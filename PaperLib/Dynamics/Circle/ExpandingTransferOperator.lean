module

public import PaperLib.Dynamics.Circle.CircleC1Complex
public import PaperLib.Dynamics.Circle.ExpandingConjugacyMME
public import PaperLib.Dynamics.Circle.SmoothExpandingMap
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.Instances.AddCircle.Lift

/-!
# Bounded Distortion, Ruelle Transfer Operators, and Spectral Decomposition on the Circle

Bounded distortion estimates for $C^2$ expanding circle maps $f : \mathbb{S} \to \mathbb{S}$,
real and complex Ruelle transfer operators on $C^1(\mathbb{S})$ and $C^1(\mathbb{S}, \mathbb{C})$,
the rank-one spectral projection onto constants with respect to `expandingCircleMME f`, and the
uniform Lasota--Yorke spectral bound $\|(L - K \Pi)^n \varphi\|_1 \le 2 e^D \|\varphi\|_1$.

## Main declarations

- `circleSecondDerivMax`, `expandingDistortionConst`,
  `abs_log_deriv_iterate_expandingBranch_sub_le`, `sum_deriv_expandingBranch_le`,
  `sum_inv_deriv_iterate_le`, `expandingTransferOp`, `expandingTransferOpComplex`,
  `expandingSpectralProj`, `expandingSpectralRem`, `norm_expandingSpectralRem_iterate_le`,
  `expandingDistortionConst_circleMulMap`, `expandingDistortionConst_sinCosExpandingMap_pos`.

## References

* Kostiantyn Drach, Zhi Fu, Vadim Kaloshin, Zhiqiang Li, Carlangelo Liverani, *Normal
  distribution of Lyapunov exponents of periodic orbits for expanding circle maps*,
  arXiv:2511.15662 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace Dynamics

open Filter Function MeasureTheory Set
open scoped ContDiff Manifold Topology

section BoundedDistortion

private lemma periodic_deriv_deriv_circleMapLift (f : UnitAddCircle → UnitAddCircle) :
    Periodic (deriv (deriv (circleMapLift f))) 1 := fun x ↦ by
  rw [← deriv_comp_add_const (deriv (circleMapLift f)) 1 x,
    show (fun u : ℝ ↦ deriv (circleMapLift f) (u + 1)) = deriv (circleMapLift f) from
      funext (periodic_deriv_circleMapLift f)]

/-- Compact maximum of $|(\tilde{f})''(x)|$ on $[0, 1]$ for $C^2$ expanding $f$, and $0$ else. -/
noncomputable def circleSecondDerivMax (f : UnitAddCircle → UnitAddCircle) : ℝ :=
  @dite _ (IsExpandingCircleMap 2 f) (Classical.propDecidable _)
    (fun _ ↦ sSup ((fun x : ℝ ↦ |deriv (deriv (circleMapLift f)) x|) '' Icc 0 1)) (fun _ ↦ 0)

/-- Definitional equality for `Dynamics.circleSecondDerivMax`. -/
lemma circleSecondDerivMax_def (f : UnitAddCircle → UnitAddCircle) :
    circleSecondDerivMax f = @dite _ (IsExpandingCircleMap 2 f) (Classical.propDecidable _)
      (fun _ ↦ sSup ((fun x : ℝ ↦ |deriv (deriv (circleMapLift f)) x|) '' Icc 0 1))
      (fun _ ↦ 0) := by rw [circleSecondDerivMax]

private lemma continuous_deriv_deriv_circleMapLift {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) : Continuous (deriv (deriv (circleMapLift f))) :=
  (contDiff_succ_iff_deriv.mp (hf.contDiff_circleMapLift :
    ContDiff ℝ (1 + 1) (circleMapLift f))).2.2.continuous_deriv_one

/-- Nonnegativity of `Dynamics.circleSecondDerivMax f`. -/
theorem circleSecondDerivMax_nonneg (f : UnitAddCircle → UnitAddCircle) :
    0 ≤ circleSecondDerivMax f := by
  by_cases hf : IsExpandingCircleMap 2 f
  · rw [circleSecondDerivMax_def, dite_eq_left_of_eq_true (eq_true hf)]
    exact (abs_nonneg _).trans (le_csSup (isCompact_Icc.image
      (continuous_deriv_deriv_circleMapLift hf).abs).bddAbove ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)
  · rw [circleSecondDerivMax_def, dite_eq_right_of_eq_false (eq_false hf)]

/-- Uniform second-derivative bound $|(\tilde{f})''(x)| \le \mathrm{circleSecondDerivMax}(f)$. -/
theorem abs_deriv_deriv_circleMapLift_le {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (x : ℝ) :
    |deriv (deriv (circleMapLift f)) x| ≤ circleSecondDerivMax f := by
  rw [circleSecondDerivMax_def, dite_eq_left_of_eq_true (eq_true hf)]
  have hper := ((periodic_deriv_deriv_circleMapLift f).int_mul ⌊x⌋ (Int.fract x)).symm
  rw [mul_one, Int.fract_add_floor] at hper
  exact hper ▸ le_csSup (isCompact_Icc.image (continuous_deriv_deriv_circleMapLift
    hf).abs).bddAbove ⟨Int.fract x, ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩, rfl⟩

/-- Bounded distortion constant $D(f) = M_2(f) / (\lambda_*(f) (\lambda_*(f) - 1))$. -/
noncomputable def expandingDistortionConst (f : UnitAddCircle → UnitAddCircle) : ℝ :=
  @dite _ (IsExpandingCircleMap 2 f) (Classical.propDecidable _)
    (fun _ ↦ circleSecondDerivMax f / (circleMinExpansion f * (circleMinExpansion f - 1)))
    (fun _ ↦ 0)

/-- Definitional equality for `Dynamics.expandingDistortionConst`. -/
lemma expandingDistortionConst_def (f : UnitAddCircle → UnitAddCircle) :
    expandingDistortionConst f = @dite _ (IsExpandingCircleMap 2 f) (Classical.propDecidable _)
      (fun _ ↦ circleSecondDerivMax f / (circleMinExpansion f * (circleMinExpansion f - 1)))
      (fun _ ↦ 0) := by rw [expandingDistortionConst]

/-- Nonnegativity of `Dynamics.expandingDistortionConst f`. -/
theorem expandingDistortionConst_nonneg (f : UnitAddCircle → UnitAddCircle) :
    0 ≤ expandingDistortionConst f := by
  by_cases hf : IsExpandingCircleMap 2 f
  · rw [expandingDistortionConst_def, dite_eq_left_of_eq_true (eq_true hf)]
    have hlam := one_lt_circleMinExpansion hf
    exact div_nonneg (circleSecondDerivMax_nonneg f)
      (mul_nonneg (zero_lt_one.trans hlam).le (sub_pos.mpr hlam).le)
  · rw [expandingDistortionConst_def, dite_eq_right_of_eq_false (eq_false hf)]

private lemma iterate_succ_expandingBranch_eq {r : ℕ∞ω} {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap r f) {F : ℝ → ℝ} (hF : IsCircleMapLift F f)
    {n k : ℕ} (hk : k ≤ n) (j : ℕ) (x : ℝ) :
    F^[k] (expandingBranch F n j x) = expandingBranch F (n - k) j x := by
  have hd := hf.one_lt_deriv_of_isCircleMapLift hF
  refine ((bijective_of_one_lt_deriv hd).iterate (n - k)).1 ?_
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel hk,
    iterate_expandingBranch hd n j x, iterate_expandingBranch hd (n - k) j x]

/-- Derivative witness `HasDerivAt` for `expandingBranch (circleMapLift f) n j`. -/
theorem hasDerivAt_expandingBranch {r : ℕ∞ω} {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap r f) (n j : ℕ) (x : ℝ) :
    HasDerivAt (expandingBranch (circleMapLift f) n j) (circleDeriv (f^[n])
      ((expandingBranch (circleMapLift f) n j x : ℝ) : UnitAddCircle))⁻¹ x := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [show expandingBranch (circleMapLift f) 0 j = fun u : ℝ ↦ u + (j : ℝ) from funext fun u ↦ by
      simpa [expandingBranch_apply, expandingCircleLiftInv_def] using Function.leftInverse_invFun
        Function.injective_id (u + j)]
    simpa using (hasDerivAt_id x).add_const (j : ℝ)
  · have hFn := (isCircleMapLift_circleMapLift hf.continuous).iterate n
    have hd := (hasDerivAt_expandingCircleLiftInv ((hf.iterate hn).one_lt_deriv_of_isCircleMapLift
      hFn) (x + j)).comp x ((hasDerivAt_id x).add_const (j : ℝ))
    rw [show (expandingCircleLiftInv ((circleMapLift f)^[n]) ∘ fun u ↦ id u + (j : ℝ)) =
        expandingBranch (circleMapLift f) n j from funext fun u ↦ (expandingBranch_apply _ n j
      u).symm, ← expandingBranch_apply (circleMapLift f) n j x, ← eq_deriv_of_isCircleMapLift hFn]
      at hd
    simpa using hd

/-- Exact inverse-derivative formula for `expandingBranch (circleMapLift f) n j`. -/
theorem deriv_expandingBranch_eq_inv_circleDeriv {r : ℕ∞ω} {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap r f) (n j : ℕ) (x : ℝ) :
    deriv (expandingBranch (circleMapLift f) n j) x = (circleDeriv (f^[n])
      ((expandingBranch (circleMapLift f) n j x : ℝ) : UnitAddCircle))⁻¹ :=
  (hasDerivAt_expandingBranch hf n j x).deriv

/-- Strict positivity of `deriv (expandingBranch (circleMapLift f) n j) x`. -/
theorem deriv_expandingBranch_pos {r : ℕ∞ω} {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap r f) (n j : ℕ) (x : ℝ) :
    0 < deriv (expandingBranch (circleMapLift f) n j) x := by
  rw [deriv_expandingBranch_eq_inv_circleDeriv hf n j x, inv_pos, circleDeriv_iterate hf n _]
  exact Finset.prod_pos fun k _ ↦ zero_lt_one.trans (one_lt_circleDeriv hf _)

private lemma deriv_expandingBranch_eq_prod {r : ℕ∞ω} {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap r f) (n j : ℕ) (x : ℝ) :
    deriv (expandingBranch (circleMapLift f) n j) x = ∏ k ∈ Finset.range n,
      (deriv (circleMapLift f) (expandingBranch (circleMapLift f) (n - k) j x))⁻¹ := by
  have hF := isCircleMapLift_circleMapLift hf.continuous
  rw [deriv_expandingBranch_eq_inv_circleDeriv hf n j x, circleDeriv_iterate hf n _,
    ← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun k hk ↦ by
    rw [← (hF.iterate k).semiconj, circleDeriv_coe,
      iterate_succ_expandingBranch_eq hf hF (Finset.mem_range.mp hk).le j x]

private lemma abs_log_deriv_circleMapLift_sub_le {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (u₁ u₂ : ℝ) :
    |Real.log (deriv (circleMapLift f) u₁) - Real.log (deriv (circleMapLift f) u₂)| ≤
      (circleSecondDerivMax f / circleMinExpansion f) * |u₁ - u₂| := by
  have hF := isCircleMapLift_circleMapLift hf.continuous
  have hd : ∀ u : ℝ, HasDerivAt (fun t ↦ Real.log (deriv (circleMapLift f) t))
      (deriv (deriv (circleMapLift f)) u / deriv (circleMapLift f) u) u := fun u ↦
    (hf.contDiff_circleMapLift.differentiable_deriv_two u).hasDerivAt.log
      (zero_lt_one.trans (hf.one_lt_deriv_circleMapLift u)).ne'
  simpa only [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun u _ ↦ (hd u).differentiableAt) (fun u _ ↦ by
      rw [(hd u).deriv, Real.norm_eq_abs, abs_div,
        abs_of_pos (zero_lt_one.trans (hf.one_lt_deriv_circleMapLift u))]
      exact div_le_div₀ (circleSecondDerivMax_nonneg f) (abs_deriv_deriv_circleMapLift_le hf u)
        (zero_lt_one.trans (one_lt_circleMinExpansion hf)) (circleMinExpansion_le_deriv hf hF u))
    (mem_univ u₂) (mem_univ u₁)

private lemma geom_sum_inv_sub_le {lam : ℝ} (hlam : 1 < lam) (n : ℕ) :
    ∑ k ∈ Finset.range n, lam⁻¹ ^ (n - k) ≤ (lam - 1)⁻¹ := by
  have hlam0 : 0 < lam := zero_lt_one.trans hlam
  have hinv_lt : lam⁻¹ < 1 := inv_lt_one_of_one_lt₀ hlam
  have hreidx : ∑ k ∈ Finset.range n, lam⁻¹ ^ (n - k) =
      lam⁻¹ * ∑ m ∈ Finset.range n, lam⁻¹ ^ m := by
    rw [← Finset.sum_range_reflect (fun k ↦ lam⁻¹ ^ (n - k)) n, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m hm ↦ by
      have := Finset.mem_range.mp hm; rw [show n - (n - 1 - m) = m + 1 by omega, pow_succ']
  rw [hreidx, geom_sum_eq hinv_lt.ne n, ← neg_div_neg_eq, neg_sub, neg_sub]
  exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg
    (inv_nonneg.mpr hlam0.le) n)) (sub_pos.mpr hinv_lt).le) (inv_nonneg.mpr hlam0.le)).trans_eq
    (by field_simp [hlam0.ne', (sub_pos.mpr hlam).ne'])

/-- Bounded-distortion bound $|\log \psi_{n, j}'(x) - \log \psi_{n, j}'(t)| \le D(f) |x - t|$. -/
theorem abs_log_deriv_iterate_expandingBranch_sub_le {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (n j : ℕ) (x t : ℝ) :
    |Real.log (deriv (expandingBranch (circleMapLift f) n j) x) -
        Real.log (deriv (expandingBranch (circleMapLift f) n j) t)| ≤
      expandingDistortionConst f * |x - t| := by
  have hF := isCircleMapLift_circleMapLift hf.continuous; have hlam := one_lt_circleMinExpansion hf
  have hc : 0 ≤ circleSecondDerivMax f / circleMinExpansion f :=
    div_nonneg (circleSecondDerivMax_nonneg f) (zero_lt_one.trans hlam).le
  have hlog : ∀ y : ℝ, Real.log (deriv (expandingBranch (circleMapLift f) n j) y) = -∑ k ∈
      Finset.range n, Real.log (deriv (circleMapLift f)
        (expandingBranch (circleMapLift f) (n - k) j y)) := fun y ↦ by
    rw [deriv_expandingBranch_eq_prod hf n j y, Real.log_prod fun k _ ↦ (inv_pos.mpr
      (zero_lt_one.trans (hf.one_lt_deriv_circleMapLift _))).ne', ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ Real.log_inv _
  rw [hlog x, hlog t, neg_sub_neg, ← Finset.sum_sub_distrib]
  have hsum : ∑ k ∈ Finset.range n, |Real.log (deriv (circleMapLift f)
        (expandingBranch (circleMapLift f) (n - k) j t)) - Real.log (deriv (circleMapLift f)
        (expandingBranch (circleMapLift f) (n - k) j x))| ≤
      ∑ k ∈ Finset.range n, (circleSecondDerivMax f / circleMinExpansion f) *
        ((circleMinExpansion f)⁻¹ ^ (n - k) * |x - t|) := Finset.sum_le_sum fun k _ ↦
    (abs_log_deriv_circleMapLift_sub_le hf _ _).trans (by
      rw [abs_sub_comm]
      exact mul_le_mul_of_nonneg_left
        (abs_expandingBranch_sub_le_circleMinExpansion hf hF (n - k) j x t) hc)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (hsum.trans ?_)
  simp_rw [← mul_assoc]; rw [← Finset.sum_mul, ← Finset.mul_sum, expandingDistortionConst_def,
    dite_eq_left_of_eq_true (eq_true hf)]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (geom_sum_inv_sub_le hlam n)
    hc).trans_eq (by rw [← div_eq_mul_inv, div_div])) (abs_nonneg _)

/-- Normalization integral $\int_0^1 \sum_{j = 0}^{K^n - 1} \psi_{n, j}'(t)\, dt = 1$. -/
theorem sum_deriv_expandingBranch_eq_one_integral {r : ℕ∞ω} {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap r f) (n : ℕ) : ∫ t in (0 : ℝ)..1,
      ∑ j : Fin (expandingDeg f ^ n), deriv (expandingBranch (circleMapLift f) n j.val) t = 1 := by
  let F := circleMapLift f; have hF := isCircleMapLift_circleMapLift hf.continuous
  have hcont : ∀ j : Fin (expandingDeg f ^ n), Continuous (deriv (expandingBranch F n j.val)) :=
    fun j ↦ (contDiff_expandingBranch one_ne_zero (hf.contDiff_circleMapLift.of_le hf.one_le)
      hf.one_lt_deriv_circleMapLift n j.val).continuous_deriv_one
  rw [intervalIntegral.integral_finsetSum fun j _ ↦ (hcont j).intervalIntegrable 0 1]
  simp_rw [show ∀ j : Fin (expandingDeg f ^ n), (∫ t in (0 : ℝ)..1,
      deriv (expandingBranch F n j.val) t) = expandingCircleLiftInv (F^[n]) ((j.val + 1 : ℕ) : ℝ) -
        expandingCircleLiftInv (F^[n]) (j.val : ℝ) from fun j ↦ by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ (hasDerivAt_expandingBranch hf n
      j.val t).congr_deriv (deriv_expandingBranch_eq_inv_circleDeriv hf n j.val t).symm)
      ((hcont j).intervalIntegrable 0 1), expandingBranch_apply, expandingBranch_apply, zero_add,
      Nat.cast_add, Nat.cast_one, add_comm 1 (j.val : ℝ)], Fin.sum_univ_eq_sum_range (fun j : ℕ ↦
    expandingCircleLiftInv (F^[n]) ((j + 1 : ℕ) : ℝ) - expandingCircleLiftInv (F^[n]) (j : ℝ)),
    Finset.sum_range_sub (fun j : ℕ ↦ expandingCircleLiftInv (F^[n]) (j : ℝ))]
  have hdeg := expandingCircleLiftInv_iterate_add_degree_pow hf hF n 0
  rw [zero_add] at hdeg; push_cast; rw [hdeg]; ring

/-- Equality between the inverse-branch Jacobian sum and the preimage fiber sum. -/
theorem sum_inv_deriv_iterate_eq_sum_deriv_expandingBranch {r : ℕ∞ω}
    {f : UnitAddCircle → UnitAddCircle} (hf : IsExpandingCircleMap r f) (n : ℕ) (x : ℝ) :
    ∑ y ∈ (finite_preimage_iterate_singleton hf n (x : UnitAddCircle)).toFinset,
        (circleDeriv (f^[n]) y)⁻¹ =
      ∑ j : Fin (expandingDeg f ^ n), deriv (expandingBranch (circleMapLift f) n j.val) x := by
  rw [sum_preimage_iterate_singleton_eq hf (isCircleMapLift_circleMapLift hf.continuous) n x
    (fun y ↦ (circleDeriv (f^[n]) y)⁻¹)]
  exact Finset.sum_congr rfl fun j _ ↦ (deriv_expandingBranch_eq_inv_circleDeriv hf n j.val x).symm

private lemma sum_deriv_expandingBranch_fract {r : ℕ∞ω} {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap r f) (n : ℕ) (x : ℝ) :
    ∑ j : Fin (expandingDeg f ^ n), deriv (expandingBranch (circleMapLift f) n j.val) x =
      ∑ j : Fin (expandingDeg f ^ n),
        deriv (expandingBranch (circleMapLift f) n j.val) (Int.fract x) := by
  have hcoe : ((Int.fract x : ℝ) : UnitAddCircle) = (x : UnitAddCircle) := by
    have h := (UnitAddCircle.coe_add_int (Int.fract x) ⌊x⌋).symm; rwa [Int.fract_add_floor] at h
  rw [← sum_inv_deriv_iterate_eq_sum_deriv_expandingBranch hf n x,
    ← sum_inv_deriv_iterate_eq_sum_deriv_expandingBranch hf n (Int.fract x), hcoe]

private lemma sum_deriv_expandingBranch_ratio_le {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (n : ℕ) {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hv : v ∈ Icc (0 : ℝ) 1) :
    ∑ j : Fin (expandingDeg f ^ n), deriv (expandingBranch (circleMapLift f) n j.val) u ≤
      Real.exp (expandingDistortionConst f) *
        ∑ j : Fin (expandingDeg f ^ n), deriv (expandingBranch (circleMapLift f) n j.val) v := by
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
  have hD := ((le_abs_self _).trans (abs_log_deriv_iterate_expandingBranch_sub_le hf n j.val u
    v)).trans (mul_le_of_le_one_right (expandingDistortionConst_nonneg f) (abs_sub_le_iff.mpr
      ⟨by linarith [hu.2, hv.1], by linarith [hu.1, hv.2]⟩))
  have hexp := Real.exp_le_exp.mpr (by linarith : Real.log (deriv (expandingBranch (circleMapLift
    f) n j.val) u) ≤ expandingDistortionConst f + Real.log (deriv (expandingBranch (circleMapLift f)
    n j.val) v))
  rwa [Real.exp_add, Real.exp_log (deriv_expandingBranch_pos hf n j.val u),
    Real.exp_log (deriv_expandingBranch_pos hf n j.val v)] at hexp

private lemma continuous_sum_deriv_expandingBranch {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (n : ℕ) : Continuous (fun t : ℝ ↦
      ∑ j : Fin (expandingDeg f ^ n), deriv (expandingBranch (circleMapLift f) n j.val) t) :=
  continuous_finsetSum _ fun j _ ↦ (contDiff_expandingBranch one_ne_zero
    (hf.contDiff_circleMapLift.of_le (by decide)) hf.one_lt_deriv_circleMapLift n
    j.val).continuous_deriv_one

/-- Upper bounded-distortion Jacobian sum estimate $\sum_{j} \psi_{n, j}'(x) \le e^{D(f)}$. -/
theorem sum_deriv_expandingBranch_le {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (n : ℕ) (x : ℝ) :
    ∑ j : Fin (expandingDeg f ^ n), deriv (expandingBranch (circleMapLift f) n j.val) x ≤
      Real.exp (expandingDistortionConst f) := by
  rw [sum_deriv_expandingBranch_fract hf n x]
  simpa [sum_deriv_expandingBranch_eq_one_integral hf n] using intervalIntegral.integral_mono_on
    zero_le_one (continuous_const.intervalIntegrable (μ := volume) 0 1)
    (((continuous_sum_deriv_expandingBranch hf n).const_mul (Real.exp
      (expandingDistortionConst f))).intervalIntegrable (μ := volume) 0 1) fun t ht ↦
      sum_deriv_expandingBranch_ratio_le hf n ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩ ht

/-- Lower bounded-distortion Jacobian sum estimate $e^{-D(f)} \le \sum_{j} \psi_{n, j}'(x)$. -/
theorem exp_neg_expandingDistortionConst_le_sum_deriv_expandingBranch
    {f : UnitAddCircle → UnitAddCircle} (hf : IsExpandingCircleMap 2 f) (n : ℕ) (x : ℝ) :
    Real.exp (-expandingDistortionConst f) ≤
      ∑ j : Fin (expandingDeg f ^ n), deriv (expandingBranch (circleMapLift f) n j.val) x := by
  rw [sum_deriv_expandingBranch_fract hf n x]
  simpa [sum_deriv_expandingBranch_eq_one_integral hf n] using intervalIntegral.integral_mono_on
    zero_le_one (((continuous_sum_deriv_expandingBranch hf n).const_mul (Real.exp
      (-expandingDistortionConst f))).intervalIntegrable (μ := volume) 0 1)
    (continuous_const.intervalIntegrable (μ := volume) 0 1) fun t ht ↦ by
      have h := mul_le_mul_of_nonneg_left (sum_deriv_expandingBranch_ratio_le hf n ht
        ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩)
        (Real.exp_pos (-expandingDistortionConst f)).le
      rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at h

/-- Upper fiber Jacobian estimate $\sum_{y \in (f^n)^{-1}(p)} ((f^n)'(y))^{-1} \le e^{D(f)}$. -/
theorem sum_inv_deriv_iterate_le {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (n : ℕ) (p : UnitAddCircle) :
    ∑ y ∈ (finite_preimage_iterate_singleton hf n p).toFinset, (circleDeriv (f^[n]) y)⁻¹ ≤
      Real.exp (expandingDistortionConst f) := by
  induction p using QuotientAddGroup.induction_on with | H x =>
  rw [sum_inv_deriv_iterate_eq_sum_deriv_expandingBranch hf n x]
  exact sum_deriv_expandingBranch_le hf n x

/-- Lower fiber Jacobian estimate $e^{-D(f)} \le \sum_{y \in (f^n)^{-1}(p)} ((f^n)'(y))^{-1}$. -/
theorem exp_neg_expandingDistortionConst_le_sum_inv_deriv_iterate
    {f : UnitAddCircle → UnitAddCircle} (hf : IsExpandingCircleMap 2 f) (n : ℕ)
    (p : UnitAddCircle) : Real.exp (-expandingDistortionConst f) ≤
      ∑ y ∈ (finite_preimage_iterate_singleton hf n p).toFinset, (circleDeriv (f^[n]) y)⁻¹ := by
  induction p using QuotientAddGroup.induction_on with | H x =>
  rw [sum_inv_deriv_iterate_eq_sum_deriv_expandingBranch hf n x]
  exact exp_neg_expandingDistortionConst_le_sum_deriv_expandingBranch hf n x

end BoundedDistortion

section TransferOperators

private lemma continuous_toCircle_add_const_lift {f : UnitAddCircle → UnitAddCircle}
    (hf : ContMDiff 𝓘(ℝ) 𝓘(ℝ) 1 f) : ContDiff ℝ 1 (circleMapLift f) :=
  let hF := isCircleMapLift_circleMapLift hf.continuous
  AddCircle.contDiff_of_comp_coe_eq (funext fun x ↦ (hF.semiconj x).symm) hF.continuous_lift hf

/-- Pullback composition $x \mapsto \bar{\psi}(f(e(x)))$ in $C^1(\mathbb{S}^1)$. -/
noncomputable def circleFieldComp (ψ : CircleC1VectorField)
    {f : UnitAddCircle → UnitAddCircle} (hf : ContMDiff 𝓘(ℝ) 𝓘(ℝ) 1 f) :
    CircleC1VectorField where
  toFun x := ψ.toCircle (f (x : UnitAddCircle))
  periodic x := by dsimp only; rw [AddCircle.coe_add_period]
  contDiff := by
    have hF := isCircleMapLift_circleMapLift hf.continuous
    rw [show (fun x : ℝ ↦ ψ.toCircle (f (x : UnitAddCircle))) = fun x ↦ ψ (circleMapLift f x) from
      funext fun x ↦ by rw [← hF.semiconj x, CircleC1VectorField.toCircle_coe]]
    exact ψ.contDiff.comp (continuous_toCircle_add_const_lift hf)

/-- Definitional equality for `Dynamics.circleFieldComp`. -/
lemma circleFieldComp_def (ψ : CircleC1VectorField) {f : UnitAddCircle → UnitAddCircle}
    (hf : ContMDiff 𝓘(ℝ) 𝓘(ℝ) 1 f) :
    ⇑(circleFieldComp ψ hf) = fun x : ℝ ↦ ψ.toCircle (f (x : UnitAddCircle)) := by
  ext x; rw [circleFieldComp]; rfl

/-- Pointwise evaluation of `Dynamics.circleFieldComp`. -/
@[simp, grind =] lemma circleFieldComp_apply (ψ : CircleC1VectorField)
    {f : UnitAddCircle → UnitAddCircle} (hf : ContMDiff 𝓘(ℝ) 𝓘(ℝ) 1 f) (x : ℝ) :
    circleFieldComp ψ hf x = ψ.toCircle (f (x : UnitAddCircle)) := by rw [circleFieldComp_def]

/-- Pullback composition $x \mapsto \bar{\psi}(f(e(x)))$ in $C^1(\mathbb{S}^1, \mathbb{C})$. -/
noncomputable def circleComplexComp (ψ : CircleC1ComplexMap)
    {f : UnitAddCircle → UnitAddCircle} (hf : ContMDiff 𝓘(ℝ) 𝓘(ℝ) 1 f) :
    CircleC1ComplexMap where
  toFun x := ψ.toCircle (f (x : UnitAddCircle))
  periodic x := by dsimp only; rw [AddCircle.coe_add_period]
  contDiff := by
    have hF := isCircleMapLift_circleMapLift hf.continuous
    rw [show (fun x : ℝ ↦ ψ.toCircle (f (x : UnitAddCircle))) = fun x ↦ ψ (circleMapLift f x) from
      funext fun x ↦ by rw [← hF.semiconj x, CircleC1ComplexMap.toCircle_coe]]
    exact ψ.contDiff.comp (continuous_toCircle_add_const_lift hf)

/-- Definitional equality for `Dynamics.circleComplexComp`. -/
lemma circleComplexComp_def (ψ : CircleC1ComplexMap) {f : UnitAddCircle → UnitAddCircle}
    (hf : ContMDiff 𝓘(ℝ) 𝓘(ℝ) 1 f) :
    ⇑(circleComplexComp ψ hf) = fun x : ℝ ↦ ψ.toCircle (f (x : UnitAddCircle)) := by
  ext x; rw [circleComplexComp]; rfl

/-- Pointwise evaluation of `Dynamics.circleComplexComp`. -/
@[simp, grind =] lemma circleComplexComp_apply (ψ : CircleC1ComplexMap)
    {f : UnitAddCircle → UnitAddCircle} (hf : ContMDiff 𝓘(ℝ) 𝓘(ℝ) 1 f) (x : ℝ) :
    circleComplexComp ψ hf x = ψ.toCircle (f (x : UnitAddCircle)) := by rw [circleComplexComp_def]

/-- Compatibility of `Dynamics.circleComplexComp` with `CircleC1ComplexMap.ofReal`. -/
theorem circleComplexComp_ofReal (ψ : CircleC1VectorField) {f : UnitAddCircle → UnitAddCircle}
    (hf : ContMDiff 𝓘(ℝ) 𝓘(ℝ) 1 f) : circleComplexComp (CircleC1ComplexMap.ofReal ψ) hf =
      CircleC1ComplexMap.ofReal (circleFieldComp ψ hf) := by
  have hF := isCircleMapLift_circleMapLift hf.continuous
  refine CircleC1ComplexMap.ext_apply fun x ↦ ?_
  rw [circleComplexComp_apply, CircleC1ComplexMap.ofReal_apply, circleFieldComp_apply,
    ← hF.semiconj x, CircleC1ComplexMap.toCircle_coe, CircleC1VectorField.toCircle_coe,
    CircleC1ComplexMap.ofReal_apply]

private lemma ofReal_injective : Function.Injective CircleC1ComplexMap.ofReal := fun _ _ h ↦ by
  simpa only [CircleC1ComplexMap.rePart_ofReal] using congrArg CircleC1ComplexMap.rePart h

private lemma ofReal_natPow_smul (k n : ℕ) (φ : CircleC1VectorField) :
    ((k : ℂ) ^ n) • CircleC1ComplexMap.ofReal φ =
      CircleC1ComplexMap.ofReal (((k : ℝ) ^ n) • φ) :=
  CircleC1ComplexMap.ext_apply fun _ ↦ by simp

private lemma iterate_ofReal_comm {T : CircleC1VectorField →L[ℝ] CircleC1VectorField}
    {TC : CircleC1ComplexMap →L[ℂ] CircleC1ComplexMap}
    (h : ∀ φ, TC (CircleC1ComplexMap.ofReal φ) = CircleC1ComplexMap.ofReal (T φ))
    (n : ℕ) (φ : CircleC1VectorField) :
    TC^[n] (CircleC1ComplexMap.ofReal φ) = CircleC1ComplexMap.ofReal (T^[n] φ) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, h]

private lemma sum_fin_pow_one {f : UnitAddCircle → UnitAddCircle} {E : Type*} [AddCommMonoid E]
    (g : ℕ → E) : (∑ j : Fin (expandingDeg f), g j.val) = ∑ j : Fin (expandingDeg f ^ 1), g j.val :=
  Fintype.sum_equiv (finCongr (pow_one (expandingDeg f)).symm) _ _ fun _ ↦ rfl

private lemma periodic_sum_expandingBranch_one {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) {E : Type*} [AddCommMonoid E] (φcircle : UnitAddCircle → E)
    (φ : ℝ → E) (hφ : ∀ u : ℝ, φ u = φcircle (u : UnitAddCircle)) : Periodic (fun x : ℝ ↦
      ∑ j : Fin (expandingDeg f), φ (expandingBranch (circleMapLift f) 1 j.val x)) 1 := fun x ↦ by
  have hF := isCircleMapLift_circleMapLift hf.continuous; simp_rw [hφ]
  rw [← sum_preimage_singleton_eq hf hF (x + 1) φcircle,
    ← sum_preimage_singleton_eq hf hF x φcircle, AddCircle.coe_add_period]

private lemma contDiff_sum_expandingBranch {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (m n : ℕ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} (hg : ContDiff ℝ 1 g) :
    ContDiff ℝ 1 (fun x : ℝ ↦ ∑ j : Fin m, g (expandingBranch (circleMapLift f) n j.val x)) :=
  ContDiff.sum fun j _ ↦ hg.comp (contDiff_expandingBranch one_ne_zero
    (hf.contDiff_circleMapLift.of_le (by decide)) hf.one_lt_deriv_circleMapLift n j.val)

private lemma deriv_sum_expandingBranch {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (m n : ℕ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : ℝ → E} (hg : Differentiable ℝ g) (x : ℝ) :
    deriv (fun u : ℝ ↦ ∑ j : Fin m, g (expandingBranch (circleMapLift f) n j.val u)) x =
      ∑ j : Fin m, deriv (expandingBranch (circleMapLift f) n j.val) x •
        deriv g (expandingBranch (circleMapLift f) n j.val x) :=
  (HasDerivAt.fun_sum fun j _ ↦ (hg _).hasDerivAt.scomp x
    ((hasDerivAt_expandingBranch hf n j.val x).congr_deriv
      (deriv_expandingBranch_eq_inv_circleDeriv hf n j.val x).symm)).deriv

private lemma sum_expandingBranch_succ {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (n : ℕ) {E : Type*} [AddCommMonoid E] (g : ℝ → E) (x : ℝ) :
    ∑ i : Fin (expandingDeg f), ∑ k : Fin (expandingDeg f ^ n),
        g (expandingBranch (circleMapLift f) n k.val (expandingBranch
            (circleMapLift f) 1 i.val x)) =
      ∑ j : Fin (expandingDeg f ^ (n + 1)),
        g (expandingBranch (circleMapLift f) (n + 1) j.val x) := by
  set F := circleMapLift f; have hF := isCircleMapLift_circleMapLift hf.continuous
  have hderiv := hf.one_lt_deriv_circleMapLift
  have hbranch : ∀ (i : Fin (expandingDeg f)) (k : Fin (expandingDeg f ^ n)),
      expandingBranch F n k.val (expandingBranch F 1 i.val x) =
        expandingBranch F (n + 1) (i.val + expandingDeg f * k.val) x := fun i k ↦
    ((bijective_of_one_lt_deriv hderiv).iterate (n + 1)).1 <| by
      rw [iterate_expandingBranch hderiv (n + 1) (i.val + expandingDeg f * k.val) x,
        Function.iterate_succ_apply', iterate_expandingBranch hderiv n k.val _,
        show (k.val : ℝ) = ((k.val : ℤ) : ℝ) from by norm_cast,
        hF.map_add_int_eq_add_mul_degree _ (k.val : ℤ), ← hF.circleMapDegree_eq,
        ← hf.coe_expandingDeg, show circleMapLift f (expandingBranch F 1 i.val x) = x + (i.val : ℝ)
          from by simpa using iterate_expandingBranch hderiv 1 i.val x]
      push_cast; ring
  simp_rw [hbranch]; rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ((Equiv.prodComm (Fin (expandingDeg f)) (Fin (expandingDeg f ^ n))).trans
    (finProdFinEquiv.trans (finCongr (pow_succ (expandingDeg f) n).symm))) _ _ fun _ ↦ rfl

private lemma norm_sum_expandingBranch_le {f : UnitAddCircle → UnitAddCircle} (m n : ℕ)
    {E : Type*} [NormedAddCommGroup E] (g : ℝ → E) {C : ℝ} (hg : ∀ y : ℝ, ‖g y‖ ≤ C) (x : ℝ) :
    ‖∑ j : Fin m, g (expandingBranch (circleMapLift f) n j.val x)‖ ≤ (m : ℝ) * C :=
  (norm_sum_le _ _).trans ((Finset.sum_le_sum fun _ _ ↦ hg _).trans_eq (by simp))

private lemma norm_sum_deriv_expandingBranch_le {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (n : ℕ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : ℝ → E) {C : ℝ} (hC : 0 ≤ C) (hg : ∀ y : ℝ, ‖g y‖ ≤ C) (x : ℝ) :
    ‖∑ j : Fin (expandingDeg f ^ n), deriv (expandingBranch (circleMapLift f) n j.val) x •
        g (expandingBranch (circleMapLift f) n j.val x)‖ ≤
      Real.exp (expandingDistortionConst f) * C := by
  have hsum : ∑ j : Fin (expandingDeg f ^ n),
      ‖deriv (expandingBranch (circleMapLift f) n j.val) x •
        g (expandingBranch (circleMapLift f) n j.val x)‖ ≤
      ∑ j : Fin (expandingDeg f ^ n), deriv (expandingBranch (circleMapLift f) n j.val) x * C :=
    Finset.sum_le_sum fun j _ ↦ by
      rw [norm_smul, Real.norm_of_nonneg (deriv_expandingBranch_pos hf n j.val x).le]
      exact mul_le_mul_of_nonneg_left (hg _) (deriv_expandingBranch_pos hf n j.val x).le
  rw [← Finset.sum_mul] at hsum
  exact (norm_sum_le _ _).trans (hsum.trans
    (mul_le_mul_of_nonneg_right (sum_deriv_expandingBranch_le hf n x) hC))

private lemma clm_pow_apply {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (T : E →L[𝕜] E) (n : ℕ) (x : E) : (T ^ n) x = T^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih,
      Function.iterate_succ_apply']

private noncomputable def transferVecCLM {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) : CircleC1VectorField →L[ℝ] CircleC1VectorField :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦ ⟨fun x ↦ ∑ j : Fin (expandingDeg f), φ (expandingBranch (circleMapLift f) 1
        j.val x), periodic_sum_expandingBranch_one hf φ.toCircle ⇑φ fun u ↦ (φ.toCircle_coe u).symm,
        contDiff_sum_expandingBranch hf (expandingDeg f) 1 φ.contDiff⟩
      map_add' := fun _ _ ↦ DFunLike.ext _ _ fun _ ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ DFunLike.ext _ _ fun _ ↦ by simp [Finset.mul_sum] }
    ((expandingDeg f : ℝ) + Real.exp (expandingDistortionConst f)) fun φ ↦ by
      rw [add_mul]; refine CircleC1VectorField.norm_le_of_bounds (fun x _ ↦ ?_) (fun x _ ↦ ?_)
      · rw [← Real.norm_eq_abs]
        exact norm_sum_expandingBranch_le (f := f) (expandingDeg f) 1 ⇑φ φ.abs_apply_le_norm x
      · change |deriv (fun u : ℝ ↦ ∑ j : Fin (expandingDeg f),
          φ (expandingBranch (circleMapLift f) 1 j.val u)) x| ≤ _
        rw [deriv_sum_expandingBranch hf (expandingDeg f) 1 φ.differentiable_coe x,
          sum_fin_pow_one (fun j ↦ deriv (expandingBranch (circleMapLift f) 1 j) x •
            deriv φ (expandingBranch (circleMapLift f) 1 j x)), ← Real.norm_eq_abs]
        exact norm_sum_deriv_expandingBranch_le hf 1 (deriv φ) (norm_nonneg φ)
          φ.abs_deriv_le_norm x

/-- Real Ruelle transfer operator on `CircleC1VectorField` for $C^2$ expanding $f$, else $0$. -/
noncomputable def expandingTransferOp (f : UnitAddCircle → UnitAddCircle) :
    CircleC1VectorField →L[ℝ] CircleC1VectorField :=
  @dite _ (IsExpandingCircleMap 2 f) (Classical.propDecidable _)
    (fun hf ↦ transferVecCLM hf) (fun _ ↦ 0)

/-- On any map that is not $C^2$ expanding, `expandingTransferOp f = 0`. -/
theorem expandingTransferOp_of_not_isExpandingCircleMap {f : UnitAddCircle → UnitAddCircle}
    (hf : ¬ IsExpandingCircleMap 2 f) : expandingTransferOp f = 0 := by
  rw [expandingTransferOp, dite_eq_right_of_eq_false (eq_false hf)]

/-- Pointwise evaluation of `Dynamics.expandingTransferOp f` on `CircleC1VectorField`. -/
theorem expandingTransferOp_apply {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (φ : CircleC1VectorField) (x : ℝ) :
    expandingTransferOp f φ x =
      ∑ j : Fin (expandingDeg f), φ (expandingBranch (circleMapLift f) 1 j.val x) := by
  rw [expandingTransferOp, dite_eq_left_of_eq_true (eq_true hf)]; rfl

/-- Definitional characterization of `Dynamics.expandingTransferOp`. -/
lemma expandingTransferOp_def (f : UnitAddCircle → UnitAddCircle) (φ : CircleC1VectorField)
    (x : ℝ) : expandingTransferOp f φ x =
      @dite _ (IsExpandingCircleMap 2 f) (Classical.propDecidable _)
        (fun _ ↦ ∑ j : Fin (expandingDeg f), φ (expandingBranch (circleMapLift f) 1 j.val x))
        (fun _ ↦ 0) := by
  by_cases hf : IsExpandingCircleMap 2 f
  · rw [dite_eq_left_of_eq_true (eq_true hf), expandingTransferOp_apply hf]
  · rw [dite_eq_right_of_eq_false (eq_false hf), expandingTransferOp_of_not_isExpandingCircleMap hf,
      zero_apply, CircleC1VectorField.zero_apply]

private noncomputable def transferCpxCLM {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) : CircleC1ComplexMap →L[ℂ] CircleC1ComplexMap :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦ ⟨fun x ↦ ∑ j : Fin (expandingDeg f), φ (expandingBranch (circleMapLift f) 1
        j.val x), periodic_sum_expandingBranch_one hf φ.toCircle ⇑φ fun u ↦ (φ.toCircle_coe u).symm,
        contDiff_sum_expandingBranch hf (expandingDeg f) 1 φ.contDiff⟩
      map_add' := fun _ _ ↦ CircleC1ComplexMap.ext_apply fun _ ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ CircleC1ComplexMap.ext_apply fun _ ↦ by simp [Finset.mul_sum] }
    ((expandingDeg f : ℝ) + Real.exp (expandingDistortionConst f)) fun φ ↦ by
      rw [add_mul]; refine CircleC1ComplexMap.norm_le_of_bounds (fun x _ ↦ ?_) (fun x _ ↦ ?_)
      · exact norm_sum_expandingBranch_le (f := f) (expandingDeg f) 1 ⇑φ φ.norm_apply_le_norm x
      · change ‖deriv (fun u : ℝ ↦ ∑ j : Fin (expandingDeg f),
          φ (expandingBranch (circleMapLift f) 1 j.val u)) x‖ ≤ _
        rw [deriv_sum_expandingBranch hf (expandingDeg f) 1 φ.differentiable_coe x,
          sum_fin_pow_one (fun j ↦ deriv (expandingBranch (circleMapLift f) 1 j) x •
            deriv φ (expandingBranch (circleMapLift f) 1 j x))]
        exact norm_sum_deriv_expandingBranch_le hf 1 (deriv φ) (norm_nonneg φ)
          φ.norm_deriv_le_norm x

/-- Complex Ruelle transfer operator on `CircleC1ComplexMap` for $C^2$ expanding $f$, else $0$. -/
noncomputable def expandingTransferOpComplex (f : UnitAddCircle → UnitAddCircle) :
    CircleC1ComplexMap →L[ℂ] CircleC1ComplexMap :=
  @dite _ (IsExpandingCircleMap 2 f) (Classical.propDecidable _)
    (fun hf ↦ transferCpxCLM hf) (fun _ ↦ 0)

/-- On any map that is not $C^2$ expanding, `expandingTransferOpComplex f = 0`. -/
theorem expandingTransferOpComplex_of_not_isExpandingCircleMap {f : UnitAddCircle → UnitAddCircle}
    (hf : ¬ IsExpandingCircleMap 2 f) : expandingTransferOpComplex f = 0 := by
  rw [expandingTransferOpComplex, dite_eq_right_of_eq_false (eq_false hf)]

/-- Pointwise evaluation of `Dynamics.expandingTransferOpComplex f` on `CircleC1ComplexMap`. -/
theorem expandingTransferOpComplex_apply {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (φ : CircleC1ComplexMap) (x : ℝ) :
    expandingTransferOpComplex f φ x =
      ∑ j : Fin (expandingDeg f), φ (expandingBranch (circleMapLift f) 1 j.val x) := by
  rw [expandingTransferOpComplex, dite_eq_left_of_eq_true (eq_true hf)]; rfl

/-- Definitional characterization of `Dynamics.expandingTransferOpComplex`. -/
lemma expandingTransferOpComplex_def (f : UnitAddCircle → UnitAddCircle)
    (φ : CircleC1ComplexMap) (x : ℝ) : expandingTransferOpComplex f φ x =
      @dite _ (IsExpandingCircleMap 2 f) (Classical.propDecidable _)
        (fun _ ↦ ∑ j : Fin (expandingDeg f), φ (expandingBranch (circleMapLift f) 1 j.val x))
        (fun _ ↦ 0) := by
  by_cases hf : IsExpandingCircleMap 2 f
  · rw [dite_eq_left_of_eq_true (eq_true hf), expandingTransferOpComplex_apply hf]
  · rw [dite_eq_right_of_eq_false (eq_false hf),
      expandingTransferOpComplex_of_not_isExpandingCircleMap hf, zero_apply,
      CircleC1ComplexMap.zero_apply]

/-- Compatibility of `Dynamics.expandingTransferOpComplex` with `CircleC1ComplexMap.ofReal`. -/
theorem expandingTransferOpComplex_ofReal (f : UnitAddCircle → UnitAddCircle)
    (φ : CircleC1VectorField) : expandingTransferOpComplex f (CircleC1ComplexMap.ofReal φ) =
      CircleC1ComplexMap.ofReal (expandingTransferOp f φ) := by
  by_cases hf : IsExpandingCircleMap 2 f
  · refine CircleC1ComplexMap.ext_apply fun x ↦ ?_
    rw [expandingTransferOpComplex_apply hf, CircleC1ComplexMap.ofReal_apply,
      expandingTransferOp_apply hf, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun j _ ↦ CircleC1ComplexMap.ofReal_apply φ _
  · simp [expandingTransferOpComplex_of_not_isExpandingCircleMap hf,
      expandingTransferOp_of_not_isExpandingCircleMap hf]

/-- Iterated pointwise formula for `(expandingTransferOpComplex f)^[n] φ`. -/
theorem expandingTransferOpComplex_iterate_apply {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (n : ℕ) (φ : CircleC1ComplexMap) (x : ℝ) :
    (expandingTransferOpComplex f)^[n] φ x =
      ∑ j : Fin (expandingDeg f ^ n), φ (expandingBranch (circleMapLift f) n j.val x) := by
  induction n generalizing x with
  | zero =>
    rw [Function.iterate_zero_apply, pow_zero]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Fin.val_zero,
      Finset.sum_singleton, expandingBranch_apply, Function.iterate_zero, Nat.cast_zero, add_zero,
      expandingCircleLiftInv_def]
    exact congrArg φ (Function.leftInverse_invFun Function.injective_id x).symm
  | succ n ih =>
    rw [Function.iterate_succ', Function.comp_apply, expandingTransferOpComplex_apply hf]
    simp_rw [ih]; exact sum_expandingBranch_succ hf n ⇑φ x

/-- Iterated pointwise formula for `(expandingTransferOp f)^[n] φ`. -/
theorem expandingTransferOp_iterate_apply {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (n : ℕ) (φ : CircleC1VectorField) (x : ℝ) :
    (expandingTransferOp f)^[n] φ x =
      ∑ j : Fin (expandingDeg f ^ n), φ (expandingBranch (circleMapLift f) n j.val x) := by
  have h := congrArg Complex.re
    (expandingTransferOpComplex_iterate_apply hf n (CircleC1ComplexMap.ofReal φ) x)
  simpa [iterate_ofReal_comm (expandingTransferOpComplex_ofReal f)] using h

/-- Iterated preimage fiber representation of `(expandingTransferOp f)^[n] φ`. -/
theorem expandingTransferOp_iterate_toCircle {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (n : ℕ) (φ : CircleC1VectorField) (p : UnitAddCircle) :
    ((expandingTransferOp f)^[n] φ).toCircle p =
      ∑ y ∈ (finite_preimage_iterate_singleton hf n p).toFinset, φ.toCircle y := by
  induction p using QuotientAddGroup.induction_on with | H x =>
  rw [CircleC1VectorField.toCircle_coe, expandingTransferOp_iterate_apply hf,
    sum_preimage_iterate_singleton_eq hf (isCircleMapLift_circleMapLift hf.continuous) n x]
  exact Finset.sum_congr rfl fun j _ ↦ (CircleC1VectorField.toCircle_coe _ _).symm

/-- Preimage fiber representation of `Dynamics.expandingTransferOp f` on `UnitAddCircle`. -/
theorem expandingTransferOp_toCircle {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (φ : CircleC1VectorField) (p : UnitAddCircle) :
    (expandingTransferOp f φ).toCircle p =
      ∑ y ∈ (finite_preimage_singleton hf p).toFinset, φ.toCircle y := by
  simpa [show (finite_preimage_iterate_singleton hf 1 p).toFinset =
    (finite_preimage_singleton hf p).toFinset from by ext; simp] using
    expandingTransferOp_iterate_toCircle hf 1 φ p

/-- Iterated preimage fiber representation of `(expandingTransferOpComplex f)^[n] φ`. -/
theorem expandingTransferOpComplex_iterate_toCircle {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (n : ℕ) (φ : CircleC1ComplexMap) (p : UnitAddCircle) :
    ((expandingTransferOpComplex f)^[n] φ).toCircle p =
      ∑ y ∈ (finite_preimage_iterate_singleton hf n p).toFinset, φ.toCircle y := by
  induction p using QuotientAddGroup.induction_on with | H x =>
  rw [CircleC1ComplexMap.toCircle_coe, expandingTransferOpComplex_iterate_apply hf,
    sum_preimage_iterate_singleton_eq hf (isCircleMapLift_circleMapLift hf.continuous) n x]
  exact Finset.sum_congr rfl fun j _ ↦ (CircleC1ComplexMap.toCircle_coe _ _).symm

/-- Preimage fiber representation of `Dynamics.expandingTransferOpComplex f` on `UnitAddCircle`. -/
theorem expandingTransferOpComplex_toCircle {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (φ : CircleC1ComplexMap) (p : UnitAddCircle) :
    (expandingTransferOpComplex f φ).toCircle p =
      ∑ y ∈ (finite_preimage_singleton hf p).toFinset, φ.toCircle y := by
  simpa [show (finite_preimage_iterate_singleton hf 1 p).toFinset =
    (finite_preimage_singleton hf p).toFinset from by ext; simp] using
    expandingTransferOpComplex_iterate_toCircle hf 1 φ p

/-- Eigenfunction relation `expandingTransferOp f (const 1) = const (expandingDeg f)`. -/
theorem expandingTransferOp_one {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) : expandingTransferOp f (CircleC1VectorField.const 1) =
      CircleC1VectorField.const (expandingDeg f : ℝ) :=
  DFunLike.ext _ _ fun x ↦ by rw [expandingTransferOp_apply hf]; simp

/-- Action of `expandingTransferOpComplex f` on constant maps `CircleC1ComplexMap.const c`. -/
theorem expandingTransferOpComplex_const {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (c : ℂ) :
    expandingTransferOpComplex f (CircleC1ComplexMap.const c) =
      CircleC1ComplexMap.const ((expandingDeg f : ℂ) * c) :=
  CircleC1ComplexMap.ext_apply fun x ↦ by rw [expandingTransferOpComplex_apply hf]; simp

/-- Eigenfunction relation `expandingTransferOpComplex f 1 = (expandingDeg f : ℂ) • 1`. -/
theorem expandingTransferOpComplex_one {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) :
    expandingTransferOpComplex f 1 = (expandingDeg f : ℂ) • 1 :=
  CircleC1ComplexMap.ext_apply fun x ↦ by rw [expandingTransferOpComplex_apply hf]; simp

/-- Iterated complex push-pull identity
$L_{f, \mathbb{C}}^n(\varphi \cdot (\psi \circ f^n)) = L_{f, \mathbb{C}}^n(\varphi) \cdot \psi$. -/
theorem expandingTransferOpComplex_iterate_mul_comp {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (n : ℕ) (φ ψ : CircleC1ComplexMap) :
    (expandingTransferOpComplex f)^[n] (φ * circleComplexComp ψ (hf.contMDiff_one.iterate n)) =
      (expandingTransferOpComplex f)^[n] φ * ψ := CircleC1ComplexMap.ext_apply fun x ↦ by
  rw [expandingTransferOpComplex_iterate_apply hf, CircleC1ComplexMap.mul_apply,
    expandingTransferOpComplex_iterate_apply hf, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [CircleC1ComplexMap.mul_apply, circleComplexComp_apply, coe_iterate_expandingBranch hf
      (isCircleMapLift_circleMapLift hf.continuous) n j.val x, CircleC1ComplexMap.toCircle_coe]

/-- Complex push-pull identity for $L_{f, \mathbb{C}}(\varphi \cdot (\psi \circ f))$. -/
theorem expandingTransferOpComplex_mul_comp {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (φ ψ : CircleC1ComplexMap) :
    expandingTransferOpComplex f (φ * circleComplexComp ψ hf.contMDiff_one) =
      expandingTransferOpComplex f φ * ψ := expandingTransferOpComplex_iterate_mul_comp hf 1 φ ψ

/-- Iterated push-pull $L_f^n(\varphi \cdot (\psi \circ f^n)) = L_f^n(\varphi)\psi$. -/
theorem expandingTransferOp_iterate_mul_comp {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (n : ℕ) (φ ψ : CircleC1VectorField) :
    (expandingTransferOp f)^[n] (φ.mul (circleFieldComp ψ (hf.contMDiff_one.iterate n))) =
      ((expandingTransferOp f)^[n] φ).mul ψ := ofReal_injective <| by
  have h := expandingTransferOpComplex_iterate_mul_comp hf n
    (CircleC1ComplexMap.ofReal φ) (CircleC1ComplexMap.ofReal ψ)
  rwa [circleComplexComp_ofReal, ← CircleC1VectorField.ofReal_mul,
    iterate_ofReal_comm (expandingTransferOpComplex_ofReal f),
    iterate_ofReal_comm (expandingTransferOpComplex_ofReal f),
    ← CircleC1VectorField.ofReal_mul] at h

/-- Push-pull identity $L_f(\varphi \cdot (\psi \circ f)) = L_f(\varphi) \cdot \psi$. -/
theorem expandingTransferOp_mul_comp {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (φ ψ : CircleC1VectorField) :
    expandingTransferOp f (φ.mul (circleFieldComp ψ hf.contMDiff_one)) =
      (expandingTransferOp f φ).mul ψ := expandingTransferOp_iterate_mul_comp hf 1 φ ψ

/-- MME integral scaling $\int L_f \varphi\, d\mu_f = K \int \varphi\, d\mu_f$. -/
theorem integral_expandingTransferOp {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (φ : CircleC1VectorField) :
    ∫ p : UnitAddCircle, (expandingTransferOp f φ).toCircle p ∂(expandingCircleMME f) =
      (expandingDeg f : ℝ) * ∫ p : UnitAddCircle, φ.toCircle p ∂(expandingCircleMME f) := by
  simp_rw [expandingTransferOp_toCircle hf φ]
  exact integral_sum_preimage_expandingCircleMME_real hf φ.continuous_toCircle

/-- Complex MME scaling $\int L_{f, \mathbb{C}} \varphi\, d\mu_f = K \int \varphi\, d\mu_f$. -/
theorem integral_expandingTransferOpComplex {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (φ : CircleC1ComplexMap) : ∫ p : UnitAddCircle,
      (expandingTransferOpComplex f φ).toCircle p ∂(expandingCircleMME f) =
      (expandingDeg f : ℂ) * ∫ p : UnitAddCircle, φ.toCircle p ∂(expandingCircleMME f) := by
  simp_rw [expandingTransferOpComplex_toCircle hf φ]
  simpa only [Complex.real_smul, Complex.ofReal_natCast] using
    integral_sum_preimage_expandingCircleMME hf φ.continuous_toCircle

/-- Pointwise derivative formula for `(expandingTransferOpComplex f)^[n] φ`. -/
theorem deriv_expandingTransferOpComplex_iterate {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (n : ℕ) (φ : CircleC1ComplexMap) (x : ℝ) :
    deriv ((expandingTransferOpComplex f)^[n] φ) x =
      ∑ j : Fin (expandingDeg f ^ n), deriv φ (expandingBranch (circleMapLift f) n j.val x) *
        ((deriv (expandingBranch (circleMapLift f) n j.val) x : ℝ) : ℂ) := by
  rw [show ⇑((expandingTransferOpComplex f)^[n] φ) = fun u : ℝ ↦ ∑ j : Fin (expandingDeg f ^ n),
      φ (expandingBranch (circleMapLift f) n j.val u) from
    funext (expandingTransferOpComplex_iterate_apply hf n φ)]
  simpa only [Complex.real_smul, mul_comm] using
    deriv_sum_expandingBranch hf (expandingDeg f ^ n) n φ.differentiable_coe x

/-- Pointwise derivative formula for `(expandingTransferOp f)^[n] φ`. -/
theorem deriv_expandingTransferOp_iterate {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (n : ℕ) (φ : CircleC1VectorField) (x : ℝ) :
    deriv ((expandingTransferOp f)^[n] φ) x =
      ∑ j : Fin (expandingDeg f ^ n), deriv φ (expandingBranch (circleMapLift f) n j.val x) *
        deriv (expandingBranch (circleMapLift f) n j.val) x := by
  have h := congrArg Complex.re (deriv_expandingTransferOpComplex_iterate hf n
    (CircleC1ComplexMap.ofReal φ) x)
  simpa [iterate_ofReal_comm (expandingTransferOpComplex_ofReal f),
    CircleC1ComplexMap.deriv_ofReal_apply] using h

/-- Complex norm bound $\|L_{f, \mathbb{C}}^n \varphi\|_1 \le (K^n + e^{D(f)}) \|\varphi\|_1$. -/
theorem norm_expandingTransferOpComplex_iterate_le (f : UnitAddCircle → UnitAddCircle) (n : ℕ)
    (φ : CircleC1ComplexMap) : ‖(expandingTransferOpComplex f)^[n] φ‖ ≤
      ((expandingDeg f : ℝ) ^ n + Real.exp (expandingDistortionConst f)) * ‖φ‖ := by
  by_cases hf : IsExpandingCircleMap 2 f
  · rw [add_mul]; refine CircleC1ComplexMap.norm_le_of_bounds (fun x _ ↦ ?_) (fun x _ ↦ ?_)
    · rw [expandingTransferOpComplex_iterate_apply hf]; simpa only [Nat.cast_pow] using
        norm_sum_expandingBranch_le (f := f) (expandingDeg f ^ n) n ⇑φ φ.norm_apply_le_norm x
    · rw [deriv_expandingTransferOpComplex_iterate hf]; simpa only [Complex.real_smul, mul_comm]
        using norm_sum_deriv_expandingBranch_le hf n (deriv φ) (norm_nonneg φ)
          φ.norm_deriv_le_norm x
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [Function.iterate_zero_apply, pow_zero]
      nlinarith [Real.one_le_exp (expandingDistortionConst_nonneg f), norm_nonneg φ]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
      rw [Function.iterate_succ_apply', expandingTransferOpComplex_of_not_isExpandingCircleMap hf,
        zero_apply, norm_zero]; positivity

/-- Uniform real $C^1$-norm bound $\|L_f^n \varphi\|_1 \le (K^n + e^{D(f)}) \|\varphi\|_1$. -/
theorem norm_expandingTransferOp_iterate_le (f : UnitAddCircle → UnitAddCircle) (n : ℕ)
    (φ : CircleC1VectorField) : ‖(expandingTransferOp f)^[n] φ‖ ≤
      ((expandingDeg f : ℝ) ^ n + Real.exp (expandingDistortionConst f)) * ‖φ‖ := by
  simpa only [← CircleC1ComplexMap.norm_ofReal,
    ← iterate_ofReal_comm (expandingTransferOpComplex_ofReal f)] using
    norm_expandingTransferOpComplex_iterate_le f n (CircleC1ComplexMap.ofReal φ)

/-- Operator-norm bound `‖(expandingTransferOp f) ^ n‖ ≤ K ^ n + exp (D f)`. -/
theorem opNorm_expandingTransferOp_pow_le (f : UnitAddCircle → UnitAddCircle) (n : ℕ) :
    ‖(expandingTransferOp f) ^ n‖ ≤
      (expandingDeg f : ℝ) ^ n + Real.exp (expandingDistortionConst f) :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun φ ↦
    (clm_pow_apply (expandingTransferOp f) n φ).symm ▸ norm_expandingTransferOp_iterate_le f n φ

/-- Operator-norm bound `‖(expandingTransferOpComplex f) ^ n‖ ≤ K ^ n + exp (D f)`. -/
theorem opNorm_expandingTransferOpComplex_pow_le (f : UnitAddCircle → UnitAddCircle) (n : ℕ) :
    ‖(expandingTransferOpComplex f) ^ n‖ ≤
      (expandingDeg f : ℝ) ^ n + Real.exp (expandingDistortionConst f) :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun φ ↦
    (clm_pow_apply (expandingTransferOpComplex f) n φ).symm ▸
      norm_expandingTransferOpComplex_iterate_le f n φ

end TransferOperators

section SpectralDecomposition

private lemma circle_funext_coe {E : Type*} {g h : UnitAddCircle → E}
    (hcoe : ∀ x : ℝ, g (x : UnitAddCircle) = h (x : UnitAddCircle)) : g = h :=
  funext fun p ↦ by induction p using QuotientAddGroup.induction_on with | H x => exact hcoe x

private lemma integrable_circle_of_continuous {E : Type*} [NormedAddCommGroup E]
    (f : UnitAddCircle → UnitAddCircle) {g : UnitAddCircle → E} (hg : Continuous g) :
    Integrable g (expandingCircleMME f) :=
  have : IsProbabilityMeasure (expandingCircleMME f) := isProbabilityMeasure_expandingCircleMME f
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)

private lemma integral_circle_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : UnitAddCircle → UnitAddCircle) (c : E) :
    ∫ _ : UnitAddCircle, c ∂(expandingCircleMME f) = c := by
  have : IsProbabilityMeasure (expandingCircleMME f) := isProbabilityMeasure_expandingCircleMME f
  rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]

private lemma norm_integral_circle_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : UnitAddCircle → UnitAddCircle) {g : UnitAddCircle → E} (hg : Continuous g)
    {C : ℝ} (hbound : ∀ p : UnitAddCircle, ‖g p‖ ≤ C) :
    ‖∫ p : UnitAddCircle, g p ∂(expandingCircleMME f)‖ ≤ C :=
  (norm_integral_le_integral_norm g).trans ((integral_mono (integrable_circle_of_continuous f
    hg).norm (integrable_circle_of_continuous f (continuous_const : Continuous fun _ ↦ C))
    hbound).trans_eq (integral_circle_const f C))

private noncomputable def spectralProjVecCLM (f : UnitAddCircle → UnitAddCircle) :
    CircleC1VectorField →L[ℝ] CircleC1VectorField :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦
        CircleC1VectorField.const (∫ p : UnitAddCircle, φ.toCircle p ∂(expandingCircleMME f))
      map_add' := fun φ ψ ↦ DFunLike.ext _ _ fun _ ↦ by
        simp only [CircleC1VectorField.const_apply, CircleC1VectorField.add_apply]
        rw [circle_funext_coe (g := (φ + ψ).toCircle) (h := fun p ↦ φ.toCircle p + ψ.toCircle p)
          fun _ ↦ by simp, integral_add (integrable_circle_of_continuous f φ.continuous_toCircle)
          (integrable_circle_of_continuous f ψ.continuous_toCircle)]
      map_smul' := fun c φ ↦ DFunLike.ext _ _ fun _ ↦ by
        simp only [CircleC1VectorField.const_apply, CircleC1VectorField.smul_apply,
          RingHom.id_apply]
        rw [circle_funext_coe (g := (c • φ).toCircle) (h := fun p ↦ c * φ.toCircle p)
          fun _ ↦ by simp, integral_const_mul] }
    1 fun φ ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, CircleC1VectorField.norm_const, one_mul,
        ← Real.norm_eq_abs]
      exact norm_integral_circle_le f φ.continuous_toCircle
        fun p ↦ by simpa [Real.norm_eq_abs] using φ.abs_toCircle_le_norm p

/-- Rank-one spectral projection onto constants with respect to `expandingCircleMME f`. -/
noncomputable def expandingSpectralProj (f : UnitAddCircle → UnitAddCircle) :
    CircleC1VectorField →L[ℝ] CircleC1VectorField :=
  @dite _ (IsExpandingCircleMap 2 f) (Classical.propDecidable _)
    (fun _ ↦ spectralProjVecCLM f) (fun _ ↦ 0)

/-- On any map that is not $C^2$ expanding, `expandingSpectralProj f = 0`. -/
theorem expandingSpectralProj_of_not_isExpandingCircleMap {f : UnitAddCircle → UnitAddCircle}
    (hf : ¬ IsExpandingCircleMap 2 f) : expandingSpectralProj f = 0 := by
  rw [expandingSpectralProj, dite_eq_right_of_eq_false (eq_false hf)]

/-- Pointwise evaluation of `Dynamics.expandingSpectralProj f` on `CircleC1VectorField`. -/
theorem expandingSpectralProj_apply {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (φ : CircleC1VectorField) : expandingSpectralProj f φ =
      CircleC1VectorField.const (∫ p : UnitAddCircle, φ.toCircle p ∂(expandingCircleMME f)) := by
  rw [expandingSpectralProj, dite_eq_left_of_eq_true (eq_true hf)]; rfl

/-- Definitional characterization of `Dynamics.expandingSpectralProj`. -/
lemma expandingSpectralProj_def (f : UnitAddCircle → UnitAddCircle) (φ : CircleC1VectorField) :
    expandingSpectralProj f φ = @dite _ (IsExpandingCircleMap 2 f) (Classical.propDecidable _)
      (fun _ ↦ CircleC1VectorField.const
        (∫ p : UnitAddCircle, φ.toCircle p ∂(expandingCircleMME f))) (fun _ ↦ 0) := by
  by_cases hf : IsExpandingCircleMap 2 f
  · rw [dite_eq_left_of_eq_true (eq_true hf), expandingSpectralProj_apply hf]
  · rw [dite_eq_right_of_eq_false (eq_false hf),
      expandingSpectralProj_of_not_isExpandingCircleMap hf, zero_apply]

private noncomputable def spectralProjCpxCLM (f : UnitAddCircle → UnitAddCircle) :
    CircleC1ComplexMap →L[ℂ] CircleC1ComplexMap :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦
        CircleC1ComplexMap.const (∫ p : UnitAddCircle, φ.toCircle p ∂(expandingCircleMME f))
      map_add' := fun φ ψ ↦ CircleC1ComplexMap.ext_apply fun _ ↦ by
        simp only [CircleC1ComplexMap.const_apply, CircleC1ComplexMap.add_apply]
        rw [circle_funext_coe (g := (φ + ψ).toCircle) (h := fun p ↦ φ.toCircle p + ψ.toCircle p)
          fun _ ↦ by simp, integral_add (integrable_circle_of_continuous f φ.continuous_toCircle)
          (integrable_circle_of_continuous f ψ.continuous_toCircle)]
      map_smul' := fun c φ ↦ CircleC1ComplexMap.ext_apply fun _ ↦ by
        simp only [CircleC1ComplexMap.const_apply, CircleC1ComplexMap.smul_apply, RingHom.id_apply]
        rw [circle_funext_coe (g := (c • φ).toCircle) (h := fun p ↦ c * φ.toCircle p)
          fun _ ↦ by simp, integral_const_mul] }
    1 fun φ ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, CircleC1ComplexMap.norm_const, one_mul]
      exact norm_integral_circle_le f φ.continuous_toCircle φ.norm_toCircle_le_norm

/-- Complex rank-one spectral projection onto constants with respect to `expandingCircleMME f`. -/
noncomputable def expandingSpectralProjComplex (f : UnitAddCircle → UnitAddCircle) :
    CircleC1ComplexMap →L[ℂ] CircleC1ComplexMap :=
  @dite _ (IsExpandingCircleMap 2 f) (Classical.propDecidable _)
    (fun _ ↦ spectralProjCpxCLM f) (fun _ ↦ 0)

/-- On any map that is not $C^2$ expanding, `expandingSpectralProjComplex f = 0`. -/
theorem expandingSpectralProjComplex_of_not_isExpandingCircleMap
    {f : UnitAddCircle → UnitAddCircle} (hf : ¬ IsExpandingCircleMap 2 f) :
    expandingSpectralProjComplex f = 0 := by
  rw [expandingSpectralProjComplex, dite_eq_right_of_eq_false (eq_false hf)]

/-- Pointwise evaluation of `Dynamics.expandingSpectralProjComplex f` on `CircleC1ComplexMap`. -/
theorem expandingSpectralProjComplex_apply {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (φ : CircleC1ComplexMap) : expandingSpectralProjComplex f φ =
      CircleC1ComplexMap.const (∫ p : UnitAddCircle, φ.toCircle p ∂(expandingCircleMME f)) := by
  rw [expandingSpectralProjComplex, dite_eq_left_of_eq_true (eq_true hf)]; rfl

/-- Definitional characterization of `Dynamics.expandingSpectralProjComplex`. -/
lemma expandingSpectralProjComplex_def (f : UnitAddCircle → UnitAddCircle)
    (φ : CircleC1ComplexMap) : expandingSpectralProjComplex f φ =
      @dite _ (IsExpandingCircleMap 2 f) (Classical.propDecidable _)
        (fun _ ↦ CircleC1ComplexMap.const
          (∫ p : UnitAddCircle, φ.toCircle p ∂(expandingCircleMME f))) (fun _ ↦ 0) := by
  by_cases hf : IsExpandingCircleMap 2 f
  · rw [dite_eq_left_of_eq_true (eq_true hf), expandingSpectralProjComplex_apply hf]
  · rw [dite_eq_right_of_eq_false (eq_false hf),
      expandingSpectralProjComplex_of_not_isExpandingCircleMap hf, zero_apply]

/-- Compatibility of `Dynamics.expandingSpectralProjComplex` with `CircleC1ComplexMap.ofReal`. -/
theorem expandingSpectralProjComplex_ofReal (f : UnitAddCircle → UnitAddCircle)
    (φ : CircleC1VectorField) : expandingSpectralProjComplex f (CircleC1ComplexMap.ofReal φ) =
      CircleC1ComplexMap.ofReal (expandingSpectralProj f φ) := by
  by_cases hf : IsExpandingCircleMap 2 f
  · rw [expandingSpectralProjComplex_apply hf, expandingSpectralProj_apply hf,
      CircleC1ComplexMap.ofReal_const, circle_funext_coe (g := (CircleC1ComplexMap.ofReal
      φ).toCircle) (h := fun p ↦ (φ.toCircle p : ℂ)) fun _ ↦ by simp]
    exact congrArg CircleC1ComplexMap.const (Complex.ofRealCLM.integral_comp_comm
      (integrable_circle_of_continuous f φ.continuous_toCircle))
  · simp [expandingSpectralProjComplex_of_not_isExpandingCircleMap hf,
      expandingSpectralProj_of_not_isExpandingCircleMap hf]

/-- Action of `expandingSpectralProjComplex f` on constant maps `CircleC1ComplexMap.const c`. -/
theorem expandingSpectralProjComplex_const {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (c : ℂ) :
    expandingSpectralProjComplex f (CircleC1ComplexMap.const c) = CircleC1ComplexMap.const c := by
  rw [expandingSpectralProjComplex_apply hf, circle_funext_coe
    (g := (CircleC1ComplexMap.const c).toCircle) (h := fun _ ↦ c) fun _ ↦ by simp,
    integral_circle_const]

/-- Idempotence $\Pi_{f, \mathbb{C}}(\Pi_{f, \mathbb{C}} \varphi) = \Pi_{f, \mathbb{C}} \varphi$. -/
theorem expandingSpectralProjComplex_idem (f : UnitAddCircle → UnitAddCircle)
    (φ : CircleC1ComplexMap) : expandingSpectralProjComplex f (expandingSpectralProjComplex f φ) =
      expandingSpectralProjComplex f φ := by
  by_cases hf : IsExpandingCircleMap 2 f
  · conv_lhs => arg 2; rw [expandingSpectralProjComplex_apply hf]
    rw [expandingSpectralProjComplex_const hf, expandingSpectralProjComplex_apply hf]
  · simp [expandingSpectralProjComplex_of_not_isExpandingCircleMap hf]

/-- Idempotence $\Pi_f(\Pi_f \varphi) = \Pi_f \varphi$. -/
theorem expandingSpectralProj_idem (f : UnitAddCircle → UnitAddCircle) (φ : CircleC1VectorField) :
    expandingSpectralProj f (expandingSpectralProj f φ) =
      expandingSpectralProj f φ := ofReal_injective <| by
  have h := expandingSpectralProjComplex_idem f (CircleC1ComplexMap.ofReal φ)
  rwa [expandingSpectralProjComplex_ofReal, expandingSpectralProjComplex_ofReal] at h

/-- Complex commutation $L_{f, \mathbb{C}} \Pi_{f, \mathbb{C}} = K \Pi_{f, \mathbb{C}}$. -/
theorem expandingTransferOpComplex_comp_expandingSpectralProjComplex
    (f : UnitAddCircle → UnitAddCircle) (φ : CircleC1ComplexMap) :
    expandingTransferOpComplex f (expandingSpectralProjComplex f φ) =
      (expandingDeg f : ℂ) • expandingSpectralProjComplex f φ := by
  by_cases hf : IsExpandingCircleMap 2 f
  · rw [expandingSpectralProjComplex_apply hf, expandingTransferOpComplex_const hf]
    exact CircleC1ComplexMap.ext_apply fun _ ↦ by simp
  · simp [expandingTransferOpComplex_of_not_isExpandingCircleMap hf,
      expandingSpectralProjComplex_of_not_isExpandingCircleMap hf]

/-- Complex commutation $\Pi_{f, \mathbb{C}} L_{f, \mathbb{C}} = K \Pi_{f, \mathbb{C}}$. -/
theorem expandingSpectralProjComplex_comp_expandingTransferOpComplex
    (f : UnitAddCircle → UnitAddCircle) (φ : CircleC1ComplexMap) :
    expandingSpectralProjComplex f (expandingTransferOpComplex f φ) =
      (expandingDeg f : ℂ) • expandingSpectralProjComplex f φ := by
  by_cases hf : IsExpandingCircleMap 2 f
  · rw [expandingSpectralProjComplex_apply hf, integral_expandingTransferOpComplex hf,
      expandingSpectralProjComplex_apply hf]
    exact CircleC1ComplexMap.ext_apply fun _ ↦ by simp
  · simp [expandingTransferOpComplex_of_not_isExpandingCircleMap hf,
      expandingSpectralProjComplex_of_not_isExpandingCircleMap hf]

/-- Commutation $L_f(\Pi_f \varphi) = K \cdot \Pi_f \varphi$. -/
theorem expandingTransferOp_comp_expandingSpectralProj (f : UnitAddCircle → UnitAddCircle)
    (φ : CircleC1VectorField) : expandingTransferOp f (expandingSpectralProj f φ) =
      (expandingDeg f : ℝ) • expandingSpectralProj f φ := ofReal_injective <| by
  have h := expandingTransferOpComplex_comp_expandingSpectralProjComplex f
    (CircleC1ComplexMap.ofReal φ)
  rw [expandingSpectralProjComplex_ofReal, expandingTransferOpComplex_ofReal,
    ← pow_one (expandingDeg f : ℂ), ofReal_natPow_smul, pow_one] at h; simpa using h

/-- Commutation $\Pi_f(L_f \varphi) = K \cdot \Pi_f \varphi$. -/
theorem expandingSpectralProj_comp_expandingTransferOp (f : UnitAddCircle → UnitAddCircle)
    (φ : CircleC1VectorField) : expandingSpectralProj f (expandingTransferOp f φ) =
      (expandingDeg f : ℝ) • expandingSpectralProj f φ := ofReal_injective <| by
  have h := expandingSpectralProjComplex_comp_expandingTransferOpComplex f
    (CircleC1ComplexMap.ofReal φ)
  rw [expandingTransferOpComplex_ofReal, expandingSpectralProjComplex_ofReal,
    expandingSpectralProjComplex_ofReal f φ, ← pow_one (expandingDeg f : ℂ),
    ofReal_natPow_smul, pow_one] at h; simpa using h

/-- Real spectral remainder operator $Q_f = L_f - K \Pi_f$ on `CircleC1VectorField`. -/
noncomputable def expandingSpectralRem (f : UnitAddCircle → UnitAddCircle) :
    CircleC1VectorField →L[ℝ] CircleC1VectorField :=
  expandingTransferOp f - (expandingDeg f : ℝ) • expandingSpectralProj f

/-- Definitional equality for `Dynamics.expandingSpectralRem`. -/
lemma expandingSpectralRem_def (f : UnitAddCircle → UnitAddCircle) : expandingSpectralRem f =
    expandingTransferOp f - (expandingDeg f : ℝ) • expandingSpectralProj f := by
  rw [expandingSpectralRem]

/-- Evaluation of `Dynamics.expandingSpectralRem f` on `CircleC1VectorField`. -/
@[simp, grind =] lemma expandingSpectralRem_apply (f : UnitAddCircle → UnitAddCircle)
    (φ : CircleC1VectorField) : expandingSpectralRem f φ =
      expandingTransferOp f φ - (expandingDeg f : ℝ) • expandingSpectralProj f φ := by
  rw [expandingSpectralRem_def, sub_apply, smul_apply]

/-- Complex spectral remainder $Q_{f, \mathbb{C}} = L_{f, \mathbb{C}} - K \Pi_{f, \mathbb{C}}$. -/
noncomputable def expandingSpectralRemComplex (f : UnitAddCircle → UnitAddCircle) :
    CircleC1ComplexMap →L[ℂ] CircleC1ComplexMap :=
  expandingTransferOpComplex f - (expandingDeg f : ℂ) • expandingSpectralProjComplex f

/-- Definitional equality for `Dynamics.expandingSpectralRemComplex`. -/
lemma expandingSpectralRemComplex_def (f : UnitAddCircle → UnitAddCircle) :
    expandingSpectralRemComplex f = expandingTransferOpComplex f -
      (expandingDeg f : ℂ) • expandingSpectralProjComplex f := by rw [expandingSpectralRemComplex]

/-- Evaluation of `Dynamics.expandingSpectralRemComplex f` on `CircleC1ComplexMap`. -/
@[simp, grind =] lemma expandingSpectralRemComplex_apply (f : UnitAddCircle → UnitAddCircle)
    (φ : CircleC1ComplexMap) : expandingSpectralRemComplex f φ = expandingTransferOpComplex f φ -
      (expandingDeg f : ℂ) • expandingSpectralProjComplex f φ := by
  rw [expandingSpectralRemComplex_def, sub_apply, smul_apply]

/-- Compatibility of `Dynamics.expandingSpectralRemComplex` with `CircleC1ComplexMap.ofReal`. -/
theorem expandingSpectralRemComplex_ofReal (f : UnitAddCircle → UnitAddCircle)
    (φ : CircleC1VectorField) : expandingSpectralRemComplex f (CircleC1ComplexMap.ofReal φ) =
      CircleC1ComplexMap.ofReal (expandingSpectralRem f φ) := CircleC1ComplexMap.ext_apply
  fun _ ↦ by simp [expandingTransferOpComplex_ofReal, expandingSpectralProjComplex_ofReal]

/-- Annihilation of $1$ by the complex remainder: $Q_{f, \mathbb{C}}(1) = 0$. -/
theorem expandingSpectralRemComplex_one (f : UnitAddCircle → UnitAddCircle) :
    expandingSpectralRemComplex f 1 = 0 := by
  by_cases hf : IsExpandingCircleMap 2 f
  · rw [expandingSpectralRemComplex_apply, expandingTransferOpComplex_one hf,
      CircleC1ComplexMap.one_eq_const, expandingSpectralProjComplex_const hf, sub_self]
  · simp [expandingTransferOpComplex_of_not_isExpandingCircleMap hf,
      expandingSpectralProjComplex_of_not_isExpandingCircleMap hf]

/-- Annihilation of the unit constant $Q_f(\mathrm{const}\, 1) = 0$. -/
theorem expandingSpectralRem_one (f : UnitAddCircle → UnitAddCircle) :
    expandingSpectralRem f (CircleC1VectorField.const 1) = 0 := ofReal_injective <| by
  have h := expandingSpectralRemComplex_one f
  rwa [← CircleC1ComplexMap.ofReal_one, expandingSpectralRemComplex_ofReal,
    ← CircleC1ComplexMap.ofReal_zero] at h

/-- One-step spectral decomposition $L_f \varphi = K \cdot \Pi_f \varphi + Q_f \varphi$. -/
theorem expandingTransferOp_eq_proj_add_rem (f : UnitAddCircle → UnitAddCircle)
    (φ : CircleC1VectorField) : expandingTransferOp f φ = (expandingDeg f : ℝ) •
      expandingSpectralProj f φ + expandingSpectralRem f φ := by
  rw [expandingSpectralRem_apply, add_sub_cancel]

/-- Complex spectral decomposition
$L_{f, \mathbb{C}} \varphi = K \Pi_{f, \mathbb{C}} \varphi + Q_{f, \mathbb{C}} \varphi$. -/
theorem expandingTransferOpComplex_eq_proj_add_rem (f : UnitAddCircle → UnitAddCircle)
    (φ : CircleC1ComplexMap) : expandingTransferOpComplex f φ =
      (expandingDeg f : ℂ) • expandingSpectralProjComplex f φ +
        expandingSpectralRemComplex f φ := by rw [expandingSpectralRemComplex_apply, add_sub_cancel]

/-- Complex orthogonality $\Pi_{f, \mathbb{C}}(Q_{f, \mathbb{C}} \varphi) = 0$. -/
theorem expandingSpectralProjComplex_comp_expandingSpectralRemComplex
    (f : UnitAddCircle → UnitAddCircle) (φ : CircleC1ComplexMap) :
    expandingSpectralProjComplex f (expandingSpectralRemComplex f φ) = 0 := by
  rw [expandingSpectralRemComplex_apply, map_sub, map_smul,
    expandingSpectralProjComplex_comp_expandingTransferOpComplex,
    expandingSpectralProjComplex_idem, sub_self]

/-- Orthogonality $\Pi_f(Q_f \varphi) = 0$. -/
theorem expandingSpectralProj_comp_expandingSpectralRem (f : UnitAddCircle → UnitAddCircle)
    (φ : CircleC1VectorField) : expandingSpectralProj f (expandingSpectralRem f φ) = 0 := by
  rw [expandingSpectralRem_apply, map_sub, map_smul,
    expandingSpectralProj_comp_expandingTransferOp, expandingSpectralProj_idem, sub_self]

/-- Zero-mean property $\int_{\mathbb{S}} \overline{Q_f \varphi}\, d\mu_f = 0$. -/
theorem integral_expandingSpectralRem (f : UnitAddCircle → UnitAddCircle)
    (φ : CircleC1VectorField) :
    ∫ p : UnitAddCircle, (expandingSpectralRem f φ).toCircle p ∂(expandingCircleMME f) = 0 := by
  by_cases hf : IsExpandingCircleMap 2 f
  · simpa [expandingSpectralProj_apply hf] using congrArg (fun ψ : CircleC1VectorField ↦ ψ 0)
      (expandingSpectralProj_comp_expandingSpectralRem f φ)
  · rw [circle_funext_coe (g := (expandingSpectralRem f φ).toCircle) (h := fun _ ↦ 0)
      fun _ ↦ by simp [expandingTransferOp_of_not_isExpandingCircleMap hf,
        expandingSpectralProj_of_not_isExpandingCircleMap hf], integral_zero]

/-- Complex zero-mean $\int_{\mathbb{S}} \overline{Q_{f, \mathbb{C}} \varphi}\, d\mu_f = 0$. -/
theorem integral_expandingSpectralRemComplex (f : UnitAddCircle → UnitAddCircle)
    (φ : CircleC1ComplexMap) : ∫ p : UnitAddCircle,
      (expandingSpectralRemComplex f φ).toCircle p ∂(expandingCircleMME f) = 0 := by
  by_cases hf : IsExpandingCircleMap 2 f
  · simpa [expandingSpectralProjComplex_apply hf] using congrArg (fun ψ : CircleC1ComplexMap ↦ ψ 0)
      (expandingSpectralProjComplex_comp_expandingSpectralRemComplex f φ)
  · rw [circle_funext_coe (g := (expandingSpectralRemComplex f φ).toCircle) (h := fun _ ↦ 0)
      fun _ ↦ by simp [expandingTransferOpComplex_of_not_isExpandingCircleMap hf,
        expandingSpectralProjComplex_of_not_isExpandingCircleMap hf], integral_zero]

/-- Iterated complex remainder identity
$L_{f, \mathbb{C}}(Q_{f, \mathbb{C}}^n \varphi) = Q_{f, \mathbb{C}}^{n + 1} \varphi$ ($n \ge 1$). -/
theorem expandingTransferOpComplex_comp_expandingSpectralRemComplex_iterate
    (f : UnitAddCircle → UnitAddCircle) {n : ℕ} (hn : 1 ≤ n) (φ : CircleC1ComplexMap) :
    expandingTransferOpComplex f ((expandingSpectralRemComplex f)^[n] φ) =
      (expandingSpectralRemComplex f)^[n + 1] φ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h0 : expandingSpectralProjComplex f ((expandingSpectralRemComplex f)^[k + 1] φ) = 0 :=
    Function.iterate_succ_apply' (expandingSpectralRemComplex f) k φ ▸
      expandingSpectralProjComplex_comp_expandingSpectralRemComplex f _
  rw [← sub_zero (expandingTransferOpComplex f _), ← smul_zero (expandingDeg f : ℂ), ← h0,
    ← expandingSpectralRemComplex_apply,
    ← Function.iterate_succ_apply' (expandingSpectralRemComplex f)]

/-- Iterated remainder identity $L_f(Q_f^n \varphi) = Q_f^{n + 1} \varphi$ ($n \ge 1$). -/
theorem expandingTransferOp_comp_expandingSpectralRem_iterate (f : UnitAddCircle → UnitAddCircle)
    {n : ℕ} (hn : 1 ≤ n) (φ : CircleC1VectorField) :
    expandingTransferOp f ((expandingSpectralRem f)^[n] φ) =
      (expandingSpectralRem f)^[n + 1] φ := ofReal_injective <| by
  have h := expandingTransferOpComplex_comp_expandingSpectralRemComplex_iterate f hn
    (CircleC1ComplexMap.ofReal φ)
  rwa [iterate_ofReal_comm (expandingSpectralRemComplex_ofReal f) n φ,
    expandingTransferOpComplex_ofReal,
    iterate_ofReal_comm (expandingSpectralRemComplex_ofReal f) (n + 1) φ] at h

/-- Complex exact formula
$Q_{f, \mathbb{C}}^n \varphi = L_{f, \mathbb{C}}^n \varphi - K^n \Pi_{f, \mathbb{C}} \varphi$
($n \ge 1$). -/
theorem expandingSpectralRemComplex_iterate_eq (f : UnitAddCircle → UnitAddCircle) {n : ℕ}
    (hn : 1 ≤ n) (φ : CircleC1ComplexMap) : (expandingSpectralRemComplex f)^[n] φ =
      (expandingTransferOpComplex f)^[n] φ -
        ((expandingDeg f : ℂ) ^ n) • expandingSpectralProjComplex f φ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : 1 ≤ k + 1 := Nat.le_add_left 1 k
    rw [← expandingTransferOpComplex_comp_expandingSpectralRemComplex_iterate f hk φ, ih hk,
      map_sub, map_smul, expandingTransferOpComplex_comp_expandingSpectralProjComplex, smul_smul,
      ← Function.iterate_succ_apply' (expandingTransferOpComplex f), ← pow_succ]

/-- Iterated complex decomposition
$L_{f, \mathbb{C}}^n \varphi = K^n \Pi_{f, \mathbb{C}} \varphi + Q_{f, \mathbb{C}}^n \varphi$
($n \ge 1$). -/
theorem expandingTransferOpComplex_iterate_eq (f : UnitAddCircle → UnitAddCircle) {n : ℕ}
    (hn : 1 ≤ n) (φ : CircleC1ComplexMap) : (expandingTransferOpComplex f)^[n] φ =
      ((expandingDeg f : ℂ) ^ n) • expandingSpectralProjComplex f φ +
        (expandingSpectralRemComplex f)^[n] φ := by
  rw [expandingSpectralRemComplex_iterate_eq f hn φ, add_sub_cancel]

/-- Exact formula $Q_f^n \varphi = L_f^n \varphi - K^n \Pi_f \varphi$ ($n \ge 1$). -/
theorem expandingSpectralRem_iterate_eq (f : UnitAddCircle → UnitAddCircle) {n : ℕ} (hn : 1 ≤ n)
    (φ : CircleC1VectorField) : (expandingSpectralRem f)^[n] φ =
      (expandingTransferOp f)^[n] φ - ((expandingDeg f : ℝ) ^ n) • expandingSpectralProj f φ :=
  ofReal_injective <| by
    have h := expandingSpectralRemComplex_iterate_eq f hn (CircleC1ComplexMap.ofReal φ)
    rwa [iterate_ofReal_comm (expandingSpectralRemComplex_ofReal f) n φ,
      iterate_ofReal_comm (expandingTransferOpComplex_ofReal f) n φ,
      expandingSpectralProjComplex_ofReal, ofReal_natPow_smul,
      ← CircleC1ComplexMap.ofReal_sub] at h

/-- Iterated decomposition $L_f^n \varphi = K^n \Pi_f \varphi + Q_f^n \varphi$ ($n \ge 1$). -/
theorem expandingTransferOp_iterate_eq (f : UnitAddCircle → UnitAddCircle) {n : ℕ} (hn : 1 ≤ n)
    (φ : CircleC1VectorField) : (expandingTransferOp f)^[n] φ =
      ((expandingDeg f : ℝ) ^ n) • expandingSpectralProj f φ +
        (expandingSpectralRem f)^[n] φ := by
  rw [expandingSpectralRem_iterate_eq f hn φ, add_sub_cancel]

/-- Zero-mean for iterates $\int_{\mathbb{S}} \overline{Q_f^n \varphi}\, d\mu_f = 0$ ($n \ge 1$). -/
theorem integral_expandingSpectralRem_iterate (f : UnitAddCircle → UnitAddCircle) {n : ℕ}
    (hn : 1 ≤ n) (φ : CircleC1VectorField) : ∫ p : UnitAddCircle,
      ((expandingSpectralRem f)^[n] φ).toCircle p ∂(expandingCircleMME f) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Function.iterate_succ_apply']; exact integral_expandingSpectralRem f _

/-- Complex zero-mean for iterates
$\int_{\mathbb{S}} \overline{Q_{f, \mathbb{C}}^n \varphi}\, d\mu_f = 0$ ($n \ge 1$). -/
theorem integral_expandingSpectralRemComplex_iterate (f : UnitAddCircle → UnitAddCircle) {n : ℕ}
    (hn : 1 ≤ n) (φ : CircleC1ComplexMap) : ∫ p : UnitAddCircle,
      ((expandingSpectralRemComplex f)^[n] φ).toCircle p ∂(expandingCircleMME f) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Function.iterate_succ_apply']; exact integral_expandingSpectralRemComplex f _

/-- Complex derivative coincidence
$(Q_{f, \mathbb{C}}^n \varphi)'(x) = (L_{f, \mathbb{C}}^n \varphi)'(x)$ ($n \ge 1$). -/
theorem deriv_expandingSpectralRemComplex_iterate (f : UnitAddCircle → UnitAddCircle) {n : ℕ}
    (hn : 1 ≤ n) (φ : CircleC1ComplexMap) (x : ℝ) :
    deriv ((expandingSpectralRemComplex f)^[n] φ) x =
      deriv ((expandingTransferOpComplex f)^[n] φ) x := by
  rw [expandingSpectralRemComplex_iterate_eq f hn φ]
  by_cases hf : IsExpandingCircleMap 2 f
  · rw [CircleC1ComplexMap.deriv_sub_apply, expandingSpectralProjComplex_apply hf,
      CircleC1ComplexMap.deriv_smul_apply, CircleC1ComplexMap.deriv_const_apply, mul_zero,
      sub_zero]
  · simp [expandingSpectralProjComplex_of_not_isExpandingCircleMap hf]

/-- Derivative coincidence $(Q_f^n \varphi)'(x) = (L_f^n \varphi)'(x)$ ($n \ge 1$). -/
theorem deriv_expandingSpectralRem_iterate (f : UnitAddCircle → UnitAddCircle) {n : ℕ}
    (hn : 1 ≤ n) (φ : CircleC1VectorField) (x : ℝ) :
    deriv ((expandingSpectralRem f)^[n] φ) x = deriv ((expandingTransferOp f)^[n] φ) x := by
  have h := congrArg Complex.re
    (deriv_expandingSpectralRemComplex_iterate f hn (CircleC1ComplexMap.ofReal φ) x)
  simpa [iterate_ofReal_comm (expandingSpectralRemComplex_ofReal f),
    iterate_ofReal_comm (expandingTransferOpComplex_ofReal f),
    CircleC1ComplexMap.deriv_ofReal_apply] using h

private lemma norm_apply_le_of_integral_toCircle_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (f : UnitAddCircle → UnitAddCircle) {g : ℝ → E}
    (hg_per : Periodic g 1) (hg_diff : Differentiable ℝ g)
    (hmean : ∫ p : UnitAddCircle, hg_per.lift p ∂(expandingCircleMME f) = 0)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ u : ℝ, ‖deriv g u‖ ≤ B) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ‖g x‖ ≤ B := by
  have hg_cont : Continuous hg_per.lift := continuous_coinduced_dom.mpr hg_diff.continuous
  rw [show g x = ∫ q : UnitAddCircle,
      (hg_per.lift (x : UnitAddCircle) - hg_per.lift q) ∂(expandingCircleMME f) by
    rw [integral_sub (integrable_circle_of_continuous f continuous_const)
      (integrable_circle_of_continuous f hg_cont), integral_circle_const, hmean, sub_zero,
      hg_per.lift_coe]]
  refine norm_integral_circle_le f (continuous_const.sub hg_cont) fun q ↦ ?_
  induction q using QuotientAddGroup.induction_on with | H y₀ =>
  have hy : ((Int.fract y₀ : ℝ) : UnitAddCircle) = (y₀ : UnitAddCircle) := by
    have h := (UnitAddCircle.coe_add_int (Int.fract y₀) ⌊y₀⌋).symm; rwa [Int.fract_add_floor] at h
  change ‖hg_per.lift (x : UnitAddCircle) - hg_per.lift (y₀ : UnitAddCircle)‖ ≤ B
  rw [← hy, hg_per.lift_coe, hg_per.lift_coe]
  refine (convex_univ.norm_image_sub_le_of_norm_deriv_le (fun u _ ↦ hg_diff u) (fun u _ ↦ hB u)
    (mem_univ _) (mem_univ x)).trans ?_
  simpa [Real.norm_eq_abs] using mul_le_of_le_one_right hB0
    (abs_sub_le_iff.mpr ⟨by linarith [hx.2, Int.fract_nonneg y₀],
      by linarith [hx.1, Int.fract_lt_one y₀]⟩)

/-- Complex spectral bound $\|Q_{f, \mathbb{C}}^n \varphi\|_1 \le 2 e^{D(f)} \|\varphi\|_1$. -/
theorem norm_expandingSpectralRemComplex_iterate_le (f : UnitAddCircle → UnitAddCircle) (n : ℕ)
    (φ : CircleC1ComplexMap) : ‖(expandingSpectralRemComplex f)^[n] φ‖ ≤
      2 * Real.exp (expandingDistortionConst f) * ‖φ‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Function.iterate_zero_apply]
    nlinarith [Real.one_le_exp (expandingDistortionConst_nonneg f), norm_nonneg φ]
  · by_cases hf : IsExpandingCircleMap 2 f
    · set ψ := (expandingSpectralRemComplex f)^[n] φ
      have hderiv : ∀ u : ℝ, ‖deriv ψ u‖ ≤ Real.exp (expandingDistortionConst f) * ‖φ‖ := fun u ↦ by
        rw [deriv_expandingSpectralRemComplex_iterate f hn φ u,
          deriv_expandingTransferOpComplex_iterate hf n φ u]
        simpa only [Complex.real_smul, mul_comm] using norm_sum_deriv_expandingBranch_le hf n
          (deriv φ) (norm_nonneg φ) φ.norm_deriv_le_norm u
      have hval : ∀ x ∈ Icc (0 : ℝ) 1, ‖ψ x‖ ≤ Real.exp (expandingDistortionConst f) * ‖φ‖ :=
        fun x hx ↦ norm_apply_le_of_integral_toCircle_eq_zero f ψ.periodic ψ.differentiable_coe
          (by simpa [CircleC1ComplexMap.toCircle_def] using
            integral_expandingSpectralRemComplex_iterate f hn φ) (by positivity) hderiv hx
      linarith [CircleC1ComplexMap.norm_le_of_bounds hval fun x _ ↦ hderiv x]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
      rw [Function.iterate_succ_apply', expandingSpectralRemComplex_apply,
        expandingTransferOpComplex_of_not_isExpandingCircleMap hf,
        expandingSpectralProjComplex_of_not_isExpandingCircleMap hf, zero_apply,
        smul_zero, sub_zero, norm_zero]; positivity

/-- Uniform real $C^1$-norm bound $\|Q_f^n \varphi\|_1 \le 2 e^{D(f)} \|\varphi\|_1$. -/
theorem norm_expandingSpectralRem_iterate_le (f : UnitAddCircle → UnitAddCircle) (n : ℕ)
    (φ : CircleC1VectorField) :
    ‖(expandingSpectralRem f)^[n] φ‖ ≤ 2 * Real.exp (expandingDistortionConst f) * ‖φ‖ := by
  simpa only [← CircleC1ComplexMap.norm_ofReal,
    ← iterate_ofReal_comm (expandingSpectralRemComplex_ofReal f)] using
    norm_expandingSpectralRemComplex_iterate_le f n (CircleC1ComplexMap.ofReal φ)

/-- Uniform operator-norm bound `‖(expandingSpectralRem f) ^ n‖ ≤ 2 * exp (D f)`. -/
theorem opNorm_expandingSpectralRem_pow_le (f : UnitAddCircle → UnitAddCircle) (n : ℕ) :
    ‖(expandingSpectralRem f) ^ n‖ ≤ 2 * Real.exp (expandingDistortionConst f) :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun φ ↦
    (clm_pow_apply (expandingSpectralRem f) n φ).symm ▸ norm_expandingSpectralRem_iterate_le f n φ

/-- Uniform complex operator-norm bound `‖(expandingSpectralRemComplex f) ^ n‖ ≤ 2 * exp (D f)`. -/
theorem opNorm_expandingSpectralRemComplex_pow_le (f : UnitAddCircle → UnitAddCircle) (n : ℕ) :
    ‖(expandingSpectralRemComplex f) ^ n‖ ≤ 2 * Real.exp (expandingDistortionConst f) :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun φ ↦ (clm_pow_apply
    (expandingSpectralRemComplex f) n φ).symm ▸ norm_expandingSpectralRemComplex_iterate_le f n φ

/-- Exponential decay $\|K^{-n} Q_f^n \varphi\|_1 \le 2 e^{D(f)} K^{-n} \|\varphi\|_1$. -/
theorem norm_inv_deg_pow_smul_expandingSpectralRem_iterate_le
    (f : UnitAddCircle → UnitAddCircle) (n : ℕ) (φ : CircleC1VectorField) :
    ‖((expandingDeg f : ℝ)⁻¹ ^ n) • (expandingSpectralRem f)^[n] φ‖ ≤
      2 * Real.exp (expandingDistortionConst f) * ((expandingDeg f : ℝ)⁻¹ ^ n) * ‖φ‖ := by
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left (norm_expandingSpectralRem_iterate_le f n φ)
    (by positivity)).trans_eq (by ring)

/-- Decay $\|K^{-n} Q_{f, \mathbb{C}}^n \varphi\|_1 \le 2 e^{D(f)} K^{-n} \|\varphi\|_1$. -/
theorem norm_inv_deg_pow_smul_expandingSpectralRemComplex_iterate_le
    (f : UnitAddCircle → UnitAddCircle) (n : ℕ) (φ : CircleC1ComplexMap) :
    ‖((expandingDeg f : ℝ)⁻¹ ^ n) • (expandingSpectralRemComplex f)^[n] φ‖ ≤
      2 * Real.exp (expandingDistortionConst f) * ((expandingDeg f : ℝ)⁻¹ ^ n) * ‖φ‖ := by
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left (norm_expandingSpectralRemComplex_iterate_le f n φ)
    (by positivity)).trans_eq (by ring)

end SpectralDecomposition

section Witnesses

/-- Every linear multiplication map `circleMulMap m` ($m \ge 2$) is $C^2$ expanding. -/
theorem isExpandingCircleMap_two_circleMulMap {m : ℕ} (hm : 2 ≤ m) :
    IsExpandingCircleMap 2 (circleMulMap m) := isExpandingCircleMap_circleMulMap hm 2 (by decide)

/-- Every linear multiplication map `circleMulMap m` has zero distortion constant $D = 0$. -/
theorem expandingDistortionConst_circleMulMap (m : ℕ) :
    expandingDistortionConst (circleMulMap m) = 0 := by
  by_cases hm : 2 ≤ m
  · have hf := isExpandingCircleMap_two_circleMulMap hm
    have hd : deriv (circleMapLift (circleMulMap m)) = fun _ : ℝ ↦ (m : ℝ) :=
      funext fun x ↦ by rw [← circleDeriv_coe, circleDeriv_circleMulMap m (x : UnitAddCircle)]
    rw [expandingDistortionConst_def, dite_eq_left_of_eq_true (eq_true hf),
      circleSecondDerivMax_def, dite_eq_left_of_eq_true (eq_true hf)]; simp [hd]
  · rw [expandingDistortionConst_def, dite_eq_right_of_eq_false
      (eq_false (not_isExpandingCircleMap_circleMulMap_of_le_one (m := m) (by omega) 2))]

/-- Kernel witness `expandingTransferOp (circleMulMap 2) CircleC1VectorField.sinTwoPi = 0`. -/
theorem expandingTransferOp_circleMulMap_sinTwoPi :
    expandingTransferOp (circleMulMap 2) CircleC1VectorField.sinTwoPi = 0 := by
  have hf := isExpandingCircleMap_two_circleMulMap le_rfl
  have hlift : IsCircleMapLift (fun t : ℝ ↦ (2 : ℝ) * t) (circleMulMap 2) :=
    ⟨continuous_const.mul continuous_id, fun t ↦ (circleMulMap_coe 2 t).symm⟩
  refine DFunLike.ext _ _ fun x ↦ ?_
  rw [← CircleC1VectorField.toCircle_coe, expandingTransferOp_toCircle hf,
    sum_preimage_singleton_eq hf hlift x _, expandingDeg_circleMulMap 2, Fin.sum_univ_two]
  have hd : ∀ t : ℝ, 1 < deriv (fun u : ℝ ↦ (2 : ℝ) * u) t := fun _ ↦ by simp
  have hbr : ∀ j : ℕ, expandingBranch (fun t : ℝ ↦ (2 : ℝ) * t) 1 j x = (x + (j : ℝ)) / 2 :=
    fun j ↦ (bijective_of_one_lt_deriv hd).1 <| by
      have h1 := iterate_expandingBranch hd 1 j x; rw [Function.iterate_one] at h1; dsimp; linarith
  simp only [Fin.val_zero, Fin.val_one, CircleC1VectorField.toCircle_coe, hbr,
    CircleC1VectorField.sinTwoPi_apply, Nat.cast_zero, add_zero, Nat.cast_one,
    CircleC1VectorField.zero_apply]
  rw [show 2 * Real.pi * ((x + 1) / 2) = 2 * Real.pi * (x / 2) + Real.pi by ring, Real.sin_add_pi]
  ring

/-- Complex kernel witness `expandingTransferOpComplex (circleMulMap 2) sinTwoPiC = 0`. -/
theorem expandingTransferOpComplex_circleMulMap_sinTwoPiC :
    expandingTransferOpComplex (circleMulMap 2) CircleC1ComplexMap.sinTwoPiC = 0 := by
  rw [CircleC1ComplexMap.sinTwoPiC_def, expandingTransferOpComplex_ofReal,
    expandingTransferOp_circleMulMap_sinTwoPi, CircleC1ComplexMap.ofReal_zero]

/-- The real-analytic non-linearizable map `sinCosExpandingMap` is $C^2$ expanding. -/
theorem isExpandingCircleMap_two_sinCosExpandingMap : IsExpandingCircleMap 2 sinCosExpandingMap :=
  isExpandingCircleMap_sinCosExpandingMap.mono_regularity (by decide) le_top

/-- Strict positivity $0 < D(f_{\mathrm{sc}})$ on `sinCosExpandingMap`. -/
theorem expandingDistortionConst_sinCosExpandingMap_pos :
    0 < expandingDistortionConst sinCosExpandingMap := by
  have hf := isExpandingCircleMap_two_sinCosExpandingMap
  let F₀ : ℝ → ℝ := fun x ↦
    2 * x + (1 / 100 : ℝ) * (Real.sin (2 * Real.pi * x) + Real.cos (2 * Real.pi * x) - 1)
  have hlin (t : ℝ) : HasDerivAt (fun u : ℝ ↦ 2 * Real.pi * u) (2 * Real.pi) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
  have hderiv1 : deriv F₀ = fun x : ℝ ↦
      2 + (2 * Real.pi / 100) * (Real.cos (2 * Real.pi * x) - Real.sin (2 * Real.pi * x)) :=
    funext fun x ↦ (((((hasDerivAt_id x).const_mul 2).add (((((Real.hasDerivAt_sin _).comp x
      (hlin x)).add ((Real.hasDerivAt_cos _).comp x (hlin x))).sub_const 1).const_mul
      (1 / 100 : ℝ))).congr_deriv (by ring)).deriv)
  have hF2 : HasDerivAt (deriv F₀) (-(4 * Real.pi ^ 2 / 100)) 0 := by
    rw [hderiv1]
    exact ((hasDerivAt_const (0 : ℝ) (2 : ℝ)).add ((((Real.hasDerivAt_cos _).comp 0
      (hlin 0)).sub ((Real.hasDerivAt_sin _).comp 0 (hlin 0))).const_mul
      (2 * Real.pi / 100))).congr_deriv (by simp [Real.sin_zero, Real.cos_zero]; ring)
  have hbd := abs_deriv_deriv_circleMapLift_le hf 0
  rw [show deriv (circleMapLift sinCosExpandingMap) = deriv F₀ from funext fun x ↦ by
      rw [← circleDeriv_coe, eq_deriv_of_isCircleMapLift ⟨by fun_prop,
        fun t ↦ (sinCosExpandingMap_coe t).symm⟩ x],
    hF2.deriv, abs_neg, abs_of_pos (by positivity)] at hbd
  have hlam := one_lt_circleMinExpansion hf
  rw [expandingDistortionConst_def, dite_eq_left_of_eq_true (eq_true hf)]
  exact div_pos (lt_of_lt_of_le (by positivity) hbd)
    (mul_pos (zero_lt_one.trans hlam) (sub_pos.mpr hlam))

/-- Exponential decay of the normalized spectral remainder on `sinCosExpandingMap` (degree $2$). -/
theorem norm_inv_deg_pow_smul_expandingSpectralRem_sinCosExpandingMap_le (n : ℕ)
    (φ : CircleC1VectorField) :
    ‖((2 : ℝ)⁻¹ ^ n) • (expandingSpectralRem sinCosExpandingMap)^[n] φ‖ ≤
      2 * Real.exp (expandingDistortionConst sinCosExpandingMap) * ((2 : ℝ)⁻¹ ^ n) * ‖φ‖ := by
  have h := norm_inv_deg_pow_smul_expandingSpectralRem_iterate_le sinCosExpandingMap n φ
  rwa [expandingDeg_sinCosExpandingMap] at h

/-- Exponential decay of the normalized complex spectral remainder on `sinCosExpandingMap`. -/
theorem norm_inv_deg_pow_smul_expandingSpectralRemComplex_sinCosExpandingMap_le (n : ℕ)
    (φ : CircleC1ComplexMap) :
    ‖((2 : ℝ)⁻¹ ^ n) • (expandingSpectralRemComplex sinCosExpandingMap)^[n] φ‖ ≤
      2 * Real.exp (expandingDistortionConst sinCosExpandingMap) * ((2 : ℝ)⁻¹ ^ n) * ‖φ‖ := by
  have h := norm_inv_deg_pow_smul_expandingSpectralRemComplex_iterate_le sinCosExpandingMap n φ
  rwa [expandingDeg_sinCosExpandingMap] at h

end Witnesses

end Dynamics

end
