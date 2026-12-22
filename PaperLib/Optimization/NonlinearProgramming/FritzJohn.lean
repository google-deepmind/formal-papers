module

public import PaperLib.Optimization.NonlinearProgramming.MFCQ
public import PaperLib.Optimization.NonlinearProgramming.SecondOrder

import PaperLib.Optimization.MonotoneEquation.ErrorBound
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Fritz-John First-Order Optimality and Local KKT Error Bounds

Fritz-John first-order optimality, KKT–Fritz-John bridges under MFCQ and LICQ, the natural KKT
residual, and the Oberlin–Wright / Robinson local KKT error bound under LICQ, strict
complementarity, and SSOSC for $\min \{ f(x) \mid h_i(x) = 0,\ g_j(x) \ge 0 \}$:

1. **Fritz-John optimality (`IsFritzJohnPoint`)**: normalized first-order optimality on real
   seminormed spaces, projection/gradient API, `IsKKTPoint.toFritzJohn`, `yObj_pos_of_hasMFCQ`,
   and KKT multiplier recovery/uniqueness under MFCQ/LICQ.
2. **KKT residual and local error bounds (`kktResidual`)**: $\min$-based KKT residual, local
   primal-dual error bound (`exists_local_kkt_error_bound_of_ssosc`), and Euclidean
   $\ell_1/\ell_\infty$ specialization (`exists_local_kkt_error_bound_euclidean_of_ssosc`).
3. **Concrete `EuclideanSpace ℝ (Fin 2)` witnesses**: positive Fritz-John/SSOSC/error-bound,
   abnormal Fritz-John (`yObj = 0`) failing MFCQ with no KKT multiplier, and quartic KKT failing
   SSOSC and every linear local KKT error bound.

## Main declarations

- `IsFritzJohnPoint`, `isFritzJohnPoint_def`, `isFritzJohnPoint_iff`, `IsFritzJohnPoint.feasible`,
  `yObj_nonneg`, `yIneq_nonneg`, `sum_eq_one`, `compl_slackness`, `stationarity`,
  `yIneq_eq_zero_of_not_mem_activeSet`, `isFritzJohnPoint_iff_gradient`, `IsKKTPoint.toFritzJohn`,
  `exists_isFritzJohnPoint_of_isKKTPoint`, `IsFritzJohnPoint.yObj_pos_of_hasMFCQ`,
  `IsFritzJohnPoint.toKKT_of_hasMFCQ`, `exists_isKKTPoint_of_isFritzJohnPoint_hasMFCQ`,
  `existsUnique_isKKTPoint_of_isFritzJohnPoint_hasLICQ`.
- `kktResidual`, `kktResidual_def`, `kktResidual_nonneg`, `kktResidual_eq_zero_iff_isKKTPoint`,
  `exists_local_kkt_error_bound_of_ssosc`, `exists_local_kkt_error_bound_euclidean_of_ssosc`.
- `exists_isFritzJohnPoint_ssosc_error_bound_fin2`,
  `exists_isFritzJohnPoint_yObj_zero_not_hasMFCQ_fin2`,
  `exists_kkt_not_ssosc_not_local_error_bound_fin2`.

## References

* Min Jiang, Rui Shen, Zhiqing Meng, Chuangyin Dang, *Optimization Conditions and Decomposable
  Algorithms for Convertible Nonconvex Optimization*, arXiv:2202.07316 (2022) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff

namespace Optimization
namespace NonlinearProgram

/-! ### 1. Fritz-John First-Order Optimality and KKT Bridges -/

section FritzJohn
variable {E ιEq ιIneq : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype ιEq] [Fintype ιIneq]

/-- Normalized Fritz-John first-order optimality at `(x, yObj, yEq, yIneq)`: primal feasibility,
nonnegative objective and inequality multipliers, `yObj + ∑ i, |yEq i| + ∑ j, yIneq j = 1`,
complementary slackness, and Fritz-John stationarity. -/
def IsFritzJohnPoint (P : NonlinearProgram E ιEq ιIneq) (x : E)
    (yObj : ℝ) (yEq : ιEq → ℝ) (yIneq : ιIneq → ℝ) : Prop :=
  P.IsFeasible x ∧ 0 ≤ yObj ∧ (∀ j, 0 ≤ yIneq j) ∧
    yObj + (∑ i, |yEq i|) + (∑ j, yIneq j) = 1 ∧ (∀ j, yIneq j * P.ineqCon j x = 0) ∧
    yObj • fderiv ℝ P.obj x - (∑ i, yEq i • fderiv ℝ (P.eqCon i) x) -
      (∑ j, yIneq j • fderiv ℝ (P.ineqCon j) x) = 0

/-- Definitional unfolding of `NonlinearProgram.IsFritzJohnPoint`. -/
theorem isFritzJohnPoint_def (P : NonlinearProgram E ιEq ιIneq) (x : E)
    (yObj : ℝ) (yEq : ιEq → ℝ) (yIneq : ιIneq → ℝ) :
    P.IsFritzJohnPoint x yObj yEq yIneq = (P.IsFeasible x ∧ 0 ≤ yObj ∧ (∀ j, 0 ≤ yIneq j) ∧
      yObj + (∑ i, |yEq i|) + (∑ j, yIneq j) = 1 ∧ (∀ j, yIneq j * P.ineqCon j x = 0) ∧
      yObj • fderiv ℝ P.obj x - (∑ i, yEq i • fderiv ℝ (P.eqCon i) x) -
        (∑ j, yIneq j • fderiv ℝ (P.ineqCon j) x) = 0) := rfl

@[simp, grind =] theorem isFritzJohnPoint_iff (P : NonlinearProgram E ιEq ιIneq) (x : E)
    (yObj : ℝ) (yEq : ιEq → ℝ) (yIneq : ιIneq → ℝ) :
    P.IsFritzJohnPoint x yObj yEq yIneq ↔ P.IsFeasible x ∧ 0 ≤ yObj ∧ (∀ j, 0 ≤ yIneq j) ∧
      yObj + (∑ i, |yEq i|) + (∑ j, yIneq j) = 1 ∧ (∀ j, yIneq j * P.ineqCon j x = 0) ∧
      yObj • fderiv ℝ P.obj x - (∑ i, yEq i • fderiv ℝ (P.eqCon i) x) -
        (∑ j, yIneq j • fderiv ℝ (P.ineqCon j) x) = 0 := Iff.rfl
section Projections
variable {P : NonlinearProgram E ιEq ιIneq} {x : E} {yObj : ℝ} {yEq : ιEq → ℝ} {yIneq : ιIneq → ℝ}
/-- Primal feasibility of a Fritz-John point. -/
theorem IsFritzJohnPoint.feasible (h : P.IsFritzJohnPoint x yObj yEq yIneq) : P.IsFeasible x := h.1

/-- Nonnegativity of the objective multiplier at a Fritz-John point. -/
theorem IsFritzJohnPoint.yObj_nonneg (h : P.IsFritzJohnPoint x yObj yEq yIneq) : 0 ≤ yObj := h.2.1

/-- Nonnegativity of each inequality multiplier at a Fritz-John point. -/
theorem IsFritzJohnPoint.yIneq_nonneg (h : P.IsFritzJohnPoint x yObj yEq yIneq) (j : ιIneq) :
    0 ≤ yIneq j := h.2.2.1 j

/-- $\ell_1$-normalization of multipliers at a Fritz-John point. -/
theorem IsFritzJohnPoint.sum_eq_one (h : P.IsFritzJohnPoint x yObj yEq yIneq) :
    yObj + (∑ i, |yEq i|) + (∑ j, yIneq j) = 1 := h.2.2.2.1

/-- Complementary slackness at a Fritz-John point. -/
theorem IsFritzJohnPoint.compl_slackness (h : P.IsFritzJohnPoint x yObj yEq yIneq) (j : ιIneq) :
    yIneq j * P.ineqCon j x = 0 := h.2.2.2.2.1 j

/-- Stationarity of the Fritz-John Lagrangian derivative at a Fritz-John point. -/
theorem IsFritzJohnPoint.stationarity (h : P.IsFritzJohnPoint x yObj yEq yIneq) :
    yObj • fderiv ℝ P.obj x - (∑ i, yEq i • fderiv ℝ (P.eqCon i) x) -
      (∑ j, yIneq j • fderiv ℝ (P.ineqCon j) x) = 0 := h.2.2.2.2.2

/-- Every inactive inequality multiplier at a Fritz-John point vanishes. -/
theorem IsFritzJohnPoint.yIneq_eq_zero_of_not_mem_activeSet
    (h : P.IsFritzJohnPoint x yObj yEq yIneq) {j : ιIneq} (hj : j ∉ P.activeSet x) :
    yIneq j = 0 := (mul_eq_zero.1 (h.compl_slackness j)).resolve_right hj

/-- Under MFCQ, the objective multiplier `yObj` of any Fritz-John point at `x` is positive. -/
theorem IsFritzJohnPoint.yObj_pos_of_hasMFCQ (h : P.IsFritzJohnPoint x yObj yEq yIneq)
    (hmfcq : P.HasMFCQ x) : 0 < yObj := by
  by_contra hnot
  have hy0 : yObj = 0 := le_antisymm (not_lt.1 hnot) h.yObj_nonneg
  obtain ⟨hEqIndep, d, hdEq, hdIneq⟩ := hmfcq
  have hsum0 : (∑ i, yEq i • fderiv ℝ (P.eqCon i) x) +
      (∑ j, yIneq j • fderiv ℝ (P.ineqCon j) x) = 0 := by
    have hs := h.stationarity; rw [hy0, zero_smul, zero_sub, sub_eq_zero] at hs
    rw [← hs, add_neg_cancel]
  have hd_sum : ∑ j : ιIneq, yIneq j * fderiv ℝ (P.ineqCon j) x d = 0 := by
    simpa only [add_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul, zero_apply,
      hdEq, mul_zero, Finset.sum_const_zero, zero_add] using
      congr_arg (fun L : StrongDual ℝ E ↦ L d) hsum0
  have hterms : ∀ j ∈ (Finset.univ : Finset ιIneq), 0 ≤ yIneq j * fderiv ℝ (P.ineqCon j) x d :=
    fun j _ ↦ by
      by_cases hj : j ∈ P.activeSet x <;>
        [exact mul_nonneg (h.yIneq_nonneg j) (hdIneq j hj).le;
         rw [h.yIneq_eq_zero_of_not_mem_activeSet hj, zero_mul]]
  have hyIneq0 : ∀ j : ιIneq, yIneq j = 0 := fun j ↦ by
    by_cases hj : j ∈ P.activeSet x
    · exact (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg hterms).1 hd_sum j
        (Finset.mem_univ j))).resolve_right (hdIneq j hj).ne'
    · exact h.yIneq_eq_zero_of_not_mem_activeSet hj
  have hyEq0 := Fintype.linearIndependent_iff.1 hEqIndep yEq (by simpa [hyIneq0] using hsum0)
  have h1 := h.sum_eq_one; simp [hy0, hyEq0, hyIneq0] at h1

/-- Under MFCQ, normalizing a Fritz-John point by `yObj > 0` produces KKT multipliers. -/
theorem IsFritzJohnPoint.toKKT_of_hasMFCQ (h : P.IsFritzJohnPoint x yObj yEq yIneq)
    (hmfcq : P.HasMFCQ x) : P.IsKKTPoint x (fun i ↦ yEq i / yObj) (fun j ↦ yIneq j / yObj) := by
  have hypos := h.yObj_pos_of_hasMFCQ hmfcq
  refine ⟨h.feasible, fun j ↦ div_nonneg (h.yIneq_nonneg j) hypos.le,
    fun j ↦ by rw [div_mul_eq_mul_div, h.compl_slackness j, zero_div], ?_⟩
  simpa only [smul_sub, Finset.smul_sum, smul_smul, inv_mul_cancel₀ hypos.ne', one_smul,
    div_eq_inv_mul, smul_zero] using congr_arg (yObj⁻¹ • ·) h.stationarity

/-- Under MFCQ, any Fritz-John point at `x` admits KKT multipliers. -/
theorem exists_isKKTPoint_of_isFritzJohnPoint_hasMFCQ (h : P.IsFritzJohnPoint x yObj yEq yIneq)
    (hmfcq : P.HasMFCQ x) : ∃ (μ : ιEq → ℝ) (lam : ιIneq → ℝ), P.IsKKTPoint x μ lam :=
  ⟨_, _, h.toKKT_of_hasMFCQ hmfcq⟩

/-- Under LICQ, any Fritz-John point at `x` admits unique KKT multipliers `(μ, lam)`. -/
theorem existsUnique_isKKTPoint_of_isFritzJohnPoint_hasLICQ
    (h : P.IsFritzJohnPoint x yObj yEq yIneq) (hlicq : P.HasLICQ x) :
    ∃! p : (ιEq → ℝ) × (ιIneq → ℝ), P.IsKKTPoint x p.1 p.2 :=
  let hkkt := h.toKKT_of_hasMFCQ hlicq.hasMFCQ
  ⟨(_, _), hkkt, fun _ hq ↦
    let hu := hq.unique_multipliers_of_hasLICQ hlicq hkkt; Prod.ext hu.1 hu.2⟩
end Projections
/-- Every KKT point `(x, μ, lam)` normalizes to a Fritz-John point via
`s = 1 + ∑ i, |μ i| + ∑ j, lam j ≥ 1`. -/
theorem IsKKTPoint.toFritzJohn {P : NonlinearProgram E ιEq ιIneq} {x : E}
    {μ : ιEq → ℝ} {lam : ιIneq → ℝ} (h : P.IsKKTPoint x μ lam) :
    P.IsFritzJohnPoint x (1 / (1 + (∑ i, |μ i|) + (∑ j, lam j)))
      (fun i ↦ μ i / (1 + (∑ i, |μ i|) + (∑ j, lam j)))
      (fun j ↦ lam j / (1 + (∑ i, |μ i|) + (∑ j, lam j))) := by
  set s : ℝ := 1 + (∑ i, |μ i|) + (∑ j, lam j)
  have hs : 0 < s := by
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ abs_nonneg (μ i),
      Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ h.2.1 j]
  refine ⟨h.1, div_nonneg zero_le_one hs.le, fun j ↦ div_nonneg (h.2.1 j) hs.le, ?_,
    fun j ↦ by rw [div_mul_eq_mul_div, h.compl_slackness j, zero_div], ?_⟩
  · have habs : ∑ i : ιEq, |μ i / s| = (∑ i : ιEq, |μ i|) / s := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ ↦ by rw [abs_div, abs_of_pos hs]
    rw [habs, ← Finset.sum_div, ← add_div, ← add_div, div_self hs.ne']
  · simpa only [smul_sub, Finset.smul_sum, smul_smul, div_eq_inv_mul, mul_one, smul_zero] using
      congr_arg (s⁻¹ • ·) h.stationarity

/-- Every KKT point admits normalized Fritz-John multipliers. -/
theorem exists_isFritzJohnPoint_of_isKKTPoint {P : NonlinearProgram E ιEq ιIneq} {x : E}
    {μ : ιEq → ℝ} {lam : ιIneq → ℝ} (h : P.IsKKTPoint x μ lam) :
    ∃ (yObj : ℝ) (yEq : ιEq → ℝ) (yIneq : ιIneq → ℝ), P.IsFritzJohnPoint x yObj yEq yIneq :=
  ⟨_, _, _, h.toFritzJohn⟩
end FritzJohn

section FritzJohnGradient
variable {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [Fintype ιEq] [Fintype ιIneq]
/-- Equivalent gradient formulation of `IsFritzJohnPoint` on a complete real inner product space. -/
theorem isFritzJohnPoint_iff_gradient (P : NonlinearProgram E ιEq ιIneq) (x : E)
    (yObj : ℝ) (yEq : ιEq → ℝ) (yIneq : ιIneq → ℝ) :
    P.IsFritzJohnPoint x yObj yEq yIneq ↔ P.IsFeasible x ∧ 0 ≤ yObj ∧ (∀ j, 0 ≤ yIneq j) ∧
      yObj + (∑ i, |yEq i|) + (∑ j, yIneq j) = 1 ∧ (∀ j, yIneq j * P.ineqCon j x = 0) ∧
      yObj • ∇ P.obj x - (∑ i, yEq i • ∇ (P.eqCon i) x) -
        (∑ j, yIneq j • ∇ (P.ineqCon j) x) = 0 := by
  rw [isFritzJohnPoint_iff]
  have hmap : InnerProductSpace.toDual ℝ E (yObj • ∇ P.obj x - (∑ i, yEq i • ∇ (P.eqCon i) x) -
        (∑ j, yIneq j • ∇ (P.ineqCon j) x)) =
      yObj • fderiv ℝ P.obj x - (∑ i, yEq i • fderiv ℝ (P.eqCon i) x) -
        (∑ j, yIneq j • fderiv ℝ (P.ineqCon j) x) := by simp [map_sub, map_sum, map_smul]
  rw [← hmap, map_eq_zero_iff _ (InnerProductSpace.toDual ℝ E).injective]
end FritzJohnGradient

/-! ### 2. KKT Residual and Oberlin–Wright / Robinson Local KKT Error Bound -/

section KKTResidual
variable {E ιEq ιIneq : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype ιEq] [Fintype ιIneq]
/-- Natural $\min$-based KKT residual at `(x, μ, lam)`: sum of the dual stationarity norm,
$\ell_1$ equality violation, and $\ell_1$ complementarity-feasibility residual. -/
noncomputable def kktResidual (P : NonlinearProgram E ιEq ιIneq) (x : E)
    (μ : ιEq → ℝ) (lam : ιIneq → ℝ) : ℝ :=
  ‖fderiv ℝ P.obj x - (∑ i, μ i • fderiv ℝ (P.eqCon i) x) -
      (∑ j, lam j • fderiv ℝ (P.ineqCon j) x)‖ +
    (∑ i, |P.eqCon i x|) + (∑ j, |min (lam j) (P.ineqCon j x)|)

/-- Definitional unfolding of `NonlinearProgram.kktResidual`. -/
theorem kktResidual_def (P : NonlinearProgram E ιEq ιIneq) (x : E)
    (μ : ιEq → ℝ) (lam : ιIneq → ℝ) :
    P.kktResidual x μ lam = ‖fderiv ℝ P.obj x - (∑ i, μ i • fderiv ℝ (P.eqCon i) x) -
        (∑ j, lam j • fderiv ℝ (P.ineqCon j) x)‖ +
      (∑ i, |P.eqCon i x|) + (∑ j, |min (lam j) (P.ineqCon j x)|) := rfl

/-- The KKT residual is always nonnegative. -/
theorem kktResidual_nonneg (P : NonlinearProgram E ιEq ιIneq) (x : E)
    (μ : ιEq → ℝ) (lam : ιIneq → ℝ) : 0 ≤ P.kktResidual x μ lam :=
  add_nonneg (add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

private lemma strongDual_norm_eq_zero_iff {L : StrongDual ℝ E} : ‖L‖ = 0 ↔ L = 0 :=
  ⟨fun h ↦ ContinuousLinearMap.ext fun v ↦
      norm_eq_zero.1 (le_antisymm (by simpa [h] using L.le_opNorm v) (norm_nonneg _)),
    fun h ↦ by simp [h]⟩

private lemma min_eq_zero_iff_nonneg_mul_eq_zero {a b : ℝ} :
    min a b = 0 ↔ 0 ≤ a ∧ 0 ≤ b ∧ a * b = 0 :=
  ⟨fun h ↦ ⟨h ▸ min_le_left a b, h ▸ min_le_right a b, by
      rcases min_choice a b with hm | hm <;> [rw [← hm, h, zero_mul]; rw [← hm, h, mul_zero]]⟩,
    fun ⟨ha, hb, hab⟩ ↦ by
      rcases mul_eq_zero.1 hab with rfl | rfl <;> [exact min_eq_left hb; exact min_eq_right ha]⟩

/-- The natural KKT residual vanishes at `(x, μ, lam)` iff `(x, μ, lam)` is a KKT point of `P`. -/
theorem kktResidual_eq_zero_iff_isKKTPoint (P : NonlinearProgram E ιEq ιIneq) (x : E)
    (μ : ιEq → ℝ) (lam : ιIneq → ℝ) :
    P.kktResidual x μ lam = 0 ↔ P.IsKKTPoint x μ lam := by
  rw [kktResidual_def, isKKTPoint_iff, isFeasible_iff]
  have h1 := norm_nonneg (fderiv ℝ P.obj x - (∑ i, μ i • fderiv ℝ (P.eqCon i) x) -
    (∑ j, lam j • fderiv ℝ (P.ineqCon j) x))
  have h2 : 0 ≤ ∑ i : ιEq, |P.eqCon i x| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have h3 : 0 ≤ ∑ j : ιIneq, |min (lam j) (P.ineqCon j x)| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  rw [add_eq_zero_iff_of_nonneg (add_nonneg h1 h2) h3, add_eq_zero_iff_of_nonneg h1 h2,
    strongDual_norm_eq_zero_iff, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)]
  simp only [Finset.mem_univ, true_implies, abs_eq_zero, min_eq_zero_iff_nonneg_mul_eq_zero]
  exact ⟨fun ⟨⟨hs, he⟩, hm⟩ ↦ ⟨⟨he, fun j ↦ (hm j).2.1⟩, fun j ↦ (hm j).1, fun j ↦ (hm j).2.2, hs⟩,
    fun ⟨⟨he, hi⟩, hl, hc, hs⟩ ↦ ⟨⟨hs, he⟩, fun j ↦ ⟨hl j, hi j, hc j⟩⟩⟩
end KKTResidual

section LocalErrorBound
variable {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Fintype ιEq] [Fintype ιIneq]
omit [FiniteDimensional ℝ E] in
private lemma hasFDerivAt_sum_smul_fderiv_fj {Z ι : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [Fintype ι] {z₀ : Z} (pE : Z →L[ℝ] E) (pM : Z →L[ℝ] (ι → ℝ)) {g : ι → E → ℝ}
    (hg : ∀ i, ContDiffAt ℝ 2 (g i) (pE z₀)) :
    HasFDerivAt (fun z ↦ ∑ i, pM z i • fderiv ℝ (g i) (pE z))
      (∑ i, (pM z₀ i • ((fderiv ℝ (fderiv ℝ (g i)) (pE z₀)).comp pE) +
        ((ContinuousLinearMap.proj i).comp pM).smulRight (fderiv ℝ (g i) (pE z₀)))) z₀ :=
  HasFDerivAt.fun_sum fun i _ ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).comp pM).hasFDerivAt.fun_smul
      ((((hg i).fderiv_right (m := 1) (by norm_num)).differentiableAt
        one_ne_zero).hasFDerivAt.comp z₀ pE.hasFDerivAt)

omit [FiniteDimensional ℝ E] in
private lemma full_kkt_system_hasFDerivAt_and_injective
    (P : NonlinearProgram E ιEq ιIneq) {x : E} {μ : ιEq → ℝ} {lam : ιIneq → ℝ}
    [DecidablePred fun j : ιIneq ↦ j ∈ P.activeSet x]
    (hf : ContDiffAt ℝ 2 P.obj x) (hEq : ∀ i, ContDiffAt ℝ 2 (P.eqCon i) x)
    (hIneq : ∀ j, ContDiffAt ℝ 2 (P.ineqCon j) x) (hlicq : P.HasLICQ x)
    (hssosc : P.HasSSOSC x μ lam) :
    ∃ DF : (E × (ιEq → ℝ) × (ιIneq → ℝ)) →L[ℝ] (StrongDual ℝ E × (ιEq → ℝ) × (ιIneq → ℝ)),
      HasFDerivAt (fun z : E × (ιEq → ℝ) × (ιIneq → ℝ) ↦
        (fderiv ℝ P.obj z.1 - (∑ i : ιEq, z.2.1 i • fderiv ℝ (P.eqCon i) z.1) -
            (∑ j : ιIneq, z.2.2 j • fderiv ℝ (P.ineqCon j) z.1),
          fun i ↦ P.eqCon i z.1,
          fun j ↦ if j ∈ P.activeSet x then P.ineqCon j z.1 else z.2.2 j))
        DF (x, μ, lam) ∧ Function.Injective DF := by
  let Z := E × (ιEq → ℝ) × (ιIneq → ℝ); let z₀ : Z := (x, μ, lam)
  let fstZ := ContinuousLinearMap.fst ℝ E ((ιEq → ℝ) × (ιIneq → ℝ))
  let snd1Z := (ContinuousLinearMap.fst ℝ (ιEq → ℝ) (ιIneq → ℝ)).comp
    (ContinuousLinearMap.snd ℝ E ((ιEq → ℝ) × (ιIneq → ℝ)))
  let snd2Z := (ContinuousLinearMap.snd ℝ (ιEq → ℝ) (ιIneq → ℝ)).comp
    (ContinuousLinearMap.snd ℝ E ((ιEq → ℝ) × (ιIneq → ℝ)))
  have hdf := (((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt
    one_ne_zero).hasFDerivAt).comp z₀ fstZ.hasFDerivAt
  have hd2 := hasFDerivAt_pi.2 fun i : ιEq ↦
    ((hEq i).differentiableAt (by norm_num)).hasFDerivAt.comp z₀ fstZ.hasFDerivAt
  have hd3 := hasFDerivAt_pi.2 fun j : ιIneq ↦
    show HasFDerivAt (fun z : Z ↦ if j ∈ P.activeSet x then P.ineqCon j z.1 else z.2.2 j)
      (if j ∈ P.activeSet x then (fderiv ℝ (P.ineqCon j) x).comp fstZ
        else (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ιIneq ↦ ℝ) j).comp snd2Z) z₀ by
      by_cases hj : j ∈ P.activeSet x <;> simp only [hj, ↓reduceIte]
      · exact ((hIneq j).differentiableAt (by norm_num)).hasFDerivAt.comp z₀ fstZ.hasFDerivAt
      · exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ιIneq ↦ ℝ) j).comp
          snd2Z).hasFDerivAt
  refine ⟨_, ((hdf.fun_sub (hasFDerivAt_sum_smul_fderiv_fj fstZ snd1Z hEq)).fun_sub
    (hasFDerivAt_sum_smul_fderiv_fj fstZ snd2Z hIneq)).prodMk (hd2.prodMk hd3),
    LinearMap.ker_eq_bot.1 ((Submodule.eq_bot_iff _).2 fun ⟨p, dμ, dlam⟩ hker ↦ ?_)⟩
  have hfst : fstZ (p, dμ, dlam) = p := rfl
  have hs1 : snd1Z (p, dμ, dlam) = dμ := rfl; have hs2 : snd2Z (p, dμ, dlam) = dlam := rfl
  have hpeq : ∀ i, fderiv ℝ (P.eqCon i) x p = 0 := fun i ↦ congr_fun (congr_arg (·.2.1) hker) i
  have h3 : ∀ j, (if j ∈ P.activeSet x then (fderiv ℝ (P.ineqCon j) x).comp fstZ
      else (ContinuousLinearMap.proj j).comp snd2Z) (p, dμ, dlam) = 0 :=
    fun j ↦ congr_fun (congr_arg (·.2.2) hker) j
  have hpineq : ∀ j, j ∈ P.activeSet x → fderiv ℝ (P.ineqCon j) x p = 0 := fun j hj ↦ by
    simpa only [hj, ↓reduceIte, ContinuousLinearMap.comp_apply, hfst] using h3 j
  have hdl_inact : ∀ j, j ∉ P.activeSet x → dlam j = 0 := fun j hj ↦ by
    simpa only [hj, ↓reduceIte, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      hs2] using h3 j
  have h1_simp : P.lagrangianSecondDeriv x μ lam p - (∑ i, dμ i • fderiv ℝ (P.eqCon i) x) -
      (∑ j, dlam j • fderiv ℝ (P.ineqCon j) x) = 0 := by
    rw [P.lagrangianSecondDeriv_eq_sub μ lam hf hEq hIneq]
    have h1' := congr_arg Prod.fst hker
    simp only [ContinuousLinearMap.prod_apply, sub_apply, FunLike.coe_sum, Finset.sum_apply,
      add_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_coe, hfst, hs1, hs2,
      Prod.fst_zero, Finset.sum_add_distrib] at h1'
    change _ = 0 at h1'
    rw [show (∑ i : ιEq, snd1Z z₀ i • (fderiv ℝ (fderiv ℝ (P.eqCon i)) (fstZ z₀)) p) =
          ∑ i : ιEq, μ i • (fderiv ℝ (fderiv ℝ (P.eqCon i)) x) p from rfl,
      show (∑ j : ιIneq, snd2Z z₀ j • (fderiv ℝ (fderiv ℝ (P.ineqCon j)) (fstZ z₀)) p) =
          ∑ j : ιIneq, lam j • (fderiv ℝ (fderiv ℝ (P.ineqCon j)) x) p from rfl,
      show fstZ z₀ = x from rfl] at h1'
    ext v; have hv := congr_arg (fun L : StrongDual ℝ E ↦ L v) h1'
    simp only [sub_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, add_apply,
      zero_apply] at hv ⊢; linarith
  have hp0 : p = 0 := by
    by_contra hpne
    have hev := congr_arg (fun L : StrongDual ℝ E ↦ L p) h1_simp
    simp only [sub_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
      zero_apply] at hev
    have hs1' : ∑ i, dμ i * fderiv ℝ (P.eqCon i) x p = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hpeq i, mul_zero]
    have hs2' : ∑ j, dlam j * fderiv ℝ (P.ineqCon j) x p = 0 := Finset.sum_eq_zero fun j _ ↦ by
      by_cases hj : j ∈ P.activeSet x <;>
        [rw [hpineq j hj, mul_zero]; rw [hdl_inact j hj, zero_mul]]
    linarith [hssosc.pos ((P.mem_activeKernel_iff).2 ⟨hpeq, hpineq⟩) hpne]
  rw [hp0, map_zero, zero_sub] at h1_simp
  obtain ⟨hdμ, hdlam⟩ := (P.hasLICQ_iff_forall_sum_eq_zero x).1 hlicq dμ dlam hdl_inact
    (neg_eq_zero.1 (by abel_nf at h1_simp ⊢; exact h1_simp))
  exact Prod.ext hp0 (Prod.ext hdμ hdlam)

private lemma norm_pi_le_sum_abs {ι : Type*} [Fintype ι] (v : ι → ℝ) : ‖v‖ ≤ ∑ i : ι, |v i| :=
  (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ ↦ abs_nonneg (v i))).2 fun i ↦ by
    rw [Real.norm_eq_abs]
    exact Finset.single_le_sum (fun k _ ↦ abs_nonneg (v k)) (Finset.mem_univ i)

/-- **Oberlin–Wright / Robinson local KKT error bound**: at a $C^2$ KKT point `(x, μ, lam)` on a
finite-dimensional real normed space satisfying LICQ, strict complementarity, and SSOSC, the
primal-dual error `‖y - x‖ + ‖μ' - μ‖ + ‖lam' - lam‖` is linearly bounded by the KKT residual
`P.kktResidual y μ' lam'` on a neighborhood of `(x, μ, lam)`. -/
theorem exists_local_kkt_error_bound_of_ssosc (P : NonlinearProgram E ιEq ιIneq) {x : E}
    {μ : ιEq → ℝ} {lam : ιIneq → ℝ} (hf : ContDiffAt ℝ 2 P.obj x)
    (hEq : ∀ i, ContDiffAt ℝ 2 (P.eqCon i) x) (hIneq : ∀ j, ContDiffAt ℝ 2 (P.ineqCon j) x)
    (hlicq : P.HasLICQ x) (hkkt : P.IsKKTPoint x μ lam)
    (hstrict : P.HasStrictComplementarity x lam) (hssosc : P.HasSSOSC x μ lam) :
    ∃ C > 0, ∃ δ > 0, ∀ (y : E) (μ' : ιEq → ℝ) (lam' : ιIneq → ℝ),
      ‖y - x‖ ≤ δ → ‖μ' - μ‖ ≤ δ → ‖lam' - lam‖ ≤ δ →
      ‖y - x‖ + ‖μ' - μ‖ + ‖lam' - lam‖ ≤ C * P.kktResidual y μ' lam' := by
  classical
  let Z := E × (ιEq → ℝ) × (ιIneq → ℝ); let W := StrongDual ℝ E × (ιEq → ℝ) × (ιIneq → ℝ)
  let z₀ : Z := (x, μ, lam)
  by_cases hnt : Nontrivial Z
  · let b := Module.finBasis ℝ E
    have : FiniteDimensional ℝ (StrongDual ℝ E) :=
      Module.Finite.equiv (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ))
    let eE := ((LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).symm.trans
      (b.dualBasis.equivFun.trans b.equivFun.symm)).toContinuousLinearEquiv
    let eW : W ≃L[ℝ] Z := eE.prodCongr (ContinuousLinearEquiv.refl ℝ ((ιEq → ℝ) × (ιIneq → ℝ)))
    let Ftilde : Z → W := fun z ↦
      (fderiv ℝ P.obj z.1 - (∑ i : ιEq, z.2.1 i • fderiv ℝ (P.eqCon i) z.1) -
          (∑ j : ιIneq, z.2.2 j • fderiv ℝ (P.ineqCon j) z.1),
        fun i ↦ P.eqCon i z.1, fun j ↦ if j ∈ P.activeSet x then P.ineqCon j z.1 else z.2.2 j)
    have hFz₀ : Ftilde z₀ = 0 := Prod.ext hkkt.stationarity (Prod.ext (funext hkkt.1.1)
      (funext fun j ↦ by
        dsimp only [Ftilde, z₀]; split_ifs with hj
        · exact hj
        · exact hkkt.lam_eq_zero_of_not_mem_activeSet hj))
    obtain ⟨DF, hDF, hinj⟩ :=
      full_kkt_system_hasFDerivAt_and_injective P hf hEq hIneq hlicq hssosc
    let G : Z → Z := fun z ↦ eW (Ftilde z)
    let J : Z →L[ℝ] Z := eW.toContinuousLinearMap.comp DF
    have hGz₀ : G z₀ = 0 := by change eW (Ftilde z₀) = 0; rw [hFz₀, map_zero]
    have hσ := MonotoneEquation.minSingularValue_pos_of_injective (A := J) (eW.injective.comp hinj)
    obtain ⟨δ₂, hδ₂, hball, hinf, _⟩ :=
      MonotoneEquation.exists_hasBallErrorBound_of_hasFDerivAt_of_minSingularValue_pos
        hGz₀ (eW.hasFDerivAt.comp z₀ hDF) hσ
    have hev_min : ∀ᶠ z : Z in 𝓝 z₀, ∀ j : ιIneq,
        (if j ∈ P.activeSet x then P.ineqCon j z.1 else z.2.2 j) =
          min (z.2.2 j) (P.ineqCon j z.1) := Filter.eventually_all.2 fun j ↦ by
      have hc_lam := (continuous_apply j).continuousAt.comp
        (continuous_snd.continuousAt.comp (continuous_snd (X := E)).continuousAt (x := z₀))
      have hc_g := (hIneq j).continuousAt.comp (continuous_fst (Y := _)).continuousAt (x := z₀)
      by_cases hj : j ∈ P.activeSet x
      · have hpos : 0 < lam j - P.ineqCon j x := by
          rw [show P.ineqCon j x = 0 from hj, sub_zero]; exact hstrict.pos hj
        filter_upwards [(hc_lam.sub hc_g).eventually (Ioi_mem_nhds hpos)] with z hz
        simp only [hj, ↓reduceIte]; exact (min_eq_right (sub_pos.1 hz).le).symm
      · have hpos : 0 < P.ineqCon j x - lam j := by
          rw [hkkt.lam_eq_zero_of_not_mem_activeSet hj, sub_zero]
          exact hkkt.1.ineqCon_pos_of_not_mem_activeSet hj
        filter_upwards [(hc_g.sub hc_lam).eventually (Ioi_mem_nhds hpos)] with z hz
        simp only [hj, ↓reduceIte]; exact (min_eq_left (sub_pos.1 hz).le).symm
    obtain ⟨δ₁, hδ₁, hmin_ball⟩ := Metric.eventually_nhds_iff.1 hev_min
    let σ := MonotoneEquation.minSingularValue J
    let C : ℝ := 6 * (‖(eW : W →L[ℝ] Z)‖ + 1) / σ; let δ : ℝ := min δ₁ δ₂ / 2
    refine ⟨C, by positivity, δ, half_pos (lt_min hδ₁ hδ₂), fun y μ' lam' hy hμ' hlam' ↦ ?_⟩
    let z : Z := (y, μ', lam')
    have hz_lt : ‖z - z₀‖ < min δ₁ δ₂ :=
      (max_le hy (max_le hμ' hlam')).trans_lt (half_lt_self (lt_min hδ₁ hδ₂))
    have hz_ball2 : z ∈ Metric.ball z₀ δ₂ := by
      rw [Metric.mem_ball, dist_eq_norm]; exact hz_lt.trans_le (min_le_right _ _)
    have hstep1 : (σ / 2) * ‖z - z₀‖ ≤ ‖G z‖ := by
      have hb := hball.bound hz_ball2; rwa [hinf z hz_ball2] at hb
    have hF_le : ‖Ftilde z‖ ≤ P.kktResidual y μ' lam' := by
      have hmin_eq := hmin_ball (by rw [dist_eq_norm]; exact hz_lt.trans_le (min_le_left _ _))
      rw [kktResidual_def]; change max ‖(Ftilde z).1‖ (max ‖(Ftilde z).2.1‖ ‖(Ftilde z).2.2‖) ≤ _
      have hb2 : ‖(Ftilde z).2.1‖ ≤ ∑ i : ιEq, |P.eqCon i y| := norm_pi_le_sum_abs _
      have hb3 : ‖(Ftilde z).2.2‖ ≤ ∑ j : ιIneq, |min (lam' j) (P.ineqCon j y)| :=
        (norm_pi_le_sum_abs _).trans (Finset.sum_congr rfl fun j _ ↦ congr_arg abs (hmin_eq j)).le
      have hnn1 := norm_nonneg (Ftilde z).1; have hnn2 := (norm_nonneg (Ftilde z).2.1).trans hb2
      have hnn3 := (norm_nonneg (Ftilde z).2.2).trans hb3
      exact max_le (by linarith) (max_le (by linarith) (by linarith))
    have hG_le : ‖G z‖ ≤ (‖(eW : W →L[ℝ] Z)‖ + 1) * P.kktResidual y μ' lam' :=
      ((eW : W →L[ℝ] Z).le_opNorm (Ftilde z)).trans <|
        (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_left hF_le (by positivity))
    have hnorm_le : ‖z - z₀‖ ≤ (2 * (‖(eW : W →L[ℝ] Z)‖ + 1) / σ) * P.kktResidual y μ' lam' := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hσ]; linarith [hstep1.trans hG_le]
    have h1 : ‖y - x‖ ≤ ‖z - z₀‖ := le_max_left _ _
    have h2 : ‖μ' - μ‖ ≤ ‖z - z₀‖ := (le_max_left _ _).trans (le_max_right _ _)
    have h3 : ‖lam' - lam‖ ≤ ‖z - z₀‖ := (le_max_right _ _).trans (le_max_right _ _)
    linarith [show 3 * ((2 * (‖(eW : W →L[ℝ] Z)‖ + 1) / σ) * P.kktResidual y μ' lam') =
      C * P.kktResidual y μ' lam' by dsimp only [C]; ring]
  · have : Subsingleton Z := not_nontrivial_iff_subsingleton.1 hnt
    refine ⟨1, zero_lt_one, 1, zero_lt_one, fun y μ' lam' _ _ _ ↦ ?_⟩
    have hzeq : ((y, μ', lam') : Z) = z₀ := Subsingleton.elim _ _
    rw [show y = x from congr_arg Prod.fst hzeq, show μ' = μ from congr_arg (·.2.1) hzeq,
      show lam' = lam from congr_arg (·.2.2) hzeq]
    simp only [sub_self, norm_zero, add_zero, one_mul]; exact P.kktResidual_nonneg x μ lam
end LocalErrorBound

section EuclideanLocalErrorBound
variable {ι ιEq ιIneq : Type*} [Fintype ι] [Fintype ιEq] [Fintype ιIneq]
private lemma norm_le_card_add_one_mul_norm_ofLp (v : EuclideanSpace ℝ ι) :
    ‖v‖ ≤ ((Fintype.card ι : ℝ) + 1) * ‖v.ofLp‖ := by
  refine le_of_sq_le_sq ?_ (by positivity); rw [EuclideanSpace.norm_sq_eq]
  have h1 : ∑ k : ι, ‖v k‖ ^ 2 ≤ (Fintype.card ι : ℝ) * ‖v.ofLp‖ ^ 2 := by
    simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦
      pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v.ofLp k) 2
  have hcard : (Fintype.card ι : ℝ) ≤ ((Fintype.card ι : ℝ) + 1) ^ 2 := by
    have : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _; nlinarith
  exact h1.trans ((mul_le_mul_of_nonneg_right hcard (sq_nonneg _)).trans_eq (by ring))

private lemma norm_euclidean_le_sum_abs (v : EuclideanSpace ℝ ι) : ‖v‖ ≤ ∑ k : ι, |v k| := by
  classical
  have hv : v = ∑ k : ι, v k • EuclideanSpace.single k (1 : ℝ) := by ext j; simp [Pi.single_apply]
  exact ((congr_arg norm hv).trans_le (norm_sum_le _ _)).trans_eq
    (Finset.sum_congr rfl fun k _ ↦ by
      rw [norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one])

/-- **Euclidean $\ell_1/\ell_\infty$ specialization of the local KKT error bound**: under LICQ,
strict complementarity, and SSOSC at a $C^2$ KKT point `(x, μ, lam)` on `EuclideanSpace ℝ ι`, the
$\ell_\infty$ primal error `‖(y - x).ofLp‖` is linearly bounded by the $\ell_1$ gradient KKT
residual on a neighborhood of `(x, μ, lam)`. -/
theorem exists_local_kkt_error_bound_euclidean_of_ssosc
    (P : NonlinearProgram (EuclideanSpace ℝ ι) ιEq ιIneq)
    {x : EuclideanSpace ℝ ι} {μ : ιEq → ℝ} {lam : ιIneq → ℝ}
    (hf : ContDiffAt ℝ 2 P.obj x) (hEq : ∀ i, ContDiffAt ℝ 2 (P.eqCon i) x)
    (hIneq : ∀ j, ContDiffAt ℝ 2 (P.ineqCon j) x) (hlicq : P.HasLICQ x)
    (hkkt : P.IsKKTPoint x μ lam) (hstrict : P.HasStrictComplementarity x lam)
    (hssosc : P.HasSSOSC x μ lam) :
    ∃ C > 0, ∃ δ > 0, ∀ (y : EuclideanSpace ℝ ι) (μ' : ιEq → ℝ) (lam' : ιIneq → ℝ),
      ‖(y - x).ofLp‖ ≤ δ → ‖μ' - μ‖ ≤ δ → ‖lam' - lam‖ ≤ δ →
      ‖(y - x).ofLp‖ ≤ C *
        ((∑ k : ι, |(∇ P.obj y - (∑ i, μ' i • ∇ (P.eqCon i) y) -
            (∑ j, lam' j • ∇ (P.ineqCon j) y)) k|) +
          (∑ i, |P.eqCon i y|) + (∑ j, |min (lam' j) (P.ineqCon j y)|)) := by
  obtain ⟨C, hC, δ₀, hδ₀, hbd⟩ :=
    P.exists_local_kkt_error_bound_of_ssosc hf hEq hIneq hlicq hkkt hstrict hssosc
  let M : ℝ := (Fintype.card ι : ℝ) + 1
  have hM_ge : 1 ≤ M := by have : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _; linarith
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge
  refine ⟨C, hC, δ₀ / M, div_pos hδ₀ hM_pos, fun y μ' lam' hy hμ' hlam' ↦ ?_⟩
  have hδ_le : δ₀ / M ≤ δ₀ := div_le_self hδ₀.le hM_ge
  have hmain := hbd y μ' lam'
    ((norm_le_card_add_one_mul_norm_ofLp (y - x)).trans <| by rwa [mul_comm, ← le_div_iff₀ hM_pos])
    (hμ'.trans hδ_le) (hlam'.trans hδ_le)
  let g := ∇ P.obj y - (∑ i, μ' i • ∇ (P.eqCon i) y) - (∑ j, lam' j • ∇ (P.ineqCon j) y)
  have hdual : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) g =
      fderiv ℝ P.obj y - (∑ i, μ' i • fderiv ℝ (P.eqCon i) y) -
        (∑ j, lam' j • fderiv ℝ (P.ineqCon j) y) := by simp [g, map_sub, map_sum, map_smul]
  have hres_le : P.kktResidual y μ' lam' ≤
      (∑ k : ι, |g k|) + (∑ i, |P.eqCon i y|) + (∑ j, |min (lam' j) (P.ineqCon j y)|) := by
    rw [kktResidual_def, ← hdual, LinearIsometryEquiv.norm_map]
    linarith [norm_euclidean_le_sum_abs g]
  have hofLp : ‖(y - x).ofLp‖ ≤ ‖y - x‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k ↦ PiLp.norm_apply_le (y - x) k
  linarith [norm_nonneg (μ' - μ), norm_nonneg (lam' - lam),
    hmain.trans (mul_le_mul_of_nonneg_left hres_le hC.le)]
end EuclideanLocalErrorBound
end NonlinearProgram

/-! ### 3. Concrete `[Nontrivial]` Witnesses on `EuclideanSpace ℝ (Fin 2)` -/
section Witnesses
private abbrev R2 := EuclideanSpace ℝ (Fin 2)

private abbrev e0 : R2 := WithLp.toLp 2 ![1, 0]

private noncomputable abbrev proj2 (i : Fin 2) : StrongDual ℝ R2 := EuclideanSpace.proj (𝕜 := ℝ) i

private lemma fderiv_proj2 (i : Fin 2) (x : R2) : fderiv ℝ (fun y : R2 ↦ y i) x = proj2 i :=
  (proj2 i).hasFDerivAt.fderiv

private lemma hasFDerivAt_coord_sq (i : Fin 2) (x : R2) :
    HasFDerivAt (fun y : R2 ↦ (y i) ^ 2) ((2 * x i) • proj2 i) x := by
  simpa [pow_one, mul_comm] using (proj2 i).hasFDerivAt.pow 2

/-- **Positive Fritz-John, MFCQ/LICQ, SSOSC, and local KKT error bound witness**:
$\min \{ y_0 + y_1^2 \mid y_0 \ge 0 \}$ at $(0, 0)$ with $\lambda_0 = 1$ satisfies Fritz-John
($y_{\mathrm{obj}} = \frac{1}{2}$), MFCQ, LICQ, KKT, strict complementarity, SSOSC, and the
local KKT error bound. -/
theorem exists_isFritzJohnPoint_ssosc_error_bound_fin2 :
    ∃ (P : NonlinearProgram (EuclideanSpace ℝ (Fin 2)) Empty (Fin 1))
      (x : EuclideanSpace ℝ (Fin 2)) (lam : Fin 1 → ℝ) (yObj : ℝ) (yIneq : Fin 1 → ℝ),
      P.IsFritzJohnPoint x yObj isEmptyElim yIneq ∧ 0 < yObj ∧
      P.HasMFCQ x ∧ P.HasLICQ x ∧ P.IsKKTPoint x isEmptyElim lam ∧
      P.HasStrictComplementarity x lam ∧ P.HasSSOSC x isEmptyElim lam ∧
      ∃ C > 0, ∃ δ > 0, ∀ (y : EuclideanSpace ℝ (Fin 2)) (μ' : Empty → ℝ) (lam' : Fin 1 → ℝ),
        ‖y - x‖ ≤ δ → ‖μ' - isEmptyElim‖ ≤ δ → ‖lam' - lam‖ ≤ δ →
        ‖y - x‖ + ‖μ' - isEmptyElim‖ + ‖lam' - lam‖ ≤ C * P.kktResidual y μ' lam' := by
  let P : NonlinearProgram R2 Empty (Fin 1) := ⟨fun y ↦ y 0 + (y 1) ^ 2, isEmptyElim, fun _ y ↦ y 0⟩
  let x : R2 := 0; let lam : Fin 1 → ℝ := fun _ ↦ 1
  have hobj_cd : ContDiff ℝ 2 P.obj := (proj2 0).contDiff.add ((proj2 1).contDiff.pow 2)
  have hineq_cd : ∀ j : Fin 1, ContDiff ℝ 2 (P.ineqCon j) := fun _ ↦ (proj2 0).contDiff
  have hf_d : ∀ y : R2, fderiv ℝ P.obj y = proj2 0 + (2 * y 1) • proj2 1 := fun y ↦
    ((proj2 0).hasFDerivAt.fun_add (hasFDerivAt_coord_sq 1 y)).fderiv
  have hlicq : P.HasLICQ x := (P.hasLICQ_iff_forall_sum_eq_zero x).2 fun _ lam' _ hsum ↦
    ⟨funext isEmptyElim, funext fun j ↦ by
      fin_cases j
      simpa [P, fderiv_proj2, e0] using congr_arg (fun L : StrongDual ℝ R2 ↦ L e0) hsum⟩
  have hkkt : P.IsKKTPoint x isEmptyElim lam := (P.isKKTPoint_iff x isEmptyElim lam).2
    ⟨(P.isFeasible_iff x).2 ⟨isEmptyElim, fun _ ↦ by simp [P, x]⟩, fun _ ↦ zero_le_one,
      fun _ ↦ by simp [P, x], by simp [P, hf_d, fderiv_proj2, x, lam]⟩
  have hssosc : P.HasSSOSC x isEmptyElim lam := fun p hp hne ↦ by
    have hp0 : p 0 = 0 := by simpa [P, fderiv_proj2] using ((P.mem_activeKernel_iff).1 hp).2 0 rfl
    have hp1 : p 1 ≠ 0 := fun h1 ↦ hne (by ext i; fin_cases i <;> [exact hp0; exact h1])
    rw [P.lagrangianSecondDeriv_eq_sub _ _ hobj_cd.contDiffAt isEmptyElim
      (fun j ↦ (hineq_cd j).contDiffAt)]
    have hf2 : fderiv ℝ (fderiv ℝ P.obj) x = ((2 : ℝ) • proj2 1).smulRight (proj2 1) := by
      rw [funext hf_d]; simpa using ((hasFDerivAt_const (proj2 0) x).fun_add
        (((proj2 1).hasFDerivAt.const_mul (2 : ℝ)).smul_const (proj2 1))).fderiv
    have hg2 : ∀ j : Fin 1, fderiv ℝ (fderiv ℝ (P.ineqCon j)) x = 0 := fun _ ↦ by
      change fderiv ℝ (fun y : R2 ↦ fderiv ℝ (fun z : R2 ↦ z 0) y) x = 0
      rw [show (fun y : R2 ↦ fderiv ℝ (fun z : R2 ↦ z 0) y) = fun _ ↦ proj2 0 from
        funext (fderiv_proj2 0)]; exact (hasFDerivAt_const (proj2 0) x).fderiv
    have hev : ((((2 : ℝ) • proj2 1).smulRight (proj2 1)) p) p = 2 * (p 1) ^ 2 := by simp; ring
    simp only [hf2, hg2, Finset.univ_eq_empty, Finset.sum_empty, sub_zero, smul_zero,
      Finset.sum_const_zero, hev]; linarith [sq_pos_of_ne_zero hp1]
  have hsc : P.HasStrictComplementarity x lam := fun _ _ ↦ zero_lt_one
  exact ⟨P, x, lam, _, _, hkkt.toFritzJohn, hkkt.toFritzJohn.yObj_pos_of_hasMFCQ hlicq.hasMFCQ,
    hlicq.hasMFCQ, hlicq, hkkt, hsc, hssosc, P.exists_local_kkt_error_bound_of_ssosc
      hobj_cd.contDiffAt isEmptyElim (fun j ↦ (hineq_cd j).contDiffAt) hlicq hkkt hsc hssosc⟩

/-- **Negative MFCQ witness (abnormal Fritz-John point with no KKT multipliers)**:
$\min \{ y_0 \mid -y_0^2 \ge 0 \}$ at $(0, 0)$ is a Fritz-John point ($y_{\mathrm{obj}} = 0$,
$y_{\mathrm{ineq}, 0} = 1$), yet fails MFCQ and admits no KKT multipliers. -/
theorem exists_isFritzJohnPoint_yObj_zero_not_hasMFCQ_fin2 :
    ∃ (P : NonlinearProgram (EuclideanSpace ℝ (Fin 2)) Empty (Fin 1))
      (x : EuclideanSpace ℝ (Fin 2)) (yIneq : Fin 1 → ℝ),
      P.IsFritzJohnPoint x 0 isEmptyElim yIneq ∧
      ¬ P.HasMFCQ x ∧ ∀ (μ : Empty → ℝ) (lam : Fin 1 → ℝ), ¬ P.IsKKTPoint x μ lam := by
  let P : NonlinearProgram R2 Empty (Fin 1) := ⟨fun y ↦ y 0, isEmptyElim, fun _ y ↦ -(y 0) ^ 2⟩
  let x : R2 := 0
  have hg_d : fderiv ℝ (P.ineqCon 0) x = 0 := by
    simpa [P, x] using (hasFDerivAt_coord_sq 0 x).fun_neg.fderiv
  refine ⟨P, x, fun _ ↦ 1, ⟨⟨isEmptyElim, fun _ ↦ by simp [P, x]⟩, le_rfl, fun _ ↦ zero_le_one,
      by simp, fun _ ↦ by simp [P, x], by simp [hg_d]⟩,
    fun ⟨_, d, _, hdIneq⟩ ↦ by
      have h0 := hdIneq 0 (by simp [P, x]); rw [hg_d] at h0; exact lt_irrefl 0 h0,
    fun μ lam hkkt ↦ ?_⟩
  have hstat := hkkt.stationarity; have hf0 : fderiv ℝ P.obj x = proj2 0 := fderiv_proj2 0 x
  simp only [hf0, Finset.univ_eq_empty, Finset.sum_empty, sub_zero, Fin.sum_univ_one, hg_d,
    smul_zero] at hstat
  have : (1 : ℝ) = 0 := by simpa [e0] using congr_arg (fun L : StrongDual ℝ R2 ↦ L e0) hstat
  norm_num at this

/-- **Sharpness witness for the local KKT error bound**: $\min \{ y_0^4 + y_1^2 \}$ at $(0, 0)$
satisfies $C^2$, LICQ, KKT, and strict complementarity, yet fails SSOSC along $(1, 0)$ and admits
no linear local KKT error bound near $(0, 0)$. -/
theorem exists_kkt_not_ssosc_not_local_error_bound_fin2 :
    ∃ (P : NonlinearProgram (EuclideanSpace ℝ (Fin 2)) Empty Empty)
      (x : EuclideanSpace ℝ (Fin 2)),
      ContDiff ℝ 2 P.obj ∧ P.HasLICQ x ∧ P.IsKKTPoint x isEmptyElim isEmptyElim ∧
      P.HasStrictComplementarity x isEmptyElim ∧ ¬ P.HasSSOSC x isEmptyElim isEmptyElim ∧
      ¬ ∃ C > 0, ∃ δ > 0, ∀ (y : EuclideanSpace ℝ (Fin 2)) (μ' lam' : Empty → ℝ),
        ‖y - x‖ ≤ δ → ‖μ' - isEmptyElim‖ ≤ δ → ‖lam' - isEmptyElim‖ ≤ δ →
        ‖y - x‖ + ‖μ' - isEmptyElim‖ + ‖lam' - isEmptyElim‖ ≤ C * P.kktResidual y μ' lam' := by
  let P : NonlinearProgram R2 Empty Empty :=
    ⟨fun y ↦ (y 0) ^ 4 + (y 1) ^ 2, isEmptyElim, isEmptyElim⟩
  let x : R2 := 0
  have hobj_cd : ContDiff ℝ 2 P.obj := ((proj2 0).contDiff.pow 4).add ((proj2 1).contDiff.pow 2)
  have hf_d : ∀ y : R2,
      fderiv ℝ P.obj y = ((4 : ℝ) * (y 0) ^ 3) • proj2 0 + (2 * y 1) • proj2 1 := fun y ↦ by
    have h4 : HasFDerivAt (fun z : R2 ↦ (z 0) ^ 4) (((4 : ℝ) * (y 0) ^ 3) • proj2 0) y := by
      have h := ((proj2 0).hasFDerivAt (x := y)).pow 4; norm_num at h; simpa [mul_comm] using h
    exact (h4.fun_add (hasFDerivAt_coord_sq 1 y)).fderiv
  have hlicq : P.HasLICQ x := (P.hasLICQ_iff_forall_sum_eq_zero x).2
    fun _ _ _ _ ↦ ⟨funext isEmptyElim, funext isEmptyElim⟩
  have hkkt : P.IsKKTPoint x isEmptyElim isEmptyElim := (P.isKKTPoint_iff x _ _).2
    ⟨(P.isFeasible_iff x).2 ⟨isEmptyElim, isEmptyElim⟩, isEmptyElim, isEmptyElim, by simp [hf_d, x]⟩
  have hnot_ssosc : ¬ P.HasSSOSC x isEmptyElim isEmptyElim := fun hssosc ↦ by
    have hne : e0 ≠ 0 := fun h0 ↦ by
      have : (1 : ℝ) = 0 := congr_arg (fun v : R2 ↦ v 0) h0; norm_num at this
    have hp := hssosc.pos ((P.mem_activeKernel_iff).2 ⟨isEmptyElim, isEmptyElim⟩) hne
    rw [P.lagrangianSecondDeriv_eq_sub _ _ hobj_cd.contDiffAt isEmptyElim isEmptyElim] at hp
    have h3 : HasFDerivAt (fun y : R2 ↦ (y 0) ^ 3) (0 : StrongDual ℝ R2) x := by
      have h := ((proj2 0).hasFDerivAt (x := x)).pow 3
      have hx0 : x 0 = 0 := rfl; simpa [hx0] using h
    have h4_0 : HasFDerivAt (fun y : R2 ↦ ((4 : ℝ) * (y 0) ^ 3) • proj2 0)
        (0 : R2 →L[ℝ] StrongDual ℝ R2) x :=
      ((h3.const_mul (4 : ℝ)).smul_const (proj2 0)).congr_fderiv
        (ContinuousLinearMap.ext fun _ ↦ by simp)
    have hf2 : fderiv ℝ (fderiv ℝ P.obj) x = ((2 : ℝ) • proj2 1).smulRight (proj2 1) := by
      rw [funext hf_d]
      simpa using (h4_0.fun_add (((proj2 1).hasFDerivAt.const_mul (2 : ℝ)).smul_const
        (proj2 1))).fderiv
    rw [hf2] at hp; norm_num [e0] at hp
  refine ⟨P, x, hobj_cd, hlicq, hkkt, fun j ↦ j.elim, hnot_ssosc, fun ⟨C, hC, δ, hδ, hbd⟩ ↦ ?_⟩
  let t : ℝ := min δ (min (1 / 2) (1 / (8 * C)))
  have ht_pos : 0 < t := lt_min hδ (lt_min (by norm_num) (by positivity))
  let y : R2 := WithLp.toLp 2 ![t, 0]
  have hy_norm : ‖y - x‖ = t := by
    rw [show y - x = y from sub_zero y, EuclideanSpace.norm_eq]
    simp [y, Fin.sum_univ_two, Real.sqrt_sq ht_pos.le]
  have hres : P.kktResidual y isEmptyElim isEmptyElim ≤ 4 * t ^ 3 := by
    rw [P.kktResidual_def]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero, add_zero, hf_d]
    have hy1 : y 1 = 0 := rfl; have hy0 : y 0 = t := rfl
    rw [hy0, hy1, mul_zero, (zero_smul ℝ (proj2 1)), add_zero, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    have hproj_le : ‖proj2 0‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
      simpa using PiLp.norm_apply_le v 0
    nlinarith [pow_nonneg ht_pos.le 3]
  have hstep := hbd y isEmptyElim isEmptyElim (hy_norm.le.trans (min_le_left _ _))
    (by simp [hδ.le]) (by simp [hδ.le])
  rw [hy_norm, show ‖(isEmptyElim : Empty → ℝ) - isEmptyElim‖ = 0 by simp, add_zero,
    add_zero] at hstep
  have ht_inv : t ≤ 1 / (8 * C) := (min_le_right _ _).trans (min_le_right _ _)
  have h1 : 4 * C * t ≤ 1 / 2 := by
    linarith [mul_le_mul_of_nonneg_left ht_inv (by positivity : (0 : ℝ) ≤ 4 * C),
      show 4 * C * (1 / (8 * C)) = 1 / 2 by field_simp [hC.ne']; ring]
  have h4Ct2 : 4 * C * t ^ 2 ≤ 1 / 4 := by
    nlinarith [(min_le_right δ _).trans (min_le_left (1 / 2) (1 / (8 * C)))]
  nlinarith [mul_le_mul_of_nonneg_left hres hC.le,
    show C * (4 * t ^ 3) = (4 * C * t ^ 2) * t by ring]
end Witnesses
end Optimization
