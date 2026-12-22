module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Signed Power Nonlinearities, Convex Energy Primitives, and Cozzi Commutators

Pointwise analytical and algebraic foundations for the signed power nonlinearity
`porosityPhi m x = |x| ^ (m - 1) * x` (`m > 0`) governing nonlocal porous medium (`m > 1`) and
fast diffusion (`0 < m < 1`) equations:

1. **Signed power nonlinearity (`porosityPhi`)**: oddness, multiplicativity, sign and modulus laws,
   strict monotonicity, continuity, differentiability (`x ≠ 0 ∨ 1 ≤ m`), `C¹` regularity on
   `{0}ᶜ` (and on `ℝ` when `1 ≤ m`), inversion `porosityPhi m⁻¹ (porosityPhi m x) = x`, order
   isomorphism `porosityPhiOrderIso`, and homeomorphism `porosityPhiHomeomorph`.
2. **Level truncations (`posTrunc`, `negTrunc`) and two-sided algebraic monotonicity**: explicit
   constant `porosityEquivConst m ≥ 1` comparing `(porosityPhi m a - porosityPhi m b) * (a - b)`
   with `(|a| + |b|) ^ (m - 1) * (a - b) ^ 2`, mean-value Lipschitz bounds, non-degenerate lower
   Lipschitz bounds on `[-M, M]` and minimum-weight bounds for `0 < m ≤ 1`, and sharp Hölder
   truncation bounds (`2 ^ (1 - m)` globally and `1` on one-sided levels).
3. **Convex energy primitives (`porosityPrimitivePos`, `porosityPrimitiveNeg`)**: half-line
   vanishing, strict positivity, reflection duality, derivatives, convexity subgradient bounds,
   level-comparison lower bounds, two-sided polynomial equivalence bounds, and `(m + 1)`-power
   upper bounds for `0 < m ≤ 1`.
4. **Cozzi algebraic kernel inequalities and truncated coercivity**: nonnegativity of truncated
   power products, quadratic and nonlinear Cozzi commutators, nonlocal tail bounds, and all four
   clamped level coercivity estimates for `max · L` and `min · (-L)` (`L ≥ 0`).

## Main declarations

* `PaperLib.PDE.porosityPhi`, `PaperLib.PDE.porosityPhiOrderIso`,
  `PaperLib.PDE.porosityPhiHomeomorph`: signed power nonlinearity and its order isomorphism
  `ℝ ≃o ℝ` and homeomorphism `ℝ ≃ₜ ℝ` for `0 < m`.
* `PaperLib.PDE.posTrunc`, `PaperLib.PDE.negTrunc`: positive and negative level-truncation
  operators.
* `PaperLib.PDE.porosityEquivConst`, `PaperLib.PDE.exists_porosityPhi_monotone_equiv`: explicit
  two-sided algebraic monotonicity constant and equivalence theorem.
* `PaperLib.PDE.porosityPrimitivePos`, `PaperLib.PDE.porosityPrimitiveNeg`,
  `PaperLib.PDE.exists_porosityPrimitive_equiv`: convex energy primitives and their two-sided
  polynomial equivalence theorem.
* `PaperLib.PDE.cozzi_quadratic_porosityPhi_posTrunc`,
  `PaperLib.PDE.cozzi_nonlinear_posTrunc_of_one_le`,
  `PaperLib.PDE.cozzi_nonlinear_posTrunc_of_le_one` (and `negTrunc` twins): Cozzi commutators.
* `PaperLib.PDE.truncated_coercivity_max_posTrunc`,
`PaperLib.PDE.truncated_coercivity_max_negTrunc`, `PaperLib.PDE.truncated_coercivity_min_posTrunc`,
`PaperLib.PDE.truncated_coercivity_min_negTrunc`: clamped level coercivity inequalities.
## References
- Kyeongbae Kim et al., arXiv:2504.15735 (2025) (CC BY 4.0). -/

public section

noncomputable section

namespace PaperLib.PDE

open Filter MeasureTheory Set
open scoped Topology

/-! ### 1. Signed Power Nonlinearity -/

/-- The signed power nonlinearity `|x| ^ (m - 1) * x` for porous medium and fast diffusion PDEs. -/
def porosityPhi (m x : ℝ) : ℝ := |x| ^ (m - 1) * x

/-- Definitional formula for `porosityPhi`. -/
lemma porosityPhi_def (m x : ℝ) : porosityPhi m x = |x| ^ (m - 1) * x := by rfl

@[simp, grind =] lemma porosityPhi_zero (m : ℝ) : porosityPhi m 0 = 0 := by simp [porosityPhi]
@[simp, grind =] lemma porosityPhi_one (x : ℝ) : porosityPhi 1 x = x := by simp [porosityPhi]
@[simp, grind =] lemma porosityPhi_one_right (m : ℝ) : porosityPhi m 1 = 1 := by simp [porosityPhi]
@[simp, grind =] lemma porosityPhi_neg (m x : ℝ) :
    porosityPhi m (-x) = -porosityPhi m x := by simp [porosityPhi]

/-- On `(0, ∞)`, `porosityPhi m x` equals `x ^ m` for every `m : ℝ`. -/
lemma porosityPhi_eq_rpow_of_pos {m x : ℝ} (hx : 0 < x) : porosityPhi m x = x ^ m := by
  rw [porosityPhi, abs_of_pos hx, ← Real.rpow_add_one hx.ne', sub_add_cancel]

/-- On `[0, ∞)` and for `0 < m`, `porosityPhi m x` equals `x ^ m`. -/
lemma porosityPhi_eq_rpow_of_nonneg {m x : ℝ} (hm : 0 < m) (hx : 0 ≤ x) :
    porosityPhi m x = x ^ m := by
  rcases hx.eq_or_lt with rfl | hpos
  · simp [Real.zero_rpow hm.ne']
  · exact porosityPhi_eq_rpow_of_pos hpos

/-- On `(-∞, 0]` and for `0 < m`, `porosityPhi m x` equals `-((-x) ^ m)`. -/
lemma porosityPhi_eq_neg_rpow_of_nonpos {m x : ℝ} (hm : 0 < m) (hx : x ≤ 0) :
    porosityPhi m x = -((-x) ^ m) := by
  have h := porosityPhi_eq_rpow_of_nonneg hm (neg_nonneg.mpr hx)
  rw [porosityPhi_neg] at h; linarith

@[simp, grind =] lemma porosityPhi_eq_zero_iff {m x : ℝ} : porosityPhi m x = 0 ↔ x = 0 :=
  ⟨fun h ↦ by_contra fun hx ↦ mul_ne_zero (Real.rpow_pos_of_pos (abs_pos.mpr hx) _).ne' hx h,
    fun h ↦ by simp [h]⟩

@[simp, grind =] lemma porosityPhi_pos_iff {m x : ℝ} : 0 < porosityPhi m x ↔ 0 < x := by
  refine ⟨fun h ↦ not_le.mp fun hx ↦ ?_,
    fun hx ↦ mul_pos (Real.rpow_pos_of_pos (abs_pos.mpr hx.ne') _) hx⟩
  rcases hx.eq_or_lt with rfl | hneg
  · simp at h
  · linarith [mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos (abs_pos.mpr hneg.ne) (m - 1)) hneg,
      show porosityPhi m x = |x| ^ (m - 1) * x from rfl]

@[simp, grind =] lemma porosityPhi_nonneg_iff {m x : ℝ} : 0 ≤ porosityPhi m x ↔ 0 ≤ x := by
  rw [le_iff_eq_or_lt, le_iff_eq_or_lt, eq_comm (a := (0 : ℝ)), porosityPhi_eq_zero_iff,
    eq_comm (a := (0 : ℝ)), porosityPhi_pos_iff]
@[simp, grind =] lemma porosityPhi_neg_iff {m x : ℝ} : porosityPhi m x < 0 ↔ x < 0 := by
  rw [← neg_pos, ← porosityPhi_neg, porosityPhi_pos_iff, neg_pos]
@[simp, grind =] lemma porosityPhi_nonpos_iff {m x : ℝ} : porosityPhi m x ≤ 0 ↔ x ≤ 0 := by
  rw [← neg_nonneg, ← porosityPhi_neg, porosityPhi_nonneg_iff, neg_nonneg]

/-- For `0 < m`, `|porosityPhi m x| = |x| ^ m`. -/
lemma abs_porosityPhi {m : ℝ} (hm : 0 < m) (x : ℝ) : |porosityPhi m x| = |x| ^ m := by
  rw [porosityPhi, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _)]
  simpa [porosityPhi] using porosityPhi_eq_rpow_of_nonneg hm (abs_nonneg x)

/-- `porosityPhi m` is multiplicative across all `m, x, y : ℝ`. -/
lemma porosityPhi_mul (m x y : ℝ) : porosityPhi m (x * y) = porosityPhi m x * porosityPhi m y := by
  by_cases hx : x = 0; · simp [hx]
  by_cases hy : y = 0; · simp [hy]
  rw [porosityPhi, porosityPhi, porosityPhi, abs_mul,
    Real.mul_rpow (abs_nonneg x) (abs_nonneg y)]; ring

/-- For `0 < m`, `porosityPhi m` is strictly increasing on `ℝ`. -/
lemma strictMono_porosityPhi {m : ℝ} (hm : 0 < m) : StrictMono (porosityPhi m) := by
  intro x y hxy
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rcases lt_trichotomy y 0 with hy | rfl | hy
    · rw [porosityPhi_eq_neg_rpow_of_nonpos hm hx.le, porosityPhi_eq_neg_rpow_of_nonpos hm hy.le,
        neg_lt_neg_iff]
      exact Real.rpow_lt_rpow (by linarith) (by linarith) hm
    · simpa using hx
    · exact ((porosityPhi_neg_iff (m := m)).mpr hx).trans ((porosityPhi_pos_iff (m := m)).mpr hy)
  · simpa using hxy
  · rw [porosityPhi_eq_rpow_of_pos hx, porosityPhi_eq_rpow_of_pos (hx.trans hxy)]
    exact Real.rpow_lt_rpow hx.le hxy hm

/-- For `0 < m`, `porosityPhi m` is monotone on `ℝ`. -/
lemma monotone_porosityPhi {m : ℝ} (hm : 0 < m) : Monotone (porosityPhi m) :=
  (strictMono_porosityPhi hm).monotone

lemma porosityPhi_le_porosityPhi_iff {m x y : ℝ} (hm : 0 < m) :
    porosityPhi m x ≤ porosityPhi m y ↔ x ≤ y := (strictMono_porosityPhi hm).le_iff_le
lemma porosityPhi_lt_porosityPhi_iff {m x y : ℝ} (hm : 0 < m) :
    porosityPhi m x < porosityPhi m y ↔ x < y := (strictMono_porosityPhi hm).lt_iff_lt
lemma porosityPhi_inj {m x y : ℝ} (hm : 0 < m) :
    porosityPhi m x = porosityPhi m y ↔ x = y := (strictMono_porosityPhi hm).injective.eq_iff
lemma porosityPhi_max {m : ℝ} (hm : 0 < m) (x y : ℝ) :
    porosityPhi m (max x y) = max (porosityPhi m x) (porosityPhi m y) :=
  (monotone_porosityPhi hm).map_max
lemma porosityPhi_min {m : ℝ} (hm : 0 < m) (x y : ℝ) :
    porosityPhi m (min x y) = min (porosityPhi m x) (porosityPhi m y) :=
  (monotone_porosityPhi hm).map_min

/-- For `0 < m`, `porosityPhi m` is continuous on `ℝ`. -/
lemma continuous_porosityPhi {m : ℝ} (hm : 0 < m) : Continuous (porosityPhi m) := by
  rw [continuous_iff_continuousAt]; intro x
  by_cases hx : x = 0
  · subst hx; rw [ContinuousAt, porosityPhi_zero, tendsto_zero_iff_norm_tendsto_zero]
    simpa [Real.norm_eq_abs, abs_porosityPhi hm, Real.zero_rpow hm.ne'] using
      ((continuous_abs.continuousAt (x := (0 : ℝ))).rpow_const (Or.inr hm.le)).tendsto
  · exact (continuous_abs.continuousAt.rpow_const
      (Or.inl (abs_ne_zero.mpr hx))).mul continuous_id.continuousAt

private lemma hasDerivAt_porosityPhi_of_ne_zero {m x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (porosityPhi m) (m * |x| ^ (m - 1)) x := by
  have hpos_case : ∀ {y : ℝ}, 0 < y → HasDerivAt (porosityPhi m) (m * |y| ^ (m - 1)) y := by
    intro y hy
    have hev : porosityPhi m =ᶠ[𝓝 y] fun z ↦ z ^ m := by
      filter_upwards [Ioi_mem_nhds hy] with z hz using porosityPhi_eq_rpow_of_pos hz
    refine (((hasDerivAt_id y).rpow_const (Or.inl hy.ne')).congr_of_eventuallyEq hev).congr_deriv ?_
    simp only [id_eq, abs_of_pos hy]; ring
  rcases hx.lt_or_gt with hneg | hpos
  · have hd := ((hpos_case (neg_pos.mpr hneg)).comp x (hasDerivAt_neg x)).neg
    refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by simp)).congr_deriv ?_
    rw [abs_neg]; ring
  · exact hpos_case hpos

private lemma hasDerivAt_porosityPhi_of_one_le {m : ℝ} (hm : 1 ≤ m) (x : ℝ) :
    HasDerivAt (porosityPhi m) (m * |x| ^ (m - 1)) x := by
  by_cases hx : x = 0
  · subst hx; rcases hm.eq_or_lt with rfl | hgt
    · simpa using (hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall porosityPhi_one)
    · have hm1 : 0 < m - 1 := sub_pos.mpr hgt
      rw [abs_zero, Real.zero_rpow hm1.ne', mul_zero, hasDerivAt_iff_tendsto_slope_zero]
      have hlim : Tendsto (fun t : ℝ ↦ |t| ^ (m - 1)) (𝓝[≠] 0) (𝓝 0) := by
        simpa [Real.zero_rpow hm1.ne'] using
          ((continuous_abs.continuousAt (x := (0 : ℝ))).rpow_const
            (Or.inr hm1.le)).tendsto.mono_left nhdsWithin_le_nhds
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
      rw [zero_add, porosityPhi_zero, sub_zero, smul_eq_mul, porosityPhi,
        mul_comm (|t| ^ (m - 1)) t, inv_mul_cancel_left₀ ht]
  · exact hasDerivAt_porosityPhi_of_ne_zero hx

/-- `porosityPhi m` has derivative `m * |x| ^ (m - 1)` at `x` whenever `x ≠ 0` or `1 ≤ m`. -/
lemma hasDerivAt_porosityPhi {m x : ℝ} (h : x ≠ 0 ∨ 1 ≤ m) :
    HasDerivAt (porosityPhi m) (m * |x| ^ (m - 1)) x :=
  h.elim hasDerivAt_porosityPhi_of_ne_zero (fun hm ↦ hasDerivAt_porosityPhi_of_one_le hm x)

/-- `porosityPhi m` is differentiable at `x` if and only if `x ≠ 0` or `1 ≤ m`. -/
lemma differentiableAt_porosityPhi_iff {m x : ℝ} :
    DifferentiableAt ℝ (porosityPhi m) x ↔ x ≠ 0 ∨ 1 ≤ m := by
  refine ⟨fun hd ↦ ?_, fun h ↦ (hasDerivAt_porosityPhi h).differentiableAt⟩
  by_contra hnot; push Not at hnot; rcases hnot with ⟨rfl, hm⟩
  have hsub : Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun y (hy : 0 < y) ↦ hy.ne'
  have hsl : Tendsto (fun t : ℝ ↦ t⁻¹ * porosityPhi m t) (𝓝[>] 0)
      (𝓝 (deriv (porosityPhi m) 0)) := by
    simpa [porosityPhi_zero, smul_eq_mul] using
      (hasDerivAt_iff_tendsto_slope_zero.mp hd.hasDerivAt).mono_left (nhdsWithin_mono 0 hsub)
  have htop : Tendsto (fun t : ℝ ↦ t⁻¹ * porosityPhi m t) (𝓝[>] 0) atTop := by
    refine (tendsto_rpow_neg_nhdsGT_zero (by linarith : m - 1 < 0)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [porosityPhi, abs_of_pos ht, mul_comm (t ^ (m - 1)) t, inv_mul_cancel_left₀ ht.ne']
  exact not_tendsto_nhds_of_tendsto_atTop htop _ hsl

/-- For any `m : ℝ`, `deriv (porosityPhi m)` is continuous on `{0}ᶜ`. -/
lemma continuousOn_deriv_porosityPhi (m : ℝ) :
    ContinuousOn (deriv (porosityPhi m)) ({0} : Set ℝ)ᶜ :=
  (continuousOn_const.mul (continuous_abs.continuousOn.rpow_const
    (fun _ hx ↦ Or.inl (abs_ne_zero.mpr hx)))).congr
    fun _ hx ↦ (hasDerivAt_porosityPhi (Or.inl hx)).deriv

/-- For `1 ≤ m`, `deriv (porosityPhi m)` is continuous on all of `ℝ`. -/
lemma continuous_deriv_porosityPhi_of_one_le {m : ℝ} (hm : 1 ≤ m) :
    Continuous (deriv (porosityPhi m)) := by
  rw [show deriv (porosityPhi m) = fun x ↦ m * |x| ^ (m - 1) from
    funext fun x ↦ (hasDerivAt_porosityPhi (Or.inr hm)).deriv]
  exact continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr (sub_nonneg.mpr hm))

/-- For any `m : ℝ`, `porosityPhi m` is `C¹` on `{0}ᶜ`. -/
lemma contDiffOn_porosityPhi (m : ℝ) : ContDiffOn ℝ 1 (porosityPhi m) ({0} : Set ℝ)ᶜ :=
  (contDiffOn_one_iff_derivWithin isOpen_compl_singleton.uniqueDiffOn).mpr
    ⟨fun _ hx ↦ (hasDerivAt_porosityPhi (Or.inl hx)).differentiableAt.differentiableWithinAt,
      (continuousOn_deriv_porosityPhi m).congr
        fun _ hx ↦ derivWithin_of_isOpen isOpen_compl_singleton hx⟩

/-- For `1 ≤ m`, `porosityPhi m` is `C¹` on all of `ℝ`. -/
lemma contDiff_porosityPhi_of_one_le {m : ℝ} (hm : 1 ≤ m) : ContDiff ℝ 1 (porosityPhi m) :=
  contDiff_one_iff_deriv.mpr ⟨fun _ ↦ (hasDerivAt_porosityPhi (Or.inr hm)).differentiableAt,
    continuous_deriv_porosityPhi_of_one_le hm⟩

/-- For `0 < m`, `porosityPhi m⁻¹ (porosityPhi m x) = x`. -/
lemma porosityPhi_inv {m : ℝ} (hm : 0 < m) (x : ℝ) : porosityPhi m⁻¹ (porosityPhi m x) = x := by
  rcases le_total 0 x with hx | hx
  · rw [porosityPhi_eq_rpow_of_nonneg hm hx,
      porosityPhi_eq_rpow_of_nonneg (inv_pos.mpr hm) (Real.rpow_nonneg hx m),
      ← Real.rpow_mul hx, mul_inv_cancel₀ hm.ne', Real.rpow_one]
  · rw [porosityPhi_eq_neg_rpow_of_nonpos hm hx, porosityPhi_neg,
      porosityPhi_eq_rpow_of_nonneg (inv_pos.mpr hm) (Real.rpow_nonneg (neg_nonneg.mpr hx) m),
      ← Real.rpow_mul (neg_nonneg.mpr hx), mul_inv_cancel₀ hm.ne', Real.rpow_one, neg_neg]

lemma porosityPhi_inv_right {m : ℝ} (hm : 0 < m) (x : ℝ) :
    porosityPhi m (porosityPhi m⁻¹ x) = x := by simpa using porosityPhi_inv (inv_pos.mpr hm) x

/-- For `0 < m`, `porosityPhi m` packaged as an order isomorphism `ℝ ≃o ℝ`. -/
def porosityPhiOrderIso (m : ℝ) (hm : 0 < m) : ℝ ≃o ℝ where
  toFun := porosityPhi m
  invFun := porosityPhi m⁻¹
  left_inv := porosityPhi_inv hm
  right_inv := porosityPhi_inv_right hm
  map_rel_iff' := porosityPhi_le_porosityPhi_iff hm

@[simp, grind =] lemma porosityPhiOrderIso_apply (m : ℝ) (hm : 0 < m) (x : ℝ) :
    porosityPhiOrderIso m hm x = porosityPhi m x := by rfl
@[simp, grind =] lemma porosityPhiOrderIso_symm_apply (m : ℝ) (hm : 0 < m) (x : ℝ) :
    (porosityPhiOrderIso m hm).symm x = porosityPhi m⁻¹ x := by rfl
lemma porosityPhiOrderIso_symm (m : ℝ) (hm : 0 < m) :
    (porosityPhiOrderIso m hm).symm = porosityPhiOrderIso m⁻¹ (inv_pos.mpr hm) := by ext x; simp

/-- For `0 < m`, `porosityPhi m` packaged as a homeomorphism `ℝ ≃ₜ ℝ`. -/
def porosityPhiHomeomorph (m : ℝ) (hm : 0 < m) : ℝ ≃ₜ ℝ where
  toEquiv := (porosityPhiOrderIso m hm).toEquiv
  continuous_toFun := continuous_porosityPhi hm
  continuous_invFun := continuous_porosityPhi (inv_pos.mpr hm)

@[simp, grind =] lemma porosityPhiHomeomorph_apply (m : ℝ) (hm : 0 < m) (x : ℝ) :
    porosityPhiHomeomorph m hm x = porosityPhi m x := by rfl
@[simp, grind =] lemma porosityPhiHomeomorph_symm_apply (m : ℝ) (hm : 0 < m) (x : ℝ) :
    (porosityPhiHomeomorph m hm).symm x = porosityPhi m⁻¹ x := by rfl
lemma porosityPhiHomeomorph_symm (m : ℝ) (hm : 0 < m) :
    (porosityPhiHomeomorph m hm).symm = porosityPhiHomeomorph m⁻¹ (inv_pos.mpr hm) := by ext x; simp

/-! ### 2. Level Truncation Operators -/

/-- Positive-part level truncation `(u - k)_+ = max (u - k) 0`. -/
def posTrunc (u k : ℝ) : ℝ := max (u - k) 0

/-- Negative-part level truncation `(u - k)_- = max (k - u) 0`. -/
def negTrunc (u k : ℝ) : ℝ := max (k - u) 0

lemma posTrunc_def (u k : ℝ) : posTrunc u k = max (u - k) 0 := by rfl
lemma negTrunc_def (u k : ℝ) : negTrunc u k = max (k - u) 0 := by rfl

lemma negTrunc_eq_posTrunc_neg (u k : ℝ) : negTrunc u k = posTrunc (-u) (-k) := by
  simp [posTrunc, negTrunc, sub_eq_add_neg, add_comm]
lemma posTrunc_neg (u k : ℝ) : posTrunc (-u) (-k) = negTrunc u k :=
  (negTrunc_eq_posTrunc_neg u k).symm
lemma negTrunc_neg (u k : ℝ) : negTrunc (-u) (-k) = posTrunc u k := by
  rw [negTrunc_eq_posTrunc_neg, neg_neg, neg_neg]

@[simp, grind =] lemma posTrunc_self (u : ℝ) : posTrunc u u = 0 := by simp [posTrunc]
@[simp, grind =] lemma negTrunc_self (u : ℝ) : negTrunc u u = 0 := by simp [negTrunc]
@[simp] lemma posTrunc_nonneg (u k : ℝ) : 0 ≤ posTrunc u k := le_max_right _ _
@[simp] lemma negTrunc_nonneg (u k : ℝ) : 0 ≤ negTrunc u k := le_max_right _ _
@[simp, grind =] lemma posTrunc_eq_zero_iff {u k : ℝ} : posTrunc u k = 0 ↔ u ≤ k := by
  simp [posTrunc]
@[simp, grind =] lemma negTrunc_eq_zero_iff {u k : ℝ} : negTrunc u k = 0 ↔ k ≤ u := by
  simp [negTrunc]
@[simp, grind =] lemma posTrunc_pos_iff {u k : ℝ} : 0 < posTrunc u k ↔ k < u := by
  simp [posTrunc, sub_pos]
@[simp, grind =] lemma negTrunc_pos_iff {u k : ℝ} : 0 < negTrunc u k ↔ u < k := by
  simp [negTrunc, sub_pos]

lemma posTrunc_of_le {u k : ℝ} (h : k ≤ u) : posTrunc u k = u - k := max_eq_left (sub_nonneg.mpr h)
lemma negTrunc_of_le {u k : ℝ} (h : u ≤ k) : negTrunc u k = k - u := max_eq_left (sub_nonneg.mpr h)
lemma posTrunc_eq_zero_of_le {u k : ℝ} (h : u ≤ k) : posTrunc u k = 0 := posTrunc_eq_zero_iff.mpr h
lemma negTrunc_eq_zero_of_le {u k : ℝ} (h : k ≤ u) : negTrunc u k = 0 := negTrunc_eq_zero_iff.mpr h

@[simp, grind =] lemma posTrunc_sub_negTrunc (u k : ℝ) : posTrunc u k - negTrunc u k = u - k := by
  rcases le_total k u with h | h <;>
    simp [posTrunc_of_le, negTrunc_of_le, posTrunc_eq_zero_of_le, negTrunc_eq_zero_of_le, h]

@[simp, grind =] lemma posTrunc_add_negTrunc (u k : ℝ) : posTrunc u k + negTrunc u k = |u - k| := by
  rcases le_total k u with h | h
  · rw [posTrunc_of_le h, negTrunc_eq_zero_of_le h, add_zero, abs_of_nonneg (sub_nonneg.mpr h)]
  · rw [posTrunc_eq_zero_of_le h, negTrunc_of_le h, zero_add, abs_of_nonpos (sub_nonpos.mpr h)]
    ring

@[simp, grind =] lemma posTrunc_mul_negTrunc (u k : ℝ) : posTrunc u k * negTrunc u k = 0 := by
  rcases le_total k u with h | h <;> simp [negTrunc_eq_zero_of_le, posTrunc_eq_zero_of_le, h]

lemma posTrunc_eq_max_sub (u k : ℝ) : posTrunc u k = max u k - k := by
  rcases le_total k u with h | h <;> simp [posTrunc_of_le, posTrunc_eq_zero_of_le, h]

lemma negTrunc_eq_sub_min (u k : ℝ) : negTrunc u k = k - min u k := by
  rcases le_total u k with h | h <;> simp [negTrunc_of_le, negTrunc_eq_zero_of_le, h]

lemma posTrunc_sub_posTrunc (a b k : ℝ) : posTrunc a k - posTrunc b k = max a k - max b k := by
  rw [posTrunc_eq_max_sub, posTrunc_eq_max_sub]; ring
lemma negTrunc_sub_negTrunc (a b k : ℝ) : negTrunc a k - negTrunc b k = min b k - min a k := by
  rw [negTrunc_eq_sub_min, negTrunc_eq_sub_min]; ring

lemma monotone_posTrunc_left (k : ℝ) : Monotone (fun u ↦ posTrunc u k) :=
  fun _ _ h ↦ max_le_max_right 0 (sub_le_sub_right h k)
lemma antitone_posTrunc_right (u : ℝ) : Antitone (fun k ↦ posTrunc u k) :=
  fun _ _ h ↦ max_le_max_right 0 (sub_le_sub_left h u)
lemma antitone_negTrunc_left (k : ℝ) : Antitone (fun u ↦ negTrunc u k) :=
  fun _ _ h ↦ max_le_max_right 0 (sub_le_sub_left h k)
lemma monotone_negTrunc_right (u : ℝ) : Monotone (fun k ↦ negTrunc u k) :=
  fun _ _ h ↦ max_le_max_right 0 (sub_le_sub_right h u)

lemma continuous_posTrunc : Continuous (fun p : ℝ × ℝ ↦ posTrunc p.1 p.2) :=
  (continuous_fst.sub continuous_snd).max continuous_const
lemma continuous_negTrunc : Continuous (fun p : ℝ × ℝ ↦ negTrunc p.1 p.2) :=
  (continuous_snd.sub continuous_fst).max continuous_const

lemma abs_posTrunc_sub_posTrunc_le (a b k : ℝ) : |posTrunc a k - posTrunc b k| ≤ |a - b| := by
  simpa only [posTrunc, sub_sub_sub_cancel_right] using abs_max_sub_max_le_abs (a - k) (b - k) 0
lemma abs_negTrunc_sub_negTrunc_le (a b k : ℝ) : |negTrunc a k - negTrunc b k| ≤ |a - b| := by
  simpa only [posTrunc_neg, show -a - -b = -(a - b) by ring, abs_neg] using
    abs_posTrunc_sub_posTrunc_le (-a) (-b) (-k)

lemma posTrunc_porosityPhi_eq {m : ℝ} (hm : 0 < m) (u k : ℝ) :
    posTrunc (porosityPhi m u) (porosityPhi m k) = porosityPhi m (max u k) - porosityPhi m k := by
  rw [posTrunc_eq_max_sub, ← porosityPhi_max hm]
lemma negTrunc_porosityPhi_eq {m : ℝ} (hm : 0 < m) (u k : ℝ) :
    negTrunc (porosityPhi m u) (porosityPhi m k) = porosityPhi m k - porosityPhi m (min u k) := by
  rw [negTrunc_eq_sub_min, ← porosityPhi_min hm]
lemma posTrunc_porosityPhi_sub_eq {m : ℝ} (hm : 0 < m) (a b k : ℝ) :
    posTrunc (porosityPhi m a) (porosityPhi m k) - posTrunc (porosityPhi m b) (porosityPhi m k) =
      porosityPhi m (max a k) - porosityPhi m (max b k) := by
  rw [posTrunc_porosityPhi_eq hm, posTrunc_porosityPhi_eq hm]; ring
lemma negTrunc_porosityPhi_sub_eq {m : ℝ} (hm : 0 < m) (a b k : ℝ) :
    negTrunc (porosityPhi m a) (porosityPhi m k) - negTrunc (porosityPhi m b) (porosityPhi m k) =
      porosityPhi m (min b k) - porosityPhi m (min a k) := by
  rw [negTrunc_porosityPhi_eq hm, negTrunc_porosityPhi_eq hm]; ring

/-! ### 3. Two-Sided Algebraic Monotonicity, Mean-Value, and Hölder Bounds -/

/-- Explicit equivalence constant `c(m) ≥ 1` for two-sided monotonicity of `porosityPhi m`. -/
def porosityEquivConst (m : ℝ) : ℝ := max 8 (max m (max (2 ^ m) m⁻¹))

lemma porosityEquivConst_def (m : ℝ) :
    porosityEquivConst m = max 8 (max m (max (2 ^ m) m⁻¹)) := by rfl
lemma one_le_porosityEquivConst (m : ℝ) : 1 ≤ porosityEquivConst m :=
  (by norm_num : (1 : ℝ) ≤ 8).trans (le_max_left _ _)
lemma porosityEquivConst_pos (m : ℝ) : 0 < porosityEquivConst m :=
  lt_of_lt_of_le zero_lt_one (one_le_porosityEquivConst m)

private lemma porosityPhi_mvt {m a b : ℝ} (hm : 0 < m) (hab : b < a)
    (hdiff : ∀ x ∈ Ioo b a, x ≠ 0 ∨ 1 ≤ m) :
    ∃ ξ ∈ Ioo b a, porosityPhi m a - porosityPhi m b = m * |ξ| ^ (m - 1) * (a - b) := by
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (porosityPhi m)
    (fun x ↦ m * |x| ^ (m - 1)) hab (continuous_porosityPhi hm).continuousOn
    (fun x hx ↦ hasDerivAt_porosityPhi (hdiff x hx))
  exact ⟨ξ, hξ, (div_eq_iff (sub_ne_zero.mpr hab.ne')).mp hslope.symm⟩

/-- Ordered mean-value upper bound for `porosityPhi m` when `1 ≤ m` and `b ≤ a`. -/
lemma porosityPhi_sub_le_of_one_le {m a b : ℝ} (hm : 1 ≤ m) (hba : b ≤ a) :
    porosityPhi m a - porosityPhi m b ≤ m * max (|a| ^ (m - 1)) (|b| ^ (m - 1)) * (a - b) := by
  rcases hba.eq_or_lt with rfl | hlt; · simp
  obtain ⟨ξ, hξ, heq⟩ := porosityPhi_mvt (by linarith) hlt (fun _ _ ↦ Or.inr hm)
  have habs : |ξ| ≤ max |a| |b| := abs_le.mpr
    ⟨by linarith [neg_le_abs b, le_max_right (|a|) (|b|), hξ.1],
      by linarith [le_abs_self a, le_max_left (|a|) (|b|), hξ.2]⟩
  have hrpow : |ξ| ^ (m - 1) ≤ max (|a| ^ (m - 1)) (|b| ^ (m - 1)) := by
    rcases max_choice |a| |b| with h | h
    · exact (Real.rpow_le_rpow (abs_nonneg ξ) (habs.trans_eq h) (sub_nonneg.mpr hm)).trans
        (le_max_left _ _)
    · exact (Real.rpow_le_rpow (abs_nonneg ξ) (habs.trans_eq h) (sub_nonneg.mpr hm)).trans
        (le_max_right _ _)
  rw [heq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow (by linarith))
    (sub_nonneg.mpr hba)

/-- Symmetric mean-value upper bound for `porosityPhi m` in the regime `1 ≤ m`. -/
lemma abs_porosityPhi_sub_le_of_one_le {m : ℝ} (hm : 1 ≤ m) (a b : ℝ) :
    |porosityPhi m a - porosityPhi m b| ≤ m * max (|a| ^ (m - 1)) (|b| ^ (m - 1)) * |a - b| := by
  wlog hba : b ≤ a generalizing a b
  · simpa only [abs_sub_comm, max_comm] using this b a (le_of_not_ge hba)
  rw [abs_of_nonneg (sub_nonneg.mpr ((monotone_porosityPhi (by linarith)) hba)),
    abs_of_nonneg (sub_nonneg.mpr hba)]
  exact porosityPhi_sub_le_of_one_le hm hba

/-- Ordered uniform lower Lipschitz bound for `porosityPhi m` (`0 < m ≤ 1`) on `[-M, M]`. -/
lemma mul_sub_le_porosityPhi_sub_of_abs_le {m M a b : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1)
    (ha : |a| ≤ M) (hb : |b| ≤ M) (hba : b ≤ a) :
    m * M ^ (m - 1) * (a - b) ≤ porosityPhi m a - porosityPhi m b := by
  have hnn : ∀ {u v : ℝ}, 0 ≤ v → v ≤ u → u ≤ M →
      m * M ^ (m - 1) * (u - v) ≤ porosityPhi m u - porosityPhi m v := by
    intro u v hv hvu huM; rcases hvu.eq_or_lt with rfl | hlt; · simp
    obtain ⟨ξ, hξ, heq⟩ := porosityPhi_mvt hm0 hlt (fun x hx ↦ Or.inl (lt_of_le_of_lt hv hx.1).ne')
    have hξp : 0 < ξ := lt_of_le_of_lt hv hξ.1
    have hrpow : M ^ (m - 1) ≤ |ξ| ^ (m - 1) := Real.rpow_le_rpow_of_nonpos
      (abs_pos.mpr hξp.ne') (by rw [abs_of_pos hξp]; exact hξ.2.le.trans huM) (sub_nonpos.mpr hm1)
    rw [heq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow hm0.le) (sub_nonneg.mpr hvu)
  rcases le_total 0 b with hb0 | hb0
  · exact hnn hb0 hba ((le_abs_self a).trans ha)
  rcases le_total a 0 with ha0 | ha0
  · have h := hnn (neg_nonneg.mpr ha0) (neg_le_neg hba)
      ((le_abs_self (-b)).trans (by simpa using hb))
    rw [porosityPhi_neg, porosityPhi_neg] at h; linarith
  · have h1 := hnn le_rfl ha0 ((le_abs_self a).trans ha)
    have h2 := hnn le_rfl (neg_nonneg.mpr hb0) ((le_abs_self (-b)).trans (by simpa using hb))
    rw [porosityPhi_zero] at h1 h2; rw [porosityPhi_neg] at h2; linarith

/-- Symmetric uniform lower Lipschitz bound for `porosityPhi m` (`0 < m ≤ 1`) on `[-M, M]`. -/
lemma mul_abs_sub_le_abs_porosityPhi_sub_of_abs_le {m M a b : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1)
    (ha : |a| ≤ M) (hb : |b| ≤ M) :
    m * M ^ (m - 1) * |a - b| ≤ |porosityPhi m a - porosityPhi m b| := by
  wlog hba : b ≤ a generalizing a b
  · simpa only [abs_sub_comm] using this hb ha (le_of_not_ge hba)
  rw [abs_of_nonneg (sub_nonneg.mpr ((monotone_porosityPhi hm0) hba)),
    abs_of_nonneg (sub_nonneg.mpr hba)]
  exact mul_sub_le_porosityPhi_sub_of_abs_le hm0 hm1 ha hb hba

lemma mul_min_rpow_sub_le_porosityPhi_sub {m a b : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) (hba : b ≤ a) :
    m * min (|a| ^ (m - 1)) (|b| ^ (m - 1)) * (a - b) ≤ porosityPhi m a - porosityPhi m b := by
  rcases hm1.eq_or_lt with rfl | hlt; · simp
  by_cases ha0 : a = 0
  · subst ha0; rw [abs_zero, Real.zero_rpow (sub_ne_zero.mpr hlt.ne),
      min_eq_left (Real.rpow_nonneg (abs_nonneg b) _), mul_zero, zero_mul]
    exact sub_nonneg.mpr ((monotone_porosityPhi hm0) hba)
  by_cases hb0 : b = 0
  · subst hb0; rw [abs_zero, Real.zero_rpow (sub_ne_zero.mpr hlt.ne),
      min_eq_right (Real.rpow_nonneg (abs_nonneg a) _), mul_zero, zero_mul]
    exact sub_nonneg.mpr ((monotone_porosityPhi hm0) hba)
  have hmin : min (|a| ^ (m - 1)) (|b| ^ (m - 1)) = (max |a| |b|) ^ (m - 1) := by
    rcases le_total |a| |b| with h | h
    · rw [max_eq_right h]
      exact min_eq_right (Real.rpow_le_rpow_of_nonpos (abs_pos.mpr ha0) h (sub_nonpos.mpr hm1))
    · rw [max_eq_left h]
      exact min_eq_left (Real.rpow_le_rpow_of_nonpos (abs_pos.mpr hb0) h (sub_nonpos.mpr hm1))
  rw [hmin]
  exact mul_sub_le_porosityPhi_sub_of_abs_le hm0 hm1 (le_max_left _ _) (le_max_right _ _) hba

/-- Symmetric minimum-weight lower bound for `porosityPhi m` when `0 < m ≤ 1`. -/
lemma mul_min_rpow_abs_sub_le_abs_porosityPhi_sub {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) (a b : ℝ) :
    m * min (|a| ^ (m - 1)) (|b| ^ (m - 1)) * |a - b| ≤ |porosityPhi m a - porosityPhi m b| := by
  wlog hba : b ≤ a generalizing a b
  · simpa only [abs_sub_comm, min_comm] using this b a (le_of_not_ge hba)
  rw [abs_of_nonneg (sub_nonneg.mpr ((monotone_porosityPhi hm0) hba)),
    abs_of_nonneg (sub_nonneg.mpr hba)]
  exact mul_min_rpow_sub_le_porosityPhi_sub hm0 hm1 hba

/-- Truncated bounded lower Lipschitz bound for `posTrunc` when `0 < m ≤ 1` and `|a|, |b| ≤ M`. -/
lemma mul_abs_posTrunc_sub_le_of_abs_le {m M a b : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1)
    (ha : |a| ≤ M) (hb : |b| ≤ M) (k : ℝ) :
    m * M ^ (m - 1) * |posTrunc a k - posTrunc b k| ≤
      |posTrunc (porosityPhi m a) (porosityPhi m k) -
        posTrunc (porosityPhi m b) (porosityPhi m k)| := by
  wlog hba : b ≤ a generalizing a b
  · simpa only [abs_sub_comm] using this hb ha (le_of_not_ge hba)
  rcases le_or_gt a k with hak | hka
  · simp [posTrunc_eq_zero_of_le hak, posTrunc_eq_zero_of_le (hba.trans hak)]
  rw [posTrunc_porosityPhi_sub_eq hm0, posTrunc_sub_posTrunc, max_eq_left hka.le]
  rcases le_or_gt k b with hkb | hbk
  · rw [max_eq_left hkb]; exact mul_abs_sub_le_abs_porosityPhi_sub_of_abs_le hm0 hm1 ha hb
  · rw [max_eq_right hbk.le]
    exact mul_abs_sub_le_abs_porosityPhi_sub_of_abs_le hm0 hm1 ha
      (abs_le.mpr ⟨(abs_le.mp hb).1.trans hbk.le, hka.le.trans (abs_le.mp ha).2⟩)

/-- Truncated bounded lower Lipschitz bound for `negTrunc` when `0 < m ≤ 1` and `|a|, |b| ≤ M`. -/
lemma mul_abs_negTrunc_sub_le_of_abs_le {m M a b : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1)
    (ha : |a| ≤ M) (hb : |b| ≤ M) (k : ℝ) :
    m * M ^ (m - 1) * |negTrunc a k - negTrunc b k| ≤
      |negTrunc (porosityPhi m a) (porosityPhi m k) -
        negTrunc (porosityPhi m b) (porosityPhi m k)| := by
  simpa only [porosityPhi_neg, posTrunc_neg] using mul_abs_posTrunc_sub_le_of_abs_le hm0 hm1
    (by simpa using ha : |-a| ≤ M) (by simpa using hb : |-b| ≤ M) (-k)

private lemma mul_min_rpow_posTrunc_sub_le {m a b : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1)
    (hba : b ≤ a) (k : ℝ) :
    m * min (|a| ^ (m - 1)) (|b| ^ (m - 1)) * (posTrunc a k - posTrunc b k) ≤
      posTrunc (porosityPhi m a) (porosityPhi m k) -
        posTrunc (porosityPhi m b) (porosityPhi m k) := by
  rcases le_or_gt a k with hak | hka
  · rw [posTrunc_eq_zero_of_le hak, posTrunc_eq_zero_of_le (hba.trans hak), sub_self, mul_zero]
    exact sub_nonneg.mpr (monotone_posTrunc_left _ ((monotone_porosityPhi hm0) hba))
  rw [posTrunc_porosityPhi_sub_eq hm0, posTrunc_sub_posTrunc, max_eq_left hka.le]
  rcases le_or_gt k b with hkb | hbk
  · rw [max_eq_left hkb]; exact mul_min_rpow_sub_le_porosityPhi_sub hm0 hm1 hba
  rw [max_eq_right hbk.le]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hm0.le)
    (sub_nonneg.mpr hka.le)).trans
    (mul_sub_le_porosityPhi_sub_of_abs_le hm0 hm1 (le_max_left |a| |k|) (le_max_right |a| |k|)
      hka.le)
  rcases le_or_gt |k| |a| with hka_abs | hak_abs
  · rw [max_eq_left hka_abs]; exact min_le_left _ _
  · rw [max_eq_right hak_abs.le]
    have hkn : k < 0 := by
      by_contra hknn; push Not at hknn
      linarith [abs_of_nonneg hknn, abs_of_pos (lt_of_le_of_lt hknn hka)]
    have hkb_abs : |k| ≤ |b| := by rw [abs_of_neg hkn, abs_of_neg (hbk.trans hkn)]; linarith
    exact (min_le_right _ _).trans
      (Real.rpow_le_rpow_of_nonpos (abs_pos.mpr hkn.ne) hkb_abs (sub_nonpos.mpr hm1))

lemma mul_min_rpow_abs_posTrunc_sub_le {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) (a b k : ℝ) :
    m * min (|a| ^ (m - 1)) (|b| ^ (m - 1)) * |posTrunc a k - posTrunc b k| ≤
      |posTrunc (porosityPhi m a) (porosityPhi m k) -
        posTrunc (porosityPhi m b) (porosityPhi m k)| := by
  wlog hba : b ≤ a generalizing a b
  · simpa only [abs_sub_comm, min_comm] using this b a (le_of_not_ge hba)
  rw [abs_of_nonneg (sub_nonneg.mpr (monotone_posTrunc_left _ ((monotone_porosityPhi hm0) hba))),
    abs_of_nonneg (sub_nonneg.mpr (monotone_posTrunc_left _ hba))]
  exact mul_min_rpow_posTrunc_sub_le hm0 hm1 hba k

lemma mul_min_rpow_abs_negTrunc_sub_le {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) (a b k : ℝ) :
    m * min (|a| ^ (m - 1)) (|b| ^ (m - 1)) * |negTrunc a k - negTrunc b k| ≤
      |negTrunc (porosityPhi m a) (porosityPhi m k) -
        negTrunc (porosityPhi m b) (porosityPhi m k)| := by
  simpa only [abs_neg, porosityPhi_neg, posTrunc_neg] using
    mul_min_rpow_abs_posTrunc_sub_le hm0 hm1 (-a) (-b) (-k)

/-- Quadratic truncated minimum-weight coercivity for `posTrunc` when `0 < m ≤ 1`. -/
lemma mul_min_rpow_sq_posTrunc_sub_le {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) (a b k : ℝ) :
    m * min (|a| ^ (m - 1)) (|b| ^ (m - 1)) * (posTrunc a k - posTrunc b k) ^ 2 ≤
      (posTrunc (porosityPhi m a) (porosityPhi m k) -
        posTrunc (porosityPhi m b) (porosityPhi m k)) * (posTrunc a k - posTrunc b k) := by
  wlog hba : b ≤ a generalizing a b
  · have h := this b a (le_of_not_ge hba); rw [min_comm (|b| ^ (m - 1))] at h; nlinarith
  nlinarith [mul_le_mul_of_nonneg_right (mul_min_rpow_posTrunc_sub_le hm0 hm1 hba k)
    (sub_nonneg.mpr (monotone_posTrunc_left k hba))]

/-- Quadratic truncated minimum-weight coercivity for `negTrunc` when `0 < m ≤ 1`. -/
lemma mul_min_rpow_sq_negTrunc_sub_le {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) (a b k : ℝ) :
    m * min (|a| ^ (m - 1)) (|b| ^ (m - 1)) * (negTrunc a k - negTrunc b k) ^ 2 ≤
      (negTrunc (porosityPhi m a) (porosityPhi m k) -
        negTrunc (porosityPhi m b) (porosityPhi m k)) * (negTrunc a k - negTrunc b k) := by
  simpa only [abs_neg, porosityPhi_neg, posTrunc_neg] using
    mul_min_rpow_sq_posTrunc_sub_le hm0 hm1 (-a) (-b) (-k)

private lemma abs_porosityPhi_sub_le_of_le_pos {m k a b : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1)
    (hk : 0 < k) (ha : k ≤ a) (hb : k ≤ b) :
    |porosityPhi m a - porosityPhi m b| ≤ m * max (|a| ^ (m - 1)) (|b| ^ (m - 1)) * |a - b| := by
  wlog hba : b ≤ a generalizing a b
  · simpa only [abs_sub_comm, max_comm] using this hb ha (le_of_not_ge hba)
  rw [abs_of_nonneg (sub_nonneg.mpr ((monotone_porosityPhi hm0) hba)),
    abs_of_nonneg (sub_nonneg.mpr hba)]
  rcases hba.eq_or_lt with rfl | hlt; · simp
  have hb_pos : 0 < b := lt_of_lt_of_le hk hb
  obtain ⟨ξ, hξ, heq⟩ := porosityPhi_mvt hm0 hlt (fun x hx ↦ Or.inl (hb_pos.trans hx.1).ne')
  have hrpow : |ξ| ^ (m - 1) ≤ max (|a| ^ (m - 1)) (|b| ^ (m - 1)) := by
    rw [abs_of_pos (hb_pos.trans hξ.1)]
    have hb_le : b ^ (m - 1) ≤ max (|a| ^ (m - 1)) (|b| ^ (m - 1)) := by
      simpa only [abs_of_pos hb_pos] using le_max_right (|a| ^ (m - 1)) (|b| ^ (m - 1))
    exact (Real.rpow_le_rpow_of_nonpos hb_pos hξ.1.le (sub_nonpos.mpr hm1)).trans hb_le
  rw [heq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow hm0.le) (sub_nonneg.mpr hba)

/-- On `[k, ∞)` (`0 < k`), `porosityPhi m` (`0 < m ≤ 1`) is `m * k ^ (m - 1)`-Lipschitz. -/
lemma abs_porosityPhi_sub_le_rpow_level_of_pos {m k a b : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1)
    (hk : 0 < k) (ha : k ≤ a) (hb : k ≤ b) :
    |porosityPhi m a - porosityPhi m b| ≤ m * k ^ (m - 1) * |a - b| :=
  (abs_porosityPhi_sub_le_of_le_pos hm0 hm1 hk ha hb).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (max_le
      (by rw [abs_of_pos (hk.trans_le ha)]
          exact Real.rpow_le_rpow_of_nonpos hk ha (sub_nonpos.mpr hm1))
      (by rw [abs_of_pos (hk.trans_le hb)]
          exact Real.rpow_le_rpow_of_nonpos hk hb (sub_nonpos.mpr hm1)))
      hm0.le) (abs_nonneg _))

lemma abs_porosityPhi_sub_le_rpow_level_of_neg {m k a b : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1)
    (hk : k < 0) (ha : a ≤ k) (hb : b ≤ k) :
    |porosityPhi m a - porosityPhi m b| ≤ m * |k| ^ (m - 1) * |a - b| := by
  simpa only [porosityPhi_neg, show -porosityPhi m b - -porosityPhi m a =
      porosityPhi m a - porosityPhi m b by ring, abs_of_neg hk, show -b - -a = a - b by ring] using
    abs_porosityPhi_sub_le_rpow_level_of_pos hm0 hm1 (neg_pos.mpr hk)
      (neg_le_neg hb) (neg_le_neg ha)

/-- Truncated upper Lipschitz bound for `posTrunc` when `0 < m ≤ 1` and `0 < k`. -/
lemma abs_posTrunc_porosityPhi_sub_le_of_pos {m k : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1)
    (hk : 0 < k) (a b : ℝ) :
    |posTrunc (porosityPhi m a) (porosityPhi m k) - posTrunc (porosityPhi m b) (porosityPhi m k)| ≤
      m * k ^ (m - 1) * |posTrunc a k - posTrunc b k| := by
  rw [posTrunc_porosityPhi_sub_eq hm0, posTrunc_sub_posTrunc]
  exact abs_porosityPhi_sub_le_rpow_level_of_pos hm0 hm1 hk (le_max_right a k) (le_max_right b k)

/-- Truncated upper Lipschitz bound for `negTrunc` when `0 < m ≤ 1` and `k < 0`. -/
lemma abs_negTrunc_porosityPhi_sub_le_of_neg {m k : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1)
    (hk : k < 0) (a b : ℝ) :
    |negTrunc (porosityPhi m a) (porosityPhi m k) - negTrunc (porosityPhi m b) (porosityPhi m k)| ≤
      m * |k| ^ (m - 1) * |negTrunc a k - negTrunc b k| := by
  simpa only [porosityPhi_neg, posTrunc_neg, abs_of_neg hk] using
    abs_posTrunc_porosityPhi_sub_le_of_pos hm0 hm1 (neg_pos.mpr hk) (-a) (-b)

/-- Lower monotonicity bound for `porosityPhi m` (`0 < m`) on ordered arguments `b ≤ a`. -/
lemma porosityEquivConst_inv_mul_le_porosityPhi_sub {m a b : ℝ} (hm : 0 < m) (hba : b ≤ a) :
    (porosityEquivConst m)⁻¹ * (|a| + |b|) ^ (m - 1) * (a - b) ≤
      porosityPhi m a - porosityPhi m b := by
  wlog hsum : 0 ≤ a + b generalizing a b
  · have h := this (neg_le_neg hba) (by linarith)
    rw [abs_neg, abs_neg, add_comm (|b|) (|a|), porosityPhi_neg, porosityPhi_neg] at h; linarith
  rcases hba.eq_or_lt with rfl | hlt; · simp
  have ha_pos : 0 < a := by linarith
  have hab_pos : 0 < |a| + |b| := lt_of_lt_of_le (abs_pos.mpr ha_pos.ne')
    (le_add_of_nonneg_right (abs_nonneg b))
  rcases le_or_gt m 1 with hm1 | hm1
  · have hinv : (porosityEquivConst m)⁻¹ ≤ m := (inv_le_comm₀ (porosityEquivConst_pos m) hm).mpr
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hinv (Real.rpow_nonneg hab_pos.le _)) (sub_nonneg.mpr hba)).trans
      (mul_sub_le_porosityPhi_sub_of_abs_le hm hm1
        (le_add_of_nonneg_right (abs_nonneg b)) (le_add_of_nonneg_left (abs_nonneg a)) hba)
  · have hinv : (porosityEquivConst m)⁻¹ ≤ (2 ^ m)⁻¹ := inv_anti₀ (by positivity)
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hinv (Real.rpow_nonneg hab_pos.le _))
      (sub_nonneg.mpr hba)).trans ?_
    rcases lt_or_ge b 0 with hb0 | hb0
    · have hab2 : |a| + |b| ≤ 2 * a := by rw [abs_of_pos ha_pos, abs_of_neg hb0]; linarith
      have hpow : (|a| + |b|) ^ (m - 1) * (a - b) ≤ 2 ^ m * a ^ m :=
        (mul_le_mul (Real.rpow_le_rpow hab_pos.le hab2 (by linarith))
          (show a - b ≤ 2 * a by linarith) (sub_nonneg.mpr hba) (by positivity)).trans_eq (by
          rw [← Real.rpow_add_one (by positivity : (2 * a) ≠ 0), sub_add_cancel,
            Real.mul_rpow zero_le_two ha_pos.le])
      have h1 : (2 ^ m)⁻¹ * (|a| + |b|) ^ (m - 1) * (a - b) ≤ a ^ m := by
        calc (2 ^ m)⁻¹ * (|a| + |b|) ^ (m - 1) * (a - b)
            = (2 ^ m)⁻¹ * ((|a| + |b|) ^ (m - 1) * (a - b)) := by ring
          _ ≤ (2 ^ m)⁻¹ * (2 ^ m * a ^ m) := mul_le_mul_of_nonneg_left hpow (by positivity)
          _ = a ^ m := inv_mul_cancel_left₀ (by positivity) _
      rw [porosityPhi_eq_rpow_of_pos ha_pos]
      linarith [h1, (porosityPhi_neg_iff (m := m)).mpr hb0]
    · let mid := (a + b) / 2
      have hmid_lt : mid < a := by dsimp [mid]; linarith
      have hmid_pos : 0 < mid := by dsimp [mid]; linarith
      obtain ⟨ξ, hξ, heq⟩ := porosityPhi_mvt hm hmid_lt (fun _ _ ↦ Or.inr hm1.le)
      have hrpow : mid ^ (m - 1) ≤ |ξ| ^ (m - 1) := by
        rw [abs_of_pos (hmid_pos.trans hξ.1)]
        exact Real.rpow_le_rpow hmid_pos.le hξ.1.le (by linarith)
      have hmid_pow : mid ^ (m - 1) = (|a| + |b|) ^ (m - 1) / 2 ^ (m - 1) := by
        rw [abs_of_pos ha_pos, abs_of_nonneg hb0]; exact Real.div_rpow (by linarith) zero_le_two _
      have h1 : (2 ^ m)⁻¹ * (|a| + |b|) ^ (m - 1) * (a - b) ≤
          porosityPhi m a - porosityPhi m mid := by
        rw [heq]
        calc (2 ^ m)⁻¹ * (|a| + |b|) ^ (m - 1) * (a - b)
            = 1 * mid ^ (m - 1) * (a - mid) := by
                rw [hmid_pow, show a - mid = (a - b) / 2 by dsimp [mid]; ring,
                  show (2 : ℝ) ^ m = 2 ^ (m - 1) * 2 by
                    rw [← Real.rpow_add_one two_ne_zero, sub_add_cancel]]; field_simp
          _ ≤ m * |ξ| ^ (m - 1) * (a - mid) := mul_le_mul_of_nonneg_right
              (mul_le_mul hm1.le hrpow (by positivity) hm.le) (sub_nonneg.mpr hmid_lt.le)
      linarith [(monotone_porosityPhi hm) (show b ≤ mid by dsimp [mid]; linarith)]

/-- Upper monotonicity bound for `porosityPhi m` (`0 < m`) on ordered arguments `b ≤ a`. -/
lemma porosityPhi_sub_le_porosityEquivConst_mul {m a b : ℝ} (hm : 0 < m) (hba : b ≤ a) :
    porosityPhi m a - porosityPhi m b ≤
      porosityEquivConst m * (|a| + |b|) ^ (m - 1) * (a - b) := by
  wlog hsum : 0 ≤ a + b generalizing a b
  · have h := this (neg_le_neg hba) (by linarith)
    rw [abs_neg, abs_neg, add_comm (|b|) (|a|), porosityPhi_neg, porosityPhi_neg] at h; linarith
  rcases hba.eq_or_lt with rfl | hlt; · simp
  have ha_pos : 0 < a := by linarith
  have hab_pos : 0 < |a| + |b| := lt_of_lt_of_le (abs_pos.mpr ha_pos.ne')
    (le_add_of_nonneg_right (abs_nonneg b))
  rcases le_or_gt 1 m with hm1 | hm1
  · have hmax : max (|a| ^ (m - 1)) (|b| ^ (m - 1)) ≤ (|a| + |b|) ^ (m - 1) :=
      max_le (Real.rpow_le_rpow (abs_nonneg a) (le_add_of_nonneg_right (abs_nonneg b))
          (sub_nonneg.mpr hm1))
        (Real.rpow_le_rpow (abs_nonneg b) (le_add_of_nonneg_left (abs_nonneg a))
          (sub_nonneg.mpr hm1))
    exact (porosityPhi_sub_le_of_one_le hm1 hba).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul ((le_max_left _ _).trans (le_max_right _ _)) hmax
        (le_max_of_le_left (Real.rpow_nonneg (abs_nonneg a) _))
        (porosityEquivConst_pos m).le) (sub_nonneg.mpr hba))
  · suffices h8 : porosityPhi m a - porosityPhi m b ≤ 8 * (|a| + |b|) ^ (m - 1) * (a - b) by
      exact h8.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hab_pos.le _))
        (sub_nonneg.mpr hba))
    rcases le_or_gt (a / 2) b with hhalf | hhalf
    · have hb_pos : 0 < b := lt_of_lt_of_le (half_pos ha_pos) hhalf
      obtain ⟨ξ, hξ, heq⟩ := porosityPhi_mvt hm hlt (fun x hx ↦ Or.inl (hb_pos.trans hx.1).ne')
      have hξ_lb : (|a| + |b|) / 3 ≤ |ξ| := by
        rw [abs_of_pos ha_pos, abs_of_pos hb_pos, abs_of_pos (hb_pos.trans hξ.1)]; linarith [hξ.1]
      have hrpow : |ξ| ^ (m - 1) ≤ 8 * (|a| + |b|) ^ (m - 1) := by
        calc |ξ| ^ (m - 1) ≤ ((|a| + |b|) / 3) ^ (m - 1) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hξ_lb (by linarith)
          _ = 3 ^ (1 - m) * (|a| + |b|) ^ (m - 1) := by
              rw [Real.div_rpow hab_pos.le (by norm_num), div_eq_inv_mul,
                ← Real.rpow_neg (by norm_num), neg_sub]
          _ ≤ 8 * (|a| + |b|) ^ (m - 1) := mul_le_mul_of_nonneg_right
              ((Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith : 1 - m ≤ 1)).trans
                (by norm_num)) (Real.rpow_nonneg hab_pos.le _)
      rw [heq]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul hm1.le hrpow (by positivity) zero_le_one).trans_eq (one_mul _))
        (sub_nonneg.mpr hba)
    · have hb_abs : |b| ≤ a := abs_le.mpr ⟨by linarith, hlt.le⟩
      have hphi_b : -porosityPhi m b ≤ a ^ m := by
        rw [← porosityPhi_neg]
        rcases le_or_gt 0 (-b) with hnb | hnb
        · rw [porosityPhi_eq_rpow_of_nonneg hm hnb]
          exact Real.rpow_le_rpow hnb (by linarith [abs_of_nonneg hnb]) hm.le
        · linarith [(porosityPhi_neg_iff (m := m)).mpr hnb, Real.rpow_nonneg ha_pos.le m]
      have hdiff : porosityPhi m a - porosityPhi m b ≤ 2 * (a ^ (m - 1) * a) := by
        rw [porosityPhi_eq_rpow_of_pos ha_pos, ← Real.rpow_add_one ha_pos.ne', sub_add_cancel]
        linarith
      have ha_pow : a ^ (m - 1) ≤ 2 * (|a| + |b|) ^ (m - 1) := by
        calc a ^ (m - 1) ≤ ((|a| + |b|) / 2) ^ (m - 1) := Real.rpow_le_rpow_of_nonpos
              (half_pos hab_pos) (by rw [abs_of_pos ha_pos]; linarith) (by linarith)
          _ = 2 ^ (1 - m) * (|a| + |b|) ^ (m - 1) := by
              rw [Real.div_rpow hab_pos.le zero_le_two, div_eq_inv_mul,
                ← Real.rpow_neg zero_le_two, neg_sub]
          _ ≤ 2 * (|a| + |b|) ^ (m - 1) := mul_le_mul_of_nonneg_right
              ((Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith : 1 - m ≤ 1)).trans_eq
                (Real.rpow_one 2)) (Real.rpow_nonneg hab_pos.le _)
      exact hdiff.trans ((mul_le_mul_of_nonneg_left
        (mul_le_mul ha_pow (show a ≤ 2 * (a - b) by linarith) ha_pos.le (by positivity))
        zero_le_two).trans_eq (by ring))

/-- Lower quadratic monotonicity inequality for `porosityPhi m` (`0 < m`) across all `a, b : ℝ`. -/
lemma porosityEquivConst_inv_mul_sq_le {m : ℝ} (hm : 0 < m) (a b : ℝ) :
    (porosityEquivConst m)⁻¹ * (|a| + |b|) ^ (m - 1) * (a - b) ^ 2 ≤
      (porosityPhi m a - porosityPhi m b) * (a - b) := by
  wlog hba : b ≤ a generalizing a b
  · have h := this b a (le_of_not_ge hba); rw [add_comm (|b|) (|a|)] at h; nlinarith
  nlinarith [mul_le_mul_of_nonneg_right
    (porosityEquivConst_inv_mul_le_porosityPhi_sub hm hba) (sub_nonneg.mpr hba)]

/-- Upper quadratic monotonicity inequality for `porosityPhi m` (`0 < m`) across all `a, b : ℝ`. -/
lemma porosityPhi_sub_mul_sub_le_porosityEquivConst {m : ℝ} (hm : 0 < m) (a b : ℝ) :
    (porosityPhi m a - porosityPhi m b) * (a - b) ≤
      porosityEquivConst m * (|a| + |b|) ^ (m - 1) * (a - b) ^ 2 := by
  wlog hba : b ≤ a generalizing a b
  · have h := this b a (le_of_not_ge hba); rw [add_comm (|b|) (|a|)] at h; nlinarith
  nlinarith [mul_le_mul_of_nonneg_right
    (porosityPhi_sub_le_porosityEquivConst_mul hm hba) (sub_nonneg.mpr hba)]

/-- Two-sided algebraic monotonicity equivalence for `porosityPhi m` (`0 < m`). -/
theorem exists_porosityPhi_monotone_equiv {m : ℝ} (hm : 0 < m) :
    ∃ c ≥ 1, ∀ a b : ℝ,
      c⁻¹ * (|a| + |b|) ^ (m - 1) * (a - b) ^ 2 ≤ (porosityPhi m a - porosityPhi m b) * (a - b) ∧
        (porosityPhi m a - porosityPhi m b) * (a - b) ≤
          c * (|a| + |b|) ^ (m - 1) * (a - b) ^ 2 :=
  ⟨porosityEquivConst m, one_le_porosityEquivConst m, fun a b ↦
    ⟨porosityEquivConst_inv_mul_sq_le hm a b, porosityPhi_sub_mul_sub_le_porosityEquivConst hm a b⟩⟩

private lemma add_rpow_le_rpow_add {m a b : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : (a + b) ^ m ≤ a ^ m + b ^ m := by
  by_cases hab : a + b = 0
  · simp [show a = 0 by linarith, show b = 0 by linarith, Real.zero_rpow hm0.ne']
  have hpos : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hab)
  have hdiv : ∀ {x : ℝ}, 0 ≤ x → x ≤ a + b → x / (a + b) ≤ (x / (a + b)) ^ m :=
    fun {x} hx hle ↦ by
      rcases hx.eq_or_lt with rfl | hxpos
      · simp [Real.zero_rpow hm0.ne']
      · simpa using Real.rpow_le_rpow_of_exponent_ge (div_pos hxpos hpos)
          ((div_le_one hpos).mpr hle) hm1
  have hsum : (1 : ℝ) ≤ (a ^ m + b ^ m) / (a + b) ^ m := by
    calc (1 : ℝ) = a / (a + b) + b / (a + b) := by field_simp
      _ ≤ (a / (a + b)) ^ m + (b / (a + b)) ^ m :=
          add_le_add (hdiv ha (le_add_of_nonneg_right hb)) (hdiv hb (le_add_of_nonneg_left ha))
      _ = (a ^ m + b ^ m) / (a + b) ^ m := by
          rw [Real.div_rpow ha hpos.le, Real.div_rpow hb hpos.le, add_div]
  simpa using (le_div_iff₀ (Real.rpow_pos_of_pos hpos m)).mp hsum

/-- Sharp Hölder bound for `posTrunc (porosityPhi m u) (porosityPhi m k)` (`0 < m ≤ 1`, `0 ≤ k`). -/
lemma posTrunc_porosityPhi_le_rpow_of_nonneg {m u k : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) (hk : 0 ≤ k) :
    posTrunc (porosityPhi m u) (porosityPhi m k) ≤ (posTrunc u k) ^ m := by
  rcases le_or_gt u k with huk | hku
  · rw [posTrunc_eq_zero_of_le ((monotone_porosityPhi hm0) huk), posTrunc_eq_zero_of_le huk,
      Real.zero_rpow hm0.ne']
  · rw [posTrunc_of_le ((monotone_porosityPhi hm0) hku.le), posTrunc_of_le hku.le,
      porosityPhi_eq_rpow_of_nonneg hm0 (hk.trans hku.le), porosityPhi_eq_rpow_of_nonneg hm0 hk]
    have h := add_rpow_le_rpow_add hm0 hm1 hk (sub_nonneg.mpr hku.le)
    rw [add_sub_cancel] at h; linarith

/-- Sharp Hölder bound for `negTrunc (porosityPhi m u) (porosityPhi m k)` (`0 < m ≤ 1`, `k ≤ 0`). -/
lemma negTrunc_porosityPhi_le_rpow_of_nonpos {m u k : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) (hk : k ≤ 0) :
    negTrunc (porosityPhi m u) (porosityPhi m k) ≤ (negTrunc u k) ^ m := by
  simpa only [porosityPhi_neg, posTrunc_neg] using
    posTrunc_porosityPhi_le_rpow_of_nonneg hm0 hm1 (neg_nonneg.mpr hk) (u := -u)

/-- Global Hölder bound for `posTrunc (porosityPhi m u) (porosityPhi m k)` when `0 < m ≤ 1`. -/
lemma posTrunc_porosityPhi_le_two_rpow_mul {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) (u k : ℝ) :
    posTrunc (porosityPhi m u) (porosityPhi m k) ≤ 2 ^ (1 - m) * (posTrunc u k) ^ m := by
  have h2 : (1 : ℝ) ≤ 2 ^ (1 - m) := by
    simpa using Real.rpow_le_rpow_of_exponent_le one_le_two (sub_nonneg.mpr hm1)
  rcases le_or_gt 0 k with hk | hk
  · exact (posTrunc_porosityPhi_le_rpow_of_nonneg hm0 hm1 hk).trans
      (le_mul_of_one_le_left (Real.rpow_nonneg (posTrunc_nonneg u k) m) h2)
  rcases le_or_gt u 0 with hu | hu
  · rcases le_or_gt u k with huk | hku
    · rw [posTrunc_eq_zero_of_le ((monotone_porosityPhi hm0) huk), posTrunc_eq_zero_of_le huk,
        Real.zero_rpow hm0.ne', mul_zero]
    · have h := negTrunc_porosityPhi_le_rpow_of_nonpos hm0 hm1 hu (u := k)
      rw [negTrunc_of_le ((monotone_porosityPhi hm0) hku.le), negTrunc_of_le hku.le,
        ← posTrunc_of_le ((monotone_porosityPhi hm0) hku.le), ← posTrunc_of_le hku.le] at h
      exact h.trans (le_mul_of_one_le_left (Real.rpow_nonneg (posTrunc_nonneg u k) m) h2)
  · have hku : k < u := hk.trans hu
    rw [posTrunc_of_le ((monotone_porosityPhi hm0) hku.le), posTrunc_of_le hku.le,
      porosityPhi_eq_rpow_of_pos hu, porosityPhi_eq_neg_rpow_of_nonpos hm0 hk.le, sub_neg_eq_add]
    have hconc := (Real.concaveOn_rpow hm0.le hm1).2 (show u ∈ Ici (0 : ℝ) from hu.le)
      (show -k ∈ Ici (0 : ℝ) from (neg_pos.mpr hk).le)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hconc
    rw [show 1 / 2 * u + 1 / 2 * (-k) = (u - k) / 2 by ring,
      Real.div_rpow (by linarith) zero_le_two] at hconc
    have h2m : (2 : ℝ) / 2 ^ m = 2 ^ (1 - m) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg zero_le_two,
        show (2 : ℝ) * 2 ^ (-m) = 2 ^ (1 : ℝ) * 2 ^ (-m) by rw [Real.rpow_one],
        ← Real.rpow_add two_pos, sub_eq_add_neg]
    linarith [show 2 * ((u - k) ^ m / 2 ^ m) = 2 ^ (1 - m) * (u - k) ^ m by rw [← h2m]; ring]

/-- Global Hölder bound for `negTrunc (porosityPhi m u) (porosityPhi m k)` when `0 < m ≤ 1`. -/
lemma negTrunc_porosityPhi_le_two_rpow_mul {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) (u k : ℝ) :
    negTrunc (porosityPhi m u) (porosityPhi m k) ≤ 2 ^ (1 - m) * (negTrunc u k) ^ m := by
  simpa only [porosityPhi_neg, posTrunc_neg] using
    posTrunc_porosityPhi_le_two_rpow_mul hm0 hm1 (-u) (-k)

/-! ### 4. Convex Energy Primitives -/

/-- Positive-part convex primitive `∫ R in Q..P, posTrunc (porosityPhi m R) (porosityPhi m Q)`. -/
def porosityPrimitivePos (m P Q : ℝ) : ℝ :=
  ∫ R in Q..P, posTrunc (porosityPhi m R) (porosityPhi m Q)

/-- Negative-part convex primitive `- ∫ R in Q..P, negTrunc (porosityPhi m R) (porosityPhi m Q)`. -/
def porosityPrimitiveNeg (m P Q : ℝ) : ℝ :=
  - ∫ R in Q..P, negTrunc (porosityPhi m R) (porosityPhi m Q)

lemma porosityPrimitivePos_def (m P Q : ℝ) :
    porosityPrimitivePos m P Q = ∫ R in Q..P, posTrunc (porosityPhi m R) (porosityPhi m Q) := by rfl
lemma porosityPrimitiveNeg_def (m P Q : ℝ) :
    porosityPrimitiveNeg m P Q = - ∫ R in Q..P, negTrunc (porosityPhi m R) (porosityPhi m Q) := by
  rfl
@[simp, grind =] lemma porosityPrimitivePos_self (m Q : ℝ) :
    porosityPrimitivePos m Q Q = 0 := by simp [porosityPrimitivePos]
@[simp, grind =] lemma porosityPrimitiveNeg_self (m Q : ℝ) :
    porosityPrimitiveNeg m Q Q = 0 := by simp [porosityPrimitiveNeg]

/-- Reflection symmetry `porosityPrimitiveNeg m P Q = porosityPrimitivePos m (-P) (-Q)`. -/
lemma porosityPrimitiveNeg_eq_porosityPrimitivePos_neg (m P Q : ℝ) :
    porosityPrimitiveNeg m P Q = porosityPrimitivePos m (-P) (-Q) := by
  have hfun : (fun R ↦ negTrunc (porosityPhi m R) (porosityPhi m Q)) =
      fun R ↦ posTrunc (porosityPhi m (-R)) (porosityPhi m (-Q)) := by
    ext R; rw [porosityPhi_neg, porosityPhi_neg, posTrunc_neg]
  rw [porosityPrimitiveNeg, hfun,
    intervalIntegral.integral_comp_neg (fun R ↦ posTrunc (porosityPhi m R) (porosityPhi m (-Q))),
    ← intervalIntegral.integral_symm, porosityPrimitivePos]
lemma porosityPrimitivePos_neg (m P Q : ℝ) :
    porosityPrimitivePos m (-P) (-Q) = porosityPrimitiveNeg m P Q :=
  (porosityPrimitiveNeg_eq_porosityPrimitivePos_neg m P Q).symm

private lemma continuous_posTrunc_porosityPhi {m : ℝ} (hm : 0 < m) (Q : ℝ) :
    Continuous (fun R ↦ posTrunc (porosityPhi m R) (porosityPhi m Q)) :=
  continuous_posTrunc.comp ((continuous_porosityPhi hm).prodMk continuous_const)

lemma porosityPrimitivePos_eq_zero_of_le {m P Q : ℝ} (hm : 0 < m) (hPQ : P ≤ Q) :
    porosityPrimitivePos m P Q = 0 := by
  rw [porosityPrimitivePos]
  refine (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun R hR ↦ ?_).trans
    intervalIntegral.integral_zero
  rw [uIcc_of_ge hPQ] at hR; exact posTrunc_eq_zero_of_le ((monotone_porosityPhi hm) hR.2)
lemma porosityPrimitiveNeg_eq_zero_of_le {m P Q : ℝ} (hm : 0 < m) (hQP : Q ≤ P) :
    porosityPrimitiveNeg m P Q = 0 := by
  rw [porosityPrimitiveNeg_eq_porosityPrimitivePos_neg]
  exact porosityPrimitivePos_eq_zero_of_le hm (neg_le_neg hQP)

lemma porosityPrimitivePos_nonneg {m : ℝ} (hm : 0 < m) (P Q : ℝ) :
    0 ≤ porosityPrimitivePos m P Q := by
  rcases le_or_gt P Q with hPQ | hQP
  · rw [porosityPrimitivePos_eq_zero_of_le hm hPQ]
  · exact intervalIntegral.integral_nonneg hQP.le (fun R _ ↦ posTrunc_nonneg _ _)
lemma porosityPrimitiveNeg_nonneg {m : ℝ} (hm : 0 < m) (P Q : ℝ) :
    0 ≤ porosityPrimitiveNeg m P Q := by
  rw [porosityPrimitiveNeg_eq_porosityPrimitivePos_neg]; exact porosityPrimitivePos_nonneg hm _ _

/-- Derivative of `porosityPrimitivePos m · Q` at `P` (`0 < m`). -/
lemma hasDerivAt_porosityPrimitivePos {m : ℝ} (hm : 0 < m) (P Q : ℝ) :
    HasDerivAt (fun x ↦ porosityPrimitivePos m x Q)
      (posTrunc (porosityPhi m P) (porosityPhi m Q)) P := by
  have hc := continuous_posTrunc_porosityPhi hm Q
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable Q P)
    (hc.stronglyMeasurableAtFilter volume (𝓝 P)) hc.continuousAt

/-- Derivative of `porosityPrimitiveNeg m · Q` at `P` (`0 < m`). -/
lemma hasDerivAt_porosityPrimitiveNeg {m : ℝ} (hm : 0 < m) (P Q : ℝ) :
    HasDerivAt (fun x ↦ porosityPrimitiveNeg m x Q)
      (-negTrunc (porosityPhi m P) (porosityPhi m Q)) P := by
  simpa only [Function.comp_def, ← porosityPrimitiveNeg_eq_porosityPrimitivePos_neg,
    porosityPhi_neg, posTrunc_neg, mul_neg, mul_one] using
    (hasDerivAt_porosityPrimitivePos hm (-P) (-Q)).comp P (hasDerivAt_neg P)

/-- Lower convexity subgradient inequality for `porosityPrimitivePos m · k` (`0 < m`). -/
lemma posTrunc_mul_sub_le_porosityPrimitivePos_sub {m : ℝ} (hm : 0 < m) (a b k : ℝ) :
    posTrunc (porosityPhi m a) (porosityPhi m k) * (b - a) ≤
      porosityPrimitivePos m b k - porosityPrimitivePos m a k := by
  let f := fun R ↦ posTrunc (porosityPhi m R) (porosityPhi m k)
  have hc : Continuous f := continuous_posTrunc_porosityPhi hm k
  have hadj : porosityPrimitivePos m b k - porosityPrimitivePos m a k = ∫ R in a..b, f R := by
    have h := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) k a) (hc.intervalIntegrable (μ := volume) a b)
    dsimp [porosityPrimitivePos, f] at h ⊢; linarith
  rw [hadj]
  have hmono : Monotone f := fun x y hxy ↦ monotone_posTrunc_left _ ((monotone_porosityPhi hm) hxy)
  rcases le_total a b with hab | hba
  · calc f a * (b - a) = ∫ _ in a..b, f a := by simp [smul_eq_mul, mul_comm]
      _ ≤ ∫ R in a..b, f R := intervalIntegral.integral_mono_on hab
          (continuous_const.intervalIntegrable a b) (hc.intervalIntegrable a b)
          (fun _ hR ↦ hmono hR.1)
  · have hup : ∫ R in b..a, f R ≤ f a * (a - b) :=
      (intervalIntegral.integral_mono_on hba (hc.intervalIntegrable b a)
        (continuous_const.intervalIntegrable b a) (fun _ hR ↦ hmono hR.2)).trans_eq
        (by simp [smul_eq_mul, mul_comm])
    rw [intervalIntegral.integral_symm]; linarith

lemma porosityPrimitivePos_sub_le_posTrunc_mul_sub {m : ℝ} (hm : 0 < m) (a b k : ℝ) :
    porosityPrimitivePos m b k - porosityPrimitivePos m a k ≤
      posTrunc (porosityPhi m b) (porosityPhi m k) * (b - a) := by
  linarith [posTrunc_mul_sub_le_porosityPrimitivePos_sub hm b a k]

/-- Lower convexity subgradient inequality for `porosityPrimitiveNeg m · k` (`0 < m`). -/
lemma negTrunc_mul_sub_le_porosityPrimitiveNeg_sub {m : ℝ} (hm : 0 < m) (a b k : ℝ) :
    negTrunc (porosityPhi m a) (porosityPhi m k) * (a - b) ≤
      porosityPrimitiveNeg m b k - porosityPrimitiveNeg m a k := by
  have h := posTrunc_mul_sub_le_porosityPrimitivePos_sub hm (-a) (-b) (-k)
  rw [← porosityPrimitiveNeg_eq_porosityPrimitivePos_neg,
    ← porosityPrimitiveNeg_eq_porosityPrimitivePos_neg, porosityPhi_neg, porosityPhi_neg,
    posTrunc_neg] at h; linarith

lemma porosityPrimitiveNeg_sub_le_negTrunc_mul_sub {m : ℝ} (hm : 0 < m) (a b k : ℝ) :
    porosityPrimitiveNeg m b k - porosityPrimitiveNeg m a k ≤
      negTrunc (porosityPhi m b) (porosityPhi m k) * (a - b) := by
  linarith [negTrunc_mul_sub_le_porosityPrimitiveNeg_sub hm b a k]

lemma convexOn_porosityPrimitivePos {m : ℝ} (hm : 0 < m) (k : ℝ) :
    ConvexOn ℝ univ (fun x ↦ porosityPrimitivePos m x k) := by
  refine ⟨convex_univ, fun x _ y _ t₁ t₂ ht₁ ht₂ hsum ↦ ?_⟩
  let z := t₁ * x + t₂ * y
  have hx := mul_le_mul_of_nonneg_left (posTrunc_mul_sub_le_porosityPrimitivePos_sub hm z x k) ht₁
  have hy := mul_le_mul_of_nonneg_left (posTrunc_mul_sub_le_porosityPrimitivePos_sub hm z y k) ht₂
  have hlin : t₁ * (x - z) + t₂ * (y - z) = 0 := by dsimp [z]; linear_combination -z * hsum
  simp only [smul_eq_mul]
  linear_combination hx + hy - posTrunc (porosityPhi m z) (porosityPhi m k) * hlin -
    porosityPrimitivePos m z k * hsum
lemma convexOn_porosityPrimitiveNeg {m : ℝ} (hm : 0 < m) (k : ℝ) :
    ConvexOn ℝ univ (fun x ↦ porosityPrimitiveNeg m x k) := by
  refine ⟨convex_univ, fun x _ y _ t₁ t₂ ht₁ ht₂ hsum ↦ ?_⟩
  have h := (convexOn_porosityPrimitivePos hm (-k)).2 (mem_univ (-x)) (mem_univ (-y)) ht₁ ht₂ hsum
  simp only [smul_eq_mul, ← porosityPrimitiveNeg_eq_porosityPrimitivePos_neg] at h ⊢
  rwa [porosityPrimitiveNeg_eq_porosityPrimitivePos_neg,
    show -(t₁ * x + t₂ * y) = t₁ * (-x) + t₂ * (-y) by ring]

/-- Level-comparison lower bound for `porosityPrimitivePos` (`k ≤ k'`, `0 < m`). -/
lemma porosityPhi_sub_mul_posTrunc_le_porosityPrimitivePos {m k k' : ℝ} (hm : 0 < m)
    (hk : k ≤ k') (u : ℝ) :
    (porosityPhi m k' - porosityPhi m k) * posTrunc u k' ≤ porosityPrimitivePos m u k := by
  rcases le_or_gt u k' with hu | hu
  · rw [posTrunc_eq_zero_of_le hu, mul_zero]; exact porosityPrimitivePos_nonneg hm u k
  · have hsub := posTrunc_mul_sub_le_porosityPrimitivePos_sub hm k' u k
    rw [posTrunc_of_le ((monotone_porosityPhi hm) hk), ← posTrunc_of_le hu.le] at hsub
    linarith [porosityPrimitivePos_nonneg hm k' k]

/-- Level-comparison lower bound for `porosityPrimitiveNeg` (`k' ≤ k`, `0 < m`). -/
lemma porosityPhi_sub_mul_negTrunc_le_porosityPrimitiveNeg {m k' k : ℝ} (hm : 0 < m)
    (hk : k' ≤ k) (u : ℝ) :
    (porosityPhi m k - porosityPhi m k') * negTrunc u k' ≤ porosityPrimitiveNeg m u k := by
  have h := porosityPhi_sub_mul_posTrunc_le_porosityPrimitivePos hm (neg_le_neg hk) (-u)
  rw [← porosityPrimitiveNeg_eq_porosityPrimitivePos_neg, porosityPhi_neg, porosityPhi_neg,
    posTrunc_neg] at h; linarith

lemma porosityPrimitivePos_pos_iff {m P Q : ℝ} (hm : 0 < m) :
    0 < porosityPrimitivePos m P Q ↔ Q < P := by
  refine ⟨fun h ↦ ?_, fun hQP ↦ ?_⟩
  · by_contra hle; push Not at hle; linarith [porosityPrimitivePos_eq_zero_of_le hm hle]
  · have hpos : 0 < (porosityPhi m ((P + Q) / 2) - porosityPhi m Q) * posTrunc P ((P + Q) / 2) :=
      mul_pos (sub_pos.mpr (strictMono_porosityPhi hm (by linarith)))
        (posTrunc_pos_iff.mpr (by linarith))
    exact hpos.trans_le (porosityPhi_sub_mul_posTrunc_le_porosityPrimitivePos hm (by linarith) P)
lemma porosityPrimitiveNeg_pos_iff {m P Q : ℝ} (hm : 0 < m) :
    0 < porosityPrimitiveNeg m P Q ↔ P < Q := by
  rw [porosityPrimitiveNeg_eq_porosityPrimitivePos_neg, porosityPrimitivePos_pos_iff hm,
    neg_lt_neg_iff]
lemma porosityPrimitivePos_eq_zero_iff {m P Q : ℝ} (hm : 0 < m) :
    porosityPrimitivePos m P Q = 0 ↔ P ≤ Q :=
  ⟨fun h ↦ not_lt.mp fun hlt ↦ ((porosityPrimitivePos_pos_iff hm).mpr hlt).ne' h,
    porosityPrimitivePos_eq_zero_of_le hm⟩
lemma porosityPrimitiveNeg_eq_zero_iff {m P Q : ℝ} (hm : 0 < m) :
    porosityPrimitiveNeg m P Q = 0 ↔ Q ≤ P := by
  rw [porosityPrimitiveNeg_eq_porosityPrimitivePos_neg, porosityPrimitivePos_eq_zero_iff hm,
    neg_le_neg_iff]

/-- Upper polynomial bound for `porosityPrimitivePos` (`0 < m`). -/
lemma porosityPrimitivePos_le_porosityEquivConst_mul {m : ℝ} (hm : 0 < m) (P Q : ℝ) :
    porosityPrimitivePos m P Q ≤
      porosityEquivConst m * (|P| + |Q|) ^ (m - 1) * posTrunc P Q ^ 2 := by
  rcases le_or_gt P Q with hPQ | hQP
  · simp [porosityPrimitivePos_eq_zero_of_le hm hPQ, posTrunc_eq_zero_of_le hPQ]
  · have hsub := porosityPrimitivePos_sub_le_posTrunc_mul_sub hm Q P Q
    rw [porosityPrimitivePos_self, sub_zero,
      posTrunc_of_le ((monotone_porosityPhi hm) hQP.le)] at hsub
    rw [posTrunc_of_le hQP.le]
    exact hsub.trans (porosityPhi_sub_mul_sub_le_porosityEquivConst hm P Q)

/-- Upper polynomial bound for `porosityPrimitiveNeg` (`0 < m`). -/
lemma porosityPrimitiveNeg_le_porosityEquivConst_mul {m : ℝ} (hm : 0 < m) (P Q : ℝ) :
    porosityPrimitiveNeg m P Q ≤
      porosityEquivConst m * (|P| + |Q|) ^ (m - 1) * negTrunc P Q ^ 2 := by
  rw [porosityPrimitiveNeg_eq_porosityPrimitivePos_neg, negTrunc_eq_posTrunc_neg]
  simpa only [abs_neg] using porosityPrimitivePos_le_porosityEquivConst_mul hm (-P) (-Q)

/-- Lower polynomial bound for `porosityPrimitivePos` (`0 < m`). -/
lemma porosityEquivConst_sq_inv_mul_posTrunc_sq_le {m : ℝ} (hm : 0 < m) (P Q : ℝ) :
    (4 * porosityEquivConst m ^ 2)⁻¹ * (|P| + |Q|) ^ (m - 1) * posTrunc P Q ^ 2 ≤
      porosityPrimitivePos m P Q := by
  rcases le_or_gt P Q with hPQ | hQP
  · simpa [posTrunc_eq_zero_of_le hPQ] using porosityPrimitivePos_nonneg hm P Q
  let M := (P + Q) / 2
  have hQM : Q ≤ M := by dsimp [M]; linarith
  have hlevel := porosityPhi_sub_mul_posTrunc_le_porosityPrimitivePos hm hQM P
  have hsub := porosityEquivConst_inv_mul_le_porosityPhi_sub hm hQM
  rw [posTrunc_of_le (by dsimp [M]; linarith : M ≤ P)] at hlevel
  have hmid : (4 * porosityEquivConst m)⁻¹ * (|M| + |Q|) ^ (m - 1) * (P - Q) ^ 2 ≤
      porosityPrimitivePos m P Q := by
    have hmul := mul_le_mul_of_nonneg_right hsub (show (0 : ℝ) ≤ (P - Q) / 2 by linarith)
    nlinarith [show (4 * porosityEquivConst m)⁻¹ * (|M| + |Q|) ^ (m - 1) * (P - Q) ^ 2 =
        (porosityEquivConst m)⁻¹ * (|M| + |Q|) ^ (m - 1) * (M - Q) * ((P - Q) / 2) by
        dsimp [M]; ring,
      show (porosityPhi m M - porosityPhi m Q) * ((P - Q) / 2) =
        (porosityPhi m M - porosityPhi m Q) * (P - M) by dsimp [M]; ring]
  have hPQ_abs : 0 < |P| + |Q| := by linarith [sub_pos.mpr hQP, le_abs_self P, neg_le_abs Q]
  have hMQ_abs : 0 < |M| + |Q| := by
    have : 0 < M - Q := by dsimp [M]; linarith
    linarith [le_abs_self M, neg_le_abs Q]
  have h_half : (|P| + |Q|) / 2 ≤ |M| + |Q| := by
    have hP : |P| ≤ 2 * |M| + |Q| := by
      rw [show P = 2 * M - Q by dsimp [M]; ring]
      exact (abs_sub _ _).trans_eq (by rw [abs_mul, abs_of_pos two_pos])
    linarith
  have h_double : |M| + |Q| ≤ 2 * (|P| + |Q|) := by
    have hM : |M| ≤ (|P| + |Q|) / 2 := by
      rw [show |M| = |P + Q| / 2 by dsimp [M]; rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]]
      exact div_le_div_of_nonneg_right (abs_add_le P Q) zero_le_two
    linarith [abs_nonneg P, abs_nonneg Q]
  have hpow : (porosityEquivConst m)⁻¹ * (|P| + |Q|) ^ (m - 1) ≤ (|M| + |Q|) ^ (m - 1) := by
    rcases le_or_gt 1 m with hm1 | hm1
    · have hr := Real.rpow_le_rpow (by positivity) h_half (sub_nonneg.mpr hm1)
      rw [Real.div_rpow hPQ_abs.le zero_le_two] at hr
      have h2pow : 2 ^ (m - 1) ≤ porosityEquivConst m :=
        (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)).trans
          ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
      exact (mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) h2pow)
        (Real.rpow_nonneg hPQ_abs.le _)).trans (by simpa only [div_eq_inv_mul] using hr)
    · have hr := Real.rpow_le_rpow_of_nonpos hMQ_abs h_double (sub_nonpos.mpr hm1.le)
      rw [Real.mul_rpow zero_le_two hPQ_abs.le] at hr
      have hinv : (porosityEquivConst m)⁻¹ ≤ (2 : ℝ)⁻¹ :=
        inv_anti₀ zero_lt_two ((by norm_num : (2 : ℝ) ≤ 8).trans (le_max_left _ _))
      rw [← Real.rpow_neg_one (2 : ℝ)] at hinv
      exact (mul_le_mul_of_nonneg_right
        (hinv.trans (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)))
        (Real.rpow_nonneg hPQ_abs.le _)).trans hr
  have hcpos := porosityEquivConst_pos m
  have hfinal := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hpow (show (0 : ℝ) ≤ (4 * porosityEquivConst m)⁻¹ by positivity))
    (sq_nonneg (P - Q))
  rw [posTrunc_of_le hQP.le]
  calc (4 * porosityEquivConst m ^ 2)⁻¹ * (|P| + |Q|) ^ (m - 1) * (P - Q) ^ 2
      = (4 * porosityEquivConst m)⁻¹ * ((porosityEquivConst m)⁻¹ * (|P| + |Q|) ^ (m - 1)) *
          (P - Q) ^ 2 := by rw [sq, ← mul_assoc, mul_inv]; ring
    _ ≤ (4 * porosityEquivConst m)⁻¹ * (|M| + |Q|) ^ (m - 1) * (P - Q) ^ 2 := hfinal
    _ ≤ porosityPrimitivePos m P Q := hmid

/-- Lower polynomial bound for `porosityPrimitiveNeg` (`0 < m`). -/
lemma porosityEquivConst_sq_inv_mul_negTrunc_sq_le {m : ℝ} (hm : 0 < m) (P Q : ℝ) :
    (4 * porosityEquivConst m ^ 2)⁻¹ * (|P| + |Q|) ^ (m - 1) * negTrunc P Q ^ 2 ≤
      porosityPrimitiveNeg m P Q := by
  rw [porosityPrimitiveNeg_eq_porosityPrimitivePos_neg, negTrunc_eq_posTrunc_neg]
  simpa only [abs_neg] using porosityEquivConst_sq_inv_mul_posTrunc_sq_le hm (-P) (-Q)

/-- Two-sided polynomial equivalence bounds for `porosityPrimitivePos` and
`porosityPrimitiveNeg` (`0 < m`). -/
theorem exists_porosityPrimitive_equiv {m : ℝ} (hm : 0 < m) :
    ∃ C ≥ 1, ∀ P Q : ℝ,
      (C⁻¹ * (|P| + |Q|) ^ (m - 1) * posTrunc P Q ^ 2 ≤ porosityPrimitivePos m P Q ∧
        porosityPrimitivePos m P Q ≤ C * (|P| + |Q|) ^ (m - 1) * posTrunc P Q ^ 2) ∧
      (C⁻¹ * (|P| + |Q|) ^ (m - 1) * negTrunc P Q ^ 2 ≤ porosityPrimitiveNeg m P Q ∧
        porosityPrimitiveNeg m P Q ≤ C * (|P| + |Q|) ^ (m - 1) * negTrunc P Q ^ 2) := by
  have hc1 := one_le_porosityEquivConst m
  have hcle : porosityEquivConst m ≤ 4 * porosityEquivConst m ^ 2 := by nlinarith
  have hup (P Q x : ℝ) :
      porosityEquivConst m * (|P| + |Q|) ^ (m - 1) * x ^ 2 ≤
        (4 * porosityEquivConst m ^ 2) * (|P| + |Q|) ^ (m - 1) * x ^ 2 :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcle (Real.rpow_nonneg (by positivity) _)) (sq_nonneg x)
  exact ⟨4 * porosityEquivConst m ^ 2, by nlinarith, fun P Q ↦
    ⟨⟨porosityEquivConst_sq_inv_mul_posTrunc_sq_le hm P Q,
        (porosityPrimitivePos_le_porosityEquivConst_mul hm P Q).trans (hup P Q _)⟩,
      ⟨porosityEquivConst_sq_inv_mul_negTrunc_sq_le hm P Q,
        (porosityPrimitiveNeg_le_porosityEquivConst_mul hm P Q).trans (hup P Q _)⟩⟩⟩

private lemma integral_posTrunc_rpow {m P Q : ℝ} (hm0 : 0 < m) (hQP : Q ≤ P) :
    ∫ R in Q..P, (posTrunc R Q) ^ m = (posTrunc P Q) ^ (m + 1) / (m + 1) := by
  have hcongr : ∫ R in Q..P, (posTrunc R Q) ^ m = ∫ R in Q..P, (R - Q) ^ m :=
    intervalIntegral.integral_congr fun R hR ↦ by
      rw [uIcc_of_le hQP] at hR; rw [posTrunc_of_le hR.1]
  rw [hcongr, intervalIntegral.integral_comp_sub_right (fun x : ℝ ↦ x ^ m) Q, sub_self,
    integral_rpow (Or.inl (by linarith : -1 < m)), Real.zero_rpow (by linarith : m + 1 ≠ 0),
    sub_zero, posTrunc_of_le hQP]

private lemma integrable_posTrunc_rpow {m : ℝ} (hm0 : 0 < m) (P Q : ℝ) :
    IntervalIntegrable (fun R ↦ (posTrunc R Q) ^ m) volume Q P :=
  ((continuous_posTrunc.comp (continuous_id.prodMk continuous_const)).rpow_const
    (fun _ ↦ Or.inr hm0.le)).intervalIntegrable Q P

/-- Global `(m + 1)`-power upper bound for `porosityPrimitivePos` when `0 < m ≤ 1`. -/
lemma porosityPrimitivePos_le_two_rpow_div {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) (P Q : ℝ) :
    porosityPrimitivePos m P Q ≤ 2 ^ (1 - m) / (m + 1) * (posTrunc P Q) ^ (m + 1) := by
  rcases le_or_gt P Q with hPQ | hQP
  · simp [porosityPrimitivePos_eq_zero_of_le hm0 hPQ, posTrunc_eq_zero_of_le hPQ,
      Real.zero_rpow (by linarith : m + 1 ≠ 0)]
  · calc porosityPrimitivePos m P Q
        ≤ ∫ R in Q..P, 2 ^ (1 - m) * (posTrunc R Q) ^ m := intervalIntegral.integral_mono_on hQP.le
            ((continuous_posTrunc_porosityPhi hm0 Q).intervalIntegrable Q P)
            ((integrable_posTrunc_rpow hm0 P Q).const_mul _)
            (fun R _ ↦ posTrunc_porosityPhi_le_two_rpow_mul hm0 hm1 R Q)
      _ = 2 ^ (1 - m) / (m + 1) * (posTrunc P Q) ^ (m + 1) := by
          rw [intervalIntegral.integral_const_mul, integral_posTrunc_rpow hm0 hQP.le]; ring
lemma porosityPrimitiveNeg_le_two_rpow_div {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) (P Q : ℝ) :
    porosityPrimitiveNeg m P Q ≤ 2 ^ (1 - m) / (m + 1) * (negTrunc P Q) ^ (m + 1) := by
  rw [porosityPrimitiveNeg_eq_porosityPrimitivePos_neg, negTrunc_eq_posTrunc_neg]
  exact porosityPrimitivePos_le_two_rpow_div hm0 hm1 (-P) (-Q)

/-- Sharp `(m + 1)`-power upper bound for `porosityPrimitivePos` when `0 < m ≤ 1` and `0 ≤ Q`. -/
lemma porosityPrimitivePos_le_rpow_div_of_nonneg {m P Q : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1)
    (hQ : 0 ≤ Q) : porosityPrimitivePos m P Q ≤ (posTrunc P Q) ^ (m + 1) / (m + 1) := by
  rcases le_or_gt P Q with hPQ | hQP
  · simp [porosityPrimitivePos_eq_zero_of_le hm0 hPQ, posTrunc_eq_zero_of_le hPQ,
      Real.zero_rpow (by linarith : m + 1 ≠ 0)]
  · exact (intervalIntegral.integral_mono_on hQP.le
      ((continuous_posTrunc_porosityPhi hm0 Q).intervalIntegrable Q P)
      (integrable_posTrunc_rpow hm0 P Q)
      (fun R _ ↦ posTrunc_porosityPhi_le_rpow_of_nonneg hm0 hm1 hQ)).trans_eq
      (integral_posTrunc_rpow hm0 hQP.le)
lemma porosityPrimitiveNeg_le_rpow_div_of_nonpos {m P Q : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1)
    (hQ : Q ≤ 0) : porosityPrimitiveNeg m P Q ≤ (negTrunc P Q) ^ (m + 1) / (m + 1) := by
  rw [porosityPrimitiveNeg_eq_porosityPrimitivePos_neg, negTrunc_eq_posTrunc_neg]
  exact porosityPrimitivePos_le_rpow_div_of_nonneg hm0 hm1 (neg_nonneg.mpr hQ)

/-! ### 5. Cozzi Algebraic Kernel Inequalities, Tail Bounds, and Truncated Coercivity -/

/-- Nonnegativity of the truncated power difference product for `posTrunc` across all `m > 0`. -/
lemma posTrunc_porosityPhi_sub_mul_posTrunc_sub_nonneg {m : ℝ} (hm : 0 < m) (a b k : ℝ) :
    0 ≤ (posTrunc (porosityPhi m a) (porosityPhi m k) -
          posTrunc (porosityPhi m b) (porosityPhi m k)) * (posTrunc a k - posTrunc b k) := by
  rw [posTrunc_porosityPhi_sub_eq hm, posTrunc_sub_posTrunc]
  rcases le_total (max b k) (max a k) with h | h
  · exact mul_nonneg (sub_nonneg.mpr ((monotone_porosityPhi hm) h)) (sub_nonneg.mpr h)
  · exact mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr ((monotone_porosityPhi hm) h)) (sub_nonpos.mpr h)

/-- Nonnegativity of the truncated power difference product for `negTrunc` across all `m > 0`. -/
lemma negTrunc_porosityPhi_sub_mul_negTrunc_sub_nonneg {m : ℝ} (hm : 0 < m) (a b k : ℝ) :
    0 ≤ (negTrunc (porosityPhi m a) (porosityPhi m k) -
          negTrunc (porosityPhi m b) (porosityPhi m k)) * (negTrunc a k - negTrunc b k) := by
  simpa only [porosityPhi_neg, posTrunc_neg] using
    posTrunc_porosityPhi_sub_mul_posTrunc_sub_nonneg hm (-a) (-b) (-k)

private lemma cozzi_monotone_posTrunc {f : ℝ → ℝ} (hf : Monotone f) {W a b k : ℝ} (hW : 0 ≤ W)
    (hslope : k ≤ a → k ≤ b → |f a - f b| ≤ W * |a - b|) (ξa ξb : ℝ) :
    1 / 2 * min (ξa ^ 2) (ξb ^ 2) * (posTrunc (f a) (f k) - posTrunc (f b) (f k)) *
        (posTrunc a k - posTrunc b k) + ξa ^ 2 * posTrunc a k * negTrunc (f b) (f k) +
      ξb ^ 2 * posTrunc b k * negTrunc (f a) (f k) -
      2 * W * max (posTrunc a k ^ 2) (posTrunc b k ^ 2) * (ξa - ξb) ^ 2 ≤
      (f a - f b) * (ξa ^ 2 * posTrunc a k - ξb ^ 2 * posTrunc b k) := by
  wlog hba : b ≤ a generalizing a b ξa ξb
  · have h := this (a := b) (b := a)
      (fun hb ha ↦ by simpa only [abs_sub_comm] using hslope ha hb) ξb ξa (le_of_not_ge hba)
    rw [min_comm (ξb ^ 2), max_comm (posTrunc b k ^ 2)] at h
    linarith [show (ξb - ξa) ^ 2 = (ξa - ξb) ^ 2 by ring]
  rcases lt_or_ge a k with hak | hka
  · have hbk : b ≤ k := hba.trans hak.le
    simp [posTrunc_eq_zero_of_le hak.le, posTrunc_eq_zero_of_le hbk,
      posTrunc_eq_zero_of_le (hf hak.le), posTrunc_eq_zero_of_le (hf hbk)]
  rcases lt_or_ge b k with hbk | hkb
  · rw [posTrunc_eq_zero_of_le hbk.le, posTrunc_eq_zero_of_le (hf hbk.le)]
    simp only [sub_zero, mul_zero, zero_mul, add_zero]
    have herr : 0 ≤ 2 * W * max (posTrunc a k ^ 2) (0 ^ 2) * (ξa - ξb) ^ 2 :=
      mul_nonneg (mul_nonneg (by linarith) (le_max_of_le_left (sq_nonneg _))) (sq_nonneg _)
    have hmin : 1 / 2 * min (ξa ^ 2) (ξb ^ 2) ≤ ξa ^ 2 := by
      linarith [min_le_left (ξa ^ 2) (ξb ^ 2), sq_nonneg ξa]
    have h1 := mul_le_mul_of_nonneg_right hmin
      (mul_nonneg (posTrunc_nonneg (f a) (f k)) (posTrunc_nonneg a k))
    have hsplit : f a - f b = posTrunc (f a) (f k) + negTrunc (f b) (f k) := by
      rw [posTrunc_of_le (hf hka), negTrunc_of_le (hf hbk.le)]; ring
    have hrhs : (posTrunc (f a) (f k) + negTrunc (f b) (f k)) * (ξa ^ 2 * posTrunc a k) =
        ξa ^ 2 * (posTrunc (f a) (f k) * posTrunc a k) +
          ξa ^ 2 * posTrunc a k * negTrunc (f b) (f k) := by ring
    rw [hsplit, hrhs, mul_assoc (1 / 2 * min (ξa ^ 2) (ξb ^ 2))]
    exact (sub_le_self _ herr).trans (add_le_add h1 le_rfl)
  · rw [negTrunc_eq_zero_of_le (hf hka), negTrunc_eq_zero_of_le (hf hkb),
      posTrunc_of_le (hf hka), posTrunc_of_le (hf hkb), posTrunc_of_le hka, posTrunc_of_le hkb]
    simp only [sub_sub_sub_cancel_right, mul_zero, add_zero]
    have herr : 0 ≤ 2 * W * max ((a - k) ^ 2) ((b - k) ^ 2) * (ξa - ξb) ^ 2 :=
      mul_nonneg (mul_nonneg (by linarith) (le_max_of_le_left (sq_nonneg _))) (sq_nonneg _)
    have hdf : 0 ≤ f a - f b := sub_nonneg.mpr (hf hba)
    let α := |ξa|; let β := |ξb|
    have hα : α ^ 2 = ξa ^ 2 := sq_abs ξa; have hβ : β ^ 2 = ξb ^ 2 := sq_abs ξb
    rcases le_or_gt β α with hle | hlt_ξ
    · have hsq_le : ξb ^ 2 ≤ ξa ^ 2 := by
        rw [← hα, ← hβ]; exact pow_le_pow_left₀ (abs_nonneg _) hle 2
      rw [min_eq_right hsq_le]
      have hstep : ξb ^ 2 * (a - b) ≤ ξa ^ 2 * (a - k) - ξb ^ 2 * (b - k) := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hstep hdf,
        mul_nonneg hdf (mul_nonneg (sq_nonneg ξb) (sub_nonneg.mpr hba))]
    · rcases hba.eq_or_lt with rfl | hlt_ab
      · simp only [sub_self, mul_zero, zero_mul, zero_sub]; linarith
      have hd_pos : 0 < a - b := sub_pos.mpr hlt_ab
      have hαβ : (β - α) ^ 2 ≤ (ξa - ξb) ^ 2 := by
        simpa only [sq_abs, show ξb - ξa = -(ξa - ξb) by ring, neg_sq] using
          pow_le_pow_left₀ (abs_nonneg _) (abs_abs_sub_abs_le_abs_sub ξb ξa) 2
      have hpoly : 1 / 2 * ξb ^ 2 * (a - b) ^ 2 - 2 * (a - k) ^ 2 * (β - α) ^ 2 ≤
          (a - b) * (ξa ^ 2 * (a - k) - ξb ^ 2 * (b - k)) := by
        rw [← hα, ← hβ]
        nlinarith [sq_nonneg (β * (a - b) - 2 * (a - k) * (β - α)),
          mul_nonneg hd_pos.le (mul_nonneg (sub_nonneg.mpr hka) (sq_nonneg (β - α)))]
      have hmul := mul_le_mul_of_nonneg_left hpoly hdf
      have hsl_ord : f a - f b ≤ W * (a - b) := by
        simpa only [abs_of_nonneg hdf, abs_of_nonneg hd_pos.le] using hslope hka hkb
      have hsl : (f a - f b) * (2 * (a - k) ^ 2 * (β - α) ^ 2) ≤
          (a - b) * (2 * W * max ((a - k) ^ 2) ((b - k) ^ 2) * (ξa - ξb) ^ 2) :=
        calc (f a - f b) * (2 * (a - k) ^ 2 * (β - α) ^ 2)
            ≤ (W * (a - b)) * (2 * (a - k) ^ 2 * (β - α) ^ 2) :=
              mul_le_mul_of_nonneg_right hsl_ord (by positivity)
          _ = (a - b) * (2 * W * (a - k) ^ 2 * (β - α) ^ 2) := by ring
          _ ≤ (a - b) * (2 * W * max ((a - k) ^ 2) ((b - k) ^ 2) * (ξa - ξb) ^ 2) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)) hαβ
                  (sq_nonneg _) (mul_nonneg (by linarith) (le_max_of_le_left (sq_nonneg _))))
                hd_pos.le
      have hmin_mul : 1 / 2 * min (ξa ^ 2) (ξb ^ 2) * (f a - f b) * (a - b) ^ 2 ≤
          (f a - f b) * (1 / 2 * ξb ^ 2 * (a - b) ^ 2) := by
        nlinarith [mul_le_mul_of_nonneg_right (min_le_right (ξa ^ 2) (ξb ^ 2))
          (mul_nonneg hdf (sq_nonneg (a - b)))]
      exact le_of_mul_le_mul_left (by linear_combination hmul + hsl + hmin_mul) hd_pos

/-- Quadratic Cozzi commutator inequality for positive truncations of `porosityPhi m`. -/
lemma cozzi_quadratic_porosityPhi_posTrunc (m a b k ξa ξb : ℝ) :
    1 / 2 * min (ξa ^ 2) (ξb ^ 2) * (posTrunc (porosityPhi m a) (porosityPhi m k) -
        posTrunc (porosityPhi m b) (porosityPhi m k)) ^ 2 +
      ξa ^ 2 * posTrunc (porosityPhi m a) (porosityPhi m k) *
        negTrunc (porosityPhi m b) (porosityPhi m k) +
      ξb ^ 2 * posTrunc (porosityPhi m b) (porosityPhi m k) *
        negTrunc (porosityPhi m a) (porosityPhi m k) -
      2 * max (posTrunc (porosityPhi m a) (porosityPhi m k) ^ 2)
        (posTrunc (porosityPhi m b) (porosityPhi m k) ^ 2) * (ξa - ξb) ^ 2 ≤
      (porosityPhi m a - porosityPhi m b) * (ξa ^ 2 * posTrunc (porosityPhi m a) (porosityPhi m k) -
        ξb ^ 2 * posTrunc (porosityPhi m b) (porosityPhi m k)) := by
  simpa only [id_eq, sq, mul_assoc, one_mul] using
    cozzi_monotone_posTrunc (f := id) monotone_id zero_le_one (a := porosityPhi m a)
      (b := porosityPhi m b) (k := porosityPhi m k) (fun _ _ ↦ by simp) ξa ξb

/-- Quadratic Cozzi commutator inequality for negative truncations of `porosityPhi m`. -/
lemma cozzi_quadratic_porosityPhi_negTrunc (m a b k ξa ξb : ℝ) :
    1 / 2 * min (ξa ^ 2) (ξb ^ 2) * (negTrunc (porosityPhi m a) (porosityPhi m k) -
        negTrunc (porosityPhi m b) (porosityPhi m k)) ^ 2 +
      ξa ^ 2 * negTrunc (porosityPhi m a) (porosityPhi m k) *
        posTrunc (porosityPhi m b) (porosityPhi m k) +
      ξb ^ 2 * negTrunc (porosityPhi m b) (porosityPhi m k) *
        posTrunc (porosityPhi m a) (porosityPhi m k) -
      2 * max (negTrunc (porosityPhi m a) (porosityPhi m k) ^ 2)
        (negTrunc (porosityPhi m b) (porosityPhi m k) ^ 2) * (ξa - ξb) ^ 2 ≤
      (porosityPhi m b - porosityPhi m a) * (ξa ^ 2 * negTrunc (porosityPhi m a) (porosityPhi m k) -
        ξb ^ 2 * negTrunc (porosityPhi m b) (porosityPhi m k)) := by
  simpa only [porosityPhi_neg, posTrunc_neg, negTrunc_neg,
    show -porosityPhi m a - -porosityPhi m b = porosityPhi m b - porosityPhi m a by ring] using
    cozzi_quadratic_porosityPhi_posTrunc m (-a) (-b) (-k) ξa ξb

/-- Nonlinear Cozzi commutator inequality for `posTrunc` when `1 ≤ m` across all `k : ℝ`. -/
lemma cozzi_nonlinear_posTrunc_of_one_le {m : ℝ} (hm : 1 ≤ m) (a b k ξa ξb : ℝ) :
    1 / 2 * min (ξa ^ 2) (ξb ^ 2) * (posTrunc (porosityPhi m a) (porosityPhi m k) -
        posTrunc (porosityPhi m b) (porosityPhi m k)) * (posTrunc a k - posTrunc b k) +
      ξa ^ 2 * posTrunc a k * negTrunc (porosityPhi m b) (porosityPhi m k) +
      ξb ^ 2 * posTrunc b k * negTrunc (porosityPhi m a) (porosityPhi m k) -
      2 * m * max (|a| ^ (m - 1)) (|b| ^ (m - 1)) *
        max (posTrunc a k ^ 2) (posTrunc b k ^ 2) * (ξa - ξb) ^ 2 ≤
      (porosityPhi m a - porosityPhi m b) * (ξa ^ 2 * posTrunc a k - ξb ^ 2 * posTrunc b k) := by
  have hW : 0 ≤ m * max (|a| ^ (m - 1)) (|b| ^ (m - 1)) :=
    mul_nonneg (by linarith) (le_max_of_le_left (Real.rpow_nonneg (abs_nonneg a) _))
  have h := cozzi_monotone_posTrunc (monotone_porosityPhi (by linarith)) hW
    (a := a) (b := b) (k := k) (fun _ _ ↦ abs_porosityPhi_sub_le_of_one_le hm a b) ξa ξb
  linarith

/-- Nonlinear Cozzi commutator inequality for `negTrunc` when `1 ≤ m` across all `k : ℝ`. -/
lemma cozzi_nonlinear_negTrunc_of_one_le {m : ℝ} (hm : 1 ≤ m) (a b k ξa ξb : ℝ) :
    1 / 2 * min (ξa ^ 2) (ξb ^ 2) * (negTrunc (porosityPhi m a) (porosityPhi m k) -
        negTrunc (porosityPhi m b) (porosityPhi m k)) * (negTrunc a k - negTrunc b k) +
      ξa ^ 2 * negTrunc a k * posTrunc (porosityPhi m b) (porosityPhi m k) +
      ξb ^ 2 * negTrunc b k * posTrunc (porosityPhi m a) (porosityPhi m k) -
      2 * m * max (|a| ^ (m - 1)) (|b| ^ (m - 1)) *
        max (negTrunc a k ^ 2) (negTrunc b k ^ 2) * (ξa - ξb) ^ 2 ≤
      (porosityPhi m b - porosityPhi m a) * (ξa ^ 2 * negTrunc a k - ξb ^ 2 * negTrunc b k) := by
  simpa only [abs_neg, porosityPhi_neg, posTrunc_neg, negTrunc_neg,
    show -porosityPhi m a - -porosityPhi m b = porosityPhi m b - porosityPhi m a by ring] using
    cozzi_nonlinear_posTrunc_of_one_le hm (-a) (-b) (-k) ξa ξb

/-- Nonlinear Cozzi commutator inequality for `posTrunc` when `0 < m ≤ 1` and `0 < k`. -/
lemma cozzi_nonlinear_posTrunc_of_le_one {m k : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) (hk : 0 < k)
    (a b ξa ξb : ℝ) :
    m / 2 * min (ξa ^ 2) (ξb ^ 2) * min (|a| ^ (m - 1)) (|b| ^ (m - 1)) *
        (posTrunc a k - posTrunc b k) ^ 2 +
      ξa ^ 2 * posTrunc a k * negTrunc (porosityPhi m b) (porosityPhi m k) +
      ξb ^ 2 * posTrunc b k * negTrunc (porosityPhi m a) (porosityPhi m k) -
      2 * m * max (|a| ^ (m - 1)) (|b| ^ (m - 1)) *
        max (posTrunc a k ^ 2) (posTrunc b k ^ 2) * (ξa - ξb) ^ 2 ≤
      (porosityPhi m a - porosityPhi m b) * (ξa ^ 2 * posTrunc a k - ξb ^ 2 * posTrunc b k) := by
  have hW : 0 ≤ m * max (|a| ^ (m - 1)) (|b| ^ (m - 1)) :=
    mul_nonneg hm0.le (le_max_of_le_left (Real.rpow_nonneg (abs_nonneg a) _))
  have hcoz := cozzi_monotone_posTrunc (monotone_porosityPhi hm0) hW
    (a := a) (b := b) (k := k) (fun ha hb ↦ abs_porosityPhi_sub_le_of_le_pos hm0 hm1 hk ha hb) ξa ξb
  have hlb := mul_le_mul_of_nonneg_left (mul_min_rpow_sq_posTrunc_sub_le hm0 hm1 a b k)
    (show 0 ≤ 1 / 2 * min (ξa ^ 2) (ξb ^ 2) by positivity)
  linarith

/-- Nonlinear Cozzi commutator inequality for `negTrunc` when `0 < m ≤ 1` and `k < 0`. -/
lemma cozzi_nonlinear_negTrunc_of_le_one {m k : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) (hk : k < 0)
    (a b ξa ξb : ℝ) :
    m / 2 * min (ξa ^ 2) (ξb ^ 2) * min (|a| ^ (m - 1)) (|b| ^ (m - 1)) *
        (negTrunc a k - negTrunc b k) ^ 2 +
      ξa ^ 2 * negTrunc a k * posTrunc (porosityPhi m b) (porosityPhi m k) +
      ξb ^ 2 * negTrunc b k * posTrunc (porosityPhi m a) (porosityPhi m k) -
      2 * m * max (|a| ^ (m - 1)) (|b| ^ (m - 1)) *
        max (negTrunc a k ^ 2) (negTrunc b k ^ 2) * (ξa - ξb) ^ 2 ≤
      (porosityPhi m b - porosityPhi m a) * (ξa ^ 2 * negTrunc a k - ξb ^ 2 * negTrunc b k) := by
  simpa only [abs_neg, porosityPhi_neg, posTrunc_neg, negTrunc_neg,
    show -porosityPhi m a - -porosityPhi m b = porosityPhi m b - porosityPhi m a by ring] using
    cozzi_nonlinear_posTrunc_of_le_one hm0 hm1 (neg_pos.mpr hk) (-a) (-b) ξa ξb

/-- Nonlocal tail-term pointwise bound for power test functions `posTrunc (porosityPhi m ·)`. -/
lemma tail_porosityPhi_posTrunc_le (m a b k : ℝ) :
    -(porosityPhi m a - porosityPhi m b) * posTrunc (porosityPhi m a) (porosityPhi m k) ≤
      posTrunc (porosityPhi m b) (porosityPhi m k) *
        posTrunc (porosityPhi m a) (porosityPhi m k) := by
  rcases le_or_gt (porosityPhi m a) (porosityPhi m k) with h | h
  · simp [posTrunc_eq_zero_of_le h]
  · have hle : porosityPhi m b - porosityPhi m k ≤ posTrunc (porosityPhi m b) (porosityPhi m k) :=
      le_max_left _ _
    exact mul_le_mul_of_nonneg_right (by linarith) (posTrunc_nonneg _ _)

/-- Nonlocal tail-term pointwise bound for power test functions `negTrunc (porosityPhi m ·)`. -/
lemma tail_porosityPhi_negTrunc_le (m a b k : ℝ) :
    (porosityPhi m a - porosityPhi m b) * negTrunc (porosityPhi m a) (porosityPhi m k) ≤
      negTrunc (porosityPhi m b) (porosityPhi m k) *
        negTrunc (porosityPhi m a) (porosityPhi m k) := by
  simpa only [porosityPhi_neg, posTrunc_neg,
    show -(-porosityPhi m a - -porosityPhi m b) = porosityPhi m a - porosityPhi m b by ring] using
    tail_porosityPhi_posTrunc_le m (-a) (-b) (-k)

/-- Nonlocal tail-term pointwise bound for linear test functions `posTrunc · k` (`0 < m`). -/
lemma tail_linear_posTrunc_le {m : ℝ} (hm : 0 < m) (a b k : ℝ) :
    -(porosityPhi m a - porosityPhi m b) * posTrunc a k ≤
      posTrunc (porosityPhi m b) (porosityPhi m k) * posTrunc a k := by
  rcases le_or_gt a k with h | h
  · simp [posTrunc_eq_zero_of_le h]
  · have hle : porosityPhi m b - porosityPhi m k ≤ posTrunc (porosityPhi m b) (porosityPhi m k) :=
      le_max_left _ _
    exact mul_le_mul_of_nonneg_right (by linarith [strictMono_porosityPhi hm h])
      (posTrunc_nonneg a k)

/-- Nonlocal tail-term pointwise bound for linear test functions `negTrunc · k` (`0 < m`). -/
lemma tail_linear_negTrunc_le {m : ℝ} (hm : 0 < m) (a b k : ℝ) :
    (porosityPhi m a - porosityPhi m b) * negTrunc a k ≤
      negTrunc (porosityPhi m b) (porosityPhi m k) * negTrunc a k := by
  simpa only [porosityPhi_neg, posTrunc_neg,
    show -(-porosityPhi m a - -porosityPhi m b) = porosityPhi m a - porosityPhi m b by ring] using
    tail_linear_posTrunc_le hm (-a) (-b) (-k)

private lemma max_clamp_prod_le {F G : ℝ → ℝ} (hF : Monotone F) (hG : Monotone G) (a b c : ℝ) :
    (F (max a c) - F (max b c)) * (G (max a c) - G (max b c)) ≤ (F a - F b) * (G a - G b) := by
  wlog hab : a ≤ b generalizing a b
  · have h := this b a (le_of_not_ge hab); linarith
  rcases le_or_gt b c with hbc | hcb
  · rw [max_eq_right (hab.trans hbc), max_eq_right hbc, sub_self, zero_mul]
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hF hab)) (sub_nonpos.mpr (hG hab))
  rcases le_or_gt a c with hac | hca
  · rw [max_eq_right hac, max_eq_left hcb.le]
    have hFc : 0 ≤ F b - F c := sub_nonneg.mpr (hF hcb.le)
    have hFa : F b - F c ≤ F b - F a := sub_le_sub_left (hF hac) _
    linarith [mul_le_mul hFa (sub_le_sub_left (hG hac) _) (sub_nonneg.mpr (hG hcb.le))
      (hFc.trans hFa)]
  · rw [max_eq_left hca.le, max_eq_left hcb.le]

private lemma rpow_lower_on_Ici {m L x y : ℝ} (hm : 1 ≤ m) (hL : 0 ≤ L)
    (hx : L ≤ x) (hy : L ≤ y) :
    L ^ (m - 1) * (x - y) ^ 2 ≤ (porosityPhi m x - porosityPhi m y) * (x - y) := by
  wlog hyx : y ≤ x generalizing x y
  · have h := this hy hx (le_of_not_ge hyx); nlinarith
  rcases hyx.eq_or_lt with rfl | hlt; · simp
  obtain ⟨ξ, hξ, heq⟩ := porosityPhi_mvt (by linarith) hlt (fun _ _ ↦ Or.inr hm)
  have hξ_lb : L ≤ |ξ| := by
    rw [abs_of_nonneg (hL.trans (hy.trans hξ.1.le))]; exact hy.trans hξ.1.le
  have hrpow : L ^ (m - 1) ≤ m * |ξ| ^ (m - 1) :=
    (one_mul _).symm.trans_le (mul_le_mul hm
      (Real.rpow_le_rpow hL hξ_lb (sub_nonneg.mpr hm)) (by positivity) (by linarith))
  rw [heq]; nlinarith [mul_le_mul_of_nonneg_right hrpow (sq_nonneg (x - y))]

/-- Clamped level coercivity for `max · L` and `posTrunc` (`1 ≤ m`, `0 ≤ L`, `L ≤ k`). -/
lemma truncated_coercivity_max_posTrunc {m L k : ℝ} (hm : 1 ≤ m) (hL : 0 ≤ L)
    (hk : L ≤ k) (a b : ℝ) :
    L ^ (m - 1) * (posTrunc (max a L) k - posTrunc (max b L) k) ^ 2 ≤
      (posTrunc (porosityPhi m a) (porosityPhi m k) -
        posTrunc (porosityPhi m b) (porosityPhi m k)) * (posTrunc a k - posTrunc b k) := by
  have h1 := rpow_lower_on_Ici hm hL (hk.trans (le_max_right (max a L) k))
    (hk.trans (le_max_right (max b L) k))
  rw [← posTrunc_sub_posTrunc _ _ k, ← posTrunc_porosityPhi_sub_eq (by linarith) _ _ k] at h1
  have h2 := max_clamp_prod_le (F := fun x ↦ posTrunc (porosityPhi m x) (porosityPhi m k))
    (G := fun x ↦ posTrunc x k)
    (fun _ _ hxy ↦ monotone_posTrunc_left _ ((monotone_porosityPhi (by linarith)) hxy))
    (monotone_posTrunc_left k) a b L
  linarith

/-- Clamped level coercivity for `max · L` and `negTrunc` (`1 ≤ m`, `0 ≤ L`, `L ≤ k`). -/
lemma truncated_coercivity_max_negTrunc {m L k : ℝ} (hm : 1 ≤ m) (hL : 0 ≤ L)
    (hk : L ≤ k) (a b : ℝ) :
    L ^ (m - 1) * (negTrunc (max a L) k - negTrunc (max b L) k) ^ 2 ≤
      (negTrunc (porosityPhi m a) (porosityPhi m k) -
        negTrunc (porosityPhi m b) (porosityPhi m k)) * (negTrunc a k - negTrunc b k) := by
  have h1 := rpow_lower_on_Ici hm hL (le_min (le_max_right b L) hk)
    (le_min (le_max_right a L) hk)
  rw [← negTrunc_sub_negTrunc _ _ k, ← negTrunc_porosityPhi_sub_eq (by linarith) _ _ k] at h1
  have h2 := max_clamp_prod_le (F := fun x ↦ -negTrunc (porosityPhi m x) (porosityPhi m k))
    (G := fun x ↦ -negTrunc x k)
    (fun _ _ hxy ↦ neg_le_neg (antitone_negTrunc_left _ ((monotone_porosityPhi (by linarith)) hxy)))
    (fun _ _ hxy ↦ neg_le_neg (antitone_negTrunc_left k hxy)) a b L
  linarith

private lemma max_neg_eq_neg_min (x L : ℝ) : max (-x) L = -min x (-L) := by
  rcases le_total x (-L) with h | h
  · rw [min_eq_left h, max_eq_left (by linarith)]
  · rw [min_eq_right h, max_eq_right (by linarith), neg_neg]

/-- Clamped coercivity for `min · (-L)` and `posTrunc` (`1 ≤ m`, `0 ≤ L`, `k ≤ -L`). -/
lemma truncated_coercivity_min_posTrunc {m L k : ℝ} (hm : 1 ≤ m) (hL : 0 ≤ L)
    (hk : k ≤ -L) (a b : ℝ) :
    L ^ (m - 1) * (posTrunc (min a (-L)) k - posTrunc (min b (-L)) k) ^ 2 ≤
      (posTrunc (porosityPhi m a) (porosityPhi m k) -
        posTrunc (porosityPhi m b) (porosityPhi m k)) * (posTrunc a k - posTrunc b k) := by
  simpa only [max_neg_eq_neg_min, porosityPhi_neg, negTrunc_neg] using
    truncated_coercivity_max_negTrunc hm hL (by linarith : L ≤ -k) (-a) (-b)

/-- Clamped coercivity for `min · (-L)` and `negTrunc` (`1 ≤ m`, `0 ≤ L`, `k ≤ -L`). -/
lemma truncated_coercivity_min_negTrunc {m L k : ℝ} (hm : 1 ≤ m) (hL : 0 ≤ L)
    (hk : k ≤ -L) (a b : ℝ) :
    L ^ (m - 1) * (negTrunc (min a (-L)) k - negTrunc (min b (-L)) k) ^ 2 ≤
      (negTrunc (porosityPhi m a) (porosityPhi m k) -
        negTrunc (porosityPhi m b) (porosityPhi m k)) * (negTrunc a k - negTrunc b k) := by
  simpa only [max_neg_eq_neg_min, porosityPhi_neg, posTrunc_neg] using
    truncated_coercivity_max_posTrunc hm hL (by linarith : L ≤ -k) (-a) (-b)

end PaperLib.PDE
end
end
