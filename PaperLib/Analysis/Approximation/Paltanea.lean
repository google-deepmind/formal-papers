module

public import PaperLib.Analysis.Approximation.Korovkin
public import PaperLib.NumericalAnalysis.PeetreKFunctional.SecondModulus

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Ditzian–Totik Second Moduli and Păltănea's Bernstein Operator Constants

Weighted second-order moduli of smoothness $\omega_2^\varphi(f; \delta)$ on `unitInterval`
following Ditzian and Totik (1987) and Păltănea (2004, 2008), contraction scaling under left
dilations $y \mapsto a y$, Păltănea's abstract barrier estimates for positive linear functionals
fixing `1` and `id`, and Păltănea's sharp $\frac{3}{2}$ pointwise and $2$ (hence $\frac{5}{2}$)
uniform second-modulus bounds for Bernstein operators via the Shannon entropy barrier, proved
under standard Lean axioms.

## Main declarations

* `unitInterval.jacobiWeight`, `unitInterval.scaleLeft`.
* `ContinuousMap.ditzianTotikModulus`, `ContinuousMap.ditzianTotikModulus_const_one`,
  `ContinuousMap.tendsto_ditzianTotikModulus_zero`,
  `ContinuousMap.secondModulusOfContinuity_comp_scaleLeft_le`,
  `ContinuousMap.ditzianTotikModulus_jacobiWeight_comp_scaleLeft_le`.
* `ContinuousMap.shannonEntropyUnitInterval`,
  `PositiveLinearMap.abs_apply_sub_le_ditzianTotikModulus_of_barrier`,
  `PositiveLinearMap.abs_apply_sub_le_secondModulusOfContinuity`,
  `PositiveLinearMap.abs_apply_sub_le_ditzianTotikModulus_jacobiWeight`,
  `PositiveLinearMap.abs_bernsteinPosLinearMap_sub_le_secondModulusOfContinuity`,
  `PositiveLinearMap.bernsteinPosLinearMap_shannonEntropyUnitInterval_sub_le`,
  `PositiveLinearMap.norm_bernsteinPosLinearMap_sub_le_two_mul_ditzianTotikModulus`,
  `PositiveLinearMap.norm_bernsteinPosLinearMap_sub_le_five_halves_mul_ditzianTotikModulus`.

## References

* José A. Adell, J. T. Alcalá, C. Sangüesa, *Random positive linear operators and their
  applications to nonparametric statistics*, arXiv:2508.13931 (2025) (source licensed under CC
  BY 4.0).
-/

public section

open Filter Set
open scoped Topology unitInterval Polynomial

namespace unitInterval

/-- The canonical Jacobi step-weight $\sigma(x) = \sqrt{x(1 - x)}$ on `unitInterval`. -/
noncomputable def jacobiWeight (x : unitInterval) : ℝ :=
  Real.sqrt ((x : ℝ) * (1 - x))

/-- Explicit unfolding of `unitInterval.jacobiWeight`. -/
lemma jacobiWeight_def (x : unitInterval) :
    jacobiWeight x = Real.sqrt ((x : ℝ) * (1 - x)) := by rfl

@[simp, grind =]
theorem jacobiWeight_zero : jacobiWeight 0 = 0 := by
  simp [jacobiWeight_def]

@[simp, grind =]
theorem jacobiWeight_one : jacobiWeight 1 = 0 := by
  simp [jacobiWeight_def]

@[simp, grind =]
theorem jacobiWeight_symm (x : unitInterval) :
    jacobiWeight (unitInterval.symm x) = jacobiWeight x := by
  simp [jacobiWeight_def, mul_comm]

/-- Nonnegativity $0 \le \sigma(x)$ of the Jacobi weight on $[0, 1]$. -/
theorem jacobiWeight_nonneg (x : unitInterval) : 0 ≤ jacobiWeight x :=
  Real.sqrt_nonneg _

/-- Exact square $\sigma(x)^2 = x(1 - x)$ on `unitInterval`. -/
@[simp, grind =]
theorem sq_jacobiWeight (x : unitInterval) :
    jacobiWeight x ^ 2 = (x : ℝ) * (1 - x) :=
  Real.sq_sqrt (mul_nonneg x.property.1 (sub_nonneg.mpr x.property.2))

/-- Uniform upper bound $\sigma(x) \le 1 / 2$ on `unitInterval`. -/
theorem jacobiWeight_le_half (x : unitInterval) : jacobiWeight x ≤ 1 / 2 := by
  rw [jacobiWeight_def, Real.sqrt_le_iff]
  refine ⟨by norm_num, ?_⟩
  nlinarith [sq_nonneg ((x : ℝ) - 1 / 2)]

/-- The Jacobi weight vanishes if and only if $x \in \{0, 1\}$. -/
@[simp, grind =]
theorem jacobiWeight_eq_zero_iff (x : unitInterval) :
    jacobiWeight x = 0 ↔ (x : ℝ) = 0 ∨ (x : ℝ) = 1 := by
  rw [jacobiWeight_def, Real.sqrt_eq_zero (mul_nonneg x.property.1
      (sub_nonneg.mpr x.property.2)), mul_eq_zero,
    sub_eq_zero]
  exact or_congr_right eq_comm

/-- Strict positivity characterization $0 < \sigma(x) \leftrightarrow 0 < x < 1$. -/
theorem jacobiWeight_pos_iff (x : unitInterval) :
    0 < jacobiWeight x ↔ 0 < (x : ℝ) ∧ (x : ℝ) < 1 := by
  rw [lt_iff_le_and_ne, ne_comm, Ne, jacobiWeight_eq_zero_iff]
  refine ⟨fun ⟨_, hne⟩ ↦ ?_, fun ⟨hx0, hx1⟩ ↦ ⟨jacobiWeight_nonneg x, ?_⟩⟩
  · push Not at hne
    exact ⟨lt_of_le_of_ne x.property.1 hne.1.symm, lt_of_le_of_ne x.property.2 hne.2⟩
  · rintro (h0 | h1) <;> linarith

/-- Strict positivity of $\sigma(x)$ on the open interval $(0, 1)$. -/
theorem jacobiWeight_pos {x : unitInterval} (hx0 : 0 < (x : ℝ)) (hx1 : (x : ℝ) < 1) :
    0 < jacobiWeight x :=
  (jacobiWeight_pos_iff x).mpr ⟨hx0, hx1⟩

/-- Continuity of the Jacobi weight $\sigma$ on `unitInterval`. -/
@[fun_prop]
theorem continuous_jacobiWeight : Continuous jacobiWeight := by
  rw [funext jacobiWeight_def]
  fun_prop

/-- Contraction $y \mapsto a y$ of `unitInterval` toward $0$ for $a \in [0, 1]$. -/
def scaleLeft (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) : C(unitInterval, unitInterval) :=
  ⟨fun y ↦ ⟨a * (y : ℝ), ⟨mul_nonneg ha0 y.property.1,
      (mul_le_of_le_one_right ha0 y.property.2).trans ha1⟩⟩,
    by fun_prop⟩

/-- Explicit unfolding of `unitInterval.scaleLeft`. -/
lemma scaleLeft_def (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    scaleLeft a ha0 ha1 =
      ⟨fun y ↦ ⟨a * (y : ℝ), ⟨mul_nonneg ha0 y.property.1,
          (mul_le_of_le_one_right ha0 y.property.2).trans ha1⟩⟩,
        by fun_prop⟩ := by rfl

@[simp, grind =]
theorem coe_scaleLeft_apply (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (y : unitInterval) :
    ((scaleLeft a ha0 ha1 y : unitInterval) : ℝ) = a * y := by rfl

@[simp, grind =]
theorem scaleLeft_one : scaleLeft 1 zero_le_one le_rfl = ContinuousMap.id unitInterval := by
  ext y; simp

end unitInterval

namespace ContinuousMap

section DitzianTotik

/-- Ditzian–Totik weighted second modulus of smoothness $\omega_2^\varphi(f; \delta)$ of
$f \in C([0, 1], \mathbb{R})$ with step-weight $\varphi : [0, 1] \to \mathbb{R}$ at scale
$\delta$. -/
noncomputable def ditzianTotikModulus (φ : unitInterval → ℝ) (f : C(unitInterval, ℝ))
    (δ : ℝ) : ℝ :=
  sSup ({0} ∪ {r : ℝ | ∃ (h : ℝ) (x : unitInterval)
    (hx1 : (x : ℝ) + h * φ x ∈ unitInterval) (hx2 : (x : ℝ) - h * φ x ∈ unitInterval),
    0 < h ∧ h ≤ δ ∧
      r = |f ⟨(x : ℝ) + h * φ x, hx1⟩ - 2 * f x + f ⟨(x : ℝ) - h * φ x, hx2⟩|})

/-- Explicit unfolding of `ContinuousMap.ditzianTotikModulus`. -/
lemma ditzianTotikModulus_def (φ : unitInterval → ℝ) (f : C(unitInterval, ℝ)) (δ : ℝ) :
    ditzianTotikModulus φ f δ =
      sSup ({0} ∪ {r : ℝ | ∃ (h : ℝ) (x : unitInterval)
        (hx1 : (x : ℝ) + h * φ x ∈ unitInterval) (hx2 : (x : ℝ) - h * φ x ∈ unitInterval),
        0 < h ∧ h ≤ δ ∧
          r = |f ⟨(x : ℝ) + h * φ x, hx1⟩ - 2 * f x + f ⟨(x : ℝ) - h * φ x, hx2⟩|}) := by rfl

private abbrev ditzianTotikSet (φ : unitInterval → ℝ) (f : C(unitInterval, ℝ)) (δ : ℝ) : Set ℝ :=
  {0} ∪ {r : ℝ | ∃ (h : ℝ) (x : unitInterval)
    (hx1 : (x : ℝ) + h * φ x ∈ unitInterval) (hx2 : (x : ℝ) - h * φ x ∈ unitInterval),
    0 < h ∧ h ≤ δ ∧
      r = |f ⟨(x : ℝ) + h * φ x, hx1⟩ - 2 * f x + f ⟨(x : ℝ) - h * φ x, hx2⟩|}

private lemma mem_ditzianTotikSet_le_four_mul_norm (φ : unitInterval → ℝ)
    (f : C(unitInterval, ℝ)) (δ : ℝ) {r : ℝ} (hr : r ∈ ditzianTotikSet φ f δ) :
    r ≤ 4 * ‖f‖ := by
  rcases hr with rfl | ⟨h, x, hx1, hx2, _, _, rfl⟩
  · positivity
  · have b0 : |f x| ≤ ‖f‖ := by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x
    have b1 : |f ⟨(x : ℝ) + h * φ x, hx1⟩| ≤ ‖f‖ := by
      simpa [Real.norm_eq_abs] using f.norm_coe_le_norm ⟨(x : ℝ) + h * φ x, hx1⟩
    have b2 : |f ⟨(x : ℝ) - h * φ x, hx2⟩| ≤ ‖f‖ := by
      simpa [Real.norm_eq_abs] using f.norm_coe_le_norm ⟨(x : ℝ) - h * φ x, hx2⟩
    have t1 := abs_add_le (f ⟨(x : ℝ) + h * φ x, hx1⟩ - 2 * f x) (f ⟨(x : ℝ) - h * φ x, hx2⟩)
    have t2 := abs_sub_le (f ⟨(x : ℝ) + h * φ x, hx1⟩) 0 (2 * f x)
    rw [sub_zero, zero_sub, abs_neg, abs_mul, abs_of_nonneg (a := 2) zero_le_two] at t2
    linarith

private lemma bddAbove_ditzianTotikSet (φ : unitInterval → ℝ) (f : C(unitInterval, ℝ)) (δ : ℝ) :
    BddAbove (ditzianTotikSet φ f δ) :=
  ⟨4 * ‖f‖, fun _ hr ↦ mem_ditzianTotikSet_le_four_mul_norm φ f δ hr⟩

/-- Vanishing $\omega_2^\varphi(f; \delta) = 0$ for $\delta \le 0$. -/
@[simp, grind =]
theorem ditzianTotikModulus_of_nonpos (φ : unitInterval → ℝ) (f : C(unitInterval, ℝ))
    {δ : ℝ} (hδ : δ ≤ 0) : ditzianTotikModulus φ f δ = 0 := by
  rw [ditzianTotikModulus_def]
  have hemp : {r : ℝ | ∃ (h : ℝ) (x : unitInterval)
      (hx1 : (x : ℝ) + h * φ x ∈ unitInterval) (hx2 : (x : ℝ) - h * φ x ∈ unitInterval),
      0 < h ∧ h ≤ δ ∧
        r = |f ⟨(x : ℝ) + h * φ x, hx1⟩ - 2 * f x + f ⟨(x : ℝ) - h * φ x, hx2⟩|} = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr ?_
    rintro _ ⟨h, _, _, _, hh, hle, _⟩
    linarith
  rw [hemp, Set.union_empty, csSup_singleton]

/-- Nonnegativity $0 \le \omega_2^\varphi(f; \delta)$ for all $\delta \in \mathbb{R}$. -/
theorem ditzianTotikModulus_nonneg (φ : unitInterval → ℝ) (f : C(unitInterval, ℝ)) (δ : ℝ) :
    0 ≤ ditzianTotikModulus φ f δ :=
  le_csSup (bddAbove_ditzianTotikSet φ f δ) (Set.mem_union_left _ (Set.mem_singleton 0))

/-- Global upper bound $\omega_2^\varphi(f; \delta) \le 4 \|f\|_{C([0, 1])}$. -/
theorem ditzianTotikModulus_le_four_mul_norm (φ : unitInterval → ℝ) (f : C(unitInterval, ℝ))
    (δ : ℝ) : ditzianTotikModulus φ f δ ≤ 4 * ‖f‖ :=
  csSup_le ⟨0, Set.mem_union_left _ rfl⟩
    fun _ hr ↦ mem_ditzianTotikSet_le_four_mul_norm φ f δ hr

/-- Scale monotonicity of $\omega_2^\varphi(f; \cdot)$ on $\mathbb{R}$. -/
theorem ditzianTotikModulus_mono (φ : unitInterval → ℝ) (f : C(unitInterval, ℝ))
    {δ₁ δ₂ : ℝ} (h : δ₁ ≤ δ₂) :
    ditzianTotikModulus φ f δ₁ ≤ ditzianTotikModulus φ f δ₂ := by
  refine csSup_le ⟨0, Set.mem_union_left _ rfl⟩ ?_
  rintro r (rfl | ⟨h', x, hx1, hx2, hh', hle, rfl⟩)
  · exact ditzianTotikModulus_nonneg φ f δ₂
  · exact le_csSup (bddAbove_ditzianTotikSet φ f δ₂)
      (Set.mem_union_right _ ⟨h', x, hx1, hx2, hh', hle.trans h, rfl⟩)

/-- Pointwise weighted second-difference bound against $\omega_2^\varphi(f; \delta)$ for
$0 \le h \le \delta$. -/
theorem abs_centeredSecondDiff_le_ditzianTotikModulus (φ : unitInterval → ℝ)
    (f : C(unitInterval, ℝ)) {h δ : ℝ} (hh0 : 0 ≤ h) (hh : h ≤ δ) (x : unitInterval)
    (hx1 : (x : ℝ) + h * φ x ∈ unitInterval) (hx2 : (x : ℝ) - h * φ x ∈ unitInterval) :
    |f ⟨(x : ℝ) + h * φ x, hx1⟩ - 2 * f x + f ⟨(x : ℝ) - h * φ x, hx2⟩| ≤
      ditzianTotikModulus φ f δ := by
  rcases eq_or_lt_of_le hh0 with rfl | hpos
  · have e1 : (⟨(x : ℝ) + 0 * φ x, hx1⟩ : unitInterval) = x := Subtype.ext (by ring)
    have e2 : (⟨(x : ℝ) - 0 * φ x, hx2⟩ : unitInterval) = x := Subtype.ext (by ring)
    rw [e1, e2, show f x - 2 * f x + f x = 0 by ring, abs_zero]
    exact ditzianTotikModulus_nonneg φ f δ
  · exact le_csSup (bddAbove_ditzianTotikSet φ f δ)
      (Set.mem_union_right _ ⟨h, x, hx1, hx2, hpos, hh, rfl⟩)

/-- Subadditivity $\omega_2^\varphi(f + g; \delta) \le \omega_2^\varphi(f; \delta) +
\omega_2^\varphi(g; \delta)$. -/
theorem ditzianTotikModulus_add_le (φ : unitInterval → ℝ) (f g : C(unitInterval, ℝ)) (δ : ℝ) :
    ditzianTotikModulus φ (f + g) δ ≤
      ditzianTotikModulus φ f δ + ditzianTotikModulus φ g δ := by
  refine csSup_le ⟨0, Set.mem_union_left _ rfl⟩ ?_
  rintro r (rfl | ⟨h, x, hx1, hx2, hh, hle, rfl⟩)
  · exact add_nonneg (ditzianTotikModulus_nonneg φ f δ) (ditzianTotikModulus_nonneg φ g δ)
  · have hsplit : (f + g) ⟨(x : ℝ) + h * φ x, hx1⟩ - 2 * (f + g) x +
        (f + g) ⟨(x : ℝ) - h * φ x, hx2⟩ =
        (f ⟨(x : ℝ) + h * φ x, hx1⟩ - 2 * f x + f ⟨(x : ℝ) - h * φ x, hx2⟩) +
          (g ⟨(x : ℝ) + h * φ x, hx1⟩ - 2 * g x + g ⟨(x : ℝ) - h * φ x, hx2⟩) := by
      simp only [add_apply]; ring
    rw [hsplit]
    exact (abs_add_le _ _).trans (add_le_add
      (abs_centeredSecondDiff_le_ditzianTotikModulus φ f hh.le hle x hx1 hx2)
      (abs_centeredSecondDiff_le_ditzianTotikModulus φ g hh.le hle x hx1 hx2))

/-- Absolute homogeneity $\omega_2^\varphi(c f; \delta) = |c|\, \omega_2^\varphi(f; \delta)$. -/
theorem ditzianTotikModulus_smul (φ : unitInterval → ℝ) (c : ℝ) (f : C(unitInterval, ℝ))
    (δ : ℝ) : ditzianTotikModulus φ (c • f) δ = |c| * ditzianTotikModulus φ f δ := by
  have hle : ∀ (a : ℝ) (g : C(unitInterval, ℝ)),
      ditzianTotikModulus φ (a • g) δ ≤ |a| * ditzianTotikModulus φ g δ := fun a g ↦ by
    refine csSup_le ⟨0, Set.mem_union_left _ rfl⟩ ?_
    rintro r (rfl | ⟨h, x, hx1, hx2, hh, hle', rfl⟩)
    · exact mul_nonneg (abs_nonneg a) (ditzianTotikModulus_nonneg φ g δ)
    · have hsc : (a • g) ⟨(x : ℝ) + h * φ x, hx1⟩ - 2 * (a • g) x +
          (a • g) ⟨(x : ℝ) - h * φ x, hx2⟩ =
          a * (g ⟨(x : ℝ) + h * φ x, hx1⟩ - 2 * g x + g ⟨(x : ℝ) - h * φ x, hx2⟩) := by
        simp only [smul_apply, smul_eq_mul]; ring
      rw [hsc, abs_mul]
      exact mul_le_mul_of_nonneg_left
        (abs_centeredSecondDiff_le_ditzianTotikModulus φ g hh.le hle' x hx1 hx2) (abs_nonneg a)
  rcases eq_or_ne c 0 with rfl | hc
  · simp only [zero_smul, abs_zero, zero_mul]
    exact le_antisymm
      ((ditzianTotikModulus_le_four_mul_norm φ 0 δ).trans (by simp))
      (ditzianTotikModulus_nonneg φ 0 δ)
  · refine le_antisymm (hle c f) ?_
    have hinv := hle c⁻¹ (c • f)
    rw [inv_smul_smul₀ hc, abs_inv] at hinv
    exact (le_inv_mul_iff₀ (abs_pos.mpr hc)).mp hinv

@[simp, grind =]
theorem ditzianTotikModulus_neg (φ : unitInterval → ℝ) (f : C(unitInterval, ℝ)) (δ : ℝ) :
    ditzianTotikModulus φ (-f) δ = ditzianTotikModulus φ f δ := by
  rw [show -f = (-1 : ℝ) • f by ext; simp, ditzianTotikModulus_smul, abs_neg, abs_one, one_mul]

/-- Affine invariance $\omega_2^\varphi(f + \ell; \delta) = \omega_2^\varphi(f; \delta)$ for every
affine function $\ell(t) = a t + b$. -/
theorem ditzianTotikModulus_add_affine (φ : unitInterval → ℝ) (f : C(unitInterval, ℝ))
    (a b δ : ℝ) :
    ditzianTotikModulus φ (f + ⟨fun t : unitInterval ↦ a * (t : ℝ) + b, by fun_prop⟩) δ =
      ditzianTotikModulus φ f δ := by
  let ell : C(unitInterval, ℝ) := ⟨fun t : unitInterval ↦ a * (t : ℝ) + b, by fun_prop⟩
  have hell : ∀ (h : ℝ) (x : unitInterval)
      (hx1 : (x : ℝ) + h * φ x ∈ unitInterval) (hx2 : (x : ℝ) - h * φ x ∈ unitInterval),
      (f + ell) ⟨(x : ℝ) + h * φ x, hx1⟩ - 2 * (f + ell) x +
        (f + ell) ⟨(x : ℝ) - h * φ x, hx2⟩ =
        f ⟨(x : ℝ) + h * φ x, hx1⟩ - 2 * f x + f ⟨(x : ℝ) - h * φ x, hx2⟩ := by
    intro h x hx1 hx2
    simp only [ell, add_apply, ContinuousMap.coe_mk]; ring
  simp only [ditzianTotikModulus_def]
  congr 2; ext r
  constructor <;> rintro ⟨h, x, hx1, hx2, hh, hle, rfl⟩
  · exact ⟨h, x, hx1, hx2, hh, hle, by rw [hell]⟩
  · exact ⟨h, x, hx1, hx2, hh, hle, by rw [hell]⟩

/-- Equivalence at unit weight: $\omega_2^1(f; \delta) = \omega_2(f; \delta)$. -/
@[simp, grind =]
theorem ditzianTotikModulus_const_one (f : C(unitInterval, ℝ)) (δ : ℝ) :
    ditzianTotikModulus (fun _ ↦ 1) f δ = f.secondModulusOfContinuity δ := by
  rw [ditzianTotikModulus_def, secondModulusOfContinuity_def]
  congr 2; ext r
  constructor
  · rintro ⟨h, x, hx1, hx2, hh, hle, rfl⟩
    have hy0 : (x : ℝ) - h ∈ unitInterval := by simpa using hx2
    have hy1 : ((x : ℝ) - h) + h ∈ unitInterval := by simp
    have hy2 : ((x : ℝ) - h) + 2 * h ∈ unitInterval := by
      convert hx1 using 1; ring
    refine ⟨h, ⟨(x : ℝ) - h, hy0⟩, hy1, hy2, hh, hle, ?_⟩
    have e1 : (⟨((x : ℝ) - h) + 2 * h, hy2⟩ : unitInterval) = ⟨(x : ℝ) + h * 1, hx1⟩ :=
      Subtype.ext (by ring)
    have e2 : (⟨((x : ℝ) - h) + h, hy1⟩ : unitInterval) = x := Subtype.ext (by ring)
    have e3 : (⟨(x : ℝ) - h, hy0⟩ : unitInterval) = ⟨(x : ℝ) - h * 1, hx2⟩ :=
      Subtype.ext (by ring)
    rw [e1, e2, e3]
  · rintro ⟨h, y, hy1, hy2, hh, hle, rfl⟩
    have hx1 : ((y : ℝ) + h) + h * 1 ∈ unitInterval := by
      convert hy2 using 1; ring
    have hx2 : ((y : ℝ) + h) - h * 1 ∈ unitInterval := by simp
    refine ⟨h, ⟨(y : ℝ) + h, hy1⟩, hx1, hx2, hh, hle, ?_⟩
    have e1 : (⟨((y : ℝ) + h) + h * 1, hx1⟩ : unitInterval) = ⟨(y : ℝ) + 2 * h, hy2⟩ :=
      Subtype.ext (by ring)
    have e2 : (⟨((y : ℝ) + h) - h * 1, hx2⟩ : unitInterval) = y := Subtype.ext (by ring)
    rw [e1, e2]

/-- Vanishing at zero scale $\lim_{\delta \to 0} \omega_2^\varphi(f; \delta) = 0$ for every
uniformly bounded weight $|\varphi(x)| \le M$. -/
theorem tendsto_ditzianTotikModulus_zero {φ : unitInterval → ℝ} {M : ℝ} (hφ : ∀ x, |φ x| ≤ M)
    (f : C(unitInterval, ℝ)) : Tendsto (ditzianTotikModulus φ f) (𝓝 0) (𝓝 0) := by
  have hM0 : 0 ≤ M := (abs_nonneg (φ 0)).trans (hφ 0)
  rw [Metric.tendsto_nhds_nhds]
  intro ε hε
  obtain ⟨η, hη_pos, hη⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) (ε / 3) (by positivity)
  refine ⟨η / (M + 1), div_pos hη_pos (by positivity), fun δ hδ ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at hδ ⊢
  rw [abs_of_nonneg (ditzianTotikModulus_nonneg φ f δ)]
  rcases le_or_gt δ 0 with hle | hgt
  · simp [hle, hε]
  · have hδ_lt : δ * (M + 1) < η := (lt_div_iff₀ (by positivity)).mp (by rwa [abs_of_pos hgt] at hδ)
    have hle_two : ditzianTotikModulus φ f δ ≤ 2 * (ε / 3) := by
      refine csSup_le ⟨0, Set.mem_union_left _ rfl⟩ ?_
      rintro r (rfl | ⟨h, x, hx1, hx2, hh, hle, rfl⟩)
      · positivity
      · have hstep : |h * φ x| < η := by
          rw [abs_mul, abs_of_pos hh]
          calc
            h * |φ x| ≤ δ * M := mul_le_mul hle (hφ x) (abs_nonneg _) hgt.le
            _ ≤ δ * (M + 1) := mul_le_mul_of_nonneg_left (by linarith) hgt.le
            _ < η := hδ_lt
        have hd1 : dist (⟨(x : ℝ) + h * φ x, hx1⟩ : unitInterval) x < η := by
          simpa [Subtype.dist_eq, Real.dist_eq] using hstep
        have hd2 : dist (⟨(x : ℝ) - h * φ x, hx2⟩ : unitInterval) x < η := by
          rw [Subtype.dist_eq, Real.dist_eq, show (x : ℝ) - h * φ x - x = -(h * φ x) by ring,
            abs_neg]
          exact hstep
        have b1 := hη hd1
        have b2 := hη hd2
        rw [Real.dist_eq] at b1 b2
        have htri := abs_add_le
          (f ⟨(x : ℝ) + h * φ x, hx1⟩ - f x) (f ⟨(x : ℝ) - h * φ x, hx2⟩ - f x)
        have heq : f ⟨(x : ℝ) + h * φ x, hx1⟩ - 2 * f x + f ⟨(x : ℝ) - h * φ x, hx2⟩ =
            (f ⟨(x : ℝ) + h * φ x, hx1⟩ - f x) + (f ⟨(x : ℝ) - h * φ x, hx2⟩ - f x) := by ring
        rw [heq]
        linarith
    linarith

/-- Contraction scaling $\omega_2(f_a; \delta) \le \omega_2(f; a\delta)$ for $f_a(y) = f(a y)$ with
$a \in (0, 1]$. -/
theorem secondModulusOfContinuity_comp_scaleLeft_le (f : C(unitInterval, ℝ)) {a : ℝ}
    (ha0 : 0 < a) (ha1 : a ≤ 1) (δ : ℝ) :
    (f.comp (unitInterval.scaleLeft a ha0.le ha1)).secondModulusOfContinuity δ ≤
      f.secondModulusOfContinuity (a * δ) := by
  rw [← ditzianTotikModulus_const_one, ← ditzianTotikModulus_const_one]
  refine csSup_le ⟨0, Set.mem_union_left _ rfl⟩ ?_
  rintro r (rfl | ⟨h, x, hx1, hx2, hh, hle, rfl⟩)
  · exact ditzianTotikModulus_nonneg _ f (a * δ)
  · have hy1 : a * (x : ℝ) + (a * h) * 1 ∈ unitInterval :=
      ⟨by nlinarith [hx1.1], by nlinarith [hx1.2]⟩
    have hy2 : a * (x : ℝ) - (a * h) * 1 ∈ unitInterval :=
      ⟨by nlinarith [hx2.1], by nlinarith [hx2.2]⟩
    have hb := abs_centeredSecondDiff_le_ditzianTotikModulus (fun _ ↦ 1) f
      (mul_pos ha0 hh).le (mul_le_mul_of_nonneg_left hle ha0.le)
      (unitInterval.scaleLeft a ha0.le ha1 x) hy1 hy2
    have e1 : (unitInterval.scaleLeft a ha0.le ha1 ⟨(x : ℝ) + h * 1, hx1⟩) =
        ⟨a * (x : ℝ) + (a * h) * 1, hy1⟩ := Subtype.ext (by simp; ring)
    have e2 : (unitInterval.scaleLeft a ha0.le ha1 ⟨(x : ℝ) - h * 1, hx2⟩) =
        ⟨a * (x : ℝ) - (a * h) * 1, hy2⟩ := Subtype.ext (by simp; ring)
    simp only [ContinuousMap.comp_apply]
    rw [e1, e2]
    exact hb

/-- Contraction scaling $\omega_2^\sigma(f_a; \delta) \le \omega_2^\sigma(f; \delta\sqrt{a})$ for
$f_a(y) = f(a y)$ with $a \in (0, 1]$ and Jacobi weight $\sigma$. -/
theorem ditzianTotikModulus_jacobiWeight_comp_scaleLeft_le (f : C(unitInterval, ℝ)) {a : ℝ}
    (ha0 : 0 < a) (ha1 : a ≤ 1) (δ : ℝ) :
    ditzianTotikModulus unitInterval.jacobiWeight
        (f.comp (unitInterval.scaleLeft a ha0.le ha1)) δ ≤
      ditzianTotikModulus unitInterval.jacobiWeight f (δ * Real.sqrt a) := by
  refine csSup_le ⟨0, Set.mem_union_left _ rfl⟩ ?_
  rintro r (rfl | ⟨h, x, hx1, hx2, hh, hle, rfl⟩)
  · exact ditzianTotikModulus_nonneg _ f _
  · by_cases hσx : unitInterval.jacobiWeight x = 0
    · have e1 : (⟨(x : ℝ) + h * unitInterval.jacobiWeight x, hx1⟩ : unitInterval) = x :=
        Subtype.ext (by simp [hσx])
      have e2 : (⟨(x : ℝ) - h * unitInterval.jacobiWeight x, hx2⟩ : unitInterval) = x :=
        Subtype.ext (by simp [hσx])
      rw [e1, e2, show (f.comp (unitInterval.scaleLeft a ha0.le ha1)) x -
        2 * (f.comp (unitInterval.scaleLeft a ha0.le ha1)) x +
        (f.comp (unitInterval.scaleLeft a ha0.le ha1)) x = 0 by ring, abs_zero]
      exact ditzianTotikModulus_nonneg _ f _
    · have hx_int : 0 < (x : ℝ) ∧ (x : ℝ) < 1 :=
        (unitInterval.jacobiWeight_pos_iff x).mp
          (lt_of_le_of_ne (unitInterval.jacobiWeight_nonneg x) (Ne.symm hσx))
      let y : unitInterval := unitInterval.scaleLeft a ha0.le ha1 x
      have hy0 : 0 < (y : ℝ) := by
        simpa [y] using mul_pos ha0 hx_int.1
      have hy1_lt : (y : ℝ) < 1 := by
        calc
          (y : ℝ) = a * x := by simp [y]
          _ < a * 1 := mul_lt_mul_of_pos_left hx_int.2 ha0
          _ ≤ 1 := by linarith
      have hσy_pos : 0 < unitInterval.jacobiWeight y := unitInterval.jacobiWeight_pos hy0 hy1_lt
      let h' : ℝ := h * a * unitInterval.jacobiWeight x / unitInterval.jacobiWeight y
      have hh'_nonneg : 0 ≤ h' :=
        div_nonneg (mul_nonneg (mul_nonneg hh.le ha0.le) (unitInterval.jacobiWeight_nonneg x))
          hσy_pos.le
      have hh'_mul : h' * unitInterval.jacobiWeight y = a * (h * unitInterval.jacobiWeight x) := by
        dsimp [h']
        rw [div_mul_cancel₀ _ hσy_pos.ne']
        ring
      have hh'_le : h' ≤ δ * Real.sqrt a := by
        have hsq : (h' * unitInterval.jacobiWeight y) ^ 2 ≤
            (h * Real.sqrt a * unitInterval.jacobiWeight y) ^ 2 := by
          rw [hh'_mul, mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt ha0.le,
            unitInterval.sq_jacobiWeight, unitInterval.sq_jacobiWeight]
          simp only [y, unitInterval.coe_scaleLeft_apply]
          have h1mx : 1 - (x : ℝ) ≤ 1 - a * (x : ℝ) := by nlinarith [hx_int.1, ha1]
          have hfac : 0 ≤ a ^ 2 * h ^ 2 * (x : ℝ) :=
            mul_nonneg (mul_nonneg (sq_nonneg a) (sq_nonneg h)) x.property.1
          nlinarith
        have hle1 : h' * unitInterval.jacobiWeight y ≤
            h * Real.sqrt a * unitInterval.jacobiWeight y :=
          (abs_le_of_sq_le_sq' hsq (by positivity)).2
        exact (le_of_mul_le_mul_right hle1 hσy_pos).trans
          (mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg a))
      have hy_coe : (y : ℝ) = a * x := by simp [y]
      have hy_add : (y : ℝ) + h' * unitInterval.jacobiWeight y ∈ unitInterval :=
        ⟨by rw [hy_coe, hh'_mul]; nlinarith [hx1.1],
          by rw [hy_coe, hh'_mul]; nlinarith [hx1.2, ha1]⟩
      have hy_sub : (y : ℝ) - h' * unitInterval.jacobiWeight y ∈ unitInterval :=
        ⟨by rw [hy_coe, hh'_mul]; nlinarith [hx2.1],
          by rw [hy_coe, hh'_mul]; nlinarith [hx2.2, ha1]⟩
      have hb := abs_centeredSecondDiff_le_ditzianTotikModulus unitInterval.jacobiWeight f
        hh'_nonneg hh'_le y hy_add hy_sub
      have e1 : unitInterval.scaleLeft a ha0.le ha1
          ⟨(x : ℝ) + h * unitInterval.jacobiWeight x, hx1⟩ =
          ⟨(y : ℝ) + h' * unitInterval.jacobiWeight y, hy_add⟩ :=
        Subtype.ext (by simp [y, hh'_mul]; ring)
      have e2 : unitInterval.scaleLeft a ha0.le ha1
          ⟨(x : ℝ) - h * unitInterval.jacobiWeight x, hx2⟩ =
          ⟨(y : ℝ) - h' * unitInterval.jacobiWeight y, hy_sub⟩ :=
        Subtype.ext (by simp [y, hh'_mul]; ring)
      simp only [ContinuousMap.comp_apply]
      rwa [e1, e2]

end DitzianTotik

section PaltaneaBarrier

/-- Negative binary Shannon entropy $\Phi(t) = t \log t + (1 - t) \log(1 - t)$ on `unitInterval`
(with $\Phi(0) = \Phi(1) = 0$). -/
noncomputable def shannonEntropyUnitInterval : C(unitInterval, ℝ) :=
  ⟨fun t ↦ (t : ℝ) * Real.log (t : ℝ) + (1 - (t : ℝ)) * Real.log (1 - (t : ℝ)), by fun_prop⟩

/-- Explicit unfolding of `ContinuousMap.shannonEntropyUnitInterval`. -/
lemma shannonEntropyUnitInterval_def :
    shannonEntropyUnitInterval =
      ⟨fun t ↦ (t : ℝ) * Real.log (t : ℝ) + (1 - (t : ℝ)) * Real.log (1 - (t : ℝ)),
        by fun_prop⟩ := by rfl

@[simp, grind =]
theorem shannonEntropyUnitInterval_apply (t : unitInterval) :
    shannonEntropyUnitInterval t =
      (t : ℝ) * Real.log (t : ℝ) + (1 - (t : ℝ)) * Real.log (1 - (t : ℝ)) := by rfl

/-- Vanishing $\Phi(0) = 0$ of the Shannon entropy barrier at the left endpoint. -/
theorem shannonEntropyUnitInterval_zero : shannonEntropyUnitInterval 0 = 0 := by
  simp

/-- Vanishing $\Phi(1) = 0$ of the Shannon entropy barrier at the right endpoint. -/
theorem shannonEntropyUnitInterval_one : shannonEntropyUnitInterval 1 = 0 := by
  simp

/-- Symmetric second-difference lower bound $\Phi(y - u) - 2\Phi(y) + \Phi(y + u) \ge
\frac{u^2}{y(1 - y)}$ for the Shannon entropy barrier on $(0, 1)$. -/
theorem shannonEntropyUnitInterval_barrier_le {y : unitInterval} (hy0 : 0 < (y : ℝ))
    (hy1 : (y : ℝ) < 1) {u : ℝ} (hu_add : (y : ℝ) + u ∈ unitInterval)
    (hu_sub : (y : ℝ) - u ∈ unitInterval) :
    u ^ 2 / ((y : ℝ) * (1 - y)) ≤
      shannonEntropyUnitInterval ⟨(y : ℝ) - u, hu_sub⟩ - 2 * shannonEntropyUnitInterval y +
        shannonEntropyUnitInterval ⟨(y : ℝ) + u, hu_add⟩ := by
  suffices hnonneg : ∀ {v : ℝ}, 0 ≤ v →
      (hv_add : (y : ℝ) + v ∈ unitInterval) → (hv_sub : (y : ℝ) - v ∈ unitInterval) →
      v ^ 2 / ((y : ℝ) * (1 - y)) ≤
        shannonEntropyUnitInterval ⟨(y : ℝ) - v, hv_sub⟩ - 2 * shannonEntropyUnitInterval y +
          shannonEntropyUnitInterval ⟨(y : ℝ) + v, hv_add⟩ by
    rcases le_or_gt 0 u with hu0 | hu_neg
    · exact hnonneg hu0 hu_add hu_sub
    · have hadd' : (y : ℝ) + (-u) ∈ unitInterval := by
        rw [show (y : ℝ) + -u = (y : ℝ) - u by ring]; exact hu_sub
      have hsub' : (y : ℝ) - (-u) ∈ unitInterval := by
        rw [show (y : ℝ) - -u = (y : ℝ) + u by ring]; exact hu_add
      have hb := hnonneg (by linarith : 0 ≤ -u) hadd' hsub'
      have e1 : (⟨(y : ℝ) - (-u), hsub'⟩ : unitInterval) = ⟨(y : ℝ) + u, hu_add⟩ :=
        Subtype.ext (by ring)
      have e2 : (⟨(y : ℝ) + (-u), hadd'⟩ : unitInterval) = ⟨(y : ℝ) - u, hu_sub⟩ :=
        Subtype.ext (by ring)
      rw [neg_sq, e1, e2] at hb
      linarith
  intro v hv0 hv_add hv_sub
  let yy : ℝ := y
  have hy_prod : 0 < yy * (1 - yy) := mul_pos hy0 (sub_pos.mpr hy1)
  let g : ℝ → ℝ := fun s ↦
    ((yy - s) * Real.log (yy - s) + (1 - yy + s) * Real.log (1 - yy + s)) +
      ((yy + s) * Real.log (yy + s) + (1 - yy - s) * Real.log (1 - yy - s)) -
      2 * (yy * Real.log yy + (1 - yy) * Real.log (1 - yy)) - s ^ 2 / (yy * (1 - yy))
  let g' : ℝ → ℝ := fun s ↦
    -Real.log (yy - s) + Real.log (1 - yy + s) + Real.log (yy + s) - Real.log (1 - yy - s) -
      2 * s / (yy * (1 - yy))
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  have hg_deriv : ∀ s ∈ Set.Ioo 0 v, HasDerivAt g (g' s) s := by
    intro s hs
    have h1 : 0 < yy - s := by linarith [hv_sub.1, hs.2]
    have h2 : 0 < 1 - yy + s := by linarith [hy1, hs.1]
    have h3 : 0 < yy + s := by linarith [hy0, hs.1]
    have h4 : 0 < 1 - yy - s := by linarith [hv_add.2, hs.2]
    have d1 : HasDerivAt (fun x ↦ (yy - x) * Real.log (yy - x))
        ((Real.log (yy - s) + 1) * (0 - 1)) s :=
      (Real.hasDerivAt_mul_log h1.ne').comp s ((hasDerivAt_const s yy).sub (hasDerivAt_id s))
    have d2 : HasDerivAt (fun x ↦ (1 - yy + x) * Real.log (1 - yy + x))
        ((Real.log (1 - yy + s) + 1) * (0 + 1)) s :=
      (Real.hasDerivAt_mul_log h2.ne').comp s
        ((hasDerivAt_const s (1 - yy)).add (hasDerivAt_id s))
    have d3 : HasDerivAt (fun x ↦ (yy + x) * Real.log (yy + x))
        ((Real.log (yy + s) + 1) * (0 + 1)) s :=
      (Real.hasDerivAt_mul_log h3.ne').comp s ((hasDerivAt_const s yy).add (hasDerivAt_id s))
    have d4 : HasDerivAt (fun x ↦ (1 - yy - x) * Real.log (1 - yy - x))
        ((Real.log (1 - yy - s) + 1) * (0 - 1)) s :=
      (Real.hasDerivAt_mul_log h4.ne').comp s
        ((hasDerivAt_const s (1 - yy)).sub (hasDerivAt_id s))
    have d5 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / (yy * (1 - yy))) (2 * s / (yy * (1 - yy))) s := by
      simpa [pow_one] using ((hasDerivAt_pow 2 s).div_const (yy * (1 - yy)))
    have hd := (((d1.add d2).add (d3.add d4)).sub_const
      (2 * (yy * Real.log yy + (1 - yy) * Real.log (1 - yy)))).sub d5
    exact hd.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by dsimp [g]) |>.congr_deriv
      (by dsimp [g']; ring)
  have hg'_nonneg : ∀ s ∈ Set.Ioo 0 v, 0 ≤ g' s := by
    intro s hs
    let g'' : ℝ → ℝ := fun t ↦
      (yy - t)⁻¹ + (1 - yy + t)⁻¹ + (yy + t)⁻¹ + (1 - yy - t)⁻¹ - 2 / (yy * (1 - yy))
    have hg'_deriv : ∀ t ∈ Set.Icc 0 s, HasDerivAt g' (g'' t) t := by
      intro t ht
      have h1 : 0 < yy - t := by linarith [hv_sub.1, hs.2, ht.2]
      have h2 : 0 < 1 - yy + t := by linarith [hy1, ht.1]
      have h3 : 0 < yy + t := by linarith [hy0, ht.1]
      have h4 : 0 < 1 - yy - t := by linarith [hv_add.2, hs.2, ht.2]
      have c1 : HasDerivAt (fun x ↦ Real.log (yy - x)) ((yy - t)⁻¹ * (0 - 1)) t :=
        (Real.hasDerivAt_log h1.ne').comp t ((hasDerivAt_const t yy).sub (hasDerivAt_id t))
      have c2 : HasDerivAt (fun x ↦ Real.log (1 - yy + x)) ((1 - yy + t)⁻¹ * (0 + 1)) t :=
        (Real.hasDerivAt_log h2.ne').comp t
          ((hasDerivAt_const t (1 - yy)).add (hasDerivAt_id t))
      have c3 : HasDerivAt (fun x ↦ Real.log (yy + x)) ((yy + t)⁻¹ * (0 + 1)) t :=
        (Real.hasDerivAt_log h3.ne').comp t ((hasDerivAt_const t yy).add (hasDerivAt_id t))
      have c4 : HasDerivAt (fun x ↦ Real.log (1 - yy - x)) ((1 - yy - t)⁻¹ * (0 - 1)) t :=
        (Real.hasDerivAt_log h4.ne').comp t
          ((hasDerivAt_const t (1 - yy)).sub (hasDerivAt_id t))
      have c5 : HasDerivAt (fun r : ℝ ↦ 2 * r / (yy * (1 - yy))) (2 / (yy * (1 - yy))) t := by
        simpa using ((hasDerivAt_id t).const_mul 2).div_const (yy * (1 - yy))
      have hc := (((c1.neg.add c2).add c3).sub c4).sub c5
      exact hc.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by dsimp [g']) |>.congr_deriv
        (by dsimp [g'']; ring)
    have hg'_mono : MonotoneOn g' (Set.Icc 0 s) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 s)
        (fun t ht ↦ (hg'_deriv t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hg'_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        fun t ht ↦ ?_
      have ht_mem : t ∈ Set.Icc 0 s := interior_subset ht
      rw [(hg'_deriv t ht_mem).deriv]
      have h1 : 0 < yy - t := by linarith [hv_sub.1, hs.2, ht_mem.2]
      have h2 : 0 < 1 - yy + t := by linarith [hy1, ht_mem.1]
      have h3 : 0 < yy + t := by linarith [hy0, ht_mem.1]
      have h4 : 0 < 1 - yy - t := by linarith [hv_add.2, hs.2, ht_mem.2]
      have hsplit : g'' t = 2 * t ^ 2 / (yy * (yy - t) * (yy + t)) +
          2 * t ^ 2 / ((1 - yy) * (1 - yy - t) * (1 - yy + t)) := by
        dsimp [g'']
        have : yy ≠ 0 := hy0.ne'
        have : 1 - yy ≠ 0 := (sub_pos.mpr hy1).ne'
        have : yy - t ≠ 0 := h1.ne'
        have : 1 - yy + t ≠ 0 := h2.ne'
        have : yy + t ≠ 0 := h3.ne'
        have : 1 - yy - t ≠ 0 := h4.ne'
        field_simp; ring
      rw [hsplit]
      positivity
    have hg'0 : g' 0 = 0 := by dsimp [g']; ring_nf
    exact hg'0 ▸ hg'_mono ⟨le_rfl, hs.1.le⟩ ⟨hs.1.le, le_rfl⟩ hs.1.le
  have hg_mono : MonotoneOn g (Set.Icc 0 v) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 v) hg_cont.continuousOn
      (fun s hs ↦
        (hg_deriv s (by simpa [interior_Icc] using hs)).differentiableAt.differentiableWithinAt)
      fun s hs ↦ ?_
    have hs_ioo : s ∈ Set.Ioo 0 v := by simpa [interior_Icc] using hs
    rw [(hg_deriv s hs_ioo).deriv]
    exact hg'_nonneg s hs_ioo
  have hg0 : g 0 = 0 := by dsimp [g]; ring_nf
  have hgv : 0 ≤ g v := hg0 ▸ hg_mono ⟨le_rfl, hv0⟩ ⟨hv0, le_rfl⟩ hv0
  dsimp [g, yy] at hgv
  simp only [shannonEntropyUnitInterval_apply]
  have e1 : 1 - ((y : ℝ) - v) = 1 - (y : ℝ) + v := by ring
  have e2 : 1 - ((y : ℝ) + v) = 1 - (y : ℝ) - v := by ring
  rw [e1, e2]
  linarith

end PaltaneaBarrier

end ContinuousMap

namespace PositiveLinearMap

section PaltaneaAbstract

private lemma apply_eq_eval_zero_of_fix_one_id (L : C(unitInterval, ℝ) →ₚ[ℝ] ℝ)
    (h1 : L 1 = 1) (hid : L (ContinuousMap.restrict unitInterval (.id ℝ)) = 0)
    (g : C(unitInterval, ℝ)) : L g = g 0 := by
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (g.continuous.continuousAt (x := 0)) ε hε
  let K : ℝ := 2 * ‖g‖ / δ
  have hK0 : 0 ≤ K := div_nonneg (mul_nonneg zero_le_two (norm_nonneg g)) hδ_pos.le
  let τ : C(unitInterval, ℝ) := ContinuousMap.restrict unitInterval (.id ℝ)
  have hdom : |g - g 0 • (1 : C(unitInterval, ℝ))| ≤ ε • 1 + K • τ :=
    ContinuousMap.le_def.mpr fun t ↦ by
      change |g t - g 0 * 1| ≤ ε * 1 + K * (t : ℝ)
      rw [mul_one, mul_one]
      by_cases ht : (t : ℝ) < δ
      · have hd : dist t (0 : unitInterval) < δ := by
          simpa [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg t.property.1] using ht
        have hlt : |g t - g 0| < ε := by simpa [Real.dist_eq] using hδ hd
        linarith [mul_nonneg hK0 t.property.1]
      · have ht_ge : δ ≤ (t : ℝ) := not_lt.mp ht
        have h1_le : 1 ≤ (t : ℝ) / δ := (one_le_div hδ_pos).mpr ht_ge
        have hg_le : |g t - g 0| ≤ 2 * ‖g‖ :=
          (abs_sub_le _ 0 _).trans (by
            rw [sub_zero, zero_sub, abs_neg, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
            linarith [g.norm_coe_le_norm t, g.norm_coe_le_norm 0])
        have hKt : 2 * ‖g‖ ≤ K * (t : ℝ) := by
          dsimp [K]
          have := mul_le_mul_of_nonneg_left h1_le (mul_nonneg zero_le_two (norm_nonneg g))
          rw [mul_one] at this
          exact this.trans_eq (by ring)
        linarith
  have hpos : L (g - g 0 • 1) ≤ L (ε • 1 + K • τ) :=
    L.monotone ((ContinuousMap.le_def.mpr fun t ↦ le_abs_self _).trans hdom)
  have hneg : L (-(ε • 1 + K • τ)) ≤ L (g - g 0 • 1) :=
    L.monotone ((_root_.neg_le_neg hdom).trans
      (ContinuousMap.le_def.mpr fun t ↦ neg_abs_le _))
  rw [map_sub, map_smul, map_add, map_smul, map_smul, h1, hid] at hpos
  rw [map_neg, map_add, map_smul, map_smul, map_sub, map_smul, h1, hid] at hneg
  simp only [smul_eq_mul, mul_one, mul_zero, add_zero] at hpos hneg
  rw [Real.dist_eq, abs_le]
  exact ⟨by linarith, by linarith⟩

private lemma apply_eq_eval_one_of_fix_one_id (L : C(unitInterval, ℝ) →ₚ[ℝ] ℝ)
    (h1 : L 1 = 1) (hid : L (ContinuousMap.restrict unitInterval (.id ℝ)) = 1)
    (g : C(unitInterval, ℝ)) : L g = g 1 := by
  let R : C(unitInterval, ℝ) →ₚ[ℝ] ℝ :=
    { toFun := fun f ↦ L (ContinuousMap.reflectUnitInterval f)
      map_add' := fun f₁ f₂ ↦ by
        rw [← map_add]; congr 1
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, ← map_smul]; congr 1
      monotone' := fun f₁ f₂ hf ↦ L.monotone (ContinuousMap.le_def.mpr fun t ↦ hf _) }
  have hR1 : R 1 = 1 := by
    change L (ContinuousMap.reflectUnitInterval 1) = 1
    rwa [show ContinuousMap.reflectUnitInterval 1 = 1 by ext; simp]
  have hRid : R (ContinuousMap.restrict unitInterval (.id ℝ)) = 0 := by
    change L (ContinuousMap.reflectUnitInterval (ContinuousMap.restrict unitInterval (.id ℝ))) = 0
    rw [show ContinuousMap.reflectUnitInterval (ContinuousMap.restrict unitInterval (.id ℝ)) =
      1 - ContinuousMap.restrict unitInterval (.id ℝ) by ext t; simp, map_sub, h1, hid, sub_self]
  have hval := apply_eq_eval_zero_of_fix_one_id R hR1 hRid (ContinuousMap.reflectUnitInterval g)
  change L (ContinuousMap.reflectUnitInterval (ContinuousMap.reflectUnitInterval g)) =
    ContinuousMap.reflectUnitInterval g 0 at hval
  have hr0 : ContinuousMap.reflectUnitInterval g 0 = g 1 := by
    rw [ContinuousMap.reflectUnitInterval_apply]
    congr 1; ext; simp
  rwa [show ContinuousMap.reflectUnitInterval (ContinuousMap.reflectUnitInterval g) = g by
    ext t; simp, hr0] at hval

private lemma chord_barrier_le {φ : unitInterval → ℝ}
    (hφ_pos : ∀ y : unitInterval, 0 < (y : ℝ) → (y : ℝ) < 1 → 0 < φ y)
    {ψ : C(unitInterval, ℝ)}
    (hψ : ∀ (y : unitInterval) (u : ℝ) (hu1 : (y : ℝ) + u ∈ unitInterval)
      (hu2 : (y : ℝ) - u ∈ unitInterval),
      0 < (y : ℝ) → (y : ℝ) < 1 → 0 < u →
      u ^ 2 / φ y ^ 2 ≤ ψ ⟨(y : ℝ) + u, hu1⟩ - 2 * ψ y + ψ ⟨(y : ℝ) - u, hu2⟩)
    (f : C(unitInterval, ℝ)) {h : ℝ} (hh : 0 < h) {t₁ x t₂ : unitInterval}
    (ht₁ : (t₁ : ℝ) < x) (ht₂ : (x : ℝ) < t₂) :
    let W := ContinuousMap.ditzianTotikModulus φ f h
    let G : unitInterval → ℝ := fun t ↦ f t - f x - W * (1 + (ψ t - ψ x) / h ^ 2)
    ((t₂ : ℝ) - x) * G t₁ + ((x : ℝ) - t₁) * G t₂ ≤ 0 := by
  intro W G
  have hlen : 0 < (t₂ : ℝ) - t₁ := by linarith
  suffices hforall : ∀ ε > (0 : ℝ),
      (((t₂ : ℝ) - x) / ((t₂ : ℝ) - t₁) * f t₁ + ((x : ℝ) - t₁) / ((t₂ : ℝ) - t₁) * f t₂ - f x) ≤
        (W + ε) * (1 + (((t₂ : ℝ) - x) / ((t₂ : ℝ) - t₁) * ψ t₁ +
          ((x : ℝ) - t₁) / ((t₂ : ℝ) - t₁) * ψ t₂ - ψ x) / h ^ 2) by
    have hlim : (((t₂ : ℝ) - x) / ((t₂ : ℝ) - t₁) * f t₁ +
        ((x : ℝ) - t₁) / ((t₂ : ℝ) - t₁) * f t₂ - f x) ≤
        W * (1 + (((t₂ : ℝ) - x) / ((t₂ : ℝ) - t₁) * ψ t₁ +
          ((x : ℝ) - t₁) / ((t₂ : ℝ) - t₁) * ψ t₂ - ψ x) / h ^ 2) := by
      refine ge_of_tendsto (x := 𝓝[>] (0 : ℝ)) ?_ (eventually_nhdsWithin_iff.mpr
        (Eventually.of_forall fun ε hε ↦ hforall ε hε))
      have ht0 : Tendsto (fun ε : ℝ ↦ W + ε) (𝓝[>] 0) (𝓝 (W + 0)) :=
        (tendsto_const_nhds.add tendsto_id).mono_left nhdsWithin_le_nhds
      rw [add_zero] at ht0
      exact ht0.mul_const _
    have hid_alg : ((t₂ : ℝ) - x) * G t₁ + ((x : ℝ) - t₁) * G t₂ =
        ((t₂ : ℝ) - t₁) * ((((t₂ : ℝ) - x) / ((t₂ : ℝ) - t₁) * f t₁ +
          ((x : ℝ) - t₁) / ((t₂ : ℝ) - t₁) * f t₂ - f x) -
          W * (1 + (((t₂ : ℝ) - x) / ((t₂ : ℝ) - t₁) * ψ t₁ +
            ((x : ℝ) - t₁) / ((t₂ : ℝ) - t₁) * ψ t₂ - ψ x) / h ^ 2)) := by
      dsimp [G]
      have : (t₂ : ℝ) - t₁ ≠ 0 := hlen.ne'
      field_simp; ring
    rw [hid_alg]
    exact mul_nonpos_of_nonneg_of_nonpos hlen.le (by linarith)
  intro ε hε
  let M : ℝ := W + ε
  have hW0 : 0 ≤ W := ContinuousMap.ditzianTotikModulus_nonneg φ f h
  have hM_pos : 0 < M := by positivity
  let ell (g : C(unitInterval, ℝ)) (t : ℝ) : ℝ :=
    ((t₂ : ℝ) - t) / ((t₂ : ℝ) - t₁) * g t₁ + (t - t₁) / ((t₂ : ℝ) - t₁) * g t₂
  let D : unitInterval → ℝ := fun t ↦ (ell f t - f t) - M * (1 + (ell ψ t - ψ t) / h ^ 2)
  have hD_cont : Continuous D := by dsimp [D, ell]; fun_prop
  let S : Set unitInterval := {t : unitInterval | (t₁ : ℝ) ≤ t ∧ (t : ℝ) ≤ t₂}
  have hS_comp : IsCompact S :=
    (isClosed_le continuous_const continuous_subtypeVal).inter
      (isClosed_le continuous_subtypeVal continuous_const) |>.isCompact
  obtain ⟨x_star, hx_star_mem, hx_star_max⟩ :=
    hS_comp.exists_isMaxOn ⟨x, ht₁.le, ht₂.le⟩ hD_cont.continuousOn
  have hDt₁ : D t₁ = -M := by
    dsimp [D, ell]
    have : (t₂ : ℝ) - t₁ ≠ 0 := hlen.ne'
    field_simp; ring
  have hDt₂ : D t₂ = -M := by
    dsimp [D, ell]
    have : (t₂ : ℝ) - t₁ ≠ 0 := hlen.ne'
    field_simp; ring
  have hDx_star : D x_star ≤ 0 := by
    by_contra! hpos
    have hx_gt_t₁ : (t₁ : ℝ) < x_star := lt_of_le_of_ne hx_star_mem.1 fun heq ↦ by
      have : x_star = t₁ := Subtype.ext heq.symm
      linarith [hDt₁, this ▸ hpos]
    have hx_lt_t₂ : (x_star : ℝ) < t₂ := lt_of_le_of_ne hx_star_mem.2 fun heq ↦ by
      have : x_star = t₂ := Subtype.ext heq
      linarith [hDt₂, this ▸ hpos]
    have hx_pos : 0 < (x_star : ℝ) := lt_of_le_of_lt t₁.property.1 hx_gt_t₁
    have hx_lt1 : (x_star : ℝ) < 1 := lt_of_lt_of_le hx_lt_t₂ t₂.property.2
    have hφx : 0 < φ x_star := hφ_pos x_star hx_pos hx_lt1
    let d_end : ℝ := min ((x_star : ℝ) - t₁) ((t₂ : ℝ) - x_star)
    have hd_end_pos : 0 < d_end := lt_min (sub_pos.mpr hx_gt_t₁) (sub_pos.mpr hx_lt_t₂)
    let u : ℝ := min d_end (h * φ x_star)
    have hu_pos : 0 < u := lt_min hd_end_pos (mul_pos hh hφx)
    have hu_le_left : u ≤ (x_star : ℝ) - t₁ := (min_le_left _ _).trans (min_le_left _ _)
    have hu_le_right : u ≤ (t₂ : ℝ) - x_star := (min_le_left _ _).trans (min_le_right _ _)
    have hu_le_hφ : u ≤ h * φ x_star := min_le_right _ _
    have hx_add_mem : (x_star : ℝ) + u ∈ unitInterval :=
      ⟨by linarith [hx_pos, hu_pos], by linarith [t₂.property.2, hu_le_right]⟩
    have hx_sub_mem : (x_star : ℝ) - u ∈ unitInterval :=
      ⟨by linarith [t₁.property.1, hu_le_left], by linarith [hx_lt1, hu_pos]⟩
    let p_add : unitInterval := ⟨(x_star : ℝ) + u, hx_add_mem⟩
    let p_sub : unitInterval := ⟨(x_star : ℝ) - u, hx_sub_mem⟩
    have hp_add_S : p_add ∈ S := ⟨by dsimp [p_add]; linarith, by dsimp [p_add]; linarith⟩
    have hp_sub_S : p_sub ∈ S := ⟨by dsimp [p_sub]; linarith, by dsimp [p_sub]; linarith⟩
    have hmax_add : D p_add ≤ D x_star := hx_star_max hp_add_S
    have hmax_sub : D p_sub ≤ D x_star := hx_star_max hp_sub_S
    have h2D : 2 * D x_star - D p_add - D p_sub =
        (f p_add - 2 * f x_star + f p_sub) -
          (M / h ^ 2) * (ψ p_add - 2 * ψ x_star + ψ p_sub) := by
      dsimp [D, ell, p_add, p_sub]; ring
    let s : ℝ := u / φ x_star
    have hs_mul : s * φ x_star = u := div_mul_cancel₀ u hφx.ne'
    have hs_le : s ≤ h := (div_le_iff₀ hφx).mpr hu_le_hφ
    have hf_diff : f p_add - 2 * f x_star + f p_sub ≤ W := by
      have hx1' : (x_star : ℝ) + s * φ x_star ∈ unitInterval := hs_mul.symm ▸ hx_add_mem
      have hx2' : (x_star : ℝ) - s * φ x_star ∈ unitInterval := hs_mul.symm ▸ hx_sub_mem
      have hb := ContinuousMap.abs_centeredSecondDiff_le_ditzianTotikModulus φ f
        (div_pos hu_pos hφx).le hs_le x_star hx1' hx2'
      have e1 : (⟨(x_star : ℝ) + s * φ x_star, hx1'⟩ : unitInterval) = p_add :=
        Subtype.ext (by simp [p_add, hs_mul])
      have e2 : (⟨(x_star : ℝ) - s * φ x_star, hx2'⟩ : unitInterval) = p_sub :=
        Subtype.ext (by simp [p_sub, hs_mul])
      rw [e1, e2] at hb
      exact (le_abs_self _).trans hb
    have hψ_diff : u ^ 2 / φ x_star ^ 2 ≤ ψ p_add - 2 * ψ x_star + ψ p_sub :=
      hψ x_star u hx_add_mem hx_sub_mem hx_pos hx_lt1 hu_pos
    have hupper : 2 * D x_star - D p_add - D p_sub ≤ W - (M / h ^ 2) * (u ^ 2 / φ x_star ^ 2) := by
      rw [h2D]
      have hfac : 0 ≤ M / h ^ 2 := div_nonneg hM_pos.le (sq_nonneg h)
      linarith [mul_le_mul_of_nonneg_left hψ_diff hfac]
    rcases le_or_gt (h * φ x_star) d_end with hcase | hcase
    · have hu_eq : u = h * φ x_star := min_eq_right hcase
      have hterm : (M / h ^ 2) * (u ^ 2 / φ x_star ^ 2) = M := by
        rw [hu_eq]
        have : h ≠ 0 := hh.ne'
        have : φ x_star ≠ 0 := hφx.ne'
        field_simp
      linarith [hmax_add, hmax_sub, hupper, hterm, show W - M = -ε by dsimp [M]; ring]
    · have hu_eq : u = d_end := min_eq_left hcase.le
      have hnonneg_term : 0 ≤ (M / h ^ 2) * (u ^ 2 / φ x_star ^ 2) := by positivity
      rcases le_total ((x_star : ℝ) - t₁) ((t₂ : ℝ) - x_star) with hside | hside
      · have hp_eq : p_sub = t₁ := Subtype.ext (by
          dsimp [p_sub]; rw [hu_eq, show d_end = (x_star : ℝ) - t₁ from min_eq_left hside]; ring)
        have hlow : M < 2 * D x_star - D p_add - D p_sub := by
          rw [hp_eq, hDt₁]; linarith [hmax_add, hpos]
        linarith [hupper, hnonneg_term, show W < M by dsimp [M]; linarith]
      · have hp_eq : p_add = t₂ := Subtype.ext (by
          dsimp [p_add]; rw [hu_eq, show d_end = (t₂ : ℝ) - x_star from min_eq_right hside]; ring)
        have hlow : M < 2 * D x_star - D p_add - D p_sub := by
          rw [hp_eq, hDt₂]; linarith [hmax_sub, hpos]
        linarith [hupper, hnonneg_term, show W < M by dsimp [M]; linarith]
  have hDx : D x ≤ 0 := (hx_star_max ⟨ht₁.le, ht₂.le⟩).trans hDx_star
  dsimp [D, ell] at hDx
  linarith

/-- Unified Păltănea barrier estimate for positive linear functionals fixing `1` and `id` at `x`. -/
theorem abs_apply_sub_le_ditzianTotikModulus_of_barrier (L : C(unitInterval, ℝ) →ₚ[ℝ] ℝ)
    {x : unitInterval} (h1 : L 1 = 1)
    (hid : L (ContinuousMap.restrict unitInterval (.id ℝ)) = x)
    {φ : unitInterval → ℝ}
    (hφ_pos : ∀ y : unitInterval, 0 < (y : ℝ) → (y : ℝ) < 1 → 0 < φ y)
    {ψ : C(unitInterval, ℝ)}
    (hψ : ∀ (y : unitInterval) (u : ℝ) (hu1 : (y : ℝ) + u ∈ unitInterval)
      (hu2 : (y : ℝ) - u ∈ unitInterval),
      0 < (y : ℝ) → (y : ℝ) < 1 → 0 < u →
      u ^ 2 / φ y ^ 2 ≤ ψ ⟨(y : ℝ) + u, hu1⟩ - 2 * ψ y + ψ ⟨(y : ℝ) - u, hu2⟩)
    (f : C(unitInterval, ℝ)) {h : ℝ} (hh : 0 < h) :
    |L f - f x| ≤
      (1 + (L ψ - ψ x) / h ^ 2) * ContinuousMap.ditzianTotikModulus φ f h := by
  rcases eq_or_lt_of_le x.property.1 with hx0 | hx0
  · have hx_eq : x = 0 := Subtype.ext hx0.symm
    subst hx_eq
    have hid0 : L (ContinuousMap.restrict unitInterval (.id ℝ)) = 0 := by simpa using hid
    rw [apply_eq_eval_zero_of_fix_one_id L h1 hid0 f,
      apply_eq_eval_zero_of_fix_one_id L h1 hid0 ψ]
    simp only [sub_self, abs_zero, zero_div, add_zero, one_mul]
    exact ContinuousMap.ditzianTotikModulus_nonneg φ f h
  · rcases eq_or_lt_of_le x.property.2 with hx1 | hx1
    · have hx_eq : x = 1 := Subtype.ext hx1
      subst hx_eq
      have hid1 : L (ContinuousMap.restrict unitInterval (.id ℝ)) = 1 := by simpa using hid
      rw [apply_eq_eval_one_of_fix_one_id L h1 hid1 f,
        apply_eq_eval_one_of_fix_one_id L h1 hid1 ψ]
      simp only [sub_self, abs_zero, zero_div, add_zero, one_mul]
      exact ContinuousMap.ditzianTotikModulus_nonneg φ f h
    · suffices hone_side : ∀ g : C(unitInterval, ℝ),
          L g - g x ≤
            (1 + (L ψ - ψ x) / h ^ 2) * ContinuousMap.ditzianTotikModulus φ g h by
        have hpos := hone_side f
        have hneg := hone_side (-f)
        rw [map_neg, neg_apply, ContinuousMap.ditzianTotikModulus_neg] at hneg
        exact abs_le.mpr ⟨by linarith, hpos⟩
      intro g
      let W : ℝ := ContinuousMap.ditzianTotikModulus φ g h
      let G : C(unitInterval, ℝ) :=
        g - g x • 1 - (W • 1 + (W / h ^ 2) • (ψ - ψ x • 1))
      have hG_eval : ∀ t : unitInterval, G t = g t - g x - W * (1 + (ψ t - ψ x) / h ^ 2) := by
        intro t; simp [G, smul_eq_mul]; ring
      have hsep : ∀ (t₁ t₂ : unitInterval), (t₁ : ℝ) < x → (x : ℝ) < t₂ →
          G t₂ / ((t₂ : ℝ) - x) ≤ -G t₁ / ((x : ℝ) - t₁) := by
        intro t₁ t₂ ht₁ ht₂
        have hch : ((t₂ : ℝ) - x) * G t₁ + ((x : ℝ) - t₁) * G t₂ ≤ 0 := by
          simpa [hG_eval, W] using chord_barrier_le hφ_pos hψ g hh ht₁ ht₂
        rw [div_le_div_iff₀ (sub_pos.mpr ht₂) (sub_pos.mpr ht₁)]
        linarith
      let S_slope : Set ℝ := (fun t₂ : unitInterval ↦ G t₂ / ((t₂ : ℝ) - x)) ''
        {t₂ : unitInterval | (x : ℝ) < t₂}
      have hS_ne : S_slope.Nonempty := ⟨G 1 / (1 - (x : ℝ)), 1, hx1, rfl⟩
      have hS_bdd : BddAbove S_slope := by
        refine ⟨-G 0 / ((x : ℝ) - 0), ?_⟩
        rintro _ ⟨t₂, ht₂, rfl⟩
        exact hsep 0 t₂ hx0 ht₂
      let c : ℝ := sSup S_slope
      have hG_le : G ≤ c • (ContinuousMap.restrict unitInterval (.id ℝ) - .const _ (x : ℝ)) := by
        refine ContinuousMap.le_def.mpr fun t ↦ ?_
        change G t ≤ c * ((t : ℝ) - x)
        rcases lt_trichotomy (t : ℝ) x with hlt | heq | hgt
        · have hc_le : c ≤ -G t / ((x : ℝ) - t) :=
            csSup_le hS_ne (by rintro _ ⟨t₂, ht₂, rfl⟩; exact hsep t t₂ hlt ht₂)
          have hmul := (le_div_iff₀ (sub_pos.mpr hlt)).mp hc_le
          linarith
        · have ht_eq : t = x := Subtype.ext heq
          have hW0 : 0 ≤ W := ContinuousMap.ditzianTotikModulus_nonneg φ g h
          rw [ht_eq, hG_eval]
          simp only [sub_self, zero_div, add_zero, mul_one, mul_zero]
          linarith
        · have hle_c : G t / ((t : ℝ) - x) ≤ c := le_csSup hS_bdd ⟨t, hgt, rfl⟩
          exact (div_le_iff₀ (sub_pos.mpr hgt)).mp hle_c
      have hLG : L G ≤ 0 := by
        have hmon : L G ≤ L (c • (ContinuousMap.restrict unitInterval (.id ℝ) -
            .const _ (x : ℝ))) := L.monotone hG_le
        refine hmon.trans_eq ?_
        rw [map_smul, map_sub,
          show ContinuousMap.const unitInterval (x : ℝ) = (x : ℝ) • 1 by ext; simp,
          map_smul, hid, h1]
        simp [smul_eq_mul]
      have hLG_expand : L G = L g - g x - W * (1 + (L ψ - ψ x) / h ^ 2) := by
        simp only [G, map_sub, map_add, map_smul, h1, smul_eq_mul]
        ring
      linarith

/-- Păltănea's abstract positive-functional bound in terms of the classical second modulus
$\omega_2(f; h)$ and second central moment $L((e_1 - x)^2)$. -/
theorem abs_apply_sub_le_secondModulusOfContinuity (L : C(unitInterval, ℝ) →ₚ[ℝ] ℝ)
    {x : unitInterval} (h1 : L 1 = 1)
    (hid : L (ContinuousMap.restrict unitInterval (.id ℝ)) = x)
    (f : C(unitInterval, ℝ)) {h : ℝ} (hh : 0 < h) :
    |L f - f x| ≤
      (1 + L ((ContinuousMap.restrict unitInterval (.id ℝ) - .const _ (x : ℝ)) ^ 2) /
        (2 * h ^ 2)) * f.secondModulusOfContinuity h := by
  let τ : C(unitInterval, ℝ) := ContinuousMap.restrict unitInterval (.id ℝ)
  let ψ : C(unitInterval, ℝ) := (1 / 2 : ℝ) • (τ ^ 2)
  have hb := abs_apply_sub_le_ditzianTotikModulus_of_barrier L h1 hid
    (φ := fun _ ↦ 1) (fun _ _ _ ↦ one_pos) (ψ := ψ)
    (fun y u hu1 hu2 _ _ _ ↦ by
      simp only [ψ, τ, smul_apply, pow_apply,
        ContinuousMap.restrict_apply, ContinuousMap.id_apply, smul_eq_mul, one_pow, div_one]
      linarith [show (1 / 2 : ℝ) * ((y : ℝ) + u) ^ 2 - 2 * ((1 / 2 : ℝ) * (y : ℝ) ^ 2) +
        (1 / 2 : ℝ) * ((y : ℝ) - u) ^ 2 = u ^ 2 by ring]) f hh
  rw [ContinuousMap.ditzianTotikModulus_const_one] at hb
  have hτ : L τ = x := hid
  have hquad : L ψ - ψ x =
      (1 / 2 : ℝ) * L ((τ - .const _ (x : ℝ)) ^ 2) := by
    have hexp : (τ - .const _ (x : ℝ)) ^ 2 =
        (2 : ℝ) • ψ - (2 * (x : ℝ)) • τ + ((x : ℝ) ^ 2) • (1 : C(unitInterval, ℝ)) := by
      ext t; simp [τ, ψ, smul_eq_mul]; ring
    have hLψ : L ((2 : ℝ) • ψ) = 2 * L ψ := by simp [smul_eq_mul]
    have hLτ : L ((2 * (x : ℝ)) • τ) = 2 * (x : ℝ) * x := by
      rw [map_smul, hτ, smul_eq_mul]
    have hL1 : L (((x : ℝ) ^ 2) • (1 : C(unitInterval, ℝ))) = (x : ℝ) ^ 2 := by
      rw [map_smul, h1, smul_eq_mul, mul_one]
    rw [hexp, map_add, map_sub, hLψ, hLτ, hL1]
    have hψx : ψ x = (1 / 2 : ℝ) * (x : ℝ) ^ 2 := by simp [ψ, τ, smul_eq_mul]
    rw [hψx]
    ring
  refine hb.trans_eq ?_
  rw [hquad]
  congr 1; ring

/-- Păltănea's abstract positive-functional bound in terms of the Jacobi-weighted Ditzian–Totik
modulus $\omega_2^\sigma(f; h)$ and the Shannon entropy defect $L(\Phi) - \Phi(x)$. -/
theorem abs_apply_sub_le_ditzianTotikModulus_jacobiWeight (L : C(unitInterval, ℝ) →ₚ[ℝ] ℝ)
    {x : unitInterval} (h1 : L 1 = 1)
    (hid : L (ContinuousMap.restrict unitInterval (.id ℝ)) = x)
    (f : C(unitInterval, ℝ)) {h : ℝ} (hh : 0 < h) :
    |L f - f x| ≤
      (1 + (L ContinuousMap.shannonEntropyUnitInterval -
        ContinuousMap.shannonEntropyUnitInterval x) / h ^ 2) *
        ContinuousMap.ditzianTotikModulus unitInterval.jacobiWeight f h := by
  refine abs_apply_sub_le_ditzianTotikModulus_of_barrier L h1 hid
    (fun _ hy0 hy1 ↦ unitInterval.jacobiWeight_pos hy0 hy1) ?_ f hh
  intro y u hu1 hu2 hy0 hy1 _
  rw [unitInterval.sq_jacobiWeight]
  have hb := ContinuousMap.shannonEntropyUnitInterval_barrier_le hy0 hy1 hu1 hu2
  linarith

end PaltaneaAbstract

section PaltaneaBernstein

/-- Endpoint interpolation $B_m(f)(0) = f(0)$ of the Bernstein positive linear operator. -/
theorem bernsteinPosLinearMap_apply_zero (m : ℕ) (f : C(unitInterval, ℝ)) :
    bernsteinPosLinearMap m f 0 = f 0 := by
  rw [bernsteinPosLinearMap_def]
  exact bernsteinApproximation.apply_zero m f

/-- Endpoint interpolation $B_m(f)(1) = f(1)$ of the Bernstein positive linear operator for
$m \ne 0$. -/
theorem bernsteinPosLinearMap_apply_one {m : ℕ} (hm : m ≠ 0) (f : C(unitInterval, ℝ)) :
    bernsteinPosLinearMap m f 1 = f 1 := by
  rw [bernsteinPosLinearMap_def]
  exact bernsteinApproximation.apply_one hm f

/-- Reproduction $B_m(\mathrm{id}) = \mathrm{id}$ of the coordinate function on `unitInterval`
for $m \ne 0$. -/
theorem bernsteinPosLinearMap_id {m : ℕ} (hm : m ≠ 0) :
    bernsteinPosLinearMap m (ContinuousMap.restrict unitInterval (.id ℝ)) =
      ContinuousMap.restrict unitInterval (.id ℝ) := by
  ext x
  have hc := bernsteinPosLinearMap_centralMoment_one hm x
  rw [PositiveLinearMap.centralMoment_one, bernsteinPosLinearMap_one,
    one_apply, mul_one, sub_eq_zero] at hc
  exact hc

private noncomputable def evalBernsteinFunctional (m : ℕ) (x : unitInterval) :
    C(unitInterval, ℝ) →ₚ[ℝ] ℝ :=
  { toFun := fun g ↦ bernsteinPosLinearMap m g x
    map_add' := fun g₁ g₂ ↦ by simp
    map_smul' := fun c g ↦ by simp
    monotone' := fun g₁ g₂ hg ↦ (bernsteinPosLinearMap m).monotone hg x }

@[simp]
private lemma evalBernsteinFunctional_apply (m : ℕ) (x : unitInterval)
    (g : C(unitInterval, ℝ)) :
    evalBernsteinFunctional m x g = bernsteinPosLinearMap m g x := rfl

/-- Păltănea's sharp pointwise $\frac{3}{2}$ second-modulus estimate for Bernstein operators:
$|B_m(f)(x) - f(x)| \le \frac{3}{2}\, \omega_2(f; \sigma(x) / \sqrt{m})$ for $m \ge 1$. -/
theorem abs_bernsteinPosLinearMap_sub_le_secondModulusOfContinuity {m : ℕ} (hm : 1 ≤ m)
    (f : C(unitInterval, ℝ)) (x : unitInterval) :
    |bernsteinPosLinearMap m f x - f x| ≤
      (3 / 2 : ℝ) * f.secondModulusOfContinuity (unitInterval.jacobiWeight x / Real.sqrt m) := by
  have hm0 : m ≠ 0 := by omega
  by_cases hσ : unitInterval.jacobiWeight x = 0
  · rcases (unitInterval.jacobiWeight_eq_zero_iff x).mp hσ with hx0 | hx1
    · have hx_eq : x = 0 := Subtype.ext hx0
      subst hx_eq
      rw [bernsteinPosLinearMap_apply_zero, sub_self, abs_zero]
      exact mul_nonneg (by norm_num) (f.secondModulusOfContinuity_nonneg _)
    · have hx_eq : x = 1 := Subtype.ext hx1
      subst hx_eq
      rw [bernsteinPosLinearMap_apply_one hm0, sub_self, abs_zero]
      exact mul_nonneg (by norm_num) (f.secondModulusOfContinuity_nonneg _)
  · have hσ_pos : 0 < unitInterval.jacobiWeight x :=
      lt_of_le_of_ne (unitInterval.jacobiWeight_nonneg x) (Ne.symm hσ)
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    let h : ℝ := unitInterval.jacobiWeight x / Real.sqrt m
    have hh_pos : 0 < h := div_pos hσ_pos (Real.sqrt_pos.mpr hm_pos)
    have hb := PositiveLinearMap.abs_apply_sub_le_secondModulusOfContinuity
      (evalBernsteinFunctional m x) (x := x) (by simp)
      (by simp [bernsteinPosLinearMap_id hm0]) f hh_pos
    change |bernsteinPosLinearMap m f x - f x| ≤
      (1 + (bernsteinPosLinearMap m).centralMoment 2 x / (2 * h ^ 2)) *
        f.secondModulusOfContinuity h at hb
    rw [bernsteinPosLinearMap_centralMoment_two hm0 x] at hb
    have hh_sq : h ^ 2 = (x : ℝ) * (1 - x) / m := by
      dsimp [h]
      rw [div_pow, unitInterval.sq_jacobiWeight, Real.sq_sqrt hm_pos.le]
    refine hb.trans_eq ?_
    rw [← hh_sq]
    have : h ^ 2 ≠ 0 := pow_ne_zero 2 hh_pos.ne'
    congr 1; field_simp; ring

/-- Shannon-entropy Bernstein defect bound $B_m(\Phi)(x) - \Phi(x) \le \frac{1}{m}$ for $m \ge 1$
and $x \in [0, 1]$. -/
theorem bernsteinPosLinearMap_shannonEntropyUnitInterval_sub_le {m : ℕ} (hm : 1 ≤ m)
    (x : unitInterval) :
    bernsteinPosLinearMap m ContinuousMap.shannonEntropyUnitInterval x -
      ContinuousMap.shannonEntropyUnitInterval x ≤ 1 / (m : ℝ) := by
  have hm0 : m ≠ 0 := by omega
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  rcases eq_or_lt_of_le x.property.1 with hx0 | hx0
  · have hx_eq : x = 0 := Subtype.ext hx0.symm
    subst hx_eq
    rw [bernsteinPosLinearMap_apply_zero, sub_self]
    positivity
  · rcases eq_or_lt_of_le x.property.2 with hx1 | hx1
    · have hx_eq : x = 1 := Subtype.ext hx1
      subst hx_eq
      rw [bernsteinPosLinearMap_apply_one hm0, sub_self]
      positivity
    · let Φ := ContinuousMap.shannonEntropyUnitInterval
      let d : C(unitInterval, ℝ) := ContinuousMap.restrict unitInterval (.id ℝ) - .const _ (x : ℝ)
      let c : ℝ := Real.log ((x : ℝ) / (1 - x))
      have h1mx : 0 < 1 - (x : ℝ) := sub_pos.mpr hx1
      have hpt : Φ - Φ x • 1 - c • d ≤ ((1 / ((x : ℝ) * (1 - x))) : ℝ) • (d ^ 2) := by
        refine ContinuousMap.le_def.mpr fun t ↦ ?_
        change Φ t - Φ x * 1 - c * ((t : ℝ) - x) ≤
          (1 / ((x : ℝ) * (1 - x))) * ((t : ℝ) - x) ^ 2
        rcases eq_or_lt_of_le t.property.1 with ht0 | ht0
        · have ht_eq : t = 0 := Subtype.ext ht0.symm
          subst ht_eq
          have hΦ0 : Φ 0 = 0 := ContinuousMap.shannonEntropyUnitInterval_zero
          rw [hΦ0]
          simp only [Φ, c, ContinuousMap.shannonEntropyUnitInterval_apply, Set.Icc.coe_zero,
            mul_one, zero_sub]
          rw [Real.log_div hx0.ne' h1mx.ne',
            show -((x : ℝ) * Real.log x + (1 - x) * Real.log (1 - x)) -
              (Real.log x - Real.log (1 - x)) * -(x : ℝ) = Real.log (1 / (1 - x)) by
              rw [one_div, Real.log_inv]; ring]
          have hlog := Real.log_le_sub_one_of_pos (one_div_pos.mpr h1mx)
          refine hlog.trans_eq ?_
          have : (x : ℝ) ≠ 0 := hx0.ne'
          have : 1 - (x : ℝ) ≠ 0 := h1mx.ne'
          field_simp; ring
        · rcases eq_or_lt_of_le t.property.2 with ht1 | ht1
          · have ht_eq : t = 1 := Subtype.ext ht1
            subst ht_eq
            have hΦ1 : Φ 1 = 0 := ContinuousMap.shannonEntropyUnitInterval_one
            rw [hΦ1]
            simp only [Φ, c, ContinuousMap.shannonEntropyUnitInterval_apply, Set.Icc.coe_one,
              mul_one]
            rw [Real.log_div hx0.ne' h1mx.ne',
              show 0 - ((x : ℝ) * Real.log x + (1 - x) * Real.log (1 - x)) -
                (Real.log x - Real.log (1 - x)) * (1 - x) = Real.log (1 / (x : ℝ)) by
                rw [one_div, Real.log_inv]; ring]
            have hlog := Real.log_le_sub_one_of_pos (one_div_pos.mpr hx0)
            refine hlog.trans_eq ?_
            have : (x : ℝ) ≠ 0 := hx0.ne'
            have : 1 - (x : ℝ) ≠ 0 := h1mx.ne'
            field_simp
          · have h1mt : 0 < 1 - (t : ℝ) := sub_pos.mpr ht1
            simp only [Φ, c, ContinuousMap.shannonEntropyUnitInterval_apply, mul_one]
            have hid : (t : ℝ) * Real.log t + (1 - t) * Real.log (1 - t) -
                ((x : ℝ) * Real.log x + (1 - x) * Real.log (1 - x)) -
                Real.log ((x : ℝ) / (1 - x)) * ((t : ℝ) - x) =
                (t : ℝ) * Real.log ((t : ℝ) / x) +
                  (1 - t) * Real.log ((1 - (t : ℝ)) / (1 - x)) := by
              rw [Real.log_div hx0.ne' h1mx.ne', Real.log_div ht0.ne' hx0.ne',
                Real.log_div h1mt.ne' h1mx.ne']
              ring
            rw [hid]
            have l1 := mul_le_mul_of_nonneg_left
              (Real.log_le_sub_one_of_pos (div_pos ht0 hx0)) ht0.le
            have l2 := mul_le_mul_of_nonneg_left
              (Real.log_le_sub_one_of_pos (div_pos h1mt h1mx)) h1mt.le
            refine (add_le_add l1 l2).trans_eq ?_
            have : (x : ℝ) ≠ 0 := hx0.ne'
            have : 1 - (x : ℝ) ≠ 0 := h1mx.ne'
            field_simp; ring
      have hmon : bernsteinPosLinearMap m (Φ - Φ x • 1 - c • d) x ≤
          bernsteinPosLinearMap m (((1 / ((x : ℝ) * (1 - x))) : ℝ) • (d ^ 2)) x :=
        (bernsteinPosLinearMap m).monotone hpt x
      have hd0 : bernsteinPosLinearMap m d x = 0 := by
        simpa [d, PositiveLinearMap.centralMoment_def] using
          bernsteinPosLinearMap_centralMoment_one hm0 x
      have hd2 : bernsteinPosLinearMap m (d ^ 2) x = (x : ℝ) * (1 - x) / m := by
        simpa [d, PositiveLinearMap.centralMoment_def] using
          bernsteinPosLinearMap_centralMoment_two hm0 x
      simp only [map_sub, map_smul, sub_apply, smul_apply,
        bernsteinPosLinearMap_one, one_apply, smul_eq_mul, mul_one, hd0,
        mul_zero, sub_zero, hd2] at hmon
      refine hmon.trans_eq ?_
      have : (x : ℝ) * (1 - x) ≠ 0 := (mul_pos hx0 h1mx).ne'
      field_simp

/-- Păltănea's uniform Ditzian–Totik bound $\|B_m(f) - f\|_{C([0, 1])} \le
2\, \omega_2^\sigma(f; 1 / \sqrt{m})$ for $m \ge 1$. -/
theorem norm_bernsteinPosLinearMap_sub_le_two_mul_ditzianTotikModulus {m : ℕ} (hm : 1 ≤ m)
    (f : C(unitInterval, ℝ)) :
    ‖bernsteinPosLinearMap m f - f‖ ≤
      2 * ContinuousMap.ditzianTotikModulus unitInterval.jacobiWeight f (1 / Real.sqrt m) := by
  have hm0 : m ≠ 0 := by omega
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  let h : ℝ := 1 / Real.sqrt m
  have hh_pos : 0 < h := one_div_pos.mpr (Real.sqrt_pos.mpr hm_pos)
  refine (ContinuousMap.norm_le _ (mul_nonneg zero_le_two
    (ContinuousMap.ditzianTotikModulus_nonneg _ f h))).mpr fun x ↦ ?_
  rw [sub_apply, Real.norm_eq_abs]
  have hb := PositiveLinearMap.abs_apply_sub_le_ditzianTotikModulus_jacobiWeight
    (evalBernsteinFunctional m x) (x := x) (by simp)
    (by simp [bernsteinPosLinearMap_id hm0]) f hh_pos
  change |bernsteinPosLinearMap m f x - f x| ≤
    (1 + (bernsteinPosLinearMap m ContinuousMap.shannonEntropyUnitInterval x -
      ContinuousMap.shannonEntropyUnitInterval x) / h ^ 2) *
      ContinuousMap.ditzianTotikModulus unitInterval.jacobiWeight f h at hb
  have hdef := bernsteinPosLinearMap_shannonEntropyUnitInterval_sub_le hm x
  have hh_sq : h ^ 2 = 1 / (m : ℝ) := by
    dsimp [h]; rw [div_pow, one_pow, Real.sq_sqrt hm_pos.le]
  have hcoef : 1 + (bernsteinPosLinearMap m ContinuousMap.shannonEntropyUnitInterval x -
      ContinuousMap.shannonEntropyUnitInterval x) / h ^ 2 ≤ 2 := by
    have hdiv : (bernsteinPosLinearMap m ContinuousMap.shannonEntropyUnitInterval x -
        ContinuousMap.shannonEntropyUnitInterval x) / h ^ 2 ≤ 1 :=
      (div_le_one (sq_pos_of_pos hh_pos)).mpr (hh_sq ▸ hdef)
    linarith
  exact hb.trans (mul_le_mul_of_nonneg_right hcoef
    (ContinuousMap.ditzianTotikModulus_nonneg _ f h))

/-- Corollary form $\|B_m(f) - f\|_{C([0, 1])} \le \frac{5}{2}\, \omega_2^\sigma(f; 1 / \sqrt{m})$
for $m \ge 1$. -/
theorem norm_bernsteinPosLinearMap_sub_le_five_halves_mul_ditzianTotikModulus {m : ℕ} (hm : 1 ≤ m)
    (f : C(unitInterval, ℝ)) :
    ‖bernsteinPosLinearMap m f - f‖ ≤
      (5 / 2 : ℝ) *
        ContinuousMap.ditzianTotikModulus unitInterval.jacobiWeight f (1 / Real.sqrt m) :=
  (norm_bernsteinPosLinearMap_sub_le_two_mul_ditzianTotikModulus hm f).trans
    (mul_le_mul_of_nonneg_right (by norm_num)
      (ContinuousMap.ditzianTotikModulus_nonneg _ f _))

end PaltaneaBernstein

end PositiveLinearMap
