module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# Degenerate Diffusion Weights and Hardy-Type Integrability on the Unit Interval

This module develops the one-dimensional theory of degenerate diffusion weights
$\sigma \colon \mathbb{R} \to \mathbb{R}$ vanishing at $x = 0$ on $(0, 1]$, proved under standard
Lean axioms (F. Alabau-Boussouira, P. Cannarsa, and G. Fragnelli, *J. Evol. Equ.* 6 (2006),
161--204; P. Cannarsa, P. Martinez, and J. Vancostenoble, *Mem. Amer. Math. Soc.* 239 (2016),
no. 1133):

1. **Weakly and strongly degenerate weight classes**:
   the degeneracy index $K_\sigma = \sup_{x \in (0, 1]} x |\sigma'(x)| / \sigma(x)$
   (`MeasureTheory.degeneracyConst`), the weakly degenerate regime $0 < K_\sigma < 1$
   (`MeasureTheory.IsWeaklyDegenerate`), the strongly degenerate regime $1 \le K_\sigma < 2$
   (`MeasureTheory.IsStronglyDegenerate`), and their union (`MeasureTheory.IsDegenerateWeight`).
2. **Power-law comparison and Hardy-type integrability bounds**:
   monotonicity of $x \mapsto x^{K_\sigma} / \sigma(x)$ on $(0, 1]$, the lower power comparison
   $\sigma(1) x^{K_\sigma} \le \sigma(x)$ on $[0, 1]$, linear upper bounds $\sigma(x) \le M x$ in
   the strongly degenerate case, global integrability of $\sigma^{-1}$ on $(0, 1)$ under weak
   degeneracy, global integrability of $x / \sigma(x)$ on $(0, 1)$ across both regimes, and
   uniform sublinear tail bounds on $x \int_x^1 \sigma(t)^{-1}\,dt$ as $x \to 0^+$.
3. **Power-law benchmark weights and threshold sharpness**:
   the model family $\sigma(x) = c \max(x, 0)^\alpha$ (`MeasureTheory.degPowerWeight`) attaining
   $K_\sigma = \alpha$, inhabiting both regimes, and refuting integrability of $\sigma^{-1}$ at
   the critical threshold $\alpha = 1$.

## Main declarations

* `MeasureTheory.degeneracyConst`, `MeasureTheory.IsWeaklyDegenerate`,
  `MeasureTheory.IsStronglyDegenerate`, `MeasureTheory.IsDegenerateWeight`
* `MeasureTheory.IsDegenerateWeight.monotoneOn_rpow_div`,
  `MeasureTheory.IsDegenerateWeight.mul_rpow_le`,
  `MeasureTheory.IsStronglyDegenerate.exists_le_mul`,
  `MeasureTheory.IsWeaklyDegenerate.integrableOn_inv`,
  `MeasureTheory.IsWeaklyDegenerate.setIntegral_inv_le`,
  `MeasureTheory.IsDegenerateWeight.integrableOn_div`,
  `MeasureTheory.IsDegenerateWeight.setIntegral_div_le`,
  `MeasureTheory.IsDegenerateWeight.exists_mul_setIntegral_inv_Ioo_le`
* `MeasureTheory.degPowerWeight`, `MeasureTheory.degeneracyConst_degPowerWeight`,
  `MeasureTheory.isWeaklyDegenerate_degPowerWeight`,
  `MeasureTheory.isStronglyDegenerate_degPowerWeight`,
  `MeasureTheory.not_integrableOn_inv_degPowerWeight_one`

## References

* Ben Bakary Junior Siriki, Adama Coulibaly, *Boundary Stabilization of a Degenerate
  Euler-Bernoulli Beam under Axial Force and Time Delay*, arXiv:2512.18179 (2025) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal Interval NNReal Topology

namespace MeasureTheory

/-- The degeneracy index `K_σ = sup_{x ∈ (0, 1]} x |σ'(x)| / σ(x)` of a weight `σ : ℝ → ℝ`. -/
def degeneracyConst (σ : ℝ → ℝ) : ℝ :=
  sSup ((fun x ↦ x * |derivWithin σ (Set.Ioc 0 1) x| / σ x) '' Set.Ioc 0 1)

/-- Definitional unfolding lemma for `degeneracyConst`. -/
theorem degeneracyConst_def (σ : ℝ → ℝ) :
    degeneracyConst σ =
      sSup ((fun x ↦ x * |derivWithin σ (Set.Ioc 0 1) x| / σ x) '' Set.Ioc 0 1) := (rfl)

/-- A weight `σ : ℝ → ℝ` is weakly degenerate on `(0, 1)` when `σ 0 = 0`, `σ > 0` on `(0, 1]`,
`σ ∈ C([0, 1]) ∩ C¹((0, 1])`, and `0 < K_σ < 1`. -/
def IsWeaklyDegenerate (σ : ℝ → ℝ) : Prop :=
  σ 0 = 0 ∧ (∀ x ∈ Set.Ioc 0 1, 0 < σ x) ∧ ContinuousOn σ (Set.Icc 0 1) ∧
    ContDiffOn ℝ 1 σ (Set.Ioc 0 1) ∧
    BddAbove ((fun x ↦ x * |derivWithin σ (Set.Ioc 0 1) x| / σ x) '' Set.Ioc 0 1) ∧
    0 < degeneracyConst σ ∧ degeneracyConst σ < 1

/-- Unfolding characterization of `IsWeaklyDegenerate`. -/
@[simp, grind =]
theorem isWeaklyDegenerate_iff (σ : ℝ → ℝ) :
    IsWeaklyDegenerate σ ↔
      σ 0 = 0 ∧ (∀ x ∈ Set.Ioc 0 1, 0 < σ x) ∧ ContinuousOn σ (Set.Icc 0 1) ∧
        ContDiffOn ℝ 1 σ (Set.Ioc 0 1) ∧
        BddAbove ((fun x ↦ x * |derivWithin σ (Set.Ioc 0 1) x| / σ x) '' Set.Ioc 0 1) ∧
        0 < degeneracyConst σ ∧ degeneracyConst σ < 1 :=
  Iff.rfl

/-- A weakly degenerate weight vanishes at `0`. -/
theorem IsWeaklyDegenerate.apply_zero {σ : ℝ → ℝ} (h : IsWeaklyDegenerate σ) : σ 0 = 0 := h.1

/-- A weakly degenerate weight is strictly positive on `(0, 1]`. -/
theorem IsWeaklyDegenerate.pos_of_mem_Ioc {σ : ℝ → ℝ} (h : IsWeaklyDegenerate σ)
    {x : ℝ} (hx : x ∈ Set.Ioc 0 1) : 0 < σ x := h.2.1 x hx

/-- A weakly degenerate weight is continuous on `[0, 1]`. -/
theorem IsWeaklyDegenerate.continuousOn_Icc {σ : ℝ → ℝ} (h : IsWeaklyDegenerate σ) :
    ContinuousOn σ (Set.Icc 0 1) := h.2.2.1

/-- A weakly degenerate weight is `C¹` on `(0, 1]`. -/
theorem IsWeaklyDegenerate.contDiffOn_Ioc {σ : ℝ → ℝ} (h : IsWeaklyDegenerate σ) :
    ContDiffOn ℝ 1 σ (Set.Ioc 0 1) := h.2.2.2.1

/-- For a weakly degenerate weight, `0 < degeneracyConst σ`. -/
theorem IsWeaklyDegenerate.degeneracyConst_pos {σ : ℝ → ℝ} (h : IsWeaklyDegenerate σ) :
    0 < degeneracyConst σ := h.2.2.2.2.2.1

/-- For a weakly degenerate weight, `degeneracyConst σ < 1`. -/
theorem IsWeaklyDegenerate.degeneracyConst_lt_one {σ : ℝ → ℝ} (h : IsWeaklyDegenerate σ) :
    degeneracyConst σ < 1 := h.2.2.2.2.2.2

/-- A weight `σ : ℝ → ℝ` is strongly degenerate on `(0, 1)` when `σ 0 = 0`, `σ > 0` on `(0, 1]`,
`σ ∈ C¹([0, 1])`, and `1 ≤ K_σ < 2`. -/
def IsStronglyDegenerate (σ : ℝ → ℝ) : Prop :=
  σ 0 = 0 ∧ (∀ x ∈ Set.Ioc 0 1, 0 < σ x) ∧ ContDiffOn ℝ 1 σ (Set.Icc 0 1) ∧
    BddAbove ((fun x ↦ x * |derivWithin σ (Set.Ioc 0 1) x| / σ x) '' Set.Ioc 0 1) ∧
    1 ≤ degeneracyConst σ ∧ degeneracyConst σ < 2

/-- Unfolding characterization of `IsStronglyDegenerate`. -/
@[simp, grind =]
theorem isStronglyDegenerate_iff (σ : ℝ → ℝ) :
    IsStronglyDegenerate σ ↔
      σ 0 = 0 ∧ (∀ x ∈ Set.Ioc 0 1, 0 < σ x) ∧ ContDiffOn ℝ 1 σ (Set.Icc 0 1) ∧
        BddAbove ((fun x ↦ x * |derivWithin σ (Set.Ioc 0 1) x| / σ x) '' Set.Ioc 0 1) ∧
        1 ≤ degeneracyConst σ ∧ degeneracyConst σ < 2 :=
  Iff.rfl

/-- A strongly degenerate weight vanishes at `0`. -/
theorem IsStronglyDegenerate.apply_zero {σ : ℝ → ℝ} (h : IsStronglyDegenerate σ) : σ 0 = 0 := h.1

/-- A strongly degenerate weight is strictly positive on `(0, 1]`. -/
theorem IsStronglyDegenerate.pos_of_mem_Ioc {σ : ℝ → ℝ} (h : IsStronglyDegenerate σ)
    {x : ℝ} (hx : x ∈ Set.Ioc 0 1) : 0 < σ x := h.2.1 x hx

/-- A strongly degenerate weight is `C¹` on `[0, 1]`. -/
theorem IsStronglyDegenerate.contDiffOn_Icc {σ : ℝ → ℝ} (h : IsStronglyDegenerate σ) :
    ContDiffOn ℝ 1 σ (Set.Icc 0 1) := h.2.2.1

/-- For a strongly degenerate weight, `1 ≤ degeneracyConst σ`. -/
theorem IsStronglyDegenerate.one_le_degeneracyConst {σ : ℝ → ℝ} (h : IsStronglyDegenerate σ) :
    1 ≤ degeneracyConst σ := h.2.2.2.2.1

/-- For a strongly degenerate weight, `degeneracyConst σ < 2`. -/
theorem IsStronglyDegenerate.degeneracyConst_lt_two {σ : ℝ → ℝ} (h : IsStronglyDegenerate σ) :
    degeneracyConst σ < 2 := h.2.2.2.2.2

/-- A weight `σ : ℝ → ℝ` is degenerate on `(0, 1)` if it is either weakly or strongly
degenerate. -/
def IsDegenerateWeight (σ : ℝ → ℝ) : Prop :=
  IsWeaklyDegenerate σ ∨ IsStronglyDegenerate σ

/-- Unfolding characterization of `IsDegenerateWeight`. -/
@[simp, grind =]
theorem isDegenerateWeight_iff (σ : ℝ → ℝ) :
    IsDegenerateWeight σ ↔ IsWeaklyDegenerate σ ∨ IsStronglyDegenerate σ :=
  Iff.rfl

/-- Every weakly degenerate weight is a degenerate weight. -/
theorem IsWeaklyDegenerate.isDegenerateWeight {σ : ℝ → ℝ} (h : IsWeaklyDegenerate σ) :
    IsDegenerateWeight σ :=
  Or.inl h

/-- Every strongly degenerate weight is a degenerate weight. -/
theorem IsStronglyDegenerate.isDegenerateWeight {σ : ℝ → ℝ} (h : IsStronglyDegenerate σ) :
    IsDegenerateWeight σ :=
  Or.inr h

/-- A weakly degenerate weight is never strongly degenerate. -/
theorem IsWeaklyDegenerate.not_isStronglyDegenerate {σ : ℝ → ℝ} (h : IsWeaklyDegenerate σ) :
    ¬ IsStronglyDegenerate σ := fun hs ↦ by
  linarith [h.degeneracyConst_lt_one, hs.one_le_degeneracyConst]

/-- A strongly degenerate weight is never weakly degenerate. -/
theorem IsStronglyDegenerate.not_isWeaklyDegenerate {σ : ℝ → ℝ} (h : IsStronglyDegenerate σ) :
    ¬ IsWeaklyDegenerate σ := fun hw ↦ hw.not_isStronglyDegenerate h

/-- A degenerate weight vanishes at `0`. -/
theorem IsDegenerateWeight.apply_zero {σ : ℝ → ℝ} (hσ : IsDegenerateWeight σ) : σ 0 = 0 := by
  rcases hσ with h | h
  · exact h.apply_zero
  · exact h.apply_zero

/-- A degenerate weight is strictly positive on `(0, 1]`. -/
theorem IsDegenerateWeight.pos_of_mem_Ioc {σ : ℝ → ℝ} (hσ : IsDegenerateWeight σ)
    {x : ℝ} (hx : x ∈ Set.Ioc 0 1) : 0 < σ x := by
  rcases hσ with h | h
  · exact h.pos_of_mem_Ioc hx
  · exact h.pos_of_mem_Ioc hx

/-- A degenerate weight is strictly positive at `1`. -/
theorem IsDegenerateWeight.apply_one_pos {σ : ℝ → ℝ} (hσ : IsDegenerateWeight σ) : 0 < σ 1 :=
  hσ.pos_of_mem_Ioc ⟨zero_lt_one, le_rfl⟩

/-- A degenerate weight is nonnegative on `[0, 1]`. -/
theorem IsDegenerateWeight.nonneg_of_mem_Icc {σ : ℝ → ℝ} (hσ : IsDegenerateWeight σ)
    {x : ℝ} (hx : x ∈ Set.Icc 0 1) : 0 ≤ σ x := by
  rcases hx.1.eq_or_lt with rfl | hx0
  · exact hσ.apply_zero.ge
  · exact (hσ.pos_of_mem_Ioc ⟨hx0, hx.2⟩).le

/-- A degenerate weight is continuous on `[0, 1]`. -/
theorem IsDegenerateWeight.continuousOn_Icc {σ : ℝ → ℝ} (hσ : IsDegenerateWeight σ) :
    ContinuousOn σ (Set.Icc 0 1) := by
  rcases hσ with h | h
  · exact h.continuousOn_Icc
  · exact h.contDiffOn_Icc.continuousOn

/-- A degenerate weight is `C¹` on `(0, 1]`. -/
theorem IsDegenerateWeight.contDiffOn_Ioc {σ : ℝ → ℝ} (hσ : IsDegenerateWeight σ) :
    ContDiffOn ℝ 1 σ (Set.Ioc 0 1) := by
  rcases hσ with h | h
  · exact h.contDiffOn_Ioc
  · exact h.contDiffOn_Icc.mono Ioc_subset_Icc_self

private theorem IsDegenerateWeight.bddAbove_ratio {σ : ℝ → ℝ} (hσ : IsDegenerateWeight σ) :
    BddAbove ((fun x ↦ x * |derivWithin σ (Set.Ioc 0 1) x| / σ x) '' Set.Ioc 0 1) := by
  rcases hσ with h | h
  · exact h.2.2.2.2.1
  · exact h.2.2.2.1

/-- The degeneracy constant `degeneracyConst σ` is strictly positive. -/
theorem IsDegenerateWeight.degeneracyConst_pos {σ : ℝ → ℝ} (hσ : IsDegenerateWeight σ) :
    0 < degeneracyConst σ := by
  rcases hσ with h | h
  · exact h.degeneracyConst_pos
  · linarith [h.one_le_degeneracyConst]

/-- The degeneracy constant `degeneracyConst σ` is strictly less than `2`. -/
theorem IsDegenerateWeight.degeneracyConst_lt_two {σ : ℝ → ℝ} (hσ : IsDegenerateWeight σ) :
    degeneracyConst σ < 2 := by
  rcases hσ with h | h
  · linarith [h.degeneracyConst_lt_one]
  · exact h.degeneracyConst_lt_two

/-- For every degenerate weight `σ`, `0 < 2 - degeneracyConst σ`. -/
theorem IsDegenerateWeight.two_sub_degeneracyConst_pos {σ : ℝ → ℝ} (hσ : IsDegenerateWeight σ) :
    0 < 2 - degeneracyConst σ :=
  sub_pos.mpr hσ.degeneracyConst_lt_two

/-- Pointwise bound `x * |derivWithin σ (Ioc 0 1) x| ≤ degeneracyConst σ * σ x` on `(0, 1]`. -/
theorem IsDegenerateWeight.mul_abs_derivWithin_le {σ : ℝ → ℝ} (hσ : IsDegenerateWeight σ)
    {x : ℝ} (hx : x ∈ Set.Ioc 0 1) :
    x * |derivWithin σ (Set.Ioc 0 1) x| ≤ degeneracyConst σ * σ x := by
  have hle : x * |derivWithin σ (Set.Ioc 0 1) x| / σ x ≤ degeneracyConst σ :=
    le_csSup hσ.bddAbove_ratio ⟨x, hx, rfl⟩
  exact (div_le_iff₀ (hσ.pos_of_mem_Ioc hx)).mp hle

/-- Pointwise bound `x * |deriv σ x| ≤ degeneracyConst σ * σ x` on `(0, 1)`. -/
theorem IsDegenerateWeight.mul_abs_deriv_le {σ : ℝ → ℝ} (hσ : IsDegenerateWeight σ)
    {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    x * |deriv σ x| ≤ degeneracyConst σ * σ x := by
  have hdw : derivWithin σ (Set.Ioc 0 1) x = deriv σ x :=
    derivWithin_of_mem_nhds (Ioc_mem_nhds hx.1 hx.2)
  rw [← hdw]
  exact hσ.mul_abs_derivWithin_le (Ioo_subset_Ioc_self hx)

/-- Monotonicity of `x ↦ x ^ degeneracyConst σ / σ x` on `(0, 1]`. -/
theorem IsDegenerateWeight.monotoneOn_rpow_div {σ : ℝ → ℝ} (hσ : IsDegenerateWeight σ) :
    MonotoneOn (fun x ↦ x ^ degeneracyConst σ / σ x) (Set.Ioc 0 1) := by
  set K := degeneracyConst σ
  have hcont : ContinuousOn (fun x ↦ x ^ K / σ x) (Set.Ioc 0 1) := by
    refine ContinuousOn.div ?_ (hσ.continuousOn_Icc.mono Ioc_subset_Icc_self) ?_
    · exact ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl hx.1.ne'
    · exact fun x hx ↦ (hσ.pos_of_mem_Ioc hx).ne'
  have hdiff : DifferentiableOn ℝ (fun x ↦ x ^ K / σ x) (interior (Set.Ioc 0 1)) := by
    rw [interior_Ioc]
    intro x hx
    have hd1 : DifferentiableAt ℝ (fun y : ℝ ↦ y ^ K) x :=
      Real.differentiableAt_rpow_const_of_ne K hx.1.ne'
    have hd2 : DifferentiableAt ℝ σ x :=
      ((hσ.contDiffOn_Ioc x (Ioo_subset_Ioc_self hx)).contDiffAt
        (Ioc_mem_nhds hx.1 hx.2)).differentiableAt one_ne_zero
    exact (hd1.div hd2 (hσ.pos_of_mem_Ioc (Ioo_subset_Ioc_self hx)).ne').differentiableWithinAt
  refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 1) hcont hdiff fun x hx ↦ ?_
  rw [interior_Ioc] at hx
  have hx0 : 0 < x := hx.1
  have hσx : 0 < σ x := hσ.pos_of_mem_Ioc (Ioo_subset_Ioc_self hx)
  have hd1 : HasDerivAt (fun y : ℝ ↦ y ^ K) (K * x ^ (K - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx0.ne')
  have hd2 : HasDerivAt σ (deriv σ x) x :=
    (((hσ.contDiffOn_Ioc x (Ioo_subset_Ioc_self hx)).contDiffAt
      (Ioc_mem_nhds hx.1 hx.2)).differentiableAt one_ne_zero).hasDerivAt
  have hd_div : deriv (fun y : ℝ ↦ y ^ K / σ y) x =
      (K * x ^ (K - 1) * σ x - x ^ K * deriv σ x) / σ x ^ 2 :=
    (hd1.div hd2 hσx.ne').deriv
  rw [hd_div]
  refine div_nonneg ?_ (sq_nonneg _)
  have hpow : x ^ K = x ^ (K - 1) * x := by
    conv_lhs => rw [show K = (K - 1) + 1 by ring, Real.rpow_add hx0, Real.rpow_one]
  have hbound : x * deriv σ x ≤ K * σ x :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) hx0.le).trans (hσ.mul_abs_deriv_le hx)
  have hnum : K * x ^ (K - 1) * σ x - x ^ K * deriv σ x =
      x ^ (K - 1) * (K * σ x - x * deriv σ x) := by
    rw [hpow]; ring
  rw [hnum]
  exact mul_nonneg (Real.rpow_nonneg hx0.le _) (sub_nonneg.mpr hbound)

/-- Lower power-law comparison `σ 1 * x ^ degeneracyConst σ ≤ σ x` for `x ∈ [0, 1]`. -/
theorem IsDegenerateWeight.mul_rpow_le {σ : ℝ → ℝ} (hσ : IsDegenerateWeight σ)
    {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    σ 1 * x ^ degeneracyConst σ ≤ σ x := by
  rcases hx.1.eq_or_lt with rfl | hx0
  · simp [Real.zero_rpow hσ.degeneracyConst_pos.ne', hσ.apply_zero]
  · have hmono := hσ.monotoneOn_rpow_div ⟨hx0, hx.2⟩ ⟨zero_lt_one, le_rfl⟩ hx.2
    simp only [Real.one_rpow] at hmono
    have hσx : 0 < σ x := hσ.pos_of_mem_Ioc ⟨hx0, hx.2⟩
    have hσ1 : 0 < σ 1 := hσ.apply_one_pos
    rw [div_le_div_iff₀ hσx hσ1, one_mul, mul_comm] at hmono
    exact hmono

/-- Every strongly degenerate weight satisfies a linear upper bound `σ x ≤ M * x` on `[0, 1]`. -/
theorem IsStronglyDegenerate.exists_le_mul {σ : ℝ → ℝ} (hσ : IsStronglyDegenerate σ) :
    ∃ M > 0, ∀ x ∈ Set.Icc 0 1, σ x ≤ M * x := by
  have hd_cont : ContinuousOn (derivWithin σ (Set.Icc 0 1)) (Set.Icc 0 1) :=
    hσ.contDiffOn_Icc.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hd_cont
  let M_nn : ℝ≥0 := ⟨max C 0 + 1, by positivity⟩
  have hM : 0 < (M_nn : ℝ) := by exact_mod_cast (show (0 : ℝ) < max C 0 + 1 by positivity)
  refine ⟨(M_nn : ℝ), hM, fun x hx ↦ ?_⟩
  have hlip : LipschitzOnWith M_nn σ (Set.Icc 0 1) :=
    (convex_Icc 0 1).lipschitzOnWith_of_nnNorm_derivWithin_le
      (hσ.contDiffOn_Icc.differentiableOn one_ne_zero) fun y hy ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm]
        exact (hC y hy).trans (by change C ≤ max C 0 + 1; linarith [le_max_left C 0])
  have hdist := hlip.dist_le_mul x hx 0 (left_mem_Icc.2 zero_le_one)
  rw [Real.dist_eq, Real.dist_eq, hσ.apply_zero, sub_zero, sub_zero, abs_of_nonneg hx.1] at hdist
  exact (le_abs_self _).trans hdist

/-- For a weakly degenerate weight `σ`, `x ↦ (σ x)⁻¹` is integrable on `(0, 1)`. -/
theorem IsWeaklyDegenerate.integrableOn_inv {σ : ℝ → ℝ} (hσ : IsWeaklyDegenerate σ) :
    IntegrableOn (fun x ↦ (σ x)⁻¹) (Set.Ioo 0 1) volume := by
  set K := degeneracyConst σ
  have hK1 : K < 1 := hσ.degeneracyConst_lt_one
  have hσ1 : 0 < σ 1 := hσ.isDegenerateWeight.apply_one_pos
  have hint_iv : IntervalIntegrable (fun x : ℝ ↦ x ^ (-K)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hint_rpow : IntegrableOn (fun x : ℝ ↦ (σ 1)⁻¹ * x ^ (-K)) (Set.Ioo 0 1) volume :=
    Integrable.const_mul ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hint_iv) _
  have hcont_inv : ContinuousOn (fun x ↦ (σ x)⁻¹) (Set.Ioo 0 1) :=
    (hσ.continuousOn_Icc.mono Ioo_subset_Icc_self).inv₀ fun x hx ↦
      (hσ.isDegenerateWeight.pos_of_mem_Ioc (Ioo_subset_Ioc_self hx)).ne'
  refine hint_rpow.mono' (hcont_inv.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hlow : 0 < σ 1 * x ^ K := mul_pos hσ1 (Real.rpow_pos_of_pos hx.1 K)
  have hle : σ 1 * x ^ K ≤ σ x := hσ.isDegenerateWeight.mul_rpow_le (Ioo_subset_Icc_self hx)
  rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (hlow.trans_le hle).le)]
  calc
    (σ x)⁻¹ ≤ (σ 1 * x ^ K)⁻¹ := inv_anti₀ hlow hle
    _ = (σ 1)⁻¹ * x ^ (-K) := by rw [mul_inv, Real.rpow_neg hx.1.le]

/-- Explicit upper bound on `∫ x in (0, 1), (σ x)⁻¹` for a weakly degenerate weight `σ`. -/
theorem IsWeaklyDegenerate.setIntegral_inv_le {σ : ℝ → ℝ} (hσ : IsWeaklyDegenerate σ) :
    ∫ x in Set.Ioo (0 : ℝ) 1, (σ x)⁻¹ ≤ 1 / (σ 1 * (1 - degeneracyConst σ)) := by
  set K := degeneracyConst σ
  have hK1 : K < 1 := hσ.degeneracyConst_lt_one
  have hσ1 : 0 < σ 1 := hσ.isDegenerateWeight.apply_one_pos
  have hint_iv : IntervalIntegrable (fun x : ℝ ↦ x ^ (-K)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hint_rpow : IntegrableOn (fun x : ℝ ↦ (σ 1)⁻¹ * x ^ (-K)) (Set.Ioo 0 1) volume :=
    Integrable.const_mul ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hint_iv) _
  have hmono : ∫ x in Set.Ioo (0 : ℝ) 1, (σ x)⁻¹ ≤
      ∫ x in Set.Ioo (0 : ℝ) 1, (σ 1)⁻¹ * x ^ (-K) := by
    refine setIntegral_mono_on hσ.integrableOn_inv hint_rpow measurableSet_Ioo fun x hx ↦ ?_
    have hlow : 0 < σ 1 * x ^ K := mul_pos hσ1 (Real.rpow_pos_of_pos hx.1 K)
    have hle : σ 1 * x ^ K ≤ σ x := hσ.isDegenerateWeight.mul_rpow_le (Ioo_subset_Icc_self hx)
    calc
      (σ x)⁻¹ ≤ (σ 1 * x ^ K)⁻¹ := inv_anti₀ hlow hle
      _ = (σ 1)⁻¹ * x ^ (-K) := by rw [mul_inv, Real.rpow_neg hx.1.le]
  have heval : ∫ x in Set.Ioo (0 : ℝ) 1, (σ 1)⁻¹ * x ^ (-K) = 1 / (σ 1 * (1 - K)) := by
    rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl (by linarith))]
    have h1 : -K + 1 = 1 - K := by ring
    rw [h1, Real.one_rpow, Real.zero_rpow (sub_ne_zero.mpr (ne_of_gt hK1)), sub_zero]
    field_simp
  exact hmono.trans_eq heval

/-- For every degenerate weight `σ`, `x ↦ x / σ x` is integrable on `(0, 1)`. -/
theorem IsDegenerateWeight.integrableOn_div {σ : ℝ → ℝ} (hσ : IsDegenerateWeight σ) :
    IntegrableOn (fun x ↦ x / σ x) (Set.Ioo 0 1) volume := by
  set K := degeneracyConst σ
  have hK2 : K < 2 := hσ.degeneracyConst_lt_two
  have hσ1 : 0 < σ 1 := hσ.apply_one_pos
  have hint_iv : IntervalIntegrable (fun x : ℝ ↦ x ^ (1 - K)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hint_rpow : IntegrableOn (fun x : ℝ ↦ (σ 1)⁻¹ * x ^ (1 - K)) (Set.Ioo 0 1) volume :=
    Integrable.const_mul ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hint_iv) _
  have hcont_div : ContinuousOn (fun x ↦ x / σ x) (Set.Ioo 0 1) :=
    continuousOn_id.div (hσ.continuousOn_Icc.mono Ioo_subset_Icc_self) fun x hx ↦
      (hσ.pos_of_mem_Ioc (Ioo_subset_Ioc_self hx)).ne'
  refine hint_rpow.mono' (hcont_div.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hlow : 0 < σ 1 * x ^ K := mul_pos hσ1 (Real.rpow_pos_of_pos hx.1 K)
  have hle : σ 1 * x ^ K ≤ σ x := hσ.mul_rpow_le (Ioo_subset_Icc_self hx)
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hx.1.le (hlow.trans_le hle).le)]
  calc
    x / σ x ≤ x / (σ 1 * x ^ K) := div_le_div_of_nonneg_left hx.1.le hlow hle
    _ = (σ 1)⁻¹ * x ^ (1 - K) := by
          rw [Real.rpow_sub hx.1, Real.rpow_one, div_eq_mul_inv, mul_inv]
          ring

/-- Explicit upper bound on `∫ x in (0, 1), x / σ x` for every degenerate weight `σ`. -/
theorem IsDegenerateWeight.setIntegral_div_le {σ : ℝ → ℝ} (hσ : IsDegenerateWeight σ) :
    ∫ x in Set.Ioo (0 : ℝ) 1, x / σ x ≤ 1 / (σ 1 * (2 - degeneracyConst σ)) := by
  set K := degeneracyConst σ
  have hK2 : K < 2 := hσ.degeneracyConst_lt_two
  have hσ1 : 0 < σ 1 := hσ.apply_one_pos
  have hint_iv : IntervalIntegrable (fun x : ℝ ↦ x ^ (1 - K)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hint_rpow : IntegrableOn (fun x : ℝ ↦ (σ 1)⁻¹ * x ^ (1 - K)) (Set.Ioo 0 1) volume :=
    Integrable.const_mul ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hint_iv) _
  have hmono : ∫ x in Set.Ioo (0 : ℝ) 1, x / σ x ≤
      ∫ x in Set.Ioo (0 : ℝ) 1, (σ 1)⁻¹ * x ^ (1 - K) := by
    refine setIntegral_mono_on hσ.integrableOn_div hint_rpow measurableSet_Ioo fun x hx ↦ ?_
    have hlow : 0 < σ 1 * x ^ K := mul_pos hσ1 (Real.rpow_pos_of_pos hx.1 K)
    have hle : σ 1 * x ^ K ≤ σ x := hσ.mul_rpow_le (Ioo_subset_Icc_self hx)
    calc
      x / σ x ≤ x / (σ 1 * x ^ K) := div_le_div_of_nonneg_left hx.1.le hlow hle
      _ = (σ 1)⁻¹ * x ^ (1 - K) := by
            rw [Real.rpow_sub hx.1, Real.rpow_one, div_eq_mul_inv, mul_inv]
            ring
  have heval : ∫ x in Set.Ioo (0 : ℝ) 1, (σ 1)⁻¹ * x ^ (1 - K) = 1 / (σ 1 * (2 - K)) := by
    rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl (by linarith))]
    have h1 : 1 - K + 1 = 2 - K := by ring
    rw [h1, Real.one_rpow, Real.zero_rpow (sub_ne_zero.mpr (ne_of_gt hK2)), sub_zero]
    field_simp
  exact hmono.trans_eq heval

/-- Uniform power-law decay of `x * ∫ t in (x, 1), (σ t)⁻¹` as `x → 0⁺` across both weak and
strong degeneracy: there exist `C > 0` and `β > 0` such that
`x * ∫ t in Ioo x 1, (σ t)⁻¹ ≤ C * x ^ β` for every `x ∈ (0, 1]`. -/
theorem IsDegenerateWeight.exists_mul_setIntegral_inv_Ioo_le {σ : ℝ → ℝ}
    (hσ : IsDegenerateWeight σ) :
    ∃ C β : ℝ, 0 < C ∧ 0 < β ∧ ∀ x ∈ Set.Ioc (0 : ℝ) 1,
      x * ∫ t in Set.Ioo x 1, (σ t)⁻¹ ≤ C * x ^ β := by
  set K := degeneracyConst σ
  set p : ℝ := (max K 1 + 2) / 2 with hp_def
  have hp1 : 1 < p := by
    have h1 : (1 : ℝ) ≤ max K 1 := le_max_right K 1
    linarith [hp_def]
  have hp2 : p < 2 := by
    have hm : max K 1 < 2 := max_lt hσ.degeneracyConst_lt_two one_lt_two
    linarith [hp_def]
  have hKp : K ≤ p := by
    have h1 : K ≤ max K 1 := le_max_left K 1
    have h2 : max K 1 < 2 := max_lt hσ.degeneracyConst_lt_two one_lt_two
    linarith [hp_def]
  have hσ1 : 0 < σ 1 := hσ.apply_one_pos
  refine ⟨1 / (σ 1 * (p - 1)), 2 - p, by positivity, by linarith, fun x hx ↦ ?_⟩
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · simp only [Ioo_self, Measure.restrict_empty, integral_zero_measure, mul_zero, Real.one_rpow,
      mul_one]
    positivity
  have hint_inv : IntegrableOn (fun t ↦ (σ t)⁻¹) (Set.Ioo x 1) volume := by
    have hcont : ContinuousOn (fun t ↦ (σ t)⁻¹) (Set.Icc x 1) :=
      (hσ.continuousOn_Icc.mono (Icc_subset_Icc hx.1.le le_rfl)).inv₀ fun t ht ↦
        (hσ.pos_of_mem_Ioc ⟨hx.1.trans_le ht.1, ht.2⟩).ne'
    exact (hcont.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hzero_not_mem : (0 : ℝ) ∉ uIcc x 1 := by
    rw [uIcc_of_le hlt.le]
    exact fun h0 ↦ hx.1.not_ge h0.1
  have hint_iv : IntervalIntegrable (fun t : ℝ ↦ t ^ (-p)) volume x 1 :=
    intervalIntegral.intervalIntegrable_rpow (Or.inr hzero_not_mem)
  have hint_rpow : IntegrableOn (fun t : ℝ ↦ (σ 1)⁻¹ * t ^ (-p)) (Set.Ioo x 1) volume :=
    Integrable.const_mul ((intervalIntegrable_iff_integrableOn_Ioo_of_le hlt.le).mp hint_iv) _
  have hmono : ∫ t in Set.Ioo x 1, (σ t)⁻¹ ≤ ∫ t in Set.Ioo x 1, (σ 1)⁻¹ * t ^ (-p) := by
    refine setIntegral_mono_on hint_inv hint_rpow measurableSet_Ioo fun t ht ↦ ?_
    have ht0 : 0 < t := hx.1.trans ht.1
    have htp : t ^ p ≤ t ^ K := Real.rpow_le_rpow_of_exponent_ge ht0 ht.2.le hKp
    have hlow : 0 < σ 1 * t ^ p := mul_pos hσ1 (Real.rpow_pos_of_pos ht0 p)
    have hle : σ 1 * t ^ p ≤ σ t :=
      (mul_le_mul_of_nonneg_left htp hσ1.le).trans (hσ.mul_rpow_le ⟨ht0.le, ht.2.le⟩)
    calc
      (σ t)⁻¹ ≤ (σ 1 * t ^ p)⁻¹ := inv_anti₀ hlow hle
      _ = (σ 1)⁻¹ * t ^ (-p) := by rw [mul_inv, Real.rpow_neg ht0.le]
  have heval : ∫ t in Set.Ioo x 1, (σ 1)⁻¹ * t ^ (-p) ≤
      x ^ (1 - p) / (σ 1 * (p - 1)) := by
    rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hlt.le,
      integral_rpow (Or.inr ⟨by linarith, hzero_not_mem⟩)]
    have h1 : -p + 1 = -(p - 1) := by ring
    have h2 : 1 - p = -(p - 1) := by ring
    rw [h1, h2, Real.one_rpow]
    have hdiv : (1 - x ^ (-(p - 1))) / -(p - 1) = (x ^ (-(p - 1)) - 1) / (p - 1) := by
      have hne : p - 1 ≠ 0 := by linarith
      field_simp; ring
    rw [hdiv]
    have hle1 : (x ^ (-(p - 1)) - 1) / (p - 1) ≤ x ^ (-(p - 1)) / (p - 1) :=
      div_le_div_of_nonneg_right (by linarith) (by linarith)
    exact (mul_le_mul_of_nonneg_left hle1 (inv_nonneg.mpr hσ1.le)).trans_eq (by ring)
  have hmul := mul_le_mul_of_nonneg_left (hmono.trans heval) hx.1.le
  refine hmul.trans_eq ?_
  have hxpow : x * x ^ (1 - p) = x ^ (2 - p) := by
    conv_rhs => rw [show 2 - p = 1 + (1 - p) by ring, Real.rpow_add hx.1, Real.rpow_one]
  calc
    x * (x ^ (1 - p) / (σ 1 * (p - 1)))
      = (1 / (σ 1 * (p - 1))) * (x * x ^ (1 - p)) := by ring
    _ = 1 / (σ 1 * (p - 1)) * x ^ (2 - p) := by rw [hxpow]

/-- Benchmark power-law degenerate weight `x ↦ c * max x 0 ^ α`. -/
def degPowerWeight (c α : ℝ) (x : ℝ) : ℝ :=
  c * max x 0 ^ α

/-- Definitional unfolding lemma for `degPowerWeight`. -/
theorem degPowerWeight_def (c α : ℝ) : degPowerWeight c α = fun x ↦ c * max x 0 ^ α := (rfl)

/-- Evaluation formula for `degPowerWeight`. -/
@[simp, grind =]
theorem degPowerWeight_apply (c α x : ℝ) : degPowerWeight c α x = c * max x 0 ^ α := (rfl)

/-- For `0 ≤ x`, `degPowerWeight c α x = c * x ^ α`. -/
theorem degPowerWeight_of_nonneg (c α : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    degPowerWeight c α x = c * x ^ α := by
  simp [max_eq_left hx]

private lemma derivWithin_degPowerWeight_Ioc {c α : ℝ} {x : ℝ} (hx : x ∈ Set.Ioc 0 1) :
    derivWithin (degPowerWeight c α) (Set.Ioc 0 1) x = c * (α * x ^ (α - 1)) := by
  have h1 : derivWithin (degPowerWeight c α) (Set.Ioc 0 1) x =
      derivWithin (fun y : ℝ ↦ c * y ^ α) (Set.Ioc 0 1) x :=
    derivWithin_congr (fun y hy ↦ degPowerWeight_of_nonneg c α hy.1.le)
      (degPowerWeight_of_nonneg c α hx.1.le)
  rw [h1]
  have hd : HasDerivAt (fun y : ℝ ↦ c * y ^ α) (c * (α * x ^ (α - 1))) x :=
    (Real.hasDerivAt_rpow_const (Or.inl hx.1.ne')).const_mul c
  exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ioc 0 1 x hx)

private lemma degPowerWeight_ratio_eq {c α : ℝ} (hc : 0 < c) (hα : 0 < α) {x : ℝ}
    (hx : x ∈ Set.Ioc 0 1) :
    x * |derivWithin (degPowerWeight c α) (Set.Ioc 0 1) x| / degPowerWeight c α x = α := by
  rw [derivWithin_degPowerWeight_Ioc hx, degPowerWeight_of_nonneg c α hx.1.le,
    abs_of_nonneg (mul_nonneg hc.le (mul_nonneg hα.le (Real.rpow_nonneg hx.1.le _)))]
  have hxpow : x * x ^ (α - 1) = x ^ α := by
    conv_rhs => rw [show α = 1 + (α - 1) by ring, Real.rpow_add hx.1, Real.rpow_one]
  have hnum : x * (c * (α * x ^ (α - 1))) = α * (c * x ^ α) := by
    calc
      x * (c * (α * x ^ (α - 1))) = c * α * (x * x ^ (α - 1)) := by ring
      _ = α * (c * x ^ α) := by rw [hxpow]; ring
  rw [hnum, mul_div_cancel_right₀ _ (mul_pos hc (Real.rpow_pos_of_pos hx.1 α)).ne']

/-- The degeneracy constant of `degPowerWeight c α` equals `α` for `c > 0` and `α > 0`. -/
theorem degeneracyConst_degPowerWeight {c α : ℝ} (hc : 0 < c) (hα : 0 < α) :
    degeneracyConst (degPowerWeight c α) = α := by
  rw [degeneracyConst_def]
  have himg : (fun x ↦ x * |derivWithin (degPowerWeight c α) (Set.Ioc 0 1) x| /
      degPowerWeight c α x) '' Set.Ioc 0 1 = {α} := by
    ext y
    simp only [mem_image, mem_singleton_iff]
    refine ⟨?_, fun hy ↦ ⟨1, ⟨zero_lt_one, le_rfl⟩,
      (degPowerWeight_ratio_eq hc hα ⟨zero_lt_one, le_rfl⟩).trans hy.symm⟩⟩
    rintro ⟨x, hx, rfl⟩
    exact degPowerWeight_ratio_eq hc hα hx
  rw [himg, csSup_singleton]

/-- For `c > 0` and `0 < α < 1`, `degPowerWeight c α` is weakly degenerate. -/
theorem isWeaklyDegenerate_degPowerWeight {c α : ℝ} (hc : 0 < c) (hα0 : 0 < α) (hα1 : α < 1) :
    IsWeaklyDegenerate (degPowerWeight c α) := by
  rw [isWeaklyDegenerate_iff, degeneracyConst_degPowerWeight hc hα0]
  refine ⟨by simp [Real.zero_rpow hα0.ne'], ?_, ?_, ?_, ?_, hα0, hα1⟩
  · intro x hx
    rw [degPowerWeight_of_nonneg c α hx.1.le]
    exact mul_pos hc (Real.rpow_pos_of_pos hx.1 α)
  · exact (continuous_const.mul ((continuous_id.max continuous_const).rpow_const
      (fun _ ↦ Or.inr hα0.le))).continuousOn
  · refine (ContDiffOn.const_smul (c := c)
      (contDiffOn_id.rpow_const_of_ne (s := Set.Ioc 0 1) (p := α) fun x hx ↦ hx.1.ne')).congr ?_
    intro x hx
    exact degPowerWeight_of_nonneg c α hx.1.le
  · refine ⟨α, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact (degPowerWeight_ratio_eq hc hα0 hx).le

/-- For `c > 0` and `1 ≤ α < 2`, `degPowerWeight c α` is strongly degenerate. -/
theorem isStronglyDegenerate_degPowerWeight {c α : ℝ} (hc : 0 < c) (hα1 : 1 ≤ α) (hα2 : α < 2) :
    IsStronglyDegenerate (degPowerWeight c α) := by
  have hα0 : 0 < α := lt_of_lt_of_le zero_lt_one hα1
  rw [isStronglyDegenerate_iff, degeneracyConst_degPowerWeight hc hα0]
  refine ⟨by simp [Real.zero_rpow hα0.ne'], ?_, ?_, ?_, hα1, hα2⟩
  · intro x hx
    rw [degPowerWeight_of_nonneg c α hx.1.le]
    exact mul_pos hc (Real.rpow_pos_of_pos hx.1 α)
  · have hcd : ContDiff ℝ 1 (fun x : ℝ ↦ c * x ^ α) := by
      rw [contDiff_one_iff_deriv]
      refine ⟨fun x ↦ (Real.hasDerivAt_rpow_const (Or.inr hα1)).const_mul c |>.differentiableAt, ?_⟩
      have hderiv_eq : deriv (fun x : ℝ ↦ c * x ^ α) = fun x : ℝ ↦ c * (α * x ^ (α - 1)) :=
        funext fun x ↦ ((Real.hasDerivAt_rpow_const (Or.inr hα1)).const_mul c).deriv
      rw [hderiv_eq]
      exact continuous_const.mul (continuous_const.mul
        (continuous_id.rpow_const fun _ ↦ Or.inr (sub_nonneg.mpr hα1)))
    exact hcd.contDiffOn.congr fun x hx ↦ degPowerWeight_of_nonneg c α hx.1
  · refine ⟨α, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact (degPowerWeight_ratio_eq hc hα0 hx).le

/-- Sharpness of `degeneracyConst σ < 1`: for `α = 1`, `(degPowerWeight c 1)⁻¹` is not
integrable on `(0, 1)`. -/
theorem not_integrableOn_inv_degPowerWeight_one {c : ℝ} (hc : 0 < c) :
    ¬ IntegrableOn (fun x ↦ (degPowerWeight c 1 x)⁻¹) (Set.Ioo 0 1) volume := by
  intro hint
  have hcongr : IntegrableOn (fun x : ℝ ↦ c⁻¹ * x⁻¹) (Set.Ioo 0 1) volume := by
    refine hint.congr_fun (fun x hx ↦ ?_) measurableSet_Ioo
    dsimp only
    rw [degPowerWeight_of_nonneg c 1 hx.1.le, Real.rpow_one, mul_inv]
  have hinv : IntegrableOn (fun x : ℝ ↦ x⁻¹) (Set.Ioo 0 1) volume := by
    rw [IntegrableOn]
    simpa [hc.ne'] using hcongr.const_mul c
  have hnot := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).symm.trans
    intervalIntegrable_inv_iff
  rcases hnot.mp hinv with h0 | hmem
  · norm_num at h0
  · exact hmem (by simp)

end MeasureTheory
