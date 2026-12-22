/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Seminorm.Norm

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Convex.Hessian
import TauCeti.Analysis.InnerProductSpace.Positive.Basic

/-!
# Regular Norms, Conjugate Seminorms, and Local-to-Global Smoothness

Foundational theory for definite real seminorms (`PaperLib.NormedSpace.IsNorm`), multiplicative
equivalence (`PaperLib.NormedSpace.WithinFactor`), conjugate norms
(`PaperLib.NormedSpace.dualSeminorm`), the three equivalent characterizations of `α`-smoothness for
`C¹` convex functions (`PaperLib.NormedSpace.convex_smooth_tfae`), and local-to-global
Lipschitz-gradient theorems (`PaperLib.NormedSpace.dualSeminorm_gradient_sub_le_of_local_quad` and
open-dense/coordinate variants).

## Main declarations

* `PaperLib.NormedSpace.IsNorm`, `PaperLib.NormedSpace.WithinFactor`,
  `PaperLib.NormedSpace.IsNorm.exists_bounds_norm`, `PaperLib.NormedSpace.IsNorm.continuous`,
  `PaperLib.NormedSpace.IsNorm.isCompact_closedBall`,
  `PaperLib.NormedSpace.IsNorm.tendsto_atTop`: definiteness, equivalence, and finite-dimensional
  bounds.
* `PaperLib.NormedSpace.dualSeminorm`, `PaperLib.NormedSpace.dualSeminormSeminorm`,
  `PaperLib.NormedSpace.abs_inner_le_mul_dualSeminorm`,
  `PaperLib.NormedSpace.abs_inner_gradient_sq_le`,
  `PaperLib.NormedSpace.dualSeminorm_gradient_sq_le`,
  `PaperLib.NormedSpace.inner_gradient_sq_self`: conjugate norms, duality pairing, and gradient
  self-bounds / Euler identity.
* `PaperLib.NormedSpace.convex_smooth_tfae`,
  `PaperLib.NormedSpace.convex_inner_gradient_sub_le_iff_dualSeminorm_gradient_sub_le`,
  `PaperLib.NormedSpace.convex_quad_upper_bound_iff_dualSeminorm_gradient_sub_le`,
  `PaperLib.NormedSpace.convex_quad_upper_bound_iff_inner_gradient_sub_le`:
  equivalence of the three `α`-smoothness conditions.
* `PaperLib.NormedSpace.dualSeminorm_gradient_sub_le_of_local_quad`,
  `PaperLib.NormedSpace.dualSeminorm_gradient_sub_le_of_local_quad_on_open_dense`,
  `PaperLib.NormedSpace.dualSeminorm_gradient_sub_le_of_local_quad_nonzero_blocks`,
  `PaperLib.NormedSpace.dualSeminorm_gradient_sub_le_of_local_quad_nonzero_coords`: local-to-global
  Lipschitz-gradient criteria on open convex and open dense domains.

## References

* Anatoli Juditsky, Arkadi Nemirovski, *Aggregating regular norms*, arXiv:2210.16664 (2022)
  (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set
open scoped Convolution InnerProductSpace Topology ContDiff

namespace PaperLib.NormedSpace

private theorem seminorm_sum_le {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    (p : Seminorm ℝ E) (s : Finset ι) (f : ι → E) :
    p (∑ i ∈ s, f i) ≤ ∑ i ∈ s, p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (map_add_le_add p _ _).trans (add_le_add_right ih _)

private theorem piLp_norm_le_sum {K : ℕ} {E : Fin K → Type*} [∀ i, NormedAddCommGroup (E i)]
    (x : PiLp 2 E) : ‖x‖ ≤ ∑ i : Fin K, ‖x.ofLp i‖ := by
  have hsq : ‖x‖ ^ 2 ≤ (∑ i : Fin K, ‖x.ofLp i‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simpa [Real.norm_eq_abs, sq_abs] using
      Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun i ↦ ‖x.ofLp i‖)
        fun _ _ ↦ norm_nonneg _
  exact le_of_sq_le_sq hsq (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)

/-! ### Definite seminorms and multiplicative equivalence -/

section Defs

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A real seminorm `p` is a norm (`IsNorm p`) when `p x = 0` forces `x = 0`. -/
def IsNorm (p : Seminorm ℝ E) : Prop := ∀ x : E, p x = 0 → x = 0

/-- Definitional characterization of `PaperLib.NormedSpace.IsNorm`. -/
theorem isNorm_def (p : Seminorm ℝ E) : IsNorm p ↔ ∀ x : E, p x = 0 → x = 0 := Iff.rfl

@[grind =]
theorem isNorm_iff (p : Seminorm ℝ E) : IsNorm p ↔ ∀ x : E, p x = 0 → x = 0 := Iff.rfl

/-- A definite seminorm is strictly positive on every nonzero vector. -/
theorem IsNorm.pos_of_ne_zero {p : Seminorm ℝ E} (hp : IsNorm p) {x : E} (hx : x ≠ 0) :
    0 < p x := (apply_nonneg p x).lt_of_ne' fun h ↦ hx (hp x h)

/-- A definite seminorm vanishes precisely at zero. -/
theorem IsNorm.eq_zero_iff {p : Seminorm ℝ E} (hp : IsNorm p) {x : E} : p x = 0 ↔ x = 0 :=
  ⟨hp x, fun h ↦ h ▸ map_zero p⟩

/-- Pullback of a definite seminorm along an injective linear map is definite. -/
theorem IsNorm.comp_injective {F : Type*} [AddCommGroup F] [Module ℝ F]
    {p : Seminorm ℝ E} (hp : IsNorm p) {L : F →ₗ[ℝ] E} (hL : Function.Injective L) :
    IsNorm (p.comp L) := fun x hx ↦ hL <| by rw [map_zero]; exact hp (L x) hx

/-- Two seminorms `p` and `q` are equivalent within factor `α ≥ 1` if
`α⁻¹ * q x ≤ p x ≤ α * q x` for every `x`. -/
def WithinFactor (α : ℝ) (p q : Seminorm ℝ E) : Prop :=
  1 ≤ α ∧ ∀ x : E, α⁻¹ * q x ≤ p x ∧ p x ≤ α * q x

/-- Definitional characterization of `PaperLib.NormedSpace.WithinFactor`. -/
theorem withinFactor_def (α : ℝ) (p q : Seminorm ℝ E) :
    WithinFactor α p q ↔ 1 ≤ α ∧ ∀ x : E, α⁻¹ * q x ≤ p x ∧ p x ≤ α * q x := Iff.rfl

@[grind =]
theorem withinFactor_iff (α : ℝ) (p q : Seminorm ℝ E) :
    WithinFactor α p q ↔ 1 ≤ α ∧ ∀ x : E, α⁻¹ * q x ≤ p x ∧ p x ≤ α * q x := Iff.rfl

/-- Reflexivity of `PaperLib.NormedSpace.WithinFactor` with factor `1`. -/
theorem WithinFactor.refl (p : Seminorm ℝ E) : WithinFactor 1 p p :=
  ⟨le_rfl, fun _ ↦ by simp⟩

/-- Symmetry of `PaperLib.NormedSpace.WithinFactor`. -/
theorem WithinFactor.symm {α : ℝ} {p q : Seminorm ℝ E} (h : WithinFactor α p q) :
    WithinFactor α q p := by
  have hα : 0 < α := lt_of_lt_of_le zero_lt_one h.1
  refine ⟨h.1, fun x ↦ ?_⟩
  obtain ⟨h1, h2⟩ := h.2 x
  have hupper : q x ≤ α * p x := by
    have hm := mul_le_mul_of_nonneg_left h1 hα.le
    rwa [← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul] at hm
  exact ⟨(inv_mul_le_iff₀ hα).2 h2, hupper⟩

/-- Transitivity of `PaperLib.NormedSpace.WithinFactor`, multiplying the factors. -/
theorem WithinFactor.trans {α β : ℝ} {p q r : Seminorm ℝ E}
    (hpq : WithinFactor α p q) (hqr : WithinFactor β q r) :
    WithinFactor (α * β) p r := by
  have hα : 0 < α := lt_of_lt_of_le zero_lt_one hpq.1
  refine ⟨one_le_mul_of_one_le_of_one_le hpq.1 hqr.1, fun x ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hpq.2 x
  obtain ⟨h3, h4⟩ := hqr.2 x
  refine ⟨?_, (h2.trans (mul_le_mul_of_nonneg_left h4 hα.le)).trans_eq (mul_assoc _ _ _).symm⟩
  calc (α * β)⁻¹ * r x = α⁻¹ * (β⁻¹ * r x) := by rw [mul_inv_rev, mul_comm β⁻¹, mul_assoc]
    _ ≤ α⁻¹ * q x := mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 hα.le)
    _ ≤ p x := h1

/-- Monotonicity of `PaperLib.NormedSpace.WithinFactor` in the factor `α`. -/
theorem WithinFactor.mono {α β : ℝ} {p q : Seminorm ℝ E}
    (h : WithinFactor α p q) (hαβ : α ≤ β) : WithinFactor β p q := by
  have hα : 0 < α := lt_of_lt_of_le zero_lt_one h.1
  refine ⟨h.1.trans hαβ, fun x ↦ ?_⟩
  obtain ⟨h1, h2⟩ := h.2 x
  have hq : 0 ≤ q x := apply_nonneg q x
  exact ⟨(mul_le_mul_of_nonneg_right (inv_anti₀ hα hαβ) hq).trans h1,
    h2.trans (mul_le_mul_of_nonneg_right hαβ hq)⟩

/-- Multiplicatively equivalent seminorms are simultaneously definite. -/
theorem WithinFactor.isNorm_iff {α : ℝ} {p q : Seminorm ℝ E} (h : WithinFactor α p q) :
    IsNorm p ↔ IsNorm q := by
  have hα : 0 < α := lt_of_lt_of_le zero_lt_one h.1
  refine ⟨fun hp x hqx ↦ hp x (le_antisymm ((h.2 x).2.trans (by rw [hqx, mul_zero]))
    (apply_nonneg p x)), fun hq x hpx ↦ hq x (le_antisymm
    (nonpos_of_mul_nonpos_right ((h.2 x).1.trans_eq hpx) (inv_pos.2 hα)) (apply_nonneg q x))⟩

/-- Multiplicative equivalence is preserved under pullback along a linear map. -/
theorem WithinFactor.comp {F : Type*} [AddCommGroup F] [Module ℝ F]
    {α : ℝ} {p q : Seminorm ℝ E} (h : WithinFactor α p q) (L : F →ₗ[ℝ] E) :
    WithinFactor α (p.comp L) (q.comp L) := ⟨h.1, fun x ↦ h.2 (L x)⟩

end Defs

section NormSeminorm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The ambient norm `normSeminorm ℝ E` is definite. -/
theorem isNorm_normSeminorm : IsNorm (normSeminorm ℝ E) := fun _ hx ↦ norm_eq_zero.1 hx

end NormSeminorm

section FiniteDimensionalNorm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem exists_upper_bound_norm (p : Seminorm ℝ E) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : E, p x ≤ C * ‖x‖ := by
  let b := Module.finBasis ℝ E
  let φ : E →L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) := b.equivFun.toLinearMap.toContinuousLinearMap
  refine ⟨‖φ‖ * (∑ i, p (b i)) + 1, by positivity, fun x ↦ ?_⟩
  have hrepr : ∑ i, φ x i • b i = x := by
    change ∑ i, b.equivFun x i • b i = x; simp [Module.Basis.equivFun_apply]
  calc p x = p (∑ i, φ x i • b i) := by rw [hrepr]
    _ ≤ ∑ i, p (φ x i • b i) := seminorm_sum_le p _ _
    _ = ∑ i, |φ x i| * p (b i) := by simp [map_smul_eq_mul, Real.norm_eq_abs]
    _ ≤ ∑ i, (‖φ‖ * ‖x‖) * p (b i) := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right ((norm_le_pi_norm (φ x) i).trans (φ.le_opNorm x))
          (apply_nonneg p _)
    _ = (‖φ‖ * ∑ i, p (b i)) * ‖x‖ := by rw [← Finset.mul_sum]; ring
    _ ≤ (‖φ‖ * (∑ i, p (b i)) + 1) * ‖x‖ := by nlinarith [norm_nonneg x]

private theorem continuous_seminorm (p : Seminorm ℝ E) : Continuous (p : E → ℝ) := by
  obtain ⟨C, hC, hle⟩ := exists_upper_bound_norm p
  refine Metric.continuous_iff.2 fun x ε hε ↦ ⟨ε / C, div_pos hε hC, fun y hy ↦ ?_⟩
  rw [Real.dist_eq, abs_lt]
  have hxy : p (y - x) < ε := by
    calc p (y - x) ≤ C * ‖y - x‖ := hle (y - x)
      _ < C * (ε / C) := mul_lt_mul_of_pos_left (by simpa [dist_eq_norm] using hy) hC
      _ = ε := mul_div_cancel₀ ε hC.ne'
  have h1 : p y - p x ≤ p (y - x) :=
    sub_le_iff_le_add.2 (by simpa [sub_add_cancel] using map_add_le_add p (y - x) x)
  have h2 : p x - p y ≤ p (y - x) := sub_le_iff_le_add.2 (by
    rw [← map_neg_eq_map p (y - x), neg_sub]
    simpa [sub_add_cancel] using map_add_le_add p (x - y) y)
  exact ⟨by linarith, by linarith⟩

/-- Every definite seminorm on a finite-dimensional real normed space is equivalent to the
ambient norm. -/
theorem IsNorm.exists_bounds_norm {p : Seminorm ℝ E} (hp : IsNorm p) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x : E, c * ‖x‖ ≤ p x ∧ p x ≤ C * ‖x‖ := by
  obtain ⟨C, hC, hupper⟩ := exists_upper_bound_norm p
  by_cases hE : Nontrivial E
  · have hne : (Metric.sphere (0 : E) 1).Nonempty :=
      _root_.NormedSpace.sphere_nonempty.2 zero_le_one
    obtain ⟨x₀, hx₀, hmin⟩ :=
      (isCompact_sphere (0 : E) 1).exists_isMinOn hne (continuous_seminorm p).continuousOn
    have hx₀_ne : x₀ ≠ 0 := fun h ↦ by
      rw [mem_sphere_zero_iff_norm, h, norm_zero] at hx₀; norm_num at hx₀
    refine ⟨p x₀, C, hp.pos_of_ne_zero hx₀_ne, hC, fun x ↦ ⟨?_, hupper x⟩⟩
    by_cases hx : x = 0
    · simp [hx]
    · have hunit : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : E) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_nonneg (norm_nonneg x), inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]
      have hle : p x₀ ≤ p (‖x‖⁻¹ • x) := hmin hunit
      rw [map_smul_eq_mul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg x),
        le_inv_mul_iff₀ (norm_pos_iff.2 hx)] at hle
      linarith
  · rw [not_nontrivial_iff_subsingleton] at hE
    refine ⟨1, C, one_pos, hC, fun x ↦ ?_⟩; simp [Subsingleton.elim x 0]

/-- Every definite seminorm on a finite-dimensional real normed space is continuous. -/
theorem IsNorm.continuous {p : Seminorm ℝ E} (_hp : IsNorm p) : Continuous (p : E → ℝ) :=
  continuous_seminorm p

/-- Every closed ball of a definite seminorm on a finite-dimensional real normed space is
compact. -/
theorem IsNorm.isCompact_closedBall {p : Seminorm ℝ E} (hp : IsNorm p) (x : E) (r : ℝ) :
    IsCompact (p.closedBall x r) := by
  obtain ⟨c, _, hc, _, hbounds⟩ := hp.exists_bounds_norm
  have hclosed : IsClosed (p.closedBall x r) :=
    isClosed_le ((continuous_seminorm p).comp (continuous_id.sub continuous_const)) continuous_const
  refine (ProperSpace.isCompact_closedBall x (r / c)).of_isClosed_subset hclosed fun y hy ↦ ?_
  rw [Metric.mem_closedBall, dist_eq_norm, le_div_iff₀' hc]
  exact (hbounds (y - x)).1.trans hy

/-- A definite seminorm on a finite-dimensional real normed space tends to `+∞` along
`cocompact E`. -/
theorem IsNorm.tendsto_atTop {p : Seminorm ℝ E} (hp : IsNorm p) :
    Tendsto (p : E → ℝ) (cocompact E) atTop := by
  obtain ⟨c, _, hc, _, hbounds⟩ := hp.exists_bounds_norm
  exact tendsto_atTop_mono (fun x ↦ (hbounds x).1) (tendsto_norm_cocompact_atTop.const_mul_atTop hc)

end FiniteDimensionalNorm

/-! ### Conjugate (dual) seminorm and gradient bounds -/

section DualSeminormDef

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The conjugate (dual) seminorm of `p` with respect to the real inner product `⟪·, ·⟫_ℝ`,
defined by `sup {⟪x, y⟫_ℝ | p x ≤ 1}`. -/
noncomputable def dualSeminorm (p : Seminorm ℝ E) (y : E) : ℝ :=
  sSup ((fun x : E ↦ ⟪x, y⟫_ℝ) '' {x : E | p x ≤ 1})

/-- Definitional formula for `PaperLib.NormedSpace.dualSeminorm`. -/
theorem dualSeminorm_def (p : Seminorm ℝ E) (y : E) :
    dualSeminorm p y = sSup ((fun x : E ↦ ⟪x, y⟫_ℝ) '' {x : E | p x ≤ 1}) := by
  rw [dualSeminorm]

/-- The dual seminorm of `0` is `0`. -/
@[simp]
theorem dualSeminorm_zero (p : Seminorm ℝ E) : dualSeminorm p 0 = 0 := by
  have himg : ((fun x : E ↦ ⟪x, (0 : E)⟫_ℝ) '' {x : E | p x ≤ 1}) = {0} := by
    ext r; simp only [mem_image, mem_ofPred_eq, inner_zero_right, mem_singleton_iff]
    exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨0, by simp, h.symm⟩⟩
  rw [dualSeminorm, himg, csSup_singleton]

end DualSeminormDef

section DualSeminormFD

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem dualSeminorm_image_nonempty (p : Seminorm ℝ E) (y : E) :
    ((fun x : E ↦ ⟪x, y⟫_ℝ) '' {x : E | p x ≤ 1}).Nonempty :=
  ⟨0, 0, by simp, inner_zero_left y⟩

private theorem dualSeminorm_image_bddAbove {p : Seminorm ℝ E} (hp : IsNorm p) (y : E) :
    BddAbove ((fun x : E ↦ ⟪x, y⟫_ℝ) '' {x : E | p x ≤ 1}) := by
  obtain ⟨c, _, hc, _, hbounds⟩ := hp.exists_bounds_norm
  refine ⟨c⁻¹ * ‖y‖, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hnx : ‖x‖ ≤ c⁻¹ := by
    calc ‖x‖ ≤ c⁻¹ * p x := (le_inv_mul_iff₀ hc).2 (by simpa [mul_comm] using (hbounds x).1)
      _ ≤ c⁻¹ * 1 := mul_le_mul_of_nonneg_left hx (inv_nonneg.2 hc.le)
      _ = c⁻¹ := mul_one _
  exact (real_inner_le_norm x y).trans (mul_le_mul_of_nonneg_right hnx (norm_nonneg y))

/-- The dual seminorm of a definite seminorm is nonnegative. -/
theorem dualSeminorm_nonneg {p : Seminorm ℝ E} (hp : IsNorm p) (y : E) :
    0 ≤ dualSeminorm p y :=
  le_csSup (dualSeminorm_image_bddAbove hp y) ⟨0, by simp, inner_zero_left y⟩

/-- Characterization of upper bounds on `dualSeminorm p y` over the unit ball of `p`. -/
theorem dualSeminorm_le_iff {p : Seminorm ℝ E} (hp : IsNorm p) {y : E} {r : ℝ} :
    dualSeminorm p y ≤ r ↔ ∀ x : E, p x ≤ 1 → ⟪x, y⟫_ℝ ≤ r := by
  refine ⟨fun h x hx ↦ (le_csSup (dualSeminorm_image_bddAbove hp y) ⟨x, hx, rfl⟩).trans h,
    fun h ↦ csSup_le (dualSeminorm_image_nonempty p y) ?_⟩
  rintro _ ⟨x, hx, rfl⟩; exact h x hx

/-- Duality inequality `|⟪x, y⟫_ℝ| ≤ p x * dualSeminorm p y`. -/
theorem abs_inner_le_mul_dualSeminorm {p : Seminorm ℝ E} (hp : IsNorm p) (x y : E) :
    |⟪x, y⟫_ℝ| ≤ p x * dualSeminorm p y := by
  by_cases hx : x = 0
  · simp [hx]
  · have hpx : 0 < p x := hp.pos_of_ne_zero hx
    have hunit : p ((p x)⁻¹ • x) ≤ 1 := by
      rw [map_smul_eq_mul, Real.norm_eq_abs, abs_inv, abs_of_pos hpx, inv_mul_cancel₀ hpx.ne']
    have hunit_neg : p (-((p x)⁻¹ • x)) ≤ 1 := by rwa [map_neg_eq_map]
    have hpos : ⟪(p x)⁻¹ • x, y⟫_ℝ ≤ dualSeminorm p y :=
      le_csSup (dualSeminorm_image_bddAbove hp y) ⟨(p x)⁻¹ • x, hunit, rfl⟩
    have hneg : ⟪-((p x)⁻¹ • x), y⟫_ℝ ≤ dualSeminorm p y :=
      le_csSup (dualSeminorm_image_bddAbove hp y) ⟨-((p x)⁻¹ • x), hunit_neg, rfl⟩
    rw [real_inner_smul_left, inv_mul_le_iff₀ hpx] at hpos
    rw [inner_neg_left, real_inner_smul_left, neg_le] at hneg
    have hneg' : -(p x * dualSeminorm p y) ≤ ⟪x, y⟫_ℝ := by
      calc -(p x * dualSeminorm p y) = p x * (-dualSeminorm p y) := by ring
        _ ≤ p x * ((p x)⁻¹ * ⟪x, y⟫_ℝ) := mul_le_mul_of_nonneg_left hneg hpx.le
        _ = ⟪x, y⟫_ℝ := mul_inv_cancel_left₀ hpx.ne' _
    exact abs_le.2 ⟨hneg', hpos⟩

/-- Characterization of upper bounds `dualSeminorm p y ≤ r` for `0 ≤ r` via all vectors. -/
theorem dualSeminorm_le_iff_forall {p : Seminorm ℝ E} (hp : IsNorm p) {y : E} {r : ℝ}
    (hr : 0 ≤ r) : dualSeminorm p y ≤ r ↔ ∀ x : E, ⟪x, y⟫_ℝ ≤ r * p x := by
  refine ⟨fun h x ↦ ?_, fun h ↦ (dualSeminorm_le_iff hp).2 fun x hx ↦ (h x).trans
    (by simpa using mul_le_mul_of_nonneg_left hx hr)⟩
  calc ⟪x, y⟫_ℝ ≤ |⟪x, y⟫_ℝ| := le_abs_self _
    _ ≤ p x * dualSeminorm p y := abs_inner_le_mul_dualSeminorm hp x y
    _ ≤ p x * r := mul_le_mul_of_nonneg_left h (apply_nonneg p x)
    _ = r * p x := mul_comm _ _

/-- Positive homogeneity of `dualSeminorm p`. -/
theorem dualSeminorm_smul {p : Seminorm ℝ E} (hp : IsNorm p) (c : ℝ) (y : E) :
    dualSeminorm p (c • y) = |c| * dualSeminorm p y := by
  by_cases hc : c = 0
  · simp [hc]
  · have hbound : ∀ (a : ℝ) (z : E), dualSeminorm p (a • z) ≤ |a| * dualSeminorm p z :=
        fun a z ↦ (dualSeminorm_le_iff hp).2 fun x hx ↦ by
      rw [real_inner_smul_right]
      calc a * ⟪x, z⟫_ℝ ≤ |a * ⟪x, z⟫_ℝ| := le_abs_self _
        _ = |a| * |⟪x, z⟫_ℝ| := abs_mul _ _
        _ ≤ |a| * (p x * dualSeminorm p z) :=
            mul_le_mul_of_nonneg_left (abs_inner_le_mul_dualSeminorm hp x z) (abs_nonneg a)
        _ ≤ |a| * (1 * dualSeminorm p z) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hx (dualSeminorm_nonneg hp z)) (abs_nonneg a)
        _ = |a| * dualSeminorm p z := by rw [one_mul]
    refine le_antisymm (hbound c y) ?_
    have hle := hbound c⁻¹ (c • y)
    rw [inv_smul_smul₀ hc, abs_inv] at hle
    exact (le_inv_mul_iff₀ (abs_pos.2 hc)).1 hle

/-- Triangle inequality for `dualSeminorm p`. -/
theorem dualSeminorm_add_le {p : Seminorm ℝ E} (hp : IsNorm p) (y₁ y₂ : E) :
    dualSeminorm p (y₁ + y₂) ≤ dualSeminorm p y₁ + dualSeminorm p y₂ := by
  refine (dualSeminorm_le_iff hp).2 fun x hx ↦ ?_
  rw [inner_add_right]
  exact add_le_add (le_csSup (dualSeminorm_image_bddAbove hp y₁) ⟨x, hx, rfl⟩)
    (le_csSup (dualSeminorm_image_bddAbove hp y₂) ⟨x, hx, rfl⟩)

/-- The dual seminorm of a definite seminorm vanishes only at zero. -/
theorem dualSeminorm_eq_zero_iff {p : Seminorm ℝ E} (hp : IsNorm p) {y : E} :
    dualSeminorm p y = 0 ↔ y = 0 := by
  refine ⟨fun h ↦ by_contra fun hy ↦ ?_, fun h ↦ by rw [h, dualSeminorm_zero]⟩
  have hnorm : ‖y‖ ^ 2 ≤ 0 := by
    calc ‖y‖ ^ 2 = ⟪y, y⟫_ℝ := (real_inner_self_eq_norm_sq y).symm
      _ ≤ |⟪y, y⟫_ℝ| := le_abs_self _
      _ ≤ p y * dualSeminorm p y := abs_inner_le_mul_dualSeminorm hp y y
      _ = 0 := by rw [h, mul_zero]
  linarith [sq_pos_of_pos (norm_pos_iff.2 hy)]

/-- The dual of the Euclidean norm `normSeminorm ℝ E` is the Euclidean norm itself. -/
theorem dualSeminorm_normSeminorm (y : E) : dualSeminorm (normSeminorm ℝ E) y = ‖y‖ := by
  refine le_antisymm ((dualSeminorm_le_iff isNorm_normSeminorm).2 fun x hx ↦
    (real_inner_le_norm x y).trans
      (by simpa using mul_le_mul_of_nonneg_right hx (norm_nonneg y))) ?_
  by_cases hy : y = 0
  · simp [hy]
  · have hunit : normSeminorm ℝ E (‖y‖⁻¹ • y) ≤ 1 := by
      simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 hy)]
    have hle := le_csSup (dualSeminorm_image_bddAbove isNorm_normSeminorm y)
      ⟨‖y‖⁻¹ • y, hunit, rfl⟩
    dsimp only at hle
    rwa [real_inner_smul_left, real_inner_self_eq_norm_sq, sq,
      inv_mul_cancel_left₀ (norm_ne_zero_iff.2 hy)] at hle

/-- Pointwise larger norms have pointwise smaller dual norms. -/
theorem dualSeminorm_antitone {p q : Seminorm ℝ E} (hp : IsNorm p) (hq : IsNorm q)
    (hpq : ∀ x : E, p x ≤ q x) (y : E) : dualSeminorm q y ≤ dualSeminorm p y :=
  (dualSeminorm_le_iff hq).2 fun x hx ↦
    le_csSup (dualSeminorm_image_bddAbove hp y) ⟨x, (hpq x).trans hx, rfl⟩

/-- The conjugate norm of a definite seminorm bundled as a `Seminorm ℝ E`. -/
noncomputable def dualSeminormSeminorm (p : Seminorm ℝ E) (hp : IsNorm p) : Seminorm ℝ E :=
  Seminorm.of (dualSeminorm p) (dualSeminorm_add_le hp) fun c y ↦ by
    simpa [Real.norm_eq_abs] using dualSeminorm_smul hp c y

@[simp]
theorem dualSeminormSeminorm_apply (p : Seminorm ℝ E) (hp : IsNorm p) (y : E) :
    dualSeminormSeminorm p hp y = dualSeminorm p y := by
  rw [dualSeminormSeminorm]; rfl

/-- The conjugate `Seminorm` of a definite seminorm is itself definite. -/
theorem isNorm_dualSeminormSeminorm (p : Seminorm ℝ E) (hp : IsNorm p) :
    IsNorm (dualSeminormSeminorm p hp) := fun _ hy ↦ (dualSeminorm_eq_zero_iff hp).1 hy

end DualSeminormFD

section GradientSqBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Directional self-bound for the gradient of a differentiable seminorm square:
`|⟪∇ (p ·)², h⟫_ℝ| ≤ 2 * p x * p h`. -/
theorem abs_inner_gradient_sq_le (p : Seminorm ℝ E) {x : E}
    (hdiff : DifferentiableAt ℝ (fun z : E ↦ (p z) ^ 2) x) (h : E) :
    |⟪gradient (fun z : E ↦ (p z) ^ 2) x, h⟫_ℝ| ≤ 2 * p x * p h := by
  have hupper : ∀ v : E, ⟪gradient (fun z : E ↦ (p z) ^ 2) x, v⟫_ℝ ≤ 2 * p x * p v := fun v ↦ by
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have hφ : HasDerivAt (fun t : ℝ ↦ (p (x + t • v)) ^ 2)
        ⟪gradient (fun z : E ↦ (p z) ^ 2) x, v⟫_ℝ 0 := by
      have hcomp := (hdiff.hasGradientAt.hasFDerivAt).comp_hasDerivAt_of_eq 0 hline (by simp)
      simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using hcomp
    have hlim : Tendsto (fun t : ℝ ↦ 2 * p x * p v + t * (p v) ^ 2) (𝓝[>] 0)
        (𝓝 (2 * p x * p v)) := by
      have hc : Continuous fun t : ℝ ↦ 2 * p x * p v + t * (p v) ^ 2 := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto_of_tendsto hφ.tendsto_slope_zero_right hlim ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [zero_add, zero_smul, add_zero, smul_eq_mul]
    have htri : p (x + t • v) ≤ p x + t * p v :=
      (map_add_le_add p x (t • v)).trans_eq
        (by rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos ht])
    have hsq := pow_le_pow_left₀ (apply_nonneg p _) htri 2
    rw [inv_mul_le_iff₀ ht]; nlinarith
  rw [abs_le]
  have := hupper (-h); rw [inner_neg_right, map_neg_eq_map] at this
  exact ⟨by linarith, hupper h⟩

/-- Euler homogeneity identity for the gradient of a differentiable seminorm square:
`⟪∇ (p ·)² x, x⟫_ℝ = 2 * (p x) ^ 2`. -/
theorem inner_gradient_sq_self (p : Seminorm ℝ E) {x : E}
    (hdiff : DifferentiableAt ℝ (fun z : E ↦ (p z) ^ 2) x) :
    ⟪gradient (fun z : E ↦ (p z) ^ 2) x, x⟫_ℝ = 2 * (p x) ^ 2 := by
  have hline : HasDerivAt (fun t : ℝ ↦ t • x) x 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
  have h1 : HasDerivAt (fun t : ℝ ↦ (p (t • x)) ^ 2)
      ⟪gradient (fun z : E ↦ (p z) ^ 2) x, x⟫_ℝ 1 := by
    have hcomp := (hdiff.hasGradientAt.hasFDerivAt).comp_hasDerivAt_of_eq 1 hline
      (one_smul ℝ x).symm
    simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using hcomp
  have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 * (p x) ^ 2) (2 * (p x) ^ 2) 1 := by
    simpa using ((hasDerivAt_pow 2 (1 : ℝ)).mul_const ((p x) ^ 2))
  rw [show (fun t : ℝ ↦ (p (t • x)) ^ 2) = fun t : ℝ ↦ t ^ 2 * (p x) ^ 2 from
    funext fun t ↦ by rw [map_smul_eq_mul, Real.norm_eq_abs, mul_pow, sq_abs]] at h1
  exact h1.unique h2

/-- Dual-norm self-bound for the gradient of a differentiable norm square:
`dualSeminorm p (∇ (p ·)² x) ≤ 2 * p x`. -/
theorem dualSeminorm_gradient_sq_le [FiniteDimensional ℝ E] {p : Seminorm ℝ E} (hp : IsNorm p)
    {x : E} (hdiff : DifferentiableAt ℝ (fun z : E ↦ (p z) ^ 2) x) :
    dualSeminorm p (gradient (fun z : E ↦ (p z) ^ 2) x) ≤ 2 * p x :=
  (dualSeminorm_le_iff_forall hp (by positivity)).2 fun h ↦ by
    rw [real_inner_comm]; exact (le_abs_self _).trans (abs_inner_gradient_sq_le p hdiff h)

end GradientSqBounds

/-! ### Lemma `simplem`: Characterizations of `α`-smoothness on open convex domains -/

section SmoothEquiv

private lemma mem_segment_add_smul {E : Type*} [AddCommGroup E] [Module ℝ E]
    {x h : E} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    x + t • h ∈ segment ℝ x (x + h) := by
  refine ⟨1 - t, t, sub_nonneg.2 ht.2, ht.1, sub_add_cancel 1 t, ?_⟩
  rw [smul_add, sub_smul, one_smul]; abel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem isPositive_inner_le_of_quad_le {p : Seminorm ℝ E} (hp : IsNorm p)
    {H : E →ₗ[ℝ] E} (hH : H.IsPositive) {α : ℝ}
    (hquad : ∀ v : E, ⟪v, H v⟫_ℝ ≤ α * (p v) ^ 2) (u v : E) :
    ⟪u, H v⟫_ℝ ≤ α * p u * p v := by
  by_cases hu : u = 0; · simp [hu]
  by_cases hv : v = 0; · simp [hv]
  have hpu := hp.pos_of_ne_zero hu
  have hpv := hp.pos_of_ne_zero hv
  have hcs := hH.two_mul_re_inner_le ((p u)⁻¹ • u) ((p v)⁻¹ • v)
  simp only [RCLike.re_to_real, map_smul, real_inner_smul_left, real_inner_smul_right] at hcs
  have h1 : (p u)⁻¹ * ((p u)⁻¹ * ⟪u, H u⟫_ℝ) ≤ α :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hquad u) (inv_nonneg.2 hpu.le))
      (inv_nonneg.2 hpu.le)).trans_eq (by field_simp [hpu.ne'])
  have h2 : (p v)⁻¹ * ((p v)⁻¹ * ⟪v, H v⟫_ℝ) ≤ α :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hquad v) (inv_nonneg.2 hpv.le))
      (inv_nonneg.2 hpv.le)).trans_eq (by field_simp [hpv.ne'])
  have hmul := mul_le_mul_of_nonneg_left (show (p u)⁻¹ * ((p v)⁻¹ * ⟪u, H v⟫_ℝ) ≤ α by linarith)
    (mul_pos hpu hpv).le
  rw [show p u * p v * ((p u)⁻¹ * ((p v)⁻¹ * ⟪u, H v⟫_ℝ)) = ⟪u, H v⟫_ℝ by
    field_simp [hpu.ne', hpv.ne']] at hmul
  exact hmul.trans_eq (by ring)

variable [FiniteDimensional ℝ E]

private theorem hessian_quad_le_of_quad_upper {p : Seminorm ℝ E} {α : ℝ} {V₀ : Set E}
    (hV₀ : IsOpen V₀) {g : E → ℝ} (hg : ContDiff ℝ ∞ g)
    (hquad : ∀ z ∈ V₀, ∀ v : E, z + v ∈ V₀ →
      g (z + v) ≤ g z + ⟪v, gradient g z⟫_ℝ + (α / 2) * (p v) ^ 2)
    {z : E} (hz : z ∈ V₀) (v : E) :
    ⟪v, fderiv ℝ (gradient g) z v⟫_ℝ ≤ α * (p v) ^ 2 := by
  have hcont : Continuous (fun t : ℝ ↦ z + t • v) := by fun_prop
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.1 (hV₀.preimage hcont) 0 (by simpa using hz)
  have hdiff_g : ∀ y : E, DifferentiableAt ℝ g y :=
    fun y ↦ (hg.differentiable (by simp)).differentiableAt
  have hgrad_c1 : ContDiff ℝ 1 (gradient g) := hg.gradient_right (m := 1) (by simp)
  let φ : ℝ → ℝ := fun t ↦ g (z + t • v) - g z - t * ⟪v, gradient g z⟫_ℝ -
    (α / 2) * t ^ 2 * (p v) ^ 2
  let φ' : ℝ → ℝ := fun t ↦ ⟪v, gradient g (z + t • v)⟫_ℝ - ⟪v, gradient g z⟫_ℝ -
    α * t * (p v) ^ 2
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (φ' t) t := fun t ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ z + s • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add z
    have h1 : HasDerivAt (fun s : ℝ ↦ g (z + s • v)) ⟪v, gradient g (z + t • v)⟫_ℝ t := by
      have hc := (hdiff_g (z + t • v)).hasGradientAt.hasFDerivAt.comp_hasDerivAt t hline
      simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply, real_inner_comm] using hc
    have h2 : HasDerivAt (fun s : ℝ ↦ s * ⟪v, gradient g z⟫_ℝ) ⟪v, gradient g z⟫_ℝ t := by
      simpa using (hasDerivAt_id t).mul_const ⟪v, gradient g z⟫_ℝ
    have h3 : HasDerivAt (fun s : ℝ ↦ (α / 2) * s ^ 2 * (p v) ^ 2) (α * t * (p v) ^ 2) t := by
      convert (((hasDerivAt_pow 2 t).const_mul (α / 2)).mul_const ((p v) ^ 2)) using 1; ring
    exact ((h1.sub_const (g z)).sub h2).sub h3
  have hφ'_deriv : HasDerivAt φ' (⟪v, fderiv ℝ (gradient g) z v⟫_ℝ - α * (p v) ^ 2) 0 := by
    have hline : HasDerivAt (fun s : ℝ ↦ z + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
    have hH := (hgrad_c1.differentiable one_ne_zero z).hasFDerivAt
    have h1 : HasDerivAt (fun s : ℝ ↦ ⟪v, gradient g (z + s • v)⟫_ℝ)
        ⟪v, fderiv ℝ (gradient g) z v⟫_ℝ 0 := by
      have hc := (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt 0
        (hH.comp_hasDerivAt_of_eq 0 hline (by simp))
      simpa [Function.comp_def, innerSL_apply_apply] using hc
    have h2 : HasDerivAt (fun s : ℝ ↦ α * s * (p v) ^ 2) (α * (p v) ^ 2) 0 := by
      simpa [mul_assoc] using (((hasDerivAt_id (0 : ℝ)).const_mul α).mul_const ((p v) ^ 2))
    exact (h1.sub_const ⟪v, gradient g z⟫_ℝ).sub h2
  have hseq : ∀ n : ℕ, ∃ c ∈ Ioo (0 : ℝ) (ε / ((n : ℝ) + 2)), φ' c ≤ 0 := fun n ↦ by
    set t : ℝ := ε / ((n : ℝ) + 2)
    have ht_pos : 0 < t := by positivity
    have hφt : φ t ≤ 0 := by
      have hq := hquad z hz (t • v) (hε_sub (by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos ht_pos]
        exact div_lt_self hε_pos (by linarith)))
      rw [real_inner_smul_left, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos ht_pos, mul_pow] at hq
      dsimp only [φ]; linarith
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' ht_pos
      (fun s _ ↦ (hφ_deriv s).continuousAt.continuousWithinAt) (fun s _ ↦ hφ_deriv s)
    refine ⟨c, hc, ?_⟩
    rw [hslope, show φ 0 = 0 by simp [φ], sub_zero, sub_zero]
    exact div_nonpos_of_nonpos_of_nonneg hφt ht_pos.le
  choose c hc_mem hc_nonpos using hseq
  have hc_tendsto : Tendsto c atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨squeeze_zero (fun n ↦ (hc_mem n).1.le) (fun n ↦ (hc_mem n).2.le)
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)),
      Eventually.of_forall fun n ↦ (hc_mem n).1⟩
  have hle := le_of_tendsto (hφ'_deriv.tendsto_slope_zero_right.comp hc_tendsto)
    (Eventually.of_forall fun n ↦ by
      simp only [zero_add, show φ' 0 = 0 by simp [φ'], sub_zero, smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (hc_mem n).1.le) (hc_nonpos n))
  linarith

private theorem smooth_convex_quad_imp_inner_gradient_sub_le {p : Seminorm ℝ E} (hp : IsNorm p)
    {α : ℝ} {V₀ : Set E} (hV₀_open : IsOpen V₀) (hV₀_conv : Convex ℝ V₀)
    {g : E → ℝ} (hg : ContDiff ℝ ∞ g) (hg_conv : ConvexOn ℝ V₀ g)
    (hquad : ∀ z ∈ V₀, ∀ v : E, z + v ∈ V₀ →
      g (z + v) ≤ g z + ⟪v, gradient g z⟫_ℝ + (α / 2) * (p v) ^ 2)
    {x h : E} (hx : x ∈ V₀) (hxh : x + h ∈ V₀) (u : E) :
    ⟪u, gradient g (x + h) - gradient g x⟫_ℝ ≤ α * p u * p h := by
  have hgrad_c1 : ContDiff ℝ 1 (gradient g) := hg.gradient_right (m := 1) (by simp)
  have hdiff_g : ∀ y : E, DifferentiableAt ℝ g y :=
    fun y ↦ (hg.differentiable (by simp)).differentiableAt
  have hH_bound : ∀ z ∈ V₀, ⟪u, fderiv ℝ (gradient g) z h⟫_ℝ ≤ α * p u * p h := fun z hz ↦ by
    have hH := (hgrad_c1.differentiable one_ne_zero z).hasFDerivAt
    have hpos := hg_conv.isPositive_of_hasFDerivAt_gradient (hV₀_open.mem_nhds hz)
      (Eventually.of_forall hdiff_g) hH
    exact isPositive_inner_le_of_quad_le hp hpos
      (fun v ↦ hessian_quad_le_of_quad_upper hV₀_open hg hquad hz v) u h
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • h ∈ V₀ :=
    fun t ht ↦ hV₀_conv.segment_subset hx hxh (mem_segment_add_smul ht)
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ ⟪u, gradient g (x + s • h)⟫_ℝ)
        ⟪u, fderiv ℝ (gradient g) (x + t • h) h⟫_ℝ t := fun t _ ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • h) h t := by
      simpa using ((hasDerivAt_id t).smul_const h).const_add x
    have hH := (hgrad_c1.differentiable one_ne_zero (x + t • h)).hasFDerivAt
    have hc := (innerSL ℝ u).hasFDerivAt.comp_hasDerivAt t (hH.comp_hasDerivAt t hline)
    simpa [Function.comp_def, innerSL_apply_apply] using hc
  have hcont_deriv : Continuous fun t : ℝ ↦ ⟪u, fderiv ℝ (gradient g) (x + t • h) h⟫_ℝ :=
    continuous_const.inner
      (((hgrad_c1.continuous_fderiv one_ne_zero).comp (by fun_prop)).clm_apply continuous_const)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont_deriv.intervalIntegrable 0 1)
  have hle := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    (hcont_deriv.intervalIntegrable 0 1) intervalIntegrable_const
    fun t ht ↦ hH_bound (x + t • h) (hseg t ht)
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul] at hle
  rw [inner_sub_right]
  simpa using hftc.symm.le.trans hle

private theorem convex_quad_imp_inner_gradient_sub_le_aux [MeasurableSpace E] [BorelSpace E]
    {p : Seminorm ℝ E} (hp : IsNorm p) {α : ℝ} {V : Set E} (hV_open : IsOpen V)
    (hV_conv : Convex ℝ V) {f : E → ℝ} (hf_c1 : ContDiffOn ℝ 1 f V) (hf_conv : ConvexOn ℝ V f)
    (hquad : ∀ x ∈ V, ∀ h : E, x + h ∈ V →
      f (x + h) ≤ f x + ⟪h, gradient f x⟫_ℝ + (α / 2) * (p h) ^ 2)
    {x h : E} (hx : x ∈ V) (hxh : x + h ∈ V) (u : E) :
    ⟪u, gradient f (x + h) - gradient f x⟫_ℝ ≤ α * p u * p h := by
  set K : Set E := segment ℝ x (x + h)
  have hK_cpt : IsCompact K := by
    rw [show K = segment ℝ x (x + h) from rfl, segment_eq_image_lineMap]
    exact isCompact_Icc.image (AffineMap.lineMap_continuous (R := ℝ))
  obtain ⟨R₁, _, hR₁_sub⟩ :=
    hK_cpt.exists_cthickening_subset_open hV_open (hV_conv.segment_subset hx hxh)
  obtain ⟨R₂, _, hR₂_cpt⟩ := hK_cpt.exists_isCompact_cthickening
  set δ : ℝ := min R₁ R₂ / 3
  have hδ_pos : 0 < δ := by positivity
  set V₀ : Set E := Metric.thickening δ K
  set K₂ : Set E := Metric.cthickening (2 * δ) K
  have hV₀_conv : Convex ℝ V₀ := (convex_segment x (x + h)).thickening δ
  have hK₂_sub : K₂ ⊆ V :=
    (Metric.cthickening_mono (by dsimp [δ]; linarith [min_le_left R₁ R₂]) K).trans hR₁_sub
  have hK₂_cpt : IsCompact K₂ :=
    hR₂_cpt.of_isClosed_subset Metric.isClosed_cthickening
      (Metric.cthickening_mono (by dsimp [δ]; linarith [min_le_right R₁ R₂]) K)
  have hsub_mem_K₂ : ∀ z ∈ V₀, ∀ w ∈ Metric.closedBall (0 : E) (δ / 2), z - w ∈ K₂ := by
    intro z hz w hw
    obtain ⟨a, haK, hza⟩ := Metric.mem_thickening_iff.1 hz
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    refine Metric.mem_cthickening_of_dist_le (z - w) a (2 * δ) K haK ?_
    calc dist (z - w) a = ‖(z - a) - w‖ := by rw [dist_eq_norm, sub_right_comm]
      _ ≤ ‖z - a‖ + ‖w‖ := norm_sub_le _ _
      _ = dist z a + ‖w‖ := by rw [dist_eq_norm]
      _ ≤ 2 * δ := by linarith
  obtain ⟨f₀, hf₀_c1, hf₀_cpt, -, -, hf₀_eq⟩ :=
    hf_c1.exists_contDiff_eventuallyEq_on_isCompact hK₂_cpt hV_open hK₂_sub
  have hf₀_val : ∀ z ∈ K₂, f₀ z = f z := fun z hz ↦ (hf₀_eq z hz).self_of_nhds
  have hf₀_grad : ∀ z ∈ K₂, gradient f₀ z = gradient f z := fun z hz ↦ by
    rw [gradient, gradient, (hf₀_eq z hz).fderiv_eq]
  let μ : Measure E := Measure.addHaar
  let ρ : ℕ → ContDiffBump (0 : E) := ContDiffBump.shrinking (show 0 < δ / 2 by positivity)
  let g : ℕ → E → ℝ := fun n ↦ (ρ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f₀
  have hρ_sub : ∀ n : ℕ, ∀ w : E, (ρ n).normed μ w ≠ 0 →
      w ∈ Metric.closedBall (0 : E) (δ / 2) := fun n w hw ↦ by
    have hball : w ∈ Metric.ball (0 : E) (ρ n).rOut := by rwa [← (ρ n).support_normed_eq (μ := μ)]
    have hle : (ρ n).rOut ≤ δ / 2 := by
      simpa only [ρ, ContDiffBump.rOut_shrinking] using
        div_le_self (show 0 ≤ δ / 2 by positivity) (by simp : (1 : ℝ) ≤ (n : ℝ) + 1)
    exact Metric.ball_subset_closedBall (Metric.ball_subset_ball hle hball)
  have hg_bound : ∀ n : ℕ, ⟪u, gradient (g n) (x + h) - gradient (g n) x⟫_ℝ ≤ α * p u * p h := by
    intro n
    have hgn_smooth : ContDiff ℝ ∞ (g n) :=
      (ρ n).hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
        (ρ n).contDiff_normed hf₀_c1.continuous.locallyIntegrable
    have hconv_ex : ConvolutionExists ((ρ n).normed μ) f₀ (ContinuousLinearMap.lsmul ℝ ℝ) μ :=
      (ρ n).hasCompactSupport_normed.convolutionExists_left_of_continuous_right
        (ContinuousLinearMap.lsmul ℝ ℝ) (ρ n).integrable_normed.locallyIntegrable hf₀_c1.continuous
    have hgn_int : ∀ z : E, Integrable (fun w : E ↦ (ρ n).normed μ w * f₀ (z - w)) μ :=
      fun z ↦ by simpa [ContinuousLinearMap.lsmul_apply, smul_eq_mul] using (hconv_ex z).integrable
    have hρ_loc : LocallyIntegrable ((ρ n).normed μ) μ :=
      ((ρ n).continuous_normed (μ := μ)).locallyIntegrable
    have hgn_grad_apply : ∀ z v : E,
        ⟪v, gradient (g n) z⟫_ℝ = ∫ w, (ρ n).normed μ w * ⟪v, gradient f₀ (z - w)⟫_ℝ ∂μ := by
      intro z v
      have hfd := hf₀_cpt.fderiv_convolution_right_apply (ContinuousLinearMap.lsmul ℝ ℝ)
        hρ_loc hf₀_c1 z v
      rw [real_inner_comm, inner_gradient_left, hfd, convolution_def]
      refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
      simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      rw [real_inner_comm, inner_gradient_left]
    have hgn_conv : ConvexOn ℝ V₀ (g n) := by
      refine ⟨hV₀_conv, fun z₁ hz₁ z₂ hz₂ a b ha hb hab ↦ ?_⟩
      simp only [g, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      have hadd := integral_add ((hgn_int z₁).const_mul a) ((hgn_int z₂).const_mul b)
      rw [integral_const_mul, integral_const_mul] at hadd; rw [← hadd]
      refine integral_mono (hgn_int (a • z₁ + b • z₂))
        (((hgn_int z₁).const_mul a).add ((hgn_int z₂).const_mul b)) fun w ↦ ?_
      change (ρ n).normed μ w * f₀ (a • z₁ + b • z₂ - w) ≤
        a * ((ρ n).normed μ w * f₀ (z₁ - w)) + b * ((ρ n).normed μ w * f₀ (z₂ - w))
      by_cases hw : (ρ n).normed μ w = 0
      · simp [hw]
      · have hwB := hρ_sub n w hw
        have hz₁w := hsub_mem_K₂ z₁ hz₁ w hwB
        have hz₂w := hsub_mem_K₂ z₂ hz₂ w hwB
        have hzw := hsub_mem_K₂ (a • z₁ + b • z₂) (hV₀_conv hz₁ hz₂ ha hb hab) w hwB
        have hcomb : a • z₁ + b • z₂ - w = a • (z₁ - w) + b • (z₂ - w) := by
          rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
        have hconv_step := hf_conv.2 (hK₂_sub hz₁w) (hK₂_sub hz₂w) ha hb hab
        rw [← hcomb, ← hf₀_val _ hzw, ← hf₀_val _ hz₁w, ← hf₀_val _ hz₂w,
          smul_eq_mul, smul_eq_mul] at hconv_step
        exact (mul_le_mul_of_nonneg_left hconv_step
          ((ρ n).nonneg_normed (μ := μ) w)).trans_eq (by ring)
    have hgn_quad : ∀ z ∈ V₀, ∀ v : E, z + v ∈ V₀ →
        g n (z + v) ≤ g n z + ⟪v, gradient (g n) z⟫_ℝ + (α / 2) * (p v) ^ 2 := by
      intro z hz v hzv
      have hgrad_int : Integrable (fun w ↦ (ρ n).normed μ w * ⟪v, gradient f₀ (z - w)⟫_ℝ) μ := by
        have hcont_grad : Continuous fun y : E ↦ ⟪v, gradient f₀ y⟫_ℝ :=
          continuous_const.inner (hf₀_c1.continuous_gradient one_ne_zero)
        simpa [ContinuousLinearMap.lsmul_apply, smul_eq_mul] using
          ((ρ n).hasCompactSupport_normed.convolutionExists_left_of_continuous_right
            (ContinuousLinearMap.lsmul ℝ ℝ) (ρ n).integrable_normed.locallyIntegrable
            hcont_grad z).integrable
      have hc_int : Integrable (fun w : E ↦ (ρ n).normed μ w * ((α / 2) * (p v) ^ 2)) μ :=
        (ρ n).integrable_normed.mul_const _
      have hconst : (α / 2) * (p v) ^ 2 =
          ∫ w, (ρ n).normed μ w * ((α / 2) * (p v) ^ 2) ∂μ := by
        rw [integral_mul_const, (ρ n).integral_normed, one_mul]
      have hg_eq : g n z = ∫ w, (ρ n).normed μ w * f₀ (z - w) ∂μ := by
        simp [g, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      have hadd1 := integral_add (hgn_int z) hgrad_int
      have hadd2 := integral_add ((hgn_int z).add hgrad_int) hc_int
      have h1 : ∫ w, (ρ n).normed μ w * f₀ (z - w) +
            (ρ n).normed μ w * ⟪v, gradient f₀ (z - w)⟫_ℝ ∂μ =
          ∫ w, (ρ n).normed μ w * f₀ (z - w) ∂μ +
            ∫ w, (ρ n).normed μ w * ⟪v, gradient f₀ (z - w)⟫_ℝ ∂μ := by
        simpa only [Pi.add_apply] using hadd1
      have h2 : ∫ w, ((ρ n).normed μ w * f₀ (z - w) +
              (ρ n).normed μ w * ⟪v, gradient f₀ (z - w)⟫_ℝ) +
            (ρ n).normed μ w * ((α / 2) * (p v) ^ 2) ∂μ =
          (∫ w, (ρ n).normed μ w * f₀ (z - w) +
              (ρ n).normed μ w * ⟪v, gradient f₀ (z - w)⟫_ℝ ∂μ) +
            ∫ w, (ρ n).normed μ w * ((α / 2) * (p v) ^ 2) ∂μ := by
        simpa only [Pi.add_apply] using hadd2
      have hrhs_eq : g n z + ⟪v, gradient (g n) z⟫_ℝ + (α / 2) * (p v) ^ 2 =
          ∫ w, ((ρ n).normed μ w * f₀ (z - w) + (ρ n).normed μ w * ⟪v, gradient f₀ (z - w)⟫_ℝ) +
            (ρ n).normed μ w * ((α / 2) * (p v) ^ 2) ∂μ := by
        rw [h2, h1, ← hg_eq, ← hgn_grad_apply z v, ← hconst]
      rw [hrhs_eq]
      change ∫ w, (ρ n).normed μ w * f₀ (z + v - w) ∂μ ≤ _
      refine integral_mono (hgn_int (z + v)) (((hgn_int z).add hgrad_int).add hc_int) fun w ↦ ?_
      change (ρ n).normed μ w * f₀ (z + v - w) ≤
        ((ρ n).normed μ w * f₀ (z - w) + (ρ n).normed μ w * ⟪v, gradient f₀ (z - w)⟫_ℝ) +
          (ρ n).normed μ w * ((α / 2) * (p v) ^ 2)
      by_cases hw : (ρ n).normed μ w = 0
      · simp [hw]
      · have hwB := hρ_sub n w hw
        have hzw := hsub_mem_K₂ z hz w hwB
        have hzvw := hsub_mem_K₂ (z + v) hzv w hwB
        have hq := hquad (z - w) (hK₂_sub hzw) v
          (by simpa [add_sub_right_comm] using hK₂_sub hzvw)
        rw [← hf₀_val _ (by simpa [add_sub_right_comm] using hzvw),
          ← hf₀_val _ hzw, ← hf₀_grad _ hzw] at hq
        rw [show z + v - w = z - w + v by abel]
        exact (mul_le_mul_of_nonneg_left hq
          ((ρ n).nonneg_normed (μ := μ) w)).trans_eq (by ring)
    exact smooth_convex_quad_imp_inner_gradient_sub_le hp Metric.isOpen_thickening hV₀_conv
      hgn_smooth hgn_conv hgn_quad
      (Metric.self_subset_thickening hδ_pos K (left_mem_segment ℝ x (x + h)))
      (Metric.self_subset_thickening hδ_pos K (right_mem_segment ℝ x (x + h))) u
  have hcont_du : Continuous fun y : E ↦ fderiv ℝ f₀ y u :=
    (hf₀_c1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hlim_z : ∀ z ∈ K,
      Tendsto (fun n : ℕ ↦ ⟪u, gradient (g n) z⟫_ℝ) atTop (𝓝 ⟪u, gradient f z⟫_ℝ) := by
    intro z hz
    have hK_K₂ : z ∈ K₂ := Metric.self_subset_cthickening K hz
    have heq : (fun n : ℕ ↦ ⟪u, gradient (g n) z⟫_ℝ) = fun n : ℕ ↦
        ((ρ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ]
          fun y : E ↦ fderiv ℝ f₀ y u) z := by
      ext n; rw [real_inner_comm, inner_gradient_left]
      exact hf₀_cpt.fderiv_convolution_right_apply (ContinuousLinearMap.lsmul ℝ ℝ)
        ((ρ n).continuous_normed (μ := μ)).locallyIntegrable hf₀_c1 z u
    rw [heq]
    have ht := ContDiffBump.convolution_tendsto_right_of_continuous (μ := μ)
      (ContDiffBump.tendsto_rOut_shrinking (show 0 < δ / 2 by positivity)) hcont_du z
    have hval : fderiv ℝ f₀ z u = ⟪u, gradient f z⟫_ℝ := by
      rw [real_inner_comm, ← hf₀_grad z hK_K₂, inner_gradient_left]
    rwa [hval] at ht
  have hlim_sub :
      Tendsto (fun n : ℕ ↦ ⟪u, gradient (g n) (x + h) - gradient (g n) x⟫_ℝ) atTop
        (𝓝 ⟪u, gradient f (x + h) - gradient f x⟫_ℝ) := by
    simp_rw [inner_sub_right]
    exact (hlim_z (x + h) (right_mem_segment ℝ x (x + h))).sub
      (hlim_z x (left_mem_segment ℝ x (x + h)))
  exact le_of_tendsto hlim_sub (Eventually.of_forall hg_bound)

private theorem convex_quad_imp_dualSeminorm_gradient_sub_le {p : Seminorm ℝ E} (hp : IsNorm p)
    {α : ℝ} (hα : 0 ≤ α) {V : Set E} (hV_open : IsOpen V) (hV_conv : Convex ℝ V)
    {f : E → ℝ} (hf_c1 : ContDiffOn ℝ 1 f V) (hf_conv : ConvexOn ℝ V f)
    (hquad : ∀ x ∈ V, ∀ h : E, x + h ∈ V →
      f (x + h) ≤ f x + ⟪h, gradient f x⟫_ℝ + (α / 2) * (p h) ^ 2)
    {x h : E} (hx : x ∈ V) (hxh : x + h ∈ V) :
    dualSeminorm p (gradient f (x + h) - gradient f x) ≤ α * p h := by
  refine (dualSeminorm_le_iff_forall hp (by positivity)).2 fun u ↦ ?_
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  have hle := convex_quad_imp_inner_gradient_sub_le_aux hp hV_open hV_conv hf_c1 hf_conv
    hquad hx hxh u
  linarith

/-- **Lemma `simplem`**: For a `C¹` convex function `f` on an open convex domain `V` of a
finite-dimensional real inner product space, with a definite seminorm `p` and `α ≥ 0`, the
following three characterizations of `α`-smoothness are equivalent:
1. `⟪h, ∇ f (x + h) - ∇ f x⟫_ℝ ≤ α * (p h)^2` for all `x, x + h ∈ V`;
2. `dualSeminorm p (∇ f (x + h) - ∇ f x) ≤ α * p h` for all `x, x + h ∈ V`;
3. `f (x + h) ≤ f x + ⟪h, ∇ f x⟫_ℝ + (α / 2) * (p h)^2` for all `x, x + h ∈ V`. -/
theorem convex_smooth_tfae {p : Seminorm ℝ E} (hp : IsNorm p) {α : ℝ} (hα : 0 ≤ α)
    {V : Set E} (hV_open : IsOpen V) (hV_conv : Convex ℝ V)
    {f : E → ℝ} (hf_c1 : ContDiffOn ℝ 1 f V) (hf_conv : ConvexOn ℝ V f) :
    List.TFAE
      [ ∀ x ∈ V, ∀ h : E, x + h ∈ V →
          ⟪h, gradient f (x + h) - gradient f x⟫_ℝ ≤ α * (p h) ^ 2,
        ∀ x ∈ V, ∀ h : E, x + h ∈ V →
          dualSeminorm p (gradient f (x + h) - gradient f x) ≤ α * p h,
        ∀ x ∈ V, ∀ h : E, x + h ∈ V →
          f (x + h) ≤ f x + ⟪h, gradient f x⟫_ℝ + (α / 2) * (p h) ^ 2 ] := by
  tfae_have 2 → 1 := fun h2 x hx h hxh ↦
    calc ⟪h, gradient f (x + h) - gradient f x⟫_ℝ
        ≤ |⟪h, gradient f (x + h) - gradient f x⟫_ℝ| := le_abs_self _
      _ ≤ p h * dualSeminorm p (gradient f (x + h) - gradient f x) :=
          abs_inner_le_mul_dualSeminorm hp h _
      _ ≤ p h * (α * p h) := mul_le_mul_of_nonneg_left (h2 x hx h hxh) (apply_nonneg p h)
      _ = α * (p h) ^ 2 := by ring
  tfae_have 1 → 3 := fun h1 x hx h hxh ↦ by
    have hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • h ∈ V :=
      fun t ht ↦ hV_conv.segment_subset hx hxh (mem_segment_add_smul ht)
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ f (x + s • h)) ⟪h, gradient f (x + t • h)⟫_ℝ t := fun t ht ↦ by
      rw [uIcc_of_le zero_le_one] at ht
      have hxt : x + t • h ∈ V := hseg t ht
      have hdiff : DifferentiableAt ℝ f (x + t • h) :=
        ((hf_c1 (x + t • h) hxt).contDiffAt (hV_open.mem_nhds hxt)).differentiableAt one_ne_zero
      have hline : HasDerivAt (fun s : ℝ ↦ x + s • h) h t := by
        simpa using ((hasDerivAt_id t).smul_const h).const_add x
      have hc := hdiff.hasGradientAt.hasFDerivAt.comp_hasDerivAt t hline
      simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply, real_inner_comm] using hc
    have hcont : ContinuousOn (fun t : ℝ ↦ ⟪h, gradient f (x + t • h)⟫_ℝ) (Icc 0 1) :=
      continuousOn_const.inner
        (((InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn
          (hf_c1.continuousOn_fderiv_of_isOpen hV_open le_rfl)).comp (by fun_prop) hseg)
    have hint : IntervalIntegrable (fun t : ℝ ↦ ⟪h, gradient f (x + t • h)⟫_ℝ) volume 0 1 :=
      hcont.intervalIntegrable_of_Icc zero_le_one
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    have hbound : ∀ t ∈ Icc (0 : ℝ) 1,
        ⟪h, gradient f (x + t • h)⟫_ℝ ≤ ⟪h, gradient f x⟫_ℝ + α * (p h) ^ 2 * t := fun t ht ↦ by
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · simp
      · have hstep := h1 x hx (t • h) (hseg t ht)
        rw [real_inner_smul_left, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos ht_pos,
          mul_pow, inner_sub_right] at hstep
        linarith [le_of_mul_le_mul_left (show t * (⟪h, gradient f (x + t • h)⟫_ℝ -
          ⟪h, gradient f x⟫_ℝ) ≤ t * (α * (p h) ^ 2 * t) by linarith) ht_pos]
    have hmono := intervalIntegral.integral_mono_on zero_le_one hint
      (Continuous.intervalIntegrable (by fun_prop) 0 1) hbound
    have hrhs_eval : ∫ t in (0 : ℝ)..1, (⟪h, gradient f x⟫_ℝ + α * (p h) ^ 2 * t) =
        ⟪h, gradient f x⟫_ℝ + (α / 2) * (p h) ^ 2 := by
      rw [intervalIntegral.integral_add intervalIntegrable_const
        (Continuous.intervalIntegrable (by fun_prop) 0 1),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
      norm_num; ring
    rw [hftc, hrhs_eval] at hmono
    simp only [one_smul, zero_smul, add_zero] at hmono; linarith
  tfae_have 3 → 2 := fun h3 x hx h hxh ↦
    convex_quad_imp_dualSeminorm_gradient_sub_le hp hα hV_open hV_conv hf_c1 hf_conv h3 hx hxh
  tfae_finish

/-- Equivalence of conditions (1) and (2) of Lemma `simplem`. -/
theorem convex_inner_gradient_sub_le_iff_dualSeminorm_gradient_sub_le
    {p : Seminorm ℝ E} (hp : IsNorm p) {α : ℝ} (hα : 0 ≤ α)
    {V : Set E} (hV_open : IsOpen V) (hV_conv : Convex ℝ V)
    {f : E → ℝ} (hf_c1 : ContDiffOn ℝ 1 f V) (hf_conv : ConvexOn ℝ V f) :
    (∀ x ∈ V, ∀ h : E, x + h ∈ V →
        ⟪h, gradient f (x + h) - gradient f x⟫_ℝ ≤ α * (p h) ^ 2) ↔
      (∀ x ∈ V, ∀ h : E, x + h ∈ V →
        dualSeminorm p (gradient f (x + h) - gradient f x) ≤ α * p h) :=
  (convex_smooth_tfae hp hα hV_open hV_conv hf_c1 hf_conv).out 1 2 (by simp) (by simp)

/-- Equivalence of conditions (3) and (2) of Lemma `simplem`. -/
theorem convex_quad_upper_bound_iff_dualSeminorm_gradient_sub_le
    {p : Seminorm ℝ E} (hp : IsNorm p) {α : ℝ} (hα : 0 ≤ α)
    {V : Set E} (hV_open : IsOpen V) (hV_conv : Convex ℝ V)
    {f : E → ℝ} (hf_c1 : ContDiffOn ℝ 1 f V) (hf_conv : ConvexOn ℝ V f) :
    (∀ x ∈ V, ∀ h : E, x + h ∈ V →
        f (x + h) ≤ f x + ⟪h, gradient f x⟫_ℝ + (α / 2) * (p h) ^ 2) ↔
      (∀ x ∈ V, ∀ h : E, x + h ∈ V →
        dualSeminorm p (gradient f (x + h) - gradient f x) ≤ α * p h) :=
  (convex_smooth_tfae hp hα hV_open hV_conv hf_c1 hf_conv).out 3 2 (by simp) (by simp)

/-- Equivalence of conditions (3) and (1) of Lemma `simplem`. -/
theorem convex_quad_upper_bound_iff_inner_gradient_sub_le
    {p : Seminorm ℝ E} (hp : IsNorm p) {α : ℝ} (hα : 0 ≤ α)
    {V : Set E} (hV_open : IsOpen V) (hV_conv : Convex ℝ V)
    {f : E → ℝ} (hf_c1 : ContDiffOn ℝ 1 f V) (hf_conv : ConvexOn ℝ V f) :
    (∀ x ∈ V, ∀ h : E, x + h ∈ V →
        f (x + h) ≤ f x + ⟪h, gradient f x⟫_ℝ + (α / 2) * (p h) ^ 2) ↔
      (∀ x ∈ V, ∀ h : E, x + h ∈ V →
        ⟪h, gradient f (x + h) - gradient f x⟫_ℝ ≤ α * (p h) ^ 2) :=
  (convex_smooth_tfae hp hα hV_open hV_conv hf_c1 hf_conv).out 3 1 (by simp) (by simp)

end SmoothEquiv

/-! ### Lemma `lem1` and Corollary `cor1`: Local-to-global Lipschitz gradients -/

section LocalToGlobal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem dualSeminorm_gradient_sub_le_on_ball {p : Seminorm ℝ E} (hp : IsNorm p)
    {γ r : ℝ} (hγ : 0 ≤ γ) {x : E} {g : E → ℝ}
    (hg_c1 : ContDiffOn ℝ 1 g (p.ball x r)) (hg_conv : ConvexOn ℝ (p.ball x r) g)
    (hquad : ∀ u v : E, p (u - x) < r → p (v - x) < r →
      g v ≤ g u + ⟪gradient g u, v - u⟫_ℝ + (γ / 2) * (p (u - v)) ^ 2)
    {u v : E} (hu : u ∈ p.ball x r) (hv : v ∈ p.ball x r) :
    dualSeminorm p (gradient g v - gradient g u) ≤ γ * p (v - u) := by
  have hball_open : IsOpen (p.ball x r) :=
    isOpen_lt (hp.continuous.comp (continuous_id.sub continuous_const)) continuous_const
  have hq' : ∀ w ∈ p.ball x r, ∀ h : E, w + h ∈ p.ball x r →
      g (w + h) ≤ g w + ⟪h, gradient g w⟫_ℝ + (γ / 2) * (p h) ^ 2 := fun w hw h hwh ↦ by
    have hstep := hquad w (w + h) hw hwh
    rwa [add_sub_cancel_left, real_inner_comm, sub_add_cancel_left, map_neg_eq_map] at hstep
  have hlip := (convex_quad_upper_bound_iff_dualSeminorm_gradient_sub_le hp hγ hball_open
    (p.convex_ball x r) hg_c1 hg_conv).1 hq' u hu (v - u) (by simpa [add_sub_cancel] using hv)
  simpa [add_sub_cancel] using hlip

private theorem dualSeminorm_gradient_sub_le_on_Icc {p : Seminorm ℝ E} (hp : IsNorm p)
    {γ : ℝ} (hγ : 0 ≤ γ) {U : Set E} {g : E → ℝ}
    (hg_c1 : ∀ z ∈ U, ∀ r > 0, {u : E | p (u - z) < r} ⊆ U → ContDiffOn ℝ 1 g (p.ball z r))
    (hg_conv : ∀ z ∈ U, ∀ r > 0, {u : E | p (u - z) < r} ⊆ U → ConvexOn ℝ (p.ball z r) g)
    (hloc : ∀ z ∈ U, ∃ r > 0, {u : E | p (u - z) < r} ⊆ U ∧
      ∀ u v : E, p (u - z) < r → p (v - z) < r →
        g v ≤ g u + ⟪gradient g u, v - u⟫_ℝ + (γ / 2) * (p (u - v)) ^ 2)
    {x y : E} {a b : ℝ} (hab : a ≤ b)
    (hseg : ∀ t ∈ Icc a b, x + t • (y - x) ∈ U) :
    dualSeminorm p (gradient g (x + b • (y - x)) - gradient g (x + a • (y - x))) ≤
      γ * (b - a) * p (y - x) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  set φ : ℝ → E := fun t ↦ x + t • (y - x)
  have hφ_cont : Continuous φ := by fun_prop
  choose r hr_pos hr_sub hr_quad using hloc
  let Vc : U → Set ℝ := fun z ↦ φ ⁻¹' p.ball z.val (r z.val z.property)
  have hVc_open : ∀ z : U, IsOpen (Vc z) := fun z ↦
    (isOpen_lt (hp.continuous.comp (continuous_id.sub continuous_const))
      continuous_const).preimage hφ_cont
  have hVc_cover : Icc a b ⊆ ⋃ z : U, Vc z := fun t ht ↦
    mem_iUnion.2 ⟨⟨φ t, hseg t ht⟩, by
      simp only [Vc, mem_preimage, Seminorm.mem_ball, sub_self, map_zero]
      exact hr_pos _ (hseg t ht)⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := lebesgue_number_lemma_of_metric isCompact_Icc hVc_open hVc_cover
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (div_pos hδ_pos (sub_pos.2 hlt))
  set step : ℝ := (b - a) / ((N : ℝ) + 1)
  have hstep_pos : 0 < step := by positivity
  have hstep_lt : step < δ := by
    rw [show step = (b - a) * (1 / ((N : ℝ) + 1)) by ring]
    exact (mul_lt_mul_of_pos_left hN (sub_pos.2 hlt)).trans_eq
      (mul_div_cancel₀ δ (sub_pos.2 hlt).ne')
  let t : ℕ → ℝ := fun k ↦ a + (k : ℝ) * step
  have ht0 : t 0 = a := by simp [t]
  have htN : t (N + 1) = b := by
    simp only [t, step, Nat.cast_add, Nat.cast_one]
    rw [mul_div_cancel₀ _ (by positivity : ((N : ℝ) + 1) ≠ 0)]; ring
  have hstep_bound : ∀ k < N + 1,
      dualSeminorm p (gradient g (φ (t (k + 1))) - gradient g (φ (t k))) ≤
        γ * step * p (y - x) := fun k hk ↦ by
    have htk_mem : t k ∈ Icc a b :=
      ⟨by dsimp [t]; linarith [mul_nonneg (Nat.cast_nonneg k) hstep_pos.le], by
        have hkle : (k : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hk.le
        calc a + (k : ℝ) * step ≤ a + ((N : ℝ) + 1) * step := by gcongr
          _ = b := by
            dsimp [step]; rw [mul_div_cancel₀ _ (by positivity : ((N : ℝ) + 1) ≠ 0)]; ring⟩
    obtain ⟨z, hz⟩ := hδ (t k) htk_mem
    have hbk : φ (t k) ∈ p.ball z.val (r z.val z.property) := hz (Metric.mem_ball_self hδ_pos)
    have hbk1 : φ (t (k + 1)) ∈ p.ball z.val (r z.val z.property) := hz (by
      rw [Metric.mem_ball, Real.dist_eq,
        show t (k + 1) - t k = step by simp only [t, Nat.cast_add, Nat.cast_one]; ring,
        abs_of_pos hstep_pos]
      exact hstep_lt)
    have hlip := dualSeminorm_gradient_sub_le_on_ball hp hγ
      (hg_c1 z.val z.property _ (hr_pos z.val z.property) (hr_sub z.val z.property))
      (hg_conv z.val z.property _ (hr_pos z.val z.property) (hr_sub z.val z.property))
      (hr_quad z.val z.property) hbk hbk1
    have hφ_sub : φ (t (k + 1)) - φ (t k) = step • (y - x) := by
      simp only [φ, t, Nat.cast_add, Nat.cast_one]
      rw [add_sub_add_left_eq_sub, ← sub_smul]; congr 1; ring
    rw [hφ_sub, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos hstep_pos] at hlip
    linarith
  have htele : gradient g (φ b) - gradient g (φ a) =
      ∑ k ∈ Finset.range (N + 1), (gradient g (φ (t (k + 1))) - gradient g (φ (t k))) := by
    rw [Finset.sum_range_sub (fun k ↦ gradient g (φ (t k))) (N + 1), ht0, htN]
  calc dualSeminorm p (gradient g (φ b) - gradient g (φ a))
      = dualSeminormSeminorm p hp (∑ k ∈ Finset.range (N + 1),
          (gradient g (φ (t (k + 1))) - gradient g (φ (t k)))) := by
        rw [htele, dualSeminormSeminorm_apply]
    _ ≤ ∑ k ∈ Finset.range (N + 1),
          dualSeminormSeminorm p hp (gradient g (φ (t (k + 1))) - gradient g (φ (t k))) :=
        seminorm_sum_le (dualSeminormSeminorm p hp) _ _
    _ = ∑ k ∈ Finset.range (N + 1),
          dualSeminorm p (gradient g (φ (t (k + 1))) - gradient g (φ (t k))) := rfl
    _ ≤ ∑ _k ∈ Finset.range (N + 1), (γ * step * p (y - x)) :=
        Finset.sum_le_sum fun k hk ↦ hstep_bound k (Finset.mem_range.1 hk)
    _ = γ * (b - a) * p (y - x) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        dsimp [step]
        have hN0 : ((N : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hN0]

/-- **Lemma `lem1`**: If `g` is `C¹` and convex on an open convex set `G` and satisfies a local
quadratic upper bound with constant `γ ≥ 0` on a `p`-ball around every point of `G`, then
`∇ g` is globally `γ`-Lipschitz on `G` with respect to `p` and `dualSeminorm p`. -/
theorem dualSeminorm_gradient_sub_le_of_local_quad {p : Seminorm ℝ E} (hp : IsNorm p)
    {γ : ℝ} (hγ : 0 ≤ γ) {G : Set E} (_hG_open : IsOpen G) (hG_conv : Convex ℝ G)
    {g : E → ℝ} (hg_c1 : ContDiffOn ℝ 1 g G) (hg_conv : ConvexOn ℝ G g)
    (hloc : ∀ x ∈ G, ∃ r > 0, {u : E | p (u - x) < r} ⊆ G ∧
      ∀ u v : E, p (u - x) < r → p (v - x) < r →
        g v ≤ g u + ⟪gradient g u, v - u⟫_ℝ + (γ / 2) * (p (u - v)) ^ 2) :
    ∀ y ∈ G, ∀ z ∈ G, dualSeminorm p (gradient g y - gradient g z) ≤ γ * p (y - z) := by
  intro y hy z hz
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, z + t • (y - z) ∈ G := fun t ht ↦ by
    refine hG_conv.segment_subset hz hy ⟨1 - t, t, sub_nonneg.2 ht.2, ht.1, sub_add_cancel 1 t, ?_⟩
    rw [smul_sub, sub_smul, one_smul]; abel
  simpa using dualSeminorm_gradient_sub_le_on_Icc hp hγ
    (fun _ _ r _ hr ↦ hg_c1.mono hr) (fun z _ r _ hr ↦ hg_conv.subset hr (p.convex_ball z r))
    hloc zero_le_one hseg

/-- **General Corollary `cor1`**: If `g` is globally `C¹` and convex on `E`, satisfies local
quadratic upper bounds with constant `γ ≥ 0` on an open dense set `U`, and every segment
between points of `U` leaves `U` at most finitely many times, then `∇ g` is globally
`γ`-Lipschitz on all of `E`. -/
theorem dualSeminorm_gradient_sub_le_of_local_quad_on_open_dense {p : Seminorm ℝ E} (hp : IsNorm p)
    {γ : ℝ} (hγ : 0 ≤ γ) {U : Set E} (_hU_open : IsOpen U) (hU_dense : Dense U)
    {g : E → ℝ} (hg_c1 : ContDiff ℝ 1 g) (hg_conv : ConvexOn ℝ Set.univ g)
    (hloc : ∀ x ∈ U, ∃ r > 0, {u : E | p (u - x) < r} ⊆ U ∧
      ∀ u v : E, p (u - x) < r → p (v - x) < r →
        g v ≤ g u + ⟪gradient g u, v - u⟫_ℝ + (γ / 2) * (p (u - v)) ^ 2)
    (hfin : ∀ x ∈ U, ∀ y ∈ U, {t ∈ Ioo (0 : ℝ) 1 | x + t • (y - x) ∉ U}.Finite) :
    ∀ x y : E, dualSeminorm p (gradient g x - gradient g y) ≤ γ * p (x - y) := by
  have hds_cont : Continuous (dualSeminorm p) := (isNorm_dualSeminormSeminorm p hp).continuous
  have hgrad_cont : Continuous (gradient g) := hg_c1.continuous_gradient one_ne_zero
  have hon_U : ∀ x ∈ U, ∀ y ∈ U,
      dualSeminorm p (gradient g y - gradient g x) ≤ γ * p (y - x) := by
    intro x hx y hy
    set φ : ℝ → E := fun t ↦ x + t • (y - x)
    have hφ_cont : Continuous φ := by fun_prop
    have hon_Ioo : ∀ a b : ℝ, a ≤ b → (∀ t ∈ Ioo a b, φ t ∈ U) →
        dualSeminorm p (gradient g (φ b) - gradient g (φ a)) ≤ γ * (b - a) * p (y - x) := by
      intro a b hab hU_Ioo
      rcases eq_or_lt_of_le hab with rfl | hlt
      · simp
      let c : ℕ → ℝ := fun n ↦ a + (b - a) / ((n : ℝ) + 3)
      let d : ℕ → ℝ := fun n ↦ b - (b - a) / ((n : ℝ) + 3)
      have hcd_le : ∀ n : ℕ, c n ≤ d n := fun n ↦ by
        dsimp [c, d]
        have hdiv : 2 * ((b - a) / ((n : ℝ) + 3)) ≤ b - a := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [sub_pos.2 hlt]
        linarith
      have hstep_n : ∀ n : ℕ,
          dualSeminorm p (gradient g (φ (d n)) - gradient g (φ (c n))) ≤
            γ * (d n - c n) * p (y - x) := fun n ↦ by
        refine dualSeminorm_gradient_sub_le_on_Icc hp hγ
          (fun _ _ _ _ _ ↦ hg_c1.contDiffOn)
          (fun z _ r _ _ ↦ hg_conv.subset (subset_univ _) (p.convex_ball z r))
          hloc (hcd_le n) fun t ht ↦ ?_
        have hpos : 0 < (b - a) / ((n : ℝ) + 3) := div_pos (sub_pos.2 hlt) (by positivity)
        exact hU_Ioo t ⟨lt_of_lt_of_le (by dsimp [c]; linarith) ht.1,
          lt_of_le_of_lt ht.2 (by dsimp [d]; linarith)⟩
      have hdiv_zero : Tendsto (fun n : ℕ ↦ (b - a) / ((n : ℝ) + 3)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hc_lim : Tendsto c atTop (𝓝 a) := by simpa using tendsto_const_nhds.add hdiv_zero
      have hd_lim : Tendsto d atTop (𝓝 b) := by simpa using tendsto_const_nhds.sub hdiv_zero
      have hlhs_lim :
          Tendsto (fun n : ℕ ↦ dualSeminorm p (gradient g (φ (d n)) - gradient g (φ (c n))))
            atTop (𝓝 (dualSeminorm p (gradient g (φ b) - gradient g (φ a)))) :=
        hds_cont.continuousAt.tendsto.comp
          ((hgrad_cont.continuousAt.tendsto.comp (hφ_cont.continuousAt.tendsto.comp hd_lim)).sub
            (hgrad_cont.continuousAt.tendsto.comp (hφ_cont.continuousAt.tendsto.comp hc_lim)))
      have hrhs_lim :
          Tendsto (fun n : ℕ ↦ γ * (d n - c n) * p (y - x)) atTop
            (𝓝 (γ * (b - a) * p (y - x))) :=
        (tendsto_const_nhds.mul (hd_lim.sub hc_lim)).mul tendsto_const_nhds
      exact le_of_tendsto_of_tendsto hlhs_lim hrhs_lim (Eventually.of_forall hstep_n)
    have hind : ∀ n : ℕ, ∀ s : Finset ℝ, s.card ≤ n → ∀ a b : ℝ, a ≤ b →
        (∀ t ∈ Ioo a b, φ t ∉ U → t ∈ s) →
        dualSeminorm p (gradient g (φ b) - gradient g (φ a)) ≤ γ * (b - a) * p (y - x) := by
      intro n; induction n with
      | zero =>
        intro s hs a b hab hbad
        have hs_empty : s = ∅ := Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero hs)
        exact hon_Ioo a b hab fun t ht ↦ by_contra fun hnot ↦
          absurd (hs_empty ▸ hbad t ht hnot) (Finset.notMem_empty t)
      | succ n ih =>
        intro s hs a b hab hbad
        classical
        by_cases hex : ∃ t₀ ∈ s, t₀ ∈ Ioo a b
        · obtain ⟨t₀, ht₀s, ht₀⟩ := hex
          have hs'_card : (s.erase t₀).card ≤ n :=
            Nat.le_of_lt_succ (lt_of_lt_of_le (Finset.card_erase_lt_of_mem ht₀s) hs)
          have h1 := ih (s.erase t₀) hs'_card a t₀ ht₀.1.le fun t ht hnot ↦
            Finset.mem_erase.2 ⟨ht.2.ne, hbad t ⟨ht.1, ht.2.trans ht₀.2⟩ hnot⟩
          have h2 := ih (s.erase t₀) hs'_card t₀ b ht₀.2.le fun t ht hnot ↦
            Finset.mem_erase.2 ⟨ht.1.ne', hbad t ⟨ht₀.1.trans ht.1, ht.2⟩ hnot⟩
          have hsplit : gradient g (φ b) - gradient g (φ a) =
              (gradient g (φ b) - gradient g (φ t₀)) + (gradient g (φ t₀) - gradient g (φ a)) := by
            abel
          rw [hsplit]
          calc dualSeminorm p
                ((gradient g (φ b) - gradient g (φ t₀)) + (gradient g (φ t₀) - gradient g (φ a)))
              ≤ dualSeminorm p (gradient g (φ b) - gradient g (φ t₀)) +
                  dualSeminorm p (gradient g (φ t₀) - gradient g (φ a)) :=
                dualSeminorm_add_le hp _ _
            _ ≤ γ * (b - t₀) * p (y - x) + γ * (t₀ - a) * p (y - x) := add_le_add h2 h1
            _ = γ * (b - a) * p (y - x) := by ring
        · push Not at hex
          exact hon_Ioo a b hab fun t ht ↦ by_contra fun hnot ↦ hex t (hbad t ht hnot) ht
    have hres := hind (hfin x hx y hy).toFinset.card (hfin x hx y hy).toFinset le_rfl 0 1
      zero_le_one fun t ht hnot ↦ (hfin x hx y hy).mem_toFinset.2 ⟨ht, hnot⟩
    simpa [φ] using hres
  have hclosed : IsClosed {z : E × E | dualSeminorm p (gradient g z.1 - gradient g z.2) ≤
      γ * p (z.1 - z.2)} :=
    isClosed_le
      (hds_cont.comp ((hgrad_cont.comp continuous_fst).sub (hgrad_cont.comp continuous_snd)))
      (continuous_const.mul (hp.continuous.comp (continuous_fst.sub continuous_snd)))
  have huniv : {z : E × E | dualSeminorm p (gradient g z.1 - gradient g z.2) ≤
      γ * p (z.1 - z.2)} = Set.univ := by
    rw [← hclosed.closure_eq]
    exact Dense.closure_eq ((hU_dense.prod hU_dense).mono fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ hon_U y hy x hx)
  intro x y
  have hmem : (x, y) ∈ Set.univ := trivial
  rw [← huniv] at hmem; exact hmem

/-- **Block-coordinate Corollary `cor1`**: On a finite `ℓ²`-product `PiLp 2 E` of nontrivial
finite-dimensional real inner product spaces, local quadratic upper bounds on the open dense
locus of vectors with all nonzero blocks imply global `γ`-Lipschitz continuity of `∇ g`. -/
theorem dualSeminorm_gradient_sub_le_of_local_quad_nonzero_blocks {K : ℕ}
    {E : Fin K → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)] [∀ i, Nontrivial (E i)]
    {p : Seminorm ℝ (PiLp 2 E)} (hp : IsNorm p) {γ : ℝ} (hγ : 0 ≤ γ)
    {g : PiLp 2 E → ℝ} (hg_c1 : ContDiff ℝ 1 g) (hg_conv : ConvexOn ℝ Set.univ g)
    (hloc : ∀ x : PiLp 2 E, (∀ i, x.ofLp i ≠ 0) →
      ∃ r > 0, {u : PiLp 2 E | p (u - x) < r} ⊆ {u : PiLp 2 E | ∀ i, u.ofLp i ≠ 0} ∧
        ∀ u v : PiLp 2 E, p (u - x) < r → p (v - x) < r →
          g v ≤ g u + ⟪gradient g u, v - u⟫_ℝ + (γ / 2) * (p (u - v)) ^ 2) :
    ∀ x y : PiLp 2 E, dualSeminorm p (gradient g x - gradient g y) ≤ γ * p (x - y) := by
  set U : Set (PiLp 2 E) := {x : PiLp 2 E | ∀ i, x.ofLp i ≠ 0}
  have hU_open : IsOpen U := by
    rw [show U = ⋂ i : Fin K, {x : PiLp 2 E | x.ofLp i ≠ 0} by ext x; simp [U]]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_ne.preimage (PiLp.continuous_apply 2 E i)
  have hU_dense : Dense U := by
    classical
    choose v hv using fun i : Fin K ↦ exists_ne (0 : E i)
    refine Metric.dense_iff.2 fun x ε hε ↦ ?_
    let s : ℝ := min 1 (ε / (2 * (∑ i : Fin K, ‖v i‖ + 1)))
    have hs_pos : 0 < s := by positivity
    let y : PiLp 2 E := WithLp.toLp 2 fun i ↦ if x.ofLp i = 0 then s • v i else x.ofLp i
    refine ⟨y, ?_, fun i ↦ ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm]
      have hcoord : ∀ i : Fin K, ‖y.ofLp i - x.ofLp i‖ ≤ s * ‖v i‖ := fun i ↦ by
        simp only [y]; split_ifs with h
        · rw [h, sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos]
        · rw [sub_self, norm_zero]; positivity
      have hS : 0 ≤ ∑ i : Fin K, ‖v i‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      have hden : 0 < 2 * (∑ i : Fin K, ‖v i‖ + 1) := by positivity
      calc ‖y - x‖ ≤ ∑ i : Fin K, ‖(y - x).ofLp i‖ := piLp_norm_le_sum (y - x)
        _ ≤ ∑ i : Fin K, s * ‖v i‖ := Finset.sum_le_sum fun i _ ↦ hcoord i
        _ = s * ∑ i : Fin K, ‖v i‖ := (Finset.mul_sum _ _ _).symm
        _ ≤ (ε / (2 * (∑ i : Fin K, ‖v i‖ + 1))) * ∑ i : Fin K, ‖v i‖ :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hS
        _ < ε := by rw [div_mul_eq_mul_div, div_lt_iff₀ hden]; nlinarith
    · simp only [y]; split_ifs with h
      · exact smul_ne_zero hs_pos.ne' (hv i)
      · exact h
  have hfin : ∀ x ∈ U, ∀ y ∈ U, {t ∈ Ioo (0 : ℝ) 1 | x + t • (y - x) ∉ U}.Finite := by
    intro x hx y _
    have hsub : {t ∈ Ioo (0 : ℝ) 1 | x + t • (y - x) ∉ U} ⊆
        ⋃ i : Fin K, {t : ℝ | x.ofLp i + t • (y.ofLp i - x.ofLp i) = 0} := fun t ht ↦ by
      have hnot : ¬ ∀ i, (x + t • (y - x)).ofLp i ≠ 0 := ht.2
      push Not at hnot; obtain ⟨i, hi⟩ := hnot; exact mem_iUnion.2 ⟨i, hi⟩
    refine (Set.finite_iUnion fun i ↦ ?_).subset hsub
    refine Set.Subsingleton.finite fun t₁ ht₁ t₂ ht₂ ↦ ?_
    simp only [mem_ofPred_eq] at ht₁ ht₂
    have hd_ne : y.ofLp i - x.ofLp i ≠ 0 := fun hd ↦ by
      rw [hd, smul_zero, add_zero] at ht₁; exact hx i ht₁
    have hdiff : (t₁ - t₂) • (y.ofLp i - x.ofLp i) = 0 := by
      rw [sub_smul]
      have : x.ofLp i + t₁ • (y.ofLp i - x.ofLp i) -
          (x.ofLp i + t₂ • (y.ofLp i - x.ofLp i)) = 0 := by rw [ht₁, ht₂, sub_self]
      simpa [add_sub_add_left_eq_sub] using this
    exact sub_eq_zero.1 ((smul_eq_zero.1 hdiff).resolve_right hd_ne)
  exact dualSeminorm_gradient_sub_le_of_local_quad_on_open_dense hp hγ hU_open hU_dense
    hg_c1 hg_conv hloc hfin

/-- **Corollary `cor1`**: On `EuclideanSpace ℝ (Fin n)`, local quadratic upper bounds on the
open dense set of vectors with all nonzero coordinates imply global `γ`-Lipschitz continuity of
`∇ g`. -/
theorem dualSeminorm_gradient_sub_le_of_local_quad_nonzero_coords {n : ℕ}
    {p : Seminorm ℝ (EuclideanSpace ℝ (Fin n))} (hp : IsNorm p) {γ : ℝ} (hγ : 0 ≤ γ)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_c1 : ContDiff ℝ 1 g) (hg_conv : ConvexOn ℝ Set.univ g)
    (hloc : ∀ x : EuclideanSpace ℝ (Fin n), (∀ i, x.ofLp i ≠ 0) →
      ∃ r > 0, {u : EuclideanSpace ℝ (Fin n) | p (u - x) < r} ⊆
          {u : EuclideanSpace ℝ (Fin n) | ∀ i, u.ofLp i ≠ 0} ∧
        ∀ u v : EuclideanSpace ℝ (Fin n), p (u - x) < r → p (v - x) < r →
          g v ≤ g u + ⟪gradient g u, v - u⟫_ℝ + (γ / 2) * (p (u - v)) ^ 2) :
    ∀ x y : EuclideanSpace ℝ (Fin n),
      dualSeminorm p (gradient g x - gradient g y) ≤ γ * p (x - y) :=
  dualSeminorm_gradient_sub_le_of_local_quad_nonzero_blocks hp hγ hg_c1 hg_conv hloc

end LocalToGlobal

end PaperLib.NormedSpace
