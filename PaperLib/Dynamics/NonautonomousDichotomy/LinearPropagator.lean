module

public import PaperLib.Dynamics.NonautonomousDichotomy.Continuous
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.ODE.DysonSeries

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.InnerProductSpace.Modulus
import TauCeti.Analysis.ODE.Gronwall

/-!
# Linear ODE Propagators, Time Rescaling, and Quadratic Lyapunov Operators

This module develops the propagator theory of continuous linear nonautonomous differential
equations `x' = A(t) x` on Banach and real Hilbert spaces, time-rescaling of propagators along
$C^1$ whole-line growth rates, the quadratic Lyapunov operator predicate `HasQuadraticLyapunovOp`,
the necessity direction from uniform exponential dichotomy to `HasQuadraticLyapunovOp`, and the
polar spectral projection splitting for invertible self-adjoint operators.

## Main declarations

- `Dynamics.IsLinearODEEvol`, `Dynamics.isLinearODEEvol_def`, `Dynamics.isLinearODEEvol_iff`,
  `Dynamics.eq_of_isLinearODEEvol`, `Dynamics.IsLinearODEEvol.norm_le_exp`,
  `Dynamics.IsLinearODEEvol.rescaledWholeLine_exp`, `Dynamics.continuous_rescaledWholeLineGen_exp`,
  `Dynamics.norm_rescaledWholeLineGen_exp_le`: propagator evolution families for `x' = A(t) x`,
  uniqueness, Grönwall norm bounds, and time-rescaling along differentiable whole-line growth rates.
- `Dynamics.linearODEEvol`, `Dynamics.linearODEEvol_def`, `Dynamics.linearODEEvol_apply`,
  `Dynamics.isLinearODEEvol_linearODEEvol`, `Dynamics.IsLinearODEEvol.eq_linearODEEvol`,
  `Dynamics.IsLinearODEEvol.comp`, `Dynamics.IsLinearODEEvol.comp_symm`,
  `Dynamics.IsLinearODEEvol.hasDerivAt_snd`, `Dynamics.IsLinearODEEvol.equiv`,
  `Dynamics.IsLinearODEEvol.isWholeLineEvolutionFamily`: Dyson-series construction of the
  propagator, cocycle and invertibility laws, second-variable differentiation, and embedding into
  whole-line evolution families.
- `Dynamics.HasQuadraticLyapunovOp`, `Dynamics.hasQuadraticLyapunovOp_def`,
  `Dynamics.hasQuadraticLyapunovOp_iff`: quadratic Lyapunov operator families `W : ℝ → H →L[ℝ] H`
  that are bounded, differentiable, self-adjoint, uniformly invertible, and satisfy
  `⟪W'(t) x + A(t)^* W(t) x + W(t) A(t) x, x⟫_ℝ ≤ -δ ⟪x, x⟫_ℝ`.
- `Dynamics.hasQuadraticLyapunovOp_of_hasUniformContMuDichotomyOn`: forward implication showing that
  a uniform exponential dichotomy on `ℝ` yields a quadratic Lyapunov operator family.
- `Dynamics.exists_polar_proj_of_selfAdjoint_isUnit`,
  `Dynamics.quadForm_sub_ge_of_polar_proj`, `Dynamics.quadForm_sub_le_of_polar_proj`:
  orthogonal polar spectral projection `Q` of an invertible self-adjoint operator `S` on a real
  Hilbert space and cross-form coercion bounds.
- `Dynamics.isLinearODEEvol_expContractionEvol`, `Dynamics.not_isLinearODEEvol_zero_zero`,
  `Dynamics.hasQuadraticLyapunovOp_neg_id`: positive and `[Nontrivial]` negative witnesses.

## References

* Lucas Backes, Davor Dragičević, *Multiscale linearization of nonautonomous systems*,
  arXiv:2203.03694 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped InnerProductSpace Topology

namespace Dynamics

/-! ### 1. Linear ODE propagators `x' = A(t) x` and time rescaling -/

section LinearODEEvolBasic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `IsLinearODEEvol A T` states that `T : ℝ → ℝ → E →L[ℝ] E` is the operator propagator of
the nonautonomous linear differential equation `x' = A(t) x`, i.e., `T(t, t) = Id` and
`∂_t T(t, s) = A(t) ∘ T(t, s)` for all `t, s ∈ ℝ`. -/
def IsLinearODEEvol (A : ℝ → E →L[ℝ] E) (T : ℝ → ℝ → E →L[ℝ] E) : Prop :=
  (∀ t : ℝ, T t t = ContinuousLinearMap.id ℝ E) ∧
    (∀ t s : ℝ, HasDerivAt (fun τ ↦ T τ s) ((A t).comp (T t s)) t)

lemma isLinearODEEvol_def (A : ℝ → E →L[ℝ] E) (T : ℝ → ℝ → E →L[ℝ] E) :
    IsLinearODEEvol A T =
      ((∀ t : ℝ, T t t = ContinuousLinearMap.id ℝ E) ∧
        (∀ t s : ℝ, HasDerivAt (fun τ ↦ T τ s) ((A t).comp (T t s)) t)) := rfl

@[simp, grind =]
lemma isLinearODEEvol_iff {A : ℝ → E →L[ℝ] E} {T : ℝ → ℝ → E →L[ℝ] E} :
    IsLinearODEEvol A T ↔
      (∀ t : ℝ, T t t = ContinuousLinearMap.id ℝ E) ∧
        (∀ t s : ℝ, HasDerivAt (fun τ ↦ T τ s) ((A t).comp (T t s)) t) := Iff.rfl

/-- Diagonal identity `T(t, t) = Id` for a linear ODE propagator. -/
lemma IsLinearODEEvol.diag {A : ℝ → E →L[ℝ] E} {T : ℝ → ℝ → E →L[ℝ] E}
    (hT : IsLinearODEEvol A T) (t : ℝ) : T t t = ContinuousLinearMap.id ℝ E := hT.1 t

/-- First-variable derivative `∂_t T(t, s) = A(t) ∘ T(t, s)`. -/
lemma IsLinearODEEvol.hasDerivAt_fst {A : ℝ → E →L[ℝ] E} {T : ℝ → ℝ → E →L[ℝ] E}
    (hT : IsLinearODEEvol A T) (t s : ℝ) :
    HasDerivAt (fun τ ↦ T τ s) ((A t).comp (T t s)) t := hT.2 t s

/-- Uniqueness of the linear ODE propagator: any two propagators for a continuous family `A`
coincide everywhere on `ℝ × ℝ`. -/
theorem eq_of_isLinearODEEvol {A : ℝ → E →L[ℝ] E} (hA : Continuous A)
    {T₁ T₂ : ℝ → ℝ → E →L[ℝ] E} (h₁ : IsLinearODEEvol A T₁)
    (h₂ : IsLinearODEEvol A T₂) : T₁ = T₂ := by
  have hL : Continuous (fun t ↦ ContinuousLinearMap.mul ℝ (E →L[ℝ] E) (A t)) :=
    (ContinuousLinearMap.mul ℝ (E →L[ℝ] E)).continuous.comp hA
  funext t s
  exact congrFun (hL.eq_of_hasDerivAt_clm_apply (v := fun τ ↦ T₁ τ s) (w := fun τ ↦ T₂ τ s)
    (fun τ ↦ by simpa only [ContinuousLinearMap.mul_apply', ContinuousLinearMap.mul_def]
      using h₁.2 τ s)
    (fun τ ↦ by simpa only [ContinuousLinearMap.mul_apply', ContinuousLinearMap.mul_def]
      using h₂.2 τ s)
    ((h₁.1 s).trans (h₂.1 s).symm)) t

/-- Grönwall norm bound: if `‖A t‖ ≤ M` for all `t ∈ ℝ`, then
`‖T(t, s)‖ ≤ exp (M * |t - s|)`. -/
theorem IsLinearODEEvol.norm_le_exp {A : ℝ → E →L[ℝ] E} {T : ℝ → ℝ → E →L[ℝ] E}
    (hT : IsLinearODEEvol A T) {M : ℝ} (hM : ∀ t : ℝ, ‖A t‖ ≤ M) (t s : ℝ) :
    ‖T t s‖ ≤ Real.exp (M * |t - s|) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_nonneg _) fun x ↦ ?_
  set u : ℝ → E := fun τ ↦ T τ s x
  have hu : ∀ τ : ℝ, HasDerivAt u (A τ (u τ)) τ := fun τ ↦ by
    simpa only [u, ContinuousLinearMap.comp_apply, map_zero, add_zero] using
      (hT.hasDerivAt_fst τ s).clm_apply (hasDerivAt_const τ x)
  have hbound : ∀ τ : ℝ, ‖A τ (u τ)‖ ≤ M * ‖u τ‖ := fun τ ↦
    ((A τ).le_opNorm (u τ)).trans (mul_le_mul_of_nonneg_right (hM τ) (norm_nonneg _))
  rcases le_total s t with hst | hts
  · have hg := norm_le_gronwallBound_of_norm_deriv_right_le (f := u) (f' := fun τ ↦ A τ (u τ))
      (δ := ‖x‖) (K := M) (ε := 0) (a := s) (b := t)
      (fun τ _ ↦ (hu τ).continuousAt.continuousWithinAt) (fun τ _ ↦ (hu τ).hasDerivWithinAt)
      (by simp [u, hT.diag s]) (fun τ _ ↦ by simpa only [add_zero] using hbound τ) t ⟨hst, le_rfl⟩
    rw [gronwallBound_ε0, mul_comm ‖x‖] at hg
    rwa [abs_of_nonneg (sub_nonneg.mpr hst)]
  · have hrev : ∀ τ : ℝ, HasDerivAt (fun r ↦ u (-r)) (-A (-τ) (u (-τ))) τ := fun τ ↦ by
      simpa only [Function.comp_def, neg_smul, one_smul] using (hu (-τ)).scomp τ (hasDerivAt_neg τ)
    have hg := norm_le_gronwallBound_of_norm_deriv_right_le (f := fun r ↦ u (-r))
      (f' := fun r ↦ -A (-r) (u (-r))) (δ := ‖x‖) (K := M) (ε := 0) (a := -s) (b := -t)
      (fun τ _ ↦ (hrev τ).continuousAt.continuousWithinAt) (fun τ _ ↦ (hrev τ).hasDerivWithinAt)
      (by simp [u, hT.diag s])
      (fun τ _ ↦ by simpa only [norm_neg, add_zero] using hbound (-τ)) (-t) ⟨neg_le_neg hts, le_rfl⟩
    rw [gronwallBound_ε0, neg_neg, sub_neg_eq_add, neg_add_eq_sub, mul_comm ‖x‖] at hg
    rwa [abs_of_nonpos (sub_nonpos.mpr hts), neg_sub]

/-- Time-rescaling the propagator of `x' = A(t) x` along a differentiable whole-line growth rate
`μ` with `0 < deriv μ t` yields a propagator for the rescaled linear equation
`y' = (e^t / μ'(μ⁻¹(e^t))) A(μ⁻¹(e^t)) y`. -/
theorem IsLinearODEEvol.rescaledWholeLine_exp {A : ℝ → E →L[ℝ] E} {T : ℝ → ℝ → E →L[ℝ] E}
    (hT : IsLinearODEEvol A T) {μ : ℝ → ℝ} (hμ : IsWholeLineGrowthRate μ)
    (hdiff : Differentiable ℝ μ) (hpos : ∀ t : ℝ, 0 < deriv μ t) :
    IsLinearODEEvol
      (fun t ↦ (Real.exp t / deriv μ (wholeLineTimeChangeFromExp μ t)) •
        A (wholeLineTimeChangeFromExp μ t))
      (rescaledWholeLineEvol T μ Real.exp) := by
  refine ⟨fun t ↦ hT.diag (wholeLineTimeChangeFromExp μ t), fun t s ↦ ?_⟩
  have hd_φ : HasDerivAt (wholeLineTimeChangeFromExp μ)
      (Real.exp t / deriv μ (wholeLineTimeChangeFromExp μ t)) t :=
    hasDerivAt_wholeLineTimeChangeFromExp hμ hdiff hpos t
  have hd_T := hT.hasDerivAt_fst (wholeLineTimeChangeFromExp μ t) (wholeLineTimeChangeFromExp μ s)
  simpa only [Function.comp_def, rescaledWholeLineEvol_def, wholeLineTimeChangeFromExp_def,
    ContinuousLinearMap.smul_comp] using hd_T.scomp t hd_φ

/-- Continuity of the time-rescaled generator `t ↦ (e^t / μ'(μ⁻¹(e^t))) A(μ⁻¹(e^t))` when
`A` is continuous and `μ` is a $C^1$ whole-line growth rate with positive derivative. -/
theorem continuous_rescaledWholeLineGen_exp {A : ℝ → E →L[ℝ] E} (hA : Continuous A)
    {μ : ℝ → ℝ} (hμ : IsWholeLineGrowthRate μ) (hc1 : ContDiff ℝ 1 μ)
    (hpos : ∀ t : ℝ, 0 < deriv μ t) :
    Continuous (fun t ↦ (Real.exp t / deriv μ (wholeLineTimeChangeFromExp μ t)) •
      A (wholeLineTimeChangeFromExp μ t)) := by
  have hcont_deriv : Continuous (deriv μ) := (contDiff_one_iff_deriv.mp hc1).2
  have hcont_φ : Continuous (wholeLineTimeChangeFromExp μ) :=
    continuous_wholeLineTimeChangeFromExp hμ
  exact (Real.continuous_exp.div (hcont_deriv.comp hcont_φ) fun t ↦ (hpos _).ne').smul
    (hA.comp hcont_φ)

/-- Uniform norm bound on the time-rescaled generator: if `‖A(t)‖ ≤ M (μ'(t) / μ(t))` for all
`t ∈ ℝ`, then the rescaled generator is bounded by `M`. -/
theorem norm_rescaledWholeLineGen_exp_le {A : ℝ → E →L[ℝ] E} {μ : ℝ → ℝ}
    (hμ : IsWholeLineGrowthRate μ) (hpos : ∀ t : ℝ, 0 < deriv μ t) {M : ℝ}
    (hbd : ∀ t : ℝ, ‖A t‖ ≤ M * (deriv μ t / μ t)) (t : ℝ) :
    ‖(Real.exp t / deriv μ (wholeLineTimeChangeFromExp μ t)) •
      A (wholeLineTimeChangeFromExp μ t)‖ ≤ M := by
  set φt : ℝ := wholeLineTimeChangeFromExp μ t
  have hμφ : μ φt = Real.exp t := apply_wholeLineTimeChangeFromExp hμ t
  have hderiv_pos : 0 < deriv μ φt := hpos φt
  have hexp_pos : 0 < Real.exp t := Real.exp_pos t
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have hmul := mul_le_mul_of_nonneg_left (hbd φt) (div_nonneg hexp_pos.le hderiv_pos.le)
  rw [hμφ] at hmul
  refine hmul.trans_eq ?_
  field_simp

/-- Canonical operator propagator `T(t, s)` of `x' = A(t) x`, constructed from the left and
right Dyson series of `A`. -/
noncomputable def linearODEEvol (A : ℝ → E →L[ℝ] E) (t s : ℝ) : E →L[ℝ] E :=
  (TauCeti.dysonSeriesLeft A t).comp (TauCeti.dysonSeries (-A) s)

lemma linearODEEvol_def (A : ℝ → E →L[ℝ] E) (t s : ℝ) :
    linearODEEvol A t s = (TauCeti.dysonSeriesLeft A t).comp (TauCeti.dysonSeries (-A) s) := rfl

@[simp, grind =]
lemma linearODEEvol_apply (A : ℝ → E →L[ℝ] E) (t s : ℝ) (x : E) :
    linearODEEvol A t s x = TauCeti.dysonSeriesLeft A t (TauCeti.dysonSeries (-A) s x) := rfl

end LinearODEEvolBasic

section LinearODEEvolComplete

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- For any continuous `A : ℝ → E →L[ℝ] E`, `linearODEEvol A` is a linear ODE propagator for
`x' = A(t) x`. -/
theorem isLinearODEEvol_linearODEEvol {A : ℝ → E →L[ℝ] E} (hA : Continuous A) :
    IsLinearODEEvol A (linearODEEvol A) := by
  refine ⟨fun t ↦ ?_, fun t s ↦ ?_⟩
  · rw [linearODEEvol_def, ← ContinuousLinearMap.mul_def,
      TauCeti.dysonSeriesLeft_mul_dysonSeries_neg hA t, ContinuousLinearMap.one_def]
  · simpa only [linearODEEvol_def, ← ContinuousLinearMap.mul_def, mul_assoc] using
      (TauCeti.hasDerivAt_dysonSeriesLeft hA t).mul_const (TauCeti.dysonSeries (-A) s)

/-- Every linear ODE propagator for a continuous `A` equals `linearODEEvol A`. -/
theorem IsLinearODEEvol.eq_linearODEEvol {A : ℝ → E →L[ℝ] E} (hA : Continuous A)
    {T : ℝ → ℝ → E →L[ℝ] E} (hT : IsLinearODEEvol A T) :
    T = linearODEEvol A :=
  eq_of_isLinearODEEvol hA hT (isLinearODEEvol_linearODEEvol hA)

/-- Cocycle law `T(t, s) ∘ T(s, r) = T(t, r)` for all `t, s, r ∈ ℝ`. -/
theorem IsLinearODEEvol.comp {A : ℝ → E →L[ℝ] E} (hA : Continuous A)
    {T : ℝ → ℝ → E →L[ℝ] E} (hT : IsLinearODEEvol A T) (t s r : ℝ) :
    (T t s).comp (T s r) = T t r := by
  rw [hT.eq_linearODEEvol hA]
  simp only [linearODEEvol_def, ← ContinuousLinearMap.mul_def]
  rw [mul_assoc, ← mul_assoc (TauCeti.dysonSeries (-A) s),
    TauCeti.dysonSeries_neg_mul_dysonSeriesLeft hA s, one_mul]

/-- Pointwise cocycle law `T(t, s) (T(s, r) x) = T(t, r) x`. -/
lemma IsLinearODEEvol.comp_apply {A : ℝ → E →L[ℝ] E} (hA : Continuous A)
    {T : ℝ → ℝ → E →L[ℝ] E} (hT : IsLinearODEEvol A T) (t s r : ℝ) (x : E) :
    T t s (T s r x) = T t r x :=
  DFunLike.congr_fun (hT.comp hA t s r) x

/-- Invertibility `T(t, s) ∘ T(s, t) = Id` for all `t, s ∈ ℝ`. -/
theorem IsLinearODEEvol.comp_symm {A : ℝ → E →L[ℝ] E} (hA : Continuous A)
    {T : ℝ → ℝ → E →L[ℝ] E} (hT : IsLinearODEEvol A T) (t s : ℝ) :
    (T t s).comp (T s t) = ContinuousLinearMap.id ℝ E :=
  (hT.comp hA t s t).trans (hT.diag t)

/-- Pointwise invertibility `T(t, s) (T(s, t) x) = x`. -/
lemma IsLinearODEEvol.comp_symm_apply {A : ℝ → E →L[ℝ] E} (hA : Continuous A)
    {T : ℝ → ℝ → E →L[ℝ] E} (hT : IsLinearODEEvol A T) (t s : ℝ) (x : E) :
    T t s (T s t x) = x :=
  DFunLike.congr_fun (hT.comp_symm hA t s) x

/-- Second-variable derivative `∂_s T(t, s) = -(T(t, s) ∘ A(s))`. -/
theorem IsLinearODEEvol.hasDerivAt_snd {A : ℝ → E →L[ℝ] E} (hA : Continuous A)
    {T : ℝ → ℝ → E →L[ℝ] E} (hT : IsLinearODEEvol A T) (t s : ℝ) :
    HasDerivAt (fun σ ↦ T t σ) (-((T t s).comp (A s))) s := by
  rw [hT.eq_linearODEEvol hA]
  simpa only [linearODEEvol_def, ← ContinuousLinearMap.mul_def, Pi.neg_apply, mul_neg, mul_assoc]
    using (TauCeti.hasDerivAt_dysonSeries hA.neg s).const_mul (TauCeti.dysonSeriesLeft A t)

/-- Continuous linear equivalence induced by `T(t, s)` with inverse `T(s, t)`. -/
noncomputable def IsLinearODEEvol.equiv {A : ℝ → E →L[ℝ] E} (hA : Continuous A)
    {T : ℝ → ℝ → E →L[ℝ] E} (hT : IsLinearODEEvol A T) (t s : ℝ) : E ≃L[ℝ] E :=
  ContinuousLinearEquiv.ofContinuousLinearMap (T t s) (T s t)
    (hT.comp_symm hA t s) (hT.comp_symm hA s t)

@[simp, grind =]
lemma IsLinearODEEvol.equiv_apply {A : ℝ → E →L[ℝ] E} (hA : Continuous A)
    {T : ℝ → ℝ → E →L[ℝ] E} (hT : IsLinearODEEvol A T) (t s : ℝ) (x : E) :
    hT.equiv hA t s x = T t s x := rfl

@[simp, grind =]
lemma IsLinearODEEvol.equiv_symm_apply {A : ℝ → E →L[ℝ] E} (hA : Continuous A)
    {T : ℝ → ℝ → E →L[ℝ] E} (hT : IsLinearODEEvol A T) (t s : ℝ) (x : E) :
    (hT.equiv hA t s).symm x = T s t x := rfl

/-- Every linear ODE propagator is a whole-line continuous-time evolution family. -/
theorem IsLinearODEEvol.isWholeLineEvolutionFamily {A : ℝ → E →L[ℝ] E} (hA : Continuous A)
    {T : ℝ → ℝ → E →L[ℝ] E} (hT : IsLinearODEEvol A T) :
    IsWholeLineEvolutionFamily T :=
  ⟨fun t _ ↦ hT.diag t, fun t _ s _ r _ _ _ ↦ hT.comp hA t s r, fun s _ v ↦
    (continuous_iff_continuousAt.mpr fun t ↦
      ((hT.hasDerivAt_fst t s).clm_apply (hasDerivAt_const t v)).continuousAt).continuousOn⟩

end LinearODEEvolComplete

/-! ### 2. Quadratic Lyapunov operator predicate -/

section LyapunovDef

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- `HasQuadraticLyapunovOp A` asserts the existence of a bounded differentiable family
`W : ℝ → H →L[ℝ] H` of self-adjoint uniformly invertible operators and a constant `δ > 0`
satisfying the Lyapunov differential inequality
`⟪W'(t) x + A(t)^* W(t) x + W(t) A(t) x, x⟫_ℝ ≤ -δ ⟪x, x⟫_ℝ` for all `t ∈ ℝ` and `x ∈ H`. -/
def HasQuadraticLyapunovOp (A : ℝ → H →L[ℝ] H) : Prop :=
  ∃ (W : ℝ → H →L[ℝ] H) (δ C₁ C₂ : ℝ), 0 < δ ∧ (∀ t : ℝ, ‖W t‖ ≤ C₁) ∧
    Differentiable ℝ W ∧ (∀ t : ℝ, IsSelfAdjoint (W t)) ∧
    (∀ t : ℝ, ∃ e : H ≃L[ℝ] H, (e : H →L[ℝ] H) = W t ∧ ‖(e.symm : H →L[ℝ] H)‖ ≤ C₂) ∧
    (∀ t : ℝ, ∀ x : H,
      ⟪deriv W t x + (A t).adjoint (W t x) + W t (A t x), x⟫_ℝ ≤ -δ * ⟪x, x⟫_ℝ)

lemma hasQuadraticLyapunovOp_def (A : ℝ → H →L[ℝ] H) :
    HasQuadraticLyapunovOp A =
      (∃ (W : ℝ → H →L[ℝ] H) (δ C₁ C₂ : ℝ), 0 < δ ∧ (∀ t : ℝ, ‖W t‖ ≤ C₁) ∧
        Differentiable ℝ W ∧ (∀ t : ℝ, IsSelfAdjoint (W t)) ∧
        (∀ t : ℝ, ∃ e : H ≃L[ℝ] H, (e : H →L[ℝ] H) = W t ∧ ‖(e.symm : H →L[ℝ] H)‖ ≤ C₂) ∧
        (∀ t : ℝ, ∀ x : H,
          ⟪deriv W t x + (A t).adjoint (W t x) + W t (A t x), x⟫_ℝ ≤ -δ * ⟪x, x⟫_ℝ)) := rfl

@[simp, grind =]
lemma hasQuadraticLyapunovOp_iff {A : ℝ → H →L[ℝ] H} :
    HasQuadraticLyapunovOp A ↔
      ∃ (W : ℝ → H →L[ℝ] H) (δ C₁ C₂ : ℝ), 0 < δ ∧ (∀ t : ℝ, ‖W t‖ ≤ C₁) ∧
        Differentiable ℝ W ∧ (∀ t : ℝ, IsSelfAdjoint (W t)) ∧
        (∀ t : ℝ, ∃ e : H ≃L[ℝ] H, (e : H →L[ℝ] H) = W t ∧ ‖(e.symm : H →L[ℝ] H)‖ ≤ C₂) ∧
        (∀ t : ℝ, ∀ x : H,
          ⟪deriv W t x + (A t).adjoint (W t x) + W t (A t x), x⟫_ℝ ≤ -δ * ⟪x, x⟫_ℝ) := Iff.rfl

end LyapunovDef

/-! ### 3. Forward direction `(i) → (ii)`: dichotomy implies Lyapunov operator -/

section DichotomyToLyapunov

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private noncomputable def adjointCLM : (H →L[ℝ] H) →L[ℝ] (H →L[ℝ] H) :=
  ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap

private lemma adjointCLM_apply (L : H →L[ℝ] H) : adjointCLM L = L.adjoint := rfl

private lemma hasDerivAt_adjoint {U : ℝ → H →L[ℝ] H} {U' : H →L[ℝ] H} {t : ℝ}
    (hU : HasDerivAt U U' t) : HasDerivAt (fun s ↦ (U s).adjoint) U'.adjoint t := by
  simpa only [Function.comp_def, adjointCLM_apply] using
    (ContinuousLinearMap.hasFDerivAt (adjointCLM (H := H))).comp_hasDerivAt t hU

omit [CompleteSpace H] in
private lemma hasDerivAt_comp_clm {U V : ℝ → H →L[ℝ] H} {U' V' : H →L[ℝ] H} {t : ℝ}
    (hU : HasDerivAt U U' t) (hV : HasDerivAt V V' t) :
    HasDerivAt (fun s ↦ (U s).comp (V s)) (U'.comp (V t) + (U t).comp V') t :=
  ((ContinuousLinearMap.compL ℝ H H H).hasDerivAt_of_bilinear
    (fun _ ↦ hU) (fun _ ↦ hV)).congr_deriv (add_comm _ _)

private lemma proj_conj_of_dichotomy {A : ℝ → H →L[ℝ] H} (hA : Continuous A)
    {T : ℝ → ℝ → H →L[ℝ] H} (hT : IsLinearODEEvol A T) {P : ℝ → H →L[ℝ] H} {ν N : ℝ}
    (hdich : HasContMuDichotomyOnWith univ T P Real.exp ν 0 N) (t s : ℝ) :
    P t = (T t s).comp ((P s).comp (T s t)) := by
  rcases hdich with ⟨-, -, -, hidem, hcomm, hker, -, -⟩
  rcases le_total s t with hst | hts
  · calc P t = (P t).comp ((T t s).comp (T s t)) := by
          rw [hT.comp_symm hA t s, ContinuousLinearMap.comp_id]
      _ = ((P t).comp (T t s)).comp (T s t) := (ContinuousLinearMap.comp_assoc _ _ _).symm
      _ = ((T t s).comp (P s)).comp (T s t) := by rw [← hcomm t (mem_univ _) s (mem_univ _) hst]
      _ = (T t s).comp ((P s).comp (T s t)) := ContinuousLinearMap.comp_assoc _ _ _
  · have hk := hker s (mem_univ _) t (mem_univ _) hts
    ext x
    have hPP : P t (P t x) = P t x := by
      simpa only [mul_apply_eq_comp] using DFunLike.congr_fun (hidem t (mem_univ _)).eq x
    have h1 : P s (T s t (P t x)) = T s t (P t x) := by
      simpa only [ContinuousLinearMap.comp_apply, hPP] using
        (DFunLike.congr_fun (hcomm s (mem_univ _) t (mem_univ _) hts) (P t x)).symm
    have hmem : (ContinuousLinearMap.id ℝ H - P t) x ∈ LinearMap.ker (P t : H →ₗ[ℝ] H) := by
      simp [hPP]
    have h2 : P s (T s t ((ContinuousLinearMap.id ℝ H - P t) x)) = 0 := by
      change T s t ((ContinuousLinearMap.id ℝ H - P t) x) ∈ LinearMap.ker (P s : H →ₗ[ℝ] H)
      rw [← hk.coe_equiv_apply ⟨_, hmem⟩]; exact (hk.equiv ⟨_, hmem⟩).property
    calc P t x = T t s (T s t (P t x)) := (hT.comp_symm_apply hA t s (P t x)).symm
      _ = T t s (P s (T s t (P t x)) + P s (T s t ((ContinuousLinearMap.id ℝ H - P t) x))) := by
            rw [h1, h2, add_zero]
      _ = T t s (P s (T s t x)) := by
            rw [← map_add, ← map_add, show P t x + (ContinuousLinearMap.id ℝ H - P t) x = x by simp]

private lemma contEvolBack_eq_evol_comp_sub {A : ℝ → H →L[ℝ] H} (hA : Continuous A)
    {T : ℝ → ℝ → H →L[ℝ] H} (hT : IsLinearODEEvol A T) {P : ℝ → H →L[ℝ] H} {ν N : ℝ}
    (hdich : HasContMuDichotomyOnWith univ T P Real.exp ν 0 N) {t s : ℝ} (hts : t ≤ s) :
    contEvolBack T P t s = (T t s).comp (ContinuousLinearMap.id ℝ H - P s) := by
  have hPt_conj := proj_conj_of_dichotomy hA hT hdich t s
  rcases hdich with ⟨-, -, -, hidem, -, hker, -, -⟩
  ext x; symm
  refine eq_contEvolBack_of_mem_ker (hidem s (mem_univ _)) (hker s (mem_univ _) t (mem_univ _) hts)
    ?_ (hT.comp_symm_apply hA s t _)
  change P t (T t s ((ContinuousLinearMap.id ℝ H - P s) x)) = 0
  have hPP : P s (P s x) = P s x := by
    simpa only [mul_apply_eq_comp] using DFunLike.congr_fun (hidem s (mem_univ _)).eq x
  rw [hPt_conj]
  simp only [ContinuousLinearMap.comp_apply, hT.comp_symm_apply hA s t,
    sub_apply, ContinuousLinearMap.id_apply, map_sub, hPP, sub_self]

private lemma exists_equiv_of_selfAdjoint_coercive {S : H →L[ℝ] H} (hsa : IsSelfAdjoint S)
    {C : ℝ} (hC : 0 ≤ C) (hcoerc : ∀ x : H, ‖x‖ ≤ C * ‖S x‖) :
    ∃ e : H ≃L[ℝ] H, (e : H →L[ℝ] H) = S ∧ ‖(e.symm : H →L[ℝ] H)‖ ≤ C := by
  have hinj_adj : Function.Injective S.adjoint :=
    hsa.adjoint_eq.symm ▸ ContinuousLinearMap.injective_of_forall_norm_le hcoerc
  obtain ⟨hu, hinv_norm⟩ :=
    ContinuousLinearMap.isUnit_and_norm_ringInverse_le_of_forall_norm_le hC hcoerc hinj_adj
  let e : H ≃L[ℝ] H := ContinuousLinearEquiv.ofUnit hu.unit
  have he_eq : (e : H →L[ℝ] H) = S := hu.unit_spec
  have he_symm : (e.symm : H →L[ℝ] H) = Ring.inverse S := by
    have hmul : S * (e.symm : H →L[ℝ] H) = 1 := he_eq ▸ e.coe_comp_coe_symm
    calc (e.symm : H →L[ℝ] H) = (Ring.inverse S * S) * (e.symm : H →L[ℝ] H) := by
          rw [Ring.inverse_mul_cancel _ hu, one_mul]
      _ = Ring.inverse S := by rw [mul_assoc, hmul, mul_one]
  exact ⟨e, he_eq, he_symm ▸ hinv_norm⟩

private lemma integral_exp_decay_Ioi {c r t : ℝ} (hr : 0 < r) :
    IntegrableOn (fun τ : ℝ ↦ c * Real.exp (r * t) * Real.exp (-r * τ)) (Ioi t) ∧
      ∫ τ in Ioi t, c * Real.exp (r * t) * Real.exp (-r * τ) = c / r := by
  refine ⟨(integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hr) t).const_mul _, ?_⟩
  rw [MeasureTheory.integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hr) t]
  have hexp_c : Real.exp (r * t) * Real.exp (-r * t) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  calc c * Real.exp (r * t) * (-Real.exp (-r * t) / -r)
      = c * (Real.exp (r * t) * Real.exp (-r * t)) / r := by ring
    _ = c / r := by rw [hexp_c, mul_one]

private lemma integral_exp_decay_Iic {c r t : ℝ} (hr : 0 < r) :
    IntegrableOn (fun τ : ℝ ↦ c * Real.exp (-r * t) * Real.exp (r * τ)) (Iic t) ∧
      ∫ τ in Iic t, c * Real.exp (-r * t) * Real.exp (r * τ) = c / r := by
  refine ⟨(integrableOn_exp_mul_Iic hr t).const_mul _, ?_⟩
  rw [MeasureTheory.integral_const_mul, integral_exp_mul_Iic hr t]
  have hexp_c : Real.exp (-r * t) * Real.exp (r * t) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  calc c * Real.exp (-r * t) * (Real.exp (r * t) / r)
      = c * (Real.exp (-r * t) * Real.exp (r * t)) / r := by ring
    _ = c / r := by rw [hexp_c, mul_one]

private lemma hasDerivAt_integral_Ioi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E} (hf_cont : Continuous f)
    (hf_int : ∀ s : ℝ, IntegrableOn f (Ioi s)) (t : ℝ) :
    HasDerivAt (fun s ↦ ∫ τ in Ioi s, f τ) (-f t) t := by
  have heq : (fun s ↦ ∫ τ in Ioi s, f τ) =
      fun s ↦ (∫ τ in Ioi 0, f τ) - ∫ τ in (0 : ℝ)..s, f τ :=
    funext fun s ↦
      eq_sub_of_add_eq' (intervalIntegral.integral_interval_add_Ioi (hf_int 0) (hf_int s))
  rw [heq]
  exact ((hasDerivAt_const t _).sub
    (intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable 0 t)
      (hf_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hf_cont.continuousAt)).congr_deriv
    (zero_sub _)

private lemma hasDerivAt_integral_Iic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E} (hf_cont : Continuous f)
    (hf_int : ∀ s : ℝ, IntegrableOn f (Iic s)) (t : ℝ) :
    HasDerivAt (fun s ↦ ∫ τ in Iic s, f τ) (f t) t := by
  have heq : (fun s ↦ ∫ τ in Iic s, f τ) =
      fun s ↦ (∫ τ in Iic 0, f τ) + ∫ τ in (0 : ℝ)..s, f τ :=
    funext fun s ↦ eq_add_of_sub_eq' (intervalIntegral.integral_Iic_sub_Iic (hf_int 0) (hf_int s))
  rw [heq]
  exact ((hasDerivAt_const t _).add
    (intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable 0 t)
      (hf_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hf_cont.continuousAt)).congr_deriv
    (zero_add _)

/-- Forward implication `(i) → (ii)`: if the linear ODE propagator `T` of a continuous
bounded generator `A : ℝ → H →L[ℝ] H` admits a uniform exponential dichotomy on `ℝ`, then `A`
admits a quadratic Lyapunov operator family. -/
theorem hasQuadraticLyapunovOp_of_hasUniformContMuDichotomyOn
    {A : ℝ → H →L[ℝ] H} (hA_cont : Continuous A) (hA_bdd : ∃ M : ℝ, ∀ t : ℝ, ‖A t‖ ≤ M)
    {T : ℝ → ℝ → H →L[ℝ] H} (hT : IsLinearODEEvol A T)
    (hdich_u : HasUniformContMuDichotomyOn univ T Real.exp) :
    HasQuadraticLyapunovOp A := by
  obtain ⟨M₀, hM₀⟩ := hA_bdd
  set M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
  have hM : ∀ t : ℝ, ‖A t‖ ≤ M := fun t ↦ (hM₀ t).trans (le_max_left M₀ 1)
  obtain ⟨ν, N, P, hdich⟩ := hdich_u
  have hν : 0 < ν := hdich.1
  have hN1 : 1 ≤ N := hdich.2.2.1
  have hidem : ∀ t : ℝ, IsIdempotentElem (P t) := fun t ↦ hdich.2.2.2.1 t (mem_univ _)
  set Q : ℝ → H →L[ℝ] H := fun t ↦ ContinuousLinearMap.id ℝ H - P t
  have hP_conj : ∀ t : ℝ, P t = (T t 0).comp ((P 0).comp (T 0 t)) :=
    fun t ↦ proj_conj_of_dichotomy hA_cont hT hdich t 0
  have hQ_conj : ∀ t : ℝ, Q t = (T t 0).comp ((Q 0).comp (T 0 t)) := fun t ↦ by
    simp only [Q, hP_conj t, ContinuousLinearMap.sub_comp, ContinuousLinearMap.id_comp,
      ContinuousLinearMap.comp_sub, hT.comp_symm hA_cont t 0]
  have hTP_eq : ∀ τ t : ℝ, (T τ t).comp (P t) = ((T τ 0).comp (P 0)).comp (T 0 t) :=
    fun τ t ↦ by
      rw [hP_conj t, ← ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc,
        hT.comp hA_cont τ t 0]
  have hTQ_eq : ∀ τ t : ℝ, (T τ t).comp (Q t) = ((T τ 0).comp (Q 0)).comp (T 0 t) :=
    fun τ t ↦ by
      rw [hQ_conj t, ← ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc,
        hT.comp hA_cont τ t 0]
  have hfwd_bound : ∀ τ t : ℝ, t ≤ τ →
      ‖(T τ t).comp (P t)‖ ≤ N * Real.exp (-ν * (τ - t)) := fun τ t htτ ↦ by
    have hf := hdich.2.2.2.2.2.2.1 τ (mem_univ _) t (mem_univ _) htτ
    rwa [Real.rpow_zero, mul_one, ← Real.exp_sub, ← Real.exp_mul, mul_comm (τ - t) (-ν)] at hf
  have hbwd_bound : ∀ τ t : ℝ, τ ≤ t →
      ‖(T τ t).comp (Q t)‖ ≤ N * Real.exp (-ν * (t - τ)) := fun τ t hτt ↦ by
    have hb := hdich.2.2.2.2.2.2.2 τ (mem_univ _) t (mem_univ _) hτt
    rw [contEvolBack_eq_evol_comp_sub hA_cont hT hdich hτt] at hb
    have hQQ : ((T τ t).comp (Q t)).comp (Q t) = (T τ t).comp (Q t) := by
      ext x
      have hPP : P t (P t x) = P t x := by
        simpa only [mul_apply_eq_comp] using DFunLike.congr_fun (hidem t).eq x
      simp [Q, hPP]
    rwa [hQQ, Real.rpow_zero, mul_one, ← Real.exp_sub, ← Real.exp_mul,
      mul_comm (t - τ) (-ν)] at hb
  have hP_norm : ∀ t : ℝ, ‖P t‖ ≤ N := fun t ↦ by simpa [hT.diag t] using hfwd_bound t t le_rfl
  have hgram_cont : ∀ (s : ℝ) (R : H →L[ℝ] H),
      Continuous (fun τ ↦ ((T τ s).comp R).adjoint.comp ((T τ s).comp R)) := fun s R ↦ by
    have hcR : Continuous (fun τ ↦ (T τ s).comp R) :=
      ((ContinuousLinearMap.compL ℝ H H H).flip R).continuous.comp
        (continuous_iff_continuousAt.mpr fun τ ↦ (hT.hasDerivAt_fst τ s).continuousAt)
    exact (ContinuousLinearMap.compL ℝ H H H).continuous₂.comp
      ((adjointCLM.continuous.comp hcR).prodMk hcR)
  set F : ℝ → H →L[ℝ] H :=
    fun τ ↦ ((T τ 0).comp (P 0)).adjoint.comp ((T τ 0).comp (P 0))
  set G : ℝ → H →L[ℝ] H :=
    fun τ ↦ ((T τ 0).comp (Q 0)).adjoint.comp ((T τ 0).comp (Q 0))
  have hF_conj : ∀ τ t : ℝ, (T 0 t).adjoint.comp ((F τ).comp (T 0 t)) =
      ((T τ t).comp (P t)).adjoint.comp ((T τ t).comp (P t)) := fun τ t ↦ by
    simp only [F, hTP_eq τ t, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc]
  have hG_conj : ∀ τ t : ℝ, (T 0 t).adjoint.comp ((G τ).comp (T 0 t)) =
      ((T τ t).comp (Q t)).adjoint.comp ((T τ t).comp (Q t)) := fun τ t ↦ by
    simp only [G, hTQ_eq τ t, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc]
  have hFt_int : ∀ t : ℝ,
      IntegrableOn (fun τ ↦ ((T τ t).comp (P t)).adjoint.comp ((T τ t).comp (P t))) (Ioi t) ∧
        ‖∫ τ in Ioi t, ((T τ t).comp (P t)).adjoint.comp ((T τ t).comp (P t))‖ ≤
          N ^ 2 / (2 * ν) := fun t ↦ by
    obtain ⟨hexp_i, hexp_v⟩ :=
      integral_exp_decay_Ioi (c := N ^ 2) (r := 2 * ν) (t := t) (by positivity)
    have hdom : ∀ᵐ τ ∂volume.restrict (Ioi t),
        ‖((T τ t).comp (P t)).adjoint.comp ((T τ t).comp (P t))‖ ≤
          N ^ 2 * Real.exp ((2 * ν) * t) * Real.exp (-(2 * ν) * τ) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
      calc ‖((T τ t).comp (P t)).adjoint.comp ((T τ t).comp (P t))‖
          ≤ ‖((T τ t).comp (P t)).adjoint‖ * ‖(T τ t).comp (P t)‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
        _ = ‖(T τ t).comp (P t)‖ ^ 2 := by rw [LinearIsometryEquiv.norm_map, sq]
        _ ≤ (N * Real.exp (-ν * (τ - t))) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (hfwd_bound τ t (le_of_lt hτ)) 2
        _ = N ^ 2 * Real.exp ((2 * ν) * t) * Real.exp (-(2 * ν) * τ) := by
              rw [mul_pow, ← Real.exp_natCast_mul, mul_assoc, ← Real.exp_add]
              congr 2; push_cast; ring
    exact ⟨hexp_i.mono' (hgram_cont t (P t)).aestronglyMeasurable hdom,
      (MeasureTheory.norm_integral_le_of_norm_le hexp_i hdom).trans_eq hexp_v⟩
  have hGt_int : ∀ t : ℝ,
      IntegrableOn (fun τ ↦ ((T τ t).comp (Q t)).adjoint.comp ((T τ t).comp (Q t))) (Iic t) ∧
        ‖∫ τ in Iic t, ((T τ t).comp (Q t)).adjoint.comp ((T τ t).comp (Q t))‖ ≤
          N ^ 2 / (2 * ν) := fun t ↦ by
    obtain ⟨hexp_i, hexp_v⟩ :=
      integral_exp_decay_Iic (c := N ^ 2) (r := 2 * ν) (t := t) (by positivity)
    have hdom : ∀ᵐ τ ∂volume.restrict (Iic t),
        ‖((T τ t).comp (Q t)).adjoint.comp ((T τ t).comp (Q t))‖ ≤
          N ^ 2 * Real.exp (-(2 * ν) * t) * Real.exp ((2 * ν) * τ) := by
      filter_upwards [ae_restrict_mem measurableSet_Iic] with τ hτ
      calc ‖((T τ t).comp (Q t)).adjoint.comp ((T τ t).comp (Q t))‖
          ≤ ‖((T τ t).comp (Q t)).adjoint‖ * ‖(T τ t).comp (Q t)‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
        _ = ‖(T τ t).comp (Q t)‖ ^ 2 := by rw [LinearIsometryEquiv.norm_map, sq]
        _ ≤ (N * Real.exp (-ν * (t - τ))) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (hbwd_bound τ t hτ) 2
        _ = N ^ 2 * Real.exp (-(2 * ν) * t) * Real.exp ((2 * ν) * τ) := by
              rw [mul_pow, ← Real.exp_natCast_mul, mul_assoc, ← Real.exp_add]
              congr 2; push_cast; ring
    exact ⟨hexp_i.mono' (hgram_cont t (Q t)).aestronglyMeasurable hdom,
      (MeasureTheory.norm_integral_le_of_norm_le hexp_i hdom).trans_eq hexp_v⟩
  let conjFrom (s t : ℝ) : (H →L[ℝ] H) →L[ℝ] (H →L[ℝ] H) :=
    (ContinuousLinearMap.compL ℝ H H H (T s t).adjoint).comp
      ((ContinuousLinearMap.compL ℝ H H H).flip (T s t))
  have hconj_inv : ∀ (t : ℝ) (L : H →L[ℝ] H),
      conjFrom t 0 (conjFrom 0 t L) = L := fun t L ↦ by
    change (T t 0).adjoint.comp (((T 0 t).adjoint.comp (L.comp (T 0 t))).comp (T t 0)) = L
    calc (T t 0).adjoint.comp (((T 0 t).adjoint.comp (L.comp (T 0 t))).comp (T t 0))
        = ((T 0 t).comp (T t 0)).adjoint.comp (L.comp ((T 0 t).comp (T t 0))) := by
            simp only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc]
      _ = L := by
            rw [hT.comp_symm hA_cont 0 t, ContinuousLinearMap.adjoint_id,
              ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]
  have hF_int : ∀ t : ℝ, IntegrableOn F (Ioi t) := fun t ↦
    ((conjFrom t 0).integrable_comp (hFt_int t).1).congr <| Eventually.of_forall fun τ ↦ by
      dsimp only [Function.comp_def]; rw [← hF_conj τ t]; exact hconj_inv t (F τ)
  have hG_int : ∀ t : ℝ, IntegrableOn G (Iic t) := fun t ↦
    ((conjFrom t 0).integrable_comp (hGt_int t).1).congr <| Eventually.of_forall fun τ ↦ by
      dsimp only [Function.comp_def]; rw [← hG_conj τ t]; exact hconj_inv t (G τ)
  set S₀ : ℝ → H →L[ℝ] H :=
    fun t ↦ (2 : ℝ) • ((∫ τ in Ioi t, F τ) - (∫ τ in Iic t, G τ))
  set W : ℝ → H →L[ℝ] H := fun t ↦ (T 0 t).adjoint.comp ((S₀ t).comp (T 0 t))
  have hW_int : ∀ t : ℝ, W t = (2 : ℝ) •
      ((∫ τ in Ioi t, ((T τ t).comp (P t)).adjoint.comp ((T τ t).comp (P t))) -
       (∫ τ in Iic t, ((T τ t).comp (Q t)).adjoint.comp ((T τ t).comp (Q t)))) := fun t ↦ by
    have h1 := ((conjFrom 0 t).integral_comp_comm (hF_int t)).symm.trans
      (setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ hF_conj τ t)
    have h2 := ((conjFrom 0 t).integral_comp_comm (hG_int t)).symm.trans
      (setIntegral_congr_fun measurableSet_Iic fun τ _ ↦ hG_conj τ t)
    change conjFrom 0 t (S₀ t) = _; rw [map_smul, map_sub, h1, h2]
  have hS₀_deriv : ∀ t : ℝ, HasDerivAt S₀ ((-2 : ℝ) • (F t + G t)) t := fun t ↦ by
    refine (((hasDerivAt_integral_Ioi (hgram_cont 0 (P 0)) hF_int t).sub
      (hasDerivAt_integral_Iic (hgram_cont 0 (Q 0)) hG_int t)).const_smul (2 : ℝ)).congr_deriv ?_
    ext x
    simp only [smul_apply, sub_apply, neg_apply, add_apply, neg_smul, smul_sub, smul_neg, smul_add]
    abel
  have hW_deriv : ∀ t : ℝ, HasDerivAt W
      ((-2 : ℝ) • ((P t).adjoint.comp (P t) + (Q t).adjoint.comp (Q t)) -
        (A t).adjoint.comp (W t) - (W t).comp (A t)) t := fun t ↦ by
    have hT0_d := hT.hasDerivAt_snd hA_cont 0 t
    have hT0_adj_d :
        HasDerivAt (fun s ↦ (T 0 s).adjoint) (-((A t).adjoint.comp (T 0 t).adjoint)) t :=
      (hasDerivAt_adjoint hT0_d).congr_deriv (by simp [ContinuousLinearMap.adjoint_comp])
    refine (hasDerivAt_comp_clm hT0_adj_d
      (hasDerivAt_comp_clm (hS₀_deriv t) hT0_d)).congr_deriv ?_
    have hFG : (T 0 t).adjoint.comp (((-2 : ℝ) • (F t + G t)).comp (T 0 t)) =
        (-2 : ℝ) • ((P t).adjoint.comp (P t) + (Q t).adjoint.comp (Q t)) := by
      have hp := hF_conj t t; have hq := hG_conj t t
      rw [hT.diag t, ContinuousLinearMap.id_comp] at hp hq
      simp only [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
        ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, hp, hq]
    ext x
    have hFGx := DFunLike.congr_fun hFG x
    simp only [W, add_apply, sub_apply, neg_apply, ContinuousLinearMap.comp_apply,
      map_add, map_neg] at hFGx ⊢
    rw [hFGx]; abel
  have hW_norm : ∀ t : ℝ, ‖W t‖ ≤ 2 * N ^ 2 / ν := fun t ↦ by
    rw [hW_int t, norm_smul, Real.norm_of_nonneg zero_le_two]
    calc 2 * ‖(∫ τ in Ioi t, ((T τ t).comp (P t)).adjoint.comp ((T τ t).comp (P t))) -
              (∫ τ in Iic t, ((T τ t).comp (Q t)).adjoint.comp ((T τ t).comp (Q t)))‖
        ≤ 2 * (N ^ 2 / (2 * ν) + N ^ 2 / (2 * ν)) := by
            gcongr; exact (norm_sub_le _ _).trans (add_le_add (hFt_int t).2 (hGt_int t).2)
      _ = 2 * N ^ 2 / ν := by field_simp; ring
  have hW_sa : ∀ t : ℝ, IsSelfAdjoint (W t) := fun t ↦ by
    rw [ContinuousLinearMap.isSelfAdjoint_iff']
    have hintF : (∫ τ in Ioi t, F τ).adjoint = ∫ τ in Ioi t, F τ :=
      (adjointCLM.integral_comp_comm (hF_int t)).symm.trans <|
        setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ by
          simp [adjointCLM_apply, F, ContinuousLinearMap.adjoint_comp,
            ContinuousLinearMap.comp_assoc]
    have hintG : (∫ τ in Iic t, G τ).adjoint = ∫ τ in Iic t, G τ :=
      (adjointCLM.integral_comp_comm (hG_int t)).symm.trans <|
        setIntegral_congr_fun measurableSet_Iic fun τ _ ↦ by
          simp [adjointCLM_apply, G, ContinuousLinearMap.adjoint_comp,
            ContinuousLinearMap.comp_assoc]
    simp only [W, S₀, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
      map_smul, map_sub, hintF, hintG, ContinuousLinearMap.comp_assoc]
  have hW_lyap : ∀ t : ℝ, ∀ x : H,
      ⟪deriv W t x + (A t).adjoint (W t x) + W t (A t x), x⟫_ℝ ≤
        -(1 : ℝ) * ⟪x, x⟫_ℝ := fun t x ↦ by
    rw [(hW_deriv t).deriv]
    have hsum : ((-2 : ℝ) • ((P t).adjoint.comp (P t) + (Q t).adjoint.comp (Q t)) -
        (A t).adjoint.comp (W t) - (W t).comp (A t)) x + (A t).adjoint (W t x) + W t (A t x) =
        (-2 : ℝ) • ((P t).adjoint (P t x) + (Q t).adjoint (Q t x)) := by
      simp only [sub_apply, smul_apply, add_apply, ContinuousLinearMap.comp_apply]; abel
    rw [hsum, inner_smul_left, inner_add_left, ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.adjoint_inner_left]
    simp only [conj_trivial, real_inner_self_eq_norm_sq]
    have htri : ‖x‖ ≤ ‖P t x‖ + ‖Q t x‖ := by
      calc ‖x‖ = ‖P t x + Q t x‖ := by simp [Q]
        _ ≤ ‖P t x‖ + ‖Q t x‖ := norm_add_le _ _
    have hsq1 := pow_le_pow_left₀ (norm_nonneg x) htri 2
    nlinarith [sq_nonneg (‖P t x‖ - ‖Q t x‖)]
  have hpt_low : ∀ t τ : ℝ, ∀ v : H,
      Real.exp (-2 * M * |t - τ|) * ‖v‖ ^ 2 ≤ ‖T τ t v‖ ^ 2 := fun t τ v ↦ by
    have hle : ‖v‖ ≤ Real.exp (M * |t - τ|) * ‖T τ t v‖ := by
      calc ‖v‖ = ‖T t τ (T τ t v)‖ := by rw [hT.comp_symm_apply hA_cont t τ]
        _ ≤ ‖T t τ‖ * ‖T τ t v‖ := (T t τ).le_opNorm _
        _ ≤ Real.exp (M * |t - τ|) * ‖T τ t v‖ :=
              mul_le_mul_of_nonneg_right (hT.norm_le_exp hM t τ) (norm_nonneg _)
    have hsq := pow_le_pow_left₀ (norm_nonneg v) hle 2
    rw [mul_pow, ← Real.exp_natCast_mul] at hsq
    have hmul := mul_le_mul_of_nonneg_left hsq (Real.exp_nonneg (-2 * M * |t - τ|))
    have hcancel : Real.exp (-2 * M * |t - τ|) * Real.exp ((2 : ℕ) * (M * |t - τ|)) = 1 := by
      rw [← Real.exp_add]
      have : -2 * M * |t - τ| + (2 : ℕ) * (M * |t - τ|) = 0 := by push_cast; ring
      rw [this, Real.exp_zero]
    rwa [← mul_assoc, hcancel, one_mul] at hmul
  have hW_inv : ∀ t : ℝ, ∃ e : H ≃L[ℝ] H,
      (e : H →L[ℝ] H) = W t ∧ ‖(e.symm : H →L[ℝ] H)‖ ≤ 2 * M * (2 * N + 1) := fun t ↦ by
    refine exists_equiv_of_selfAdjoint_coercive (hW_sa t) (by positivity) fun x ↦ ?_
    by_cases hx0 : x = 0
    · simp [hx0]
    set x₁ : H := P t x; set x₂ : H := Q t x; set y : H := x₁ - x₂
    have hy_norm : ‖y‖ ≤ (2 * N + 1) * ‖x‖ := by
      rw [show y = (2 : ℝ) • P t x - x by
        simp only [y, x₁, x₂, Q, sub_apply, ContinuousLinearMap.id_apply, two_smul]; abel]
      calc ‖(2 : ℝ) • P t x - x‖ ≤ ‖(2 : ℝ) • P t x‖ + ‖x‖ := norm_sub_le _ _
        _ = 2 * ‖P t x‖ + ‖x‖ := by rw [norm_smul, Real.norm_of_nonneg zero_le_two]
        _ ≤ 2 * (N * ‖x‖) + ‖x‖ := by
              gcongr; exact ((P t).le_opNorm x).trans
                (mul_le_mul_of_nonneg_right (hP_norm t) (norm_nonneg x))
        _ = (2 * N + 1) * ‖x‖ := by ring
    have hPP : P t (P t x) = P t x := by
      simpa only [mul_apply_eq_comp] using DFunLike.congr_fun (hidem t).eq x
    have hPQ : P t x₂ = 0 := by simp [x₂, Q, hPP]
    have hQP : Q t x₁ = 0 := by simp [x₁, Q, hPP]
    have hQx₂ : Q t x₂ = x₂ := by simp [x₂, Q, hPP]
    let evalY : (H →L[ℝ] H) →L[ℝ] ℝ :=
      (innerSL ℝ y).comp (ContinuousLinearMap.apply ℝ H x)
    have heval_apply : ∀ L : H →L[ℝ] H, evalY L = ⟪L x, y⟫_ℝ := fun L ↦ by
      simp [evalY, real_inner_comm]
    have h1_fn : ∀ τ : ℝ,
        evalY (((T τ t).comp (P t)).adjoint.comp ((T τ t).comp (P t))) =
          ‖T τ t x₁‖ ^ 2 := fun τ ↦ by
      rw [heval_apply]; simp [ContinuousLinearMap.adjoint_inner_left, y, hPP, hPQ, x₁]
    have h2_fn : ∀ τ : ℝ,
        evalY (((T τ t).comp (Q t)).adjoint.comp ((T τ t).comp (Q t))) =
          -(‖T τ t x₂‖ ^ 2) := fun τ ↦ by
      rw [heval_apply]; simp [ContinuousLinearMap.adjoint_inner_left, y, hQP, hQx₂, x₂]
    have hWy : ⟪W t x, y⟫_ℝ = 2 *
        ((∫ τ in Ioi t, ‖T τ t x₁‖ ^ 2) + (∫ τ in Iic t, ‖T τ t x₂‖ ^ 2)) := by
      rw [← heval_apply (W t), hW_int t, map_smul, map_sub, smul_eq_mul,
        ← evalY.integral_comp_comm (hFt_int t).1, ← evalY.integral_comp_comm (hGt_int t).1,
        setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ h1_fn τ,
        setIntegral_congr_fun measurableSet_Iic fun τ _ ↦ h2_fn τ, integral_neg, sub_neg_eq_add]
    have hint_norm1 : IntegrableOn (fun τ ↦ ‖T τ t x₁‖ ^ 2) (Ioi t) :=
      (evalY.integrable_comp (hFt_int t).1).congr (Eventually.of_forall h1_fn)
    have hint_norm2 : IntegrableOn (fun τ ↦ ‖T τ t x₂‖ ^ 2) (Iic t) :=
      (evalY.integrable_comp (hGt_int t).1).neg.congr
        (Eventually.of_forall fun τ ↦ neg_eq_iff_eq_neg.mpr (h2_fn τ))
    have hlow1 : ‖x₁‖ ^ 2 / (2 * M) ≤ ∫ τ in Ioi t, ‖T τ t x₁‖ ^ 2 := by
      obtain ⟨hexp1, hval1⟩ :=
        integral_exp_decay_Ioi (c := ‖x₁‖ ^ 2) (r := 2 * M) (t := t) (by positivity)
      rw [← hval1]
      refine setIntegral_mono_on hexp1 hint_norm1 measurableSet_Ioi fun τ hτ ↦ ?_
      have habs : |t - τ| = τ - t := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (le_of_lt hτ))]
      rw [show ‖x₁‖ ^ 2 * Real.exp ((2 * M) * t) * Real.exp (-(2 * M) * τ) =
        Real.exp (-2 * M * |t - τ|) * ‖x₁‖ ^ 2 by
          rw [habs, mul_assoc, ← Real.exp_add, mul_comm (‖x₁‖ ^ 2)]; congr 2; ring]
      exact hpt_low t τ x₁
    have hlow2 : ‖x₂‖ ^ 2 / (2 * M) ≤ ∫ τ in Iic t, ‖T τ t x₂‖ ^ 2 := by
      obtain ⟨hexp2, hval2⟩ :=
        integral_exp_decay_Iic (c := ‖x₂‖ ^ 2) (r := 2 * M) (t := t) (by positivity)
      rw [← hval2]
      refine setIntegral_mono_on hexp2 hint_norm2 measurableSet_Iic fun τ hτ ↦ ?_
      have habs : |t - τ| = t - τ := abs_of_nonneg (sub_nonneg.mpr hτ)
      rw [show ‖x₂‖ ^ 2 * Real.exp (-(2 * M) * t) * Real.exp ((2 * M) * τ) =
        Real.exp (-2 * M * |t - τ|) * ‖x₂‖ ^ 2 by
          rw [habs, mul_assoc, ← Real.exp_add, mul_comm (‖x₂‖ ^ 2)]; congr 2; ring]
      exact hpt_low t τ x₂
    have hx_sum : ‖x‖ ^ 2 ≤ 2 * (‖x₁‖ ^ 2 + ‖x₂‖ ^ 2) := by
      have htri : ‖x‖ ≤ ‖x₁‖ + ‖x₂‖ :=
        (by simp [x₁, x₂, Q] : ‖x‖ = ‖x₁ + x₂‖).trans_le (norm_add_le _ _)
      have hsq := pow_le_pow_left₀ (norm_nonneg x) htri 2
      nlinarith [sq_nonneg (‖x₁‖ - ‖x₂‖)]
    have hWy_low : ‖x‖ ^ 2 / (2 * M) ≤ ⟪W t x, y⟫_ℝ := by
      rw [hWy]
      have hxM : ‖x‖ ^ 2 / (2 * M) ≤ 2 * (‖x₁‖ ^ 2 / (2 * M) + ‖x₂‖ ^ 2 / (2 * M)) := by
        rw [show 2 * (‖x₁‖ ^ 2 / (2 * M) + ‖x₂‖ ^ 2 / (2 * M)) = (‖x₁‖ ^ 2 + ‖x₂‖ ^ 2) / M by
          field_simp, div_le_div_iff₀ (by positivity) hM_pos]
        nlinarith
      exact hxM.trans (mul_le_mul_of_nonneg_left (add_le_add hlow1 hlow2) zero_le_two)
    have hcs : ⟪W t x, y⟫_ℝ ≤ ‖W t x‖ * ((2 * N + 1) * ‖x‖) :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hy_norm (norm_nonneg _))
    have hcomb : ‖x‖ ^ 2 ≤ (2 * M * (2 * N + 1) * ‖W t x‖) * ‖x‖ := by
      have := hWy_low.trans hcs; rw [div_le_iff₀ (by positivity)] at this; linarith
    exact le_of_mul_le_mul_right (by simpa [sq] using hcomb) (norm_pos_iff.mpr hx0)
  exact ⟨W, 1, 2 * N ^ 2 / ν, 2 * M * (2 * N + 1), zero_lt_one, hW_norm,
    fun t ↦ (hW_deriv t).differentiableAt, hW_sa, hW_inv, hW_lyap⟩

end DichotomyToLyapunov

/-! ### 4. Spectral polar projection for invertible self-adjoint operators -/

section PolarProjection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Orthogonal spectral polar projection `Q` associated with an invertible self-adjoint operator
`S : H →L[ℝ] H`: `Q` is an orthogonal projection commuting with `S` such that `S` is positive
semidefinite on `Ran Q` (`Q x = x → 0 ≤ ⟪S x, x⟫_ℝ`) and negative semidefinite on `ker Q`
(`Q x = 0 → ⟪S x, x⟫_ℝ ≤ 0`). -/
theorem exists_polar_proj_of_selfAdjoint_isUnit {S : H →L[ℝ] H}
    (hsa : IsSelfAdjoint S) (hu : IsUnit S) :
    ∃ Q : H →L[ℝ] H, IsIdempotentElem Q ∧ IsSelfAdjoint Q ∧ Commute S Q ∧
      ‖Q‖ ≤ 1 ∧ ‖ContinuousLinearMap.id ℝ H - Q‖ ≤ 1 ∧
      (∀ x : H, Q x = x → 0 ≤ ⟪S x, x⟫_ℝ) ∧ (∀ x : H, Q x = 0 → ⟪S x, x⟫_ℝ ≤ 0) := by
  have hSin : S.IsInvertible :=
    let ⟨u, hu⟩ := hu; ⟨ContinuousLinearEquiv.unitsEquiv ℝ H u, hu ▸ rfl⟩
  have hMu : IsUnit S.modulus := (S.isStrictlyPositive_modulus_of_isInvertible hSin).isUnit
  have hcommM : Commute S S.modulus :=
    S.commute_modulus_of_commute (by rw [hsa.adjoint_eq]; exact Commute.mul_right rfl rfl)
  have hMinv_sa : IsSelfAdjoint (Ring.inverse S.modulus) := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff', ← ContinuousLinearMap.ringInverse_adjoint,
      S.isSelfAdjoint_modulus.adjoint_eq]
  have hcommMinv : Commute S (Ring.inverse S.modulus) := by
    change S * Ring.inverse S.modulus = Ring.inverse S.modulus * S
    calc S * Ring.inverse S.modulus
        = (Ring.inverse S.modulus * S.modulus) * (S * Ring.inverse S.modulus) := by
            rw [Ring.inverse_mul_cancel _ hMu, one_mul]
      _ = Ring.inverse S.modulus * (S * S.modulus) * Ring.inverse S.modulus := by
            simp only [mul_assoc, hcommM.eq]
      _ = Ring.inverse S.modulus * S := by
            simp only [mul_assoc, Ring.mul_inverse_cancel _ hMu, mul_one]
  set U : H →L[ℝ] H := (Ring.inverse S.modulus).comp S
  have hU_sa : IsSelfAdjoint U := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff', ContinuousLinearMap.adjoint_comp,
      hsa.adjoint_eq, hMinv_sa.adjoint_eq]
    exact hcommMinv.eq
  have hU_sq : U * U = 1 := by
    have hMM : S.modulus * S.modulus = S * S := by
      simpa only [ContinuousLinearMap.mul_def, hsa.adjoint_eq] using S.modulus_comp_modulus
    calc U * U = Ring.inverse S.modulus * (S * Ring.inverse S.modulus) * S := by
          change (Ring.inverse S.modulus * S) * (Ring.inverse S.modulus * S) = _
          simp only [mul_assoc]
      _ = Ring.inverse S.modulus * (Ring.inverse S.modulus * S.modulus) * S.modulus := by
          rw [hcommMinv.eq]; simp only [mul_assoc, hMM]
      _ = 1 := by rw [Ring.inverse_mul_cancel _ hMu, mul_one, Ring.inverse_mul_cancel _ hMu]
  set Q : H →L[ℝ] H := (2⁻¹ : ℝ) • (ContinuousLinearMap.id ℝ H + U)
  have hQ_idem : IsIdempotentElem Q := by
    have h1 : (1 + U) * (1 + U) = (2 : ℝ) • (1 + U) := by
      calc (1 + U) * (1 + U) = 1 + U + U + U * U := by noncomm_ring
        _ = (2 : ℝ) • (1 + U) := by rw [hU_sq, two_smul]; abel
    change ((2⁻¹ : ℝ) • (1 + U)) * ((2⁻¹ : ℝ) • (1 + U)) = (2⁻¹ : ℝ) • (1 + U)
    rw [smul_mul_smul_comm, h1, smul_smul]; norm_num
  have hQ_sa : IsSelfAdjoint Q := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff']
    simp [Q, hU_sa.adjoint_eq, ContinuousLinearMap.adjoint_id]
  have hidem_norm : ∀ {P : H →L[ℝ] H},
      IsIdempotentElem P → IsSelfAdjoint P → ‖P‖ ≤ 1 := fun {P} hPi hPsa ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul]
    have hPPx : P (P x) = P x := by
      simpa only [mul_apply_eq_comp] using DFunLike.congr_fun hPi.eq x
    have hsq : ‖P x‖ ^ 2 ≤ ‖P x‖ * ‖x‖ := by
      calc ‖P x‖ ^ 2 = ⟪P x, P x⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
        _ = ⟪x, P.adjoint (P x)⟫_ℝ := by rw [ContinuousLinearMap.adjoint_inner_right]
        _ = ⟪x, P (P x)⟫_ℝ := by rw [hPsa.adjoint_eq]
        _ = ⟪x, P x⟫_ℝ := by rw [hPPx]
        _ = ⟪P x, x⟫_ℝ := real_inner_comm _ _
        _ ≤ ‖P x‖ * ‖x‖ := real_inner_le_norm _ _
    rcases eq_or_lt_of_le (norm_nonneg (P x)) with h0 | hpos
    · rw [← h0]; exact norm_nonneg x
    · exact le_of_mul_le_mul_left (by simpa only [sq] using hsq) hpos
  have hMU : ∀ x : H, S.modulus (U x) = S x := fun x ↦ DFunLike.congr_fun
    (show S.modulus * (Ring.inverse S.modulus * S) = S by
      rw [← mul_assoc, Ring.mul_inverse_cancel _ hMu, one_mul]) x
  have hM_pos : ∀ x : H, 0 ≤ ⟪S.modulus x, x⟫_ℝ := fun x ↦ by
    simpa [ContinuousLinearMap.reApplyInnerSelf_apply] using S.isPositive_modulus.2 x
  have h2Q : ∀ x : H, (2 : ℝ) • Q x = x + U x := fun x ↦ by
    change (2 : ℝ) • ((2⁻¹ : ℝ) • (x + U x)) = x + U x; rw [smul_smul]; norm_num
  refine ⟨Q, hQ_idem, hQ_sa,
    (Commute.one_right S).add_right (Commute.mul_right hcommMinv rfl) |>.smul_right (2⁻¹ : ℝ),
    hidem_norm hQ_idem hQ_sa,
    hidem_norm hQ_idem.one_sub ((IsSelfAdjoint.one (R := H →L[ℝ] H)).sub hQ_sa),
    fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hUx : U x = x :=
      add_left_cancel (by have h2 := h2Q x; rw [hx, two_smul] at h2; exact h2.symm)
    rw [← hMU x, hUx]; exact hM_pos x
  · have hUx : U x = -x :=
      eq_neg_of_add_eq_zero_right (by have h2 := h2Q x; rw [hx, smul_zero] at h2; exact h2.symm)
    rw [← hMU x, hUx, map_neg, inner_neg_left, neg_nonpos]; exact hM_pos x

/-- Lower quadratic-form bound against the orthogonal polar projection `Q`: if `Q w₁ = w₁` and
`‖S‖ ≤ C₁`, then `-C₁ ‖w₂‖² ≤ ⟪S (w₁ - w₂), w₁ - w₂⟫_ℝ` for any `w₂ : H`. -/
lemma quadForm_sub_ge_of_polar_proj {S Q : H →L[ℝ] H}
    (hS_sa : IsSelfAdjoint S) {C₁ : ℝ} (hS_norm : ‖S‖ ≤ C₁) (hC₁ : 0 ≤ C₁)
    (hQ_idem : IsIdempotentElem Q) (hQ_sa : IsSelfAdjoint Q) (hcomm : Commute S Q)
    (hQ_compl_norm : ‖ContinuousLinearMap.id ℝ H - Q‖ ≤ 1)
    (hpos : ∀ x : H, Q x = x → 0 ≤ ⟪S x, x⟫_ℝ) {w₁ : H} (hw₁ : Q w₁ = w₁) (w₂ : H) :
    -C₁ * ‖w₂‖ ^ 2 ≤ ⟪S (w₁ - w₂), w₁ - w₂⟫_ℝ := by
  set a : H := w₁ - Q w₂
  set b : H := (ContinuousLinearMap.id ℝ H - Q) w₂
  have hQQ : Q (Q w₂) = Q w₂ := by
    simpa only [mul_apply_eq_comp] using DFunLike.congr_fun hQ_idem.eq w₂
  have hQa : Q a = a := by simp [a, hw₁, hQQ]
  have hQb : Q b = 0 := by simp [b, hQQ]
  have horth : ⟪S a, b⟫_ℝ = 0 := by
    calc ⟪S a, b⟫_ℝ = ⟪S (Q a), b⟫_ℝ := by rw [hQa]
      _ = ⟪Q (S a), b⟫_ℝ := by
            simpa only [mul_apply_eq_comp] using
              congrArg (⟪·, b⟫_ℝ) (DFunLike.congr_fun hcomm.eq a)
      _ = ⟪S a, Q b⟫_ℝ := by
            rw [← ContinuousLinearMap.adjoint_inner_right, hQ_sa.adjoint_eq]
      _ = 0 := by rw [hQb, inner_zero_right]
  have horth2 : ⟪S b, a⟫_ℝ = 0 := by
    rw [← ContinuousLinearMap.adjoint_inner_right, hS_sa.adjoint_eq, real_inner_comm, horth]
  have hb_norm : ‖b‖ ≤ ‖w₂‖ := by
    simpa only [one_mul] using ((ContinuousLinearMap.id ℝ H - Q).le_opNorm w₂).trans
      (mul_le_mul_of_nonneg_right hQ_compl_norm (norm_nonneg w₂))
  have h1 : |⟪S b, b⟫_ℝ| ≤ C₁ * ‖w₂‖ ^ 2 := by
    calc |⟪S b, b⟫_ℝ| ≤ ‖S b‖ * ‖b‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖S‖ * ‖b‖) * ‖b‖ :=
            mul_le_mul_of_nonneg_right (S.le_opNorm b) (norm_nonneg b)
      _ ≤ (C₁ * ‖w₂‖) * ‖w₂‖ := by gcongr
      _ = C₁ * ‖w₂‖ ^ 2 := by ring
  rw [show w₁ - w₂ = a - b by simp only [a, b, sub_apply, ContinuousLinearMap.id_apply]; abel,
    show ⟪S (a - b), a - b⟫_ℝ = ⟪S a, a⟫_ℝ + ⟪S b, b⟫_ℝ by
      simp only [map_sub, inner_sub_left, inner_sub_right, horth, horth2]; ring]
  linarith [hpos a hQa, (abs_le.mp h1).1]

/-- Upper quadratic-form bound against the orthogonal polar projection `Q`: if `Q w₁ = 0` and
`‖S‖ ≤ C₁`, then `⟪S (w₂ - w₁), w₂ - w₁⟫_ℝ ≤ C₁ ‖w₂‖²` for any `w₂ : H`. -/
lemma quadForm_sub_le_of_polar_proj {S Q : H →L[ℝ] H}
    (hS_sa : IsSelfAdjoint S) {C₁ : ℝ} (hS_norm : ‖S‖ ≤ C₁) (hC₁ : 0 ≤ C₁)
    (hQ_idem : IsIdempotentElem Q) (hQ_sa : IsSelfAdjoint Q) (hcomm : Commute S Q)
    (hQ_norm : ‖Q‖ ≤ 1) (hneg : ∀ x : H, Q x = 0 → ⟪S x, x⟫_ℝ ≤ 0)
    {w₁ : H} (hw₁ : Q w₁ = 0) (w₂ : H) :
    ⟪S (w₂ - w₁), w₂ - w₁⟫_ℝ ≤ C₁ * ‖w₂‖ ^ 2 := by
  have h := quadForm_sub_ge_of_polar_proj (Q := ContinuousLinearMap.id ℝ H - Q)
    hS_sa.neg (by simpa using hS_norm) hC₁
    hQ_idem.one_sub ((IsSelfAdjoint.one (R := H →L[ℝ] H)).sub hQ_sa)
    (((Commute.one_right S).sub_right hcomm).neg_left) (by rwa [sub_sub_self])
    (fun x hx ↦ by rw [neg_apply, inner_neg_left, neg_nonneg]; exact hneg x (sub_eq_self.mp hx))
    (by simp [hw₁] : (ContinuousLinearMap.id ℝ H - Q) w₁ = w₁) w₂
  have hsymm : ⟪(-S) (w₁ - w₂), w₁ - w₂⟫_ℝ = -⟪S (w₂ - w₁), w₂ - w₁⟫_ℝ := by
    rw [show w₁ - w₂ = -(w₂ - w₁) from (neg_sub _ _).symm,
      neg_apply, map_neg, neg_neg, inner_neg_right]
  linarith

end PolarProjection

/-! ### 5. Non-vacuity and separation witnesses on `[Nontrivial]` carriers -/

section NonVacuityWitnesses

/-- `expContractionEvol` is the linear ODE propagator of the autonomous contraction `x' = -x`. -/
theorem isLinearODEEvol_expContractionEvol {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsLinearODEEvol (fun _ : ℝ ↦ -ContinuousLinearMap.id ℝ E) (expContractionEvol (X := E)) := by
  refine ⟨fun t ↦ by simp [expContractionEvol_def], fun t s ↦ ?_⟩
  have hexp : HasDerivAt (fun τ : ℝ ↦ Real.exp (-(τ - s))) (-Real.exp (-(t - s))) t := by
    have hlin : HasDerivAt (fun τ : ℝ ↦ -(τ - s)) (-1) t :=
      ((hasDerivAt_id t).sub_const s).fun_neg
    exact hlin.exp.congr_deriv (by ring)
  refine (hexp.smul_const (ContinuousLinearMap.id ℝ E)).congr_deriv ?_
  ext v; simp [expContractionEvol_apply]

/-- Negative `[Nontrivial]` witness: on any nontrivial normed space `E`, the identically zero
family `0 : ℝ → ℝ → E →L[ℝ] E` is not a linear ODE propagator for `0 : ℝ → E →L[ℝ] E`. -/
theorem not_isLinearODEEvol_zero_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] :
    ¬ IsLinearODEEvol (0 : ℝ → E →L[ℝ] E) (0 : ℝ → ℝ → E →L[ℝ] E) := by
  rintro ⟨hdiag, -⟩
  have h01 : (0 : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E := hdiag 0
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  exact hv (DFunLike.congr_fun h01.symm v)

/-- Positive witness: on any real Hilbert space `H`, the autonomous generator `A(t) = -Id` admits
the constant quadratic Lyapunov operator `W(t) = Id` with `δ = 2` and norm bounds
`C₁ = C₂ = 1`. -/
theorem hasQuadraticLyapunovOp_neg_id {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] :
    HasQuadraticLyapunovOp (fun _ : ℝ ↦ -ContinuousLinearMap.id ℝ H) := by
  refine ⟨fun _ ↦ ContinuousLinearMap.id ℝ H, 2, 1, 1, zero_lt_two,
    fun _ ↦ ContinuousLinearMap.norm_id_le, differentiable_const _,
    fun _ ↦ IsSelfAdjoint.one (R := H →L[ℝ] H),
    fun _ ↦ ⟨ContinuousLinearEquiv.refl ℝ H, rfl, ContinuousLinearMap.norm_id_le⟩,
    fun t x ↦ ?_⟩
  rw [deriv_const]
  simp only [zero_apply, ContinuousLinearMap.id_apply, neg_apply, map_neg,
    ContinuousLinearMap.adjoint_id, zero_add]
  linarith [real_inner_self_nonneg (x := x),
    show ⟪-x + -x, x⟫_ℝ = -2 * ⟪x, x⟫_ℝ by rw [inner_add_left, inner_neg_left]; ring]

end NonVacuityWitnesses

end Dynamics
