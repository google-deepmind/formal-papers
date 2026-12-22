module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Asymptotic Phase, Isochrons, Phase Reduction, and Affine Covariance

This module develops reusable foundations for asymptotic phase reduction of continuous-time
dynamical systems in general normed and inner-product spaces:

- Asymptotic phase equivalence (`AsymptoticallyInPhase`) and isochron fibers (`isochronSet`) for
  flows on a normed additive commutative group, including equivalence-relation properties,
  fiber-coincidence characterizations, and non-vacuity / non-tautology witnesses on `[Nontrivial]`
  spaces.
- First-order unperturbed and perturbed phase reduction along differentiable trajectories in both
  Fréchet-derivative (`HasDerivAt.phase_of_unperturbed`, `HasDerivAt.phase_of_perturbed`) and
  Hilbert-space gradient (`HasDerivAt.phase_of_unperturbed_gradient`,
  `HasDerivAt.phase_of_perturbed_gradient`) forms.
- Malkin's adjoint equation and bilinear conservation along solutions of the linearized and adjoint
  equations, both pointwise (`HasDerivAt.inner_adjoint_eq_zero`,
  `HasDerivAt.inner_adjoint_eq_zero_of_smul`, `HasDerivAt.inner_adjoint_eq_zero_of_adjoint`) and
  globally on `ℝ` (`inner_adjoint_eq_const`, `inner_adjoint_eq_const_of_smul`,
  `inner_adjoint_eq_const_of_adjoint`).
- Affine coordinate preprocessing (`affinePreprocess`, `affinePreprocessInv`,
  `affineTransformedField`, `affinePreprocessHomeomorph`), dynamical covariance of trajectories
  (`HasDerivAt.affinePreprocess`, `HasDerivAt.affine_coord_change`), and invariance of asymptotic
  phase equivalence under affine coordinate changes (`asymptoticallyInPhase_affinePreprocess_iff`).

## Main declarations

- `Dynamics.AsymptoticallyInPhase`, `Dynamics.equivalence_asymptoticallyInPhase`,
  `Dynamics.isochronSet`, `Dynamics.isochronSet_eq_of_asymptoticallyInPhase`,
  `Dynamics.isochronSet_eq_iff_asymptoticallyInPhase`,
  `Dynamics.exists_asymptoticallyInPhase_of_ne`, `Dynamics.exists_not_asymptoticallyInPhase`:
  asymptotic phase equivalence, isochrons, and nontrivial witnesses.
- `HasDerivAt.phase_of_unperturbed`, `HasDerivAt.phase_of_perturbed`,
  `HasDerivAt.phase_of_unperturbed_gradient`, `HasDerivAt.phase_of_perturbed_gradient`:
  chain-rule phase reduction for unperturbed and perturbed flows.
- `HasDerivAt.inner_adjoint_eq_zero`, `HasDerivAt.inner_adjoint_eq_zero_of_smul`,
  `HasDerivAt.inner_adjoint_eq_zero_of_adjoint`, `Dynamics.inner_adjoint_eq_const`,
  `Dynamics.inner_adjoint_eq_const_of_smul`, `Dynamics.inner_adjoint_eq_const_of_adjoint`:
  Malkin adjoint equation and bilinear conservation.
- `Dynamics.affinePreprocess`, `Dynamics.affinePreprocessInv`, `Dynamics.affineTransformedField`,
  `Dynamics.affinePreprocessHomeomorph`, `HasDerivAt.affinePreprocess`,
  `HasDerivAt.affine_coord_change`, `Dynamics.asymptoticallyInPhase_affinePreprocess_iff`:
  affine coordinate preprocessing and dynamical covariance.

## References

* Stephen Coombes, Mustafa Sayli, Rüdiger Thul, Rachel Nicks, Mason A Porter, et al.,
  *Oscillatory networks: Insights from piecewise-linear modeling*, arXiv:2308.09655 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter
open scoped Topology RealInnerProductSpace

namespace Dynamics

/-! ### Asymptotic Phase Equivalence and Isochrons -/

section AsymptoticPhase

variable {E : Type*} [NormedAddCommGroup E]

/-- Two initial states `x₁, x₂ : E` are asymptotically in phase under the time-indexed evolution
`Φ : ℝ → E → E` if the distance `‖Φ t x₁ - Φ t x₂‖` converges to `0` as `t → +∞`. -/
def AsymptoticallyInPhase (Φ : ℝ → E → E) (x₁ x₂ : E) : Prop :=
  Tendsto (fun t ↦ ‖Φ t x₁ - Φ t x₂‖) atTop (𝓝 0)

theorem asymptoticallyInPhase_def (Φ : ℝ → E → E) (x₁ x₂ : E) :
    AsymptoticallyInPhase Φ x₁ x₂ = Tendsto (fun t ↦ ‖Φ t x₁ - Φ t x₂‖) atTop (𝓝 0) :=
  rfl

@[simp]
theorem asymptoticallyInPhase_iff (Φ : ℝ → E → E) (x₁ x₂ : E) :
    AsymptoticallyInPhase Φ x₁ x₂ ↔ Tendsto (fun t ↦ ‖Φ t x₁ - Φ t x₂‖) atTop (𝓝 0) :=
  Iff.rfl

/-- Every state is asymptotically in phase with itself under any evolution `Φ`. -/
theorem AsymptoticallyInPhase.refl (Φ : ℝ → E → E) (x : E) :
    AsymptoticallyInPhase Φ x x := by
  simpa only [asymptoticallyInPhase_iff, sub_self, norm_zero] using tendsto_const_nhds

/-- Asymptotic phase equivalence is symmetric. -/
theorem AsymptoticallyInPhase.symm {Φ : ℝ → E → E} {x₁ x₂ : E}
    (h : AsymptoticallyInPhase Φ x₁ x₂) :
    AsymptoticallyInPhase Φ x₂ x₁ := by
  simpa only [asymptoticallyInPhase_iff, norm_sub_rev] using h

/-- Asymptotic phase equivalence is transitive. -/
theorem AsymptoticallyInPhase.trans {Φ : ℝ → E → E} {x₁ x₂ x₃ : E}
    (h₁₂ : AsymptoticallyInPhase Φ x₁ x₂) (h₂₃ : AsymptoticallyInPhase Φ x₂ x₃) :
    AsymptoticallyInPhase Φ x₁ x₃ := by
  rw [asymptoticallyInPhase_iff] at h₁₂ h₂₃ ⊢
  refine squeeze_zero (fun t ↦ norm_nonneg _)
    (fun t ↦ norm_sub_le_norm_sub_add_norm_sub (Φ t x₁) (Φ t x₂) (Φ t x₃)) ?_
  simpa only [add_zero] using h₁₂.add h₂₃

/-- For any evolution `Φ : ℝ → E → E`, asymptotic phase equivalence is an equivalence relation on
`E`. -/
theorem equivalence_asymptoticallyInPhase (Φ : ℝ → E → E) :
    Equivalence (AsymptoticallyInPhase Φ) :=
  ⟨AsymptoticallyInPhase.refl Φ, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- The isochron of phase `ψ` associated to an evolution `Φ : ℝ → E → E` and reference orbit
parametrization `χ : ℝ → E` is the set of states asymptotically in phase with `χ ψ`. -/
def isochronSet (Φ : ℝ → E → E) (χ : ℝ → E) (ψ : ℝ) : Set E :=
  {x : E | AsymptoticallyInPhase Φ x (χ ψ)}

theorem isochronSet_def (Φ : ℝ → E → E) (χ : ℝ → E) (ψ : ℝ) :
    isochronSet Φ χ ψ = {x : E | AsymptoticallyInPhase Φ x (χ ψ)} :=
  rfl

@[simp]
theorem mem_isochronSet_iff (Φ : ℝ → E → E) (χ : ℝ → E) (ψ : ℝ) (x : E) :
    x ∈ isochronSet Φ χ ψ ↔ AsymptoticallyInPhase Φ x (χ ψ) :=
  Iff.rfl

/-- The reference point `χ ψ` lies in its own isochron `isochronSet Φ χ ψ`. -/
theorem center_mem_isochronSet (Φ : ℝ → E → E) (χ : ℝ → E) (ψ : ℝ) :
    χ ψ ∈ isochronSet Φ χ ψ :=
  AsymptoticallyInPhase.refl Φ (χ ψ)

/-- Any two points lying in the same isochron are asymptotically in phase with each other. -/
theorem asymptoticallyInPhase_of_mem_isochronSet {Φ : ℝ → E → E} {χ : ℝ → E} {ψ : ℝ}
    {x₁ x₂ : E} (hx₁ : x₁ ∈ isochronSet Φ χ ψ) (hx₂ : x₂ ∈ isochronSet Φ χ ψ) :
    AsymptoticallyInPhase Φ x₁ x₂ :=
  hx₁.trans hx₂.symm

/-- Two isochrons coincide whenever their reference points are asymptotically in phase. -/
theorem isochronSet_eq_of_asymptoticallyInPhase {Φ : ℝ → E → E} {χ : ℝ → E} {ψ₁ ψ₂ : ℝ}
    (h : AsymptoticallyInPhase Φ (χ ψ₁) (χ ψ₂)) :
    isochronSet Φ χ ψ₁ = isochronSet Φ χ ψ₂ :=
  Set.ext fun _ ↦ ⟨fun hx ↦ hx.trans h, fun hx ↦ hx.trans h.symm⟩

/-- Two isochrons coincide if and only if their reference points are asymptotically in phase. -/
theorem isochronSet_eq_iff_asymptoticallyInPhase (Φ : ℝ → E → E) (χ : ℝ → E) (ψ₁ ψ₂ : ℝ) :
    isochronSet Φ χ ψ₁ = isochronSet Φ χ ψ₂ ↔ AsymptoticallyInPhase Φ (χ ψ₁) (χ ψ₂) :=
  ⟨fun h ↦ (mem_isochronSet_iff Φ χ ψ₂ (χ ψ₁)).mp (h ▸ center_mem_isochronSet Φ χ ψ₁),
    isochronSet_eq_of_asymptoticallyInPhase⟩

/-- Non-vacuity witness: on any nontrivial real normed space, the exponentially contracting flow
places distinct states asymptotically in phase. -/
theorem exists_asymptoticallyInPhase_of_ne [NormedSpace ℝ E] [Nontrivial E] :
    ∃ (Φ : ℝ → E → E) (x₁ x₂ : E), x₁ ≠ x₂ ∧ AsymptoticallyInPhase Φ x₁ x₂ := by
  obtain ⟨x₁, x₂, hne⟩ := exists_pair_ne E
  refine ⟨fun t x ↦ Real.exp (-t) • x, x₁, x₂, hne, ?_⟩
  rw [asymptoticallyInPhase_iff]
  have hnorm : ∀ t : ℝ, ‖Real.exp (-t) • x₁ - Real.exp (-t) • x₂‖ =
      Real.exp (-t) * ‖x₁ - x₂‖ := fun t ↦ by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  simpa only [hnorm, zero_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.mul_const ‖x₁ - x₂‖

/-- Non-tautology witness: on any nontrivial normed group, the identity flow admits pairs of states
that are not asymptotically in phase. -/
theorem exists_not_asymptoticallyInPhase [Nontrivial E] :
    ∃ (Φ : ℝ → E → E) (x₁ x₂ : E), ¬ AsymptoticallyInPhase Φ x₁ x₂ := by
  obtain ⟨x₁, x₂, hne⟩ := exists_pair_ne E
  refine ⟨fun _ x ↦ x, x₁, x₂, ?_⟩
  rw [asymptoticallyInPhase_iff]
  intro h
  have hzero : ‖x₁ - x₂‖ = 0 := tendsto_nhds_unique tendsto_const_nhds h
  exact sub_ne_zero.mpr hne (norm_eq_zero.mp hzero)

end AsymptoticPhase

/-! ### First-Order Phase Reduction -/

section PhaseReduction

/-- First-order phase evolution along an unperturbed trajectory: if `x` has velocity `F (x t)` at
`t` and the phase observable `ϕ` has Fréchet derivative `L` at `x t` satisfying `L (F (x t)) = ω`,
then `ϕ ∘ x` has derivative `ω` at `t`. -/
theorem _root_.HasDerivAt.phase_of_unperturbed {E G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {x : ℝ → E} {F : E → E} {ϕ : E → G} {L : E →L[ℝ] G} {t : ℝ} {ω : G}
    (hx : HasDerivAt x (F (x t)) t) (hϕ : HasFDerivAt ϕ L (x t)) (hω : L (F (x t)) = ω) :
    HasDerivAt (fun s ↦ ϕ (x s)) ω t := by
  simpa only [Function.comp_def, hω] using hϕ.comp_hasDerivAt t hx

/-- First-order phase reduction along a perturbed trajectory: if `x` has velocity
`F (x t) + P (x t) t` at `t` and `ϕ` has Fréchet derivative `L` at `x t` with `L (F (x t)) = ω`,
then `ϕ ∘ x` has derivative `ω + L (P (x t) t)` at `t`. -/
theorem _root_.HasDerivAt.phase_of_perturbed {E G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {x : ℝ → E} {F : E → E} {P : E → ℝ → E} {ϕ : E → G} {L : E →L[ℝ] G} {t : ℝ} {ω : G}
    (hx : HasDerivAt x (F (x t) + P (x t) t) t) (hϕ : HasFDerivAt ϕ L (x t))
    (hω : L (F (x t)) = ω) :
    HasDerivAt (fun s ↦ ϕ (x s)) (ω + L (P (x t) t)) t := by
  simpa only [Function.comp_def, map_add, hω] using hϕ.comp_hasDerivAt t hx

/-- Hilbert-space gradient form of unperturbed phase evolution: if `x` has velocity `F (x t)` at
`t` and `ϕ : E → ℝ` has gradient `g` at `x t` with `⟪g, F (x t)⟫ = ω`, then `ϕ ∘ x` has
derivative `ω` at `t`. -/
theorem _root_.HasDerivAt.phase_of_unperturbed_gradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    {x : ℝ → E} {F : E → E} {ϕ : E → ℝ} {g : E} {t ω : ℝ}
    (hx : HasDerivAt x (F (x t)) t) (hϕ : HasGradientAt ϕ g (x t))
    (hω : ⟪g, F (x t)⟫ = ω) :
    HasDerivAt (fun s ↦ ϕ (x s)) ω t :=
  hx.phase_of_unperturbed hϕ.hasFDerivAt
    (by simpa only [InnerProductSpace.toDual_apply_apply] using hω)

/-- Hilbert-space gradient form of perturbed phase reduction: if `x` has velocity
`F (x t) + P (x t) t` at `t` and `ϕ : E → ℝ` has gradient `g` at `x t` with `⟪g, F (x t)⟫ = ω`,
then `ϕ ∘ x` has derivative `ω + ⟪g, P (x t) t⟫` at `t`. -/
theorem _root_.HasDerivAt.phase_of_perturbed_gradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    {x : ℝ → E} {F : E → E} {P : E → ℝ → E} {ϕ : E → ℝ} {g : E} {t ω : ℝ}
    (hx : HasDerivAt x (F (x t) + P (x t) t) t) (hϕ : HasGradientAt ϕ g (x t))
    (hω : ⟪g, F (x t)⟫ = ω) :
    HasDerivAt (fun s ↦ ϕ (x s)) (ω + ⟪g, P (x t) t⟫) t := by
  simpa only [InnerProductSpace.toDual_apply_apply] using
    hx.phase_of_perturbed hϕ.hasFDerivAt
      (by simpa only [InnerProductSpace.toDual_apply_apply] using hω)

end PhaseReduction

/-! ### Malkin's Adjoint Equation and Bilinear Conservation -/

section MalkinAdjoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Pointwise bilinear conservation for Malkin's adjoint equation: if `Z` and `V` satisfy the
weak adjoint and linearized variational equations at `θ` with common scaling `c`, then the inner
product `s ↦ ⟪Z s, V s⟫` has zero derivative at `θ`. -/
theorem _root_.HasDerivAt.inner_adjoint_eq_zero
    {Z V : ℝ → E} {Z' : E} {J : ℝ → E → E} {c θ : ℝ}
    (hZ : HasDerivAt Z Z' θ) (hV : HasDerivAt V (c • J θ (V θ)) θ)
    (hadj : ∀ v, ⟪Z', v⟫ = -(c * ⟪Z θ, J θ v⟫)) :
    HasDerivAt (fun s ↦ ⟪Z s, V s⟫) 0 θ := by
  have h := hZ.inner ℝ hV
  have hzero : ⟪Z θ, c • J θ (V θ)⟫ + ⟪Z', V θ⟫ = 0 := by
    rw [inner_smul_right, hadj (V θ), add_neg_cancel]
  rwa [hzero] at h

/-- Scaled pointwise bilinear conservation for Malkin's adjoint equation: when `w ≠ 0`,
`w • V' = J θ (V θ)`, and `⟪w • Z', v⟫ = -⟪Z θ, J θ v⟫` for all `v`, the inner product
`s ↦ ⟪Z s, V s⟫` has zero derivative at `θ`. -/
theorem _root_.HasDerivAt.inner_adjoint_eq_zero_of_smul
    {Z V : ℝ → E} {Z' V' : E} {J : ℝ → E → E} {w θ : ℝ}
    (hZ : HasDerivAt Z Z' θ) (hV : HasDerivAt V V' θ) (hw : w ≠ 0)
    (hVeq : w • V' = J θ (V θ)) (hadj : ∀ v, ⟪w • Z', v⟫ = -⟪Z θ, J θ v⟫) :
    HasDerivAt (fun s ↦ ⟪Z s, V s⟫) 0 θ := by
  have h := hZ.inner ℝ hV
  have hmul : w * (⟪Z θ, V'⟫ + ⟪Z', V θ⟫) = 0 := by
    calc
      w * (⟪Z θ, V'⟫ + ⟪Z', V θ⟫)
          = w * ⟪Z θ, V'⟫ + w * ⟪Z', V θ⟫ := mul_add _ _ _
      _ = ⟪Z θ, w • V'⟫ + ⟪w • Z', V θ⟫ := by
            rw [inner_smul_right, inner_smul_left, RCLike.conj_to_real]
      _ = ⟪Z θ, J θ (V θ)⟫ + -⟪Z θ, J θ (V θ)⟫ := by rw [hVeq, hadj (V θ)]
      _ = 0 := add_neg_cancel _
  have hzero : ⟪Z θ, V'⟫ + ⟪Z', V θ⟫ = 0 := (mul_eq_zero.mp hmul).resolve_left hw
  rwa [hzero] at h

/-- Hilbert-space operator form of pointwise bilinear conservation for Malkin's adjoint equation:
if `w ≠ 0`, `w • V' = J θ (V θ)`, and `w • Z' + (J θ).adjoint (Z θ) = 0`, then `s ↦ ⟪Z s, V s⟫`
has zero derivative at `θ`. -/
theorem _root_.HasDerivAt.inner_adjoint_eq_zero_of_adjoint [CompleteSpace E]
    {Z V : ℝ → E} {Z' V' : E} {J : ℝ → (E →L[ℝ] E)} {w θ : ℝ}
    (hZ : HasDerivAt Z Z' θ) (hV : HasDerivAt V V' θ) (hw : w ≠ 0)
    (hVeq : w • V' = J θ (V θ)) (hadj : w • Z' + (J θ).adjoint (Z θ) = 0) :
    HasDerivAt (fun s ↦ ⟪Z s, V s⟫) 0 θ := by
  refine hZ.inner_adjoint_eq_zero_of_smul (J := fun s v ↦ J s v) hV hw hVeq fun v ↦ ?_
  have heq : w • Z' = -(J θ).adjoint (Z θ) := eq_neg_of_add_eq_zero_left hadj
  rw [heq, inner_neg_left, ContinuousLinearMap.adjoint_inner_left]

/-- Global bilinear conservation for Malkin's adjoint equation: if `Z` and `V` satisfy the weak
adjoint and linearized variational equations everywhere on `ℝ`, then `⟪Z θ, V θ⟫` is constant
and equal to `⟪Z 0, V 0⟫`. -/
theorem inner_adjoint_eq_const {Z V Z' : ℝ → E} {J : ℝ → E → E} {c : ℝ}
    (hZ : ∀ θ, HasDerivAt Z (Z' θ) θ) (hV : ∀ θ, HasDerivAt V (c • J θ (V θ)) θ)
    (hadj : ∀ θ v, ⟪Z' θ, v⟫ = -(c * ⟪Z θ, J θ v⟫)) (θ : ℝ) :
    ⟪Z θ, V θ⟫ = ⟪Z 0, V 0⟫ := by
  have hd : ∀ s, HasDerivAt (fun t ↦ ⟪Z t, V t⟫) 0 s :=
    fun s ↦ (hZ s).inner_adjoint_eq_zero (hV s) (hadj s)
  exact is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt)
    (fun s ↦ (hd s).deriv) θ 0

/-- Global scaled bilinear conservation for Malkin's adjoint equation: when `w ≠ 0`,
`w • V' θ = J θ (V θ)`, and `⟪w • Z' θ, v⟫ = -⟪Z θ, J θ v⟫` everywhere on `ℝ`, the inner
product `⟪Z θ, V θ⟫` is constant and equal to `⟪Z 0, V 0⟫`. -/
theorem inner_adjoint_eq_const_of_smul {Z V Z' V' : ℝ → E} {J : ℝ → E → E} {w : ℝ}
    (hw : w ≠ 0) (hZ : ∀ θ, HasDerivAt Z (Z' θ) θ) (hV : ∀ θ, HasDerivAt V (V' θ) θ)
    (hVeq : ∀ θ, w • V' θ = J θ (V θ))
    (hadj : ∀ θ v, ⟪w • Z' θ, v⟫ = -⟪Z θ, J θ v⟫) (θ : ℝ) :
    ⟪Z θ, V θ⟫ = ⟪Z 0, V 0⟫ := by
  have hd : ∀ s, HasDerivAt (fun t ↦ ⟪Z t, V t⟫) 0 s :=
    fun s ↦ (hZ s).inner_adjoint_eq_zero_of_smul (hV s) hw (hVeq s) (hadj s)
  exact is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt)
    (fun s ↦ (hd s).deriv) θ 0

/-- Global Hilbert-space operator form of bilinear conservation for Malkin's adjoint equation:
when `w ≠ 0`, `w • V' θ = J θ (V θ)`, and `w • Z' θ + (J θ).adjoint (Z θ) = 0` everywhere on `ℝ`,
the inner product `⟪Z θ, V θ⟫` is constant and equal to `⟪Z 0, V 0⟫`. -/
theorem inner_adjoint_eq_const_of_adjoint [CompleteSpace E]
    {Z V Z' V' : ℝ → E} {J : ℝ → (E →L[ℝ] E)} {w : ℝ}
    (hw : w ≠ 0) (hZ : ∀ θ, HasDerivAt Z (Z' θ) θ) (hV : ∀ θ, HasDerivAt V (V' θ) θ)
    (hVeq : ∀ θ, w • V' θ = J θ (V θ))
    (hadj : ∀ θ, w • Z' θ + (J θ).adjoint (Z θ) = 0) (θ : ℝ) :
    ⟪Z θ, V θ⟫ = ⟪Z 0, V 0⟫ := by
  have hd : ∀ s, HasDerivAt (fun t ↦ ⟪Z t, V t⟫) 0 s :=
    fun s ↦ (hZ s).inner_adjoint_eq_zero_of_adjoint (hV s) hw (hVeq s) (hadj s)
  exact is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt)
    (fun s ↦ (hd s).deriv) θ 0

end MalkinAdjoint

/-! ### Affine Coordinate Preprocessing and Dynamical Covariance -/

section AffineCovariance

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Affine coordinate preprocessing map `x ↦ A x + b` induced by a continuous linear equivalence
`A : E ≃L[ℝ] F` and translation vector `b : F`. -/
def affinePreprocess (A : E ≃L[ℝ] F) (b : F) (x : E) : F :=
  A x + b

theorem affinePreprocess_def (A : E ≃L[ℝ] F) (b : F) (x : E) :
    affinePreprocess A b x = A x + b :=
  rfl

/-- Inverse affine coordinate preprocessing map `y ↦ A.symm (y - b)`. -/
def affinePreprocessInv (A : E ≃L[ℝ] F) (b : F) (y : F) : E :=
  A.symm (y - b)

theorem affinePreprocessInv_def (A : E ≃L[ℝ] F) (b : F) (y : F) :
    affinePreprocessInv A b y = A.symm (y - b) :=
  rfl

/-- Pushforward of a vector field `f : E → E` under the affine coordinate change
`affinePreprocess A b`. -/
def affineTransformedField (A : E ≃L[ℝ] F) (b : F) (f : E → E) (y : F) : F :=
  A (f (affinePreprocessInv A b y))

theorem affineTransformedField_def (A : E ≃L[ℝ] F) (b : F) (f : E → E) (y : F) :
    affineTransformedField A b f y = A (f (affinePreprocessInv A b y)) :=
  rfl

@[simp]
theorem affinePreprocessInv_affinePreprocess (A : E ≃L[ℝ] F) (b : F) (x : E) :
    affinePreprocessInv A b (affinePreprocess A b x) = x := by
  simp only [affinePreprocessInv_def, affinePreprocess_def, add_sub_cancel_right,
    ContinuousLinearEquiv.symm_apply_apply]

@[simp]
theorem affinePreprocess_affinePreprocessInv (A : E ≃L[ℝ] F) (b : F) (y : F) :
    affinePreprocess A b (affinePreprocessInv A b y) = y := by
  simp only [affinePreprocess_def, affinePreprocessInv_def,
    ContinuousLinearEquiv.apply_symm_apply, sub_add_cancel]

@[simp]
theorem affineTransformedField_affinePreprocess (A : E ≃L[ℝ] F) (b : F) (f : E → E) (x : E) :
    affineTransformedField A b f (affinePreprocess A b x) = A (f x) := by
  simp only [affineTransformedField_def, affinePreprocessInv_affinePreprocess]

@[simp]
theorem affinePreprocess_zero (A : E ≃L[ℝ] F) (b : F) :
    affinePreprocess A b 0 = b := by
  simp only [affinePreprocess_def, map_zero, zero_add]

@[simp]
theorem affinePreprocessInv_self (A : E ≃L[ℝ] F) (b : F) :
    affinePreprocessInv A b b = 0 := by
  simp only [affinePreprocessInv_def, sub_self, map_zero]

theorem affinePreprocess_sub (A : E ≃L[ℝ] F) (b : F) (x₁ x₂ : E) :
    affinePreprocess A b x₁ - affinePreprocess A b x₂ = A (x₁ - x₂) := by
  simp only [affinePreprocess_def, add_sub_add_right_eq_sub, map_sub]

theorem affinePreprocess_injective (A : E ≃L[ℝ] F) (b : F) :
    Function.Injective (affinePreprocess A b) :=
  Function.LeftInverse.injective (affinePreprocessInv_affinePreprocess A b)

theorem affinePreprocess_bijective (A : E ≃L[ℝ] F) (b : F) :
    Function.Bijective (affinePreprocess A b) :=
  ⟨affinePreprocess_injective A b,
    Function.RightInverse.surjective (affinePreprocess_affinePreprocessInv A b)⟩

theorem continuous_affinePreprocess (A : E ≃L[ℝ] F) (b : F) :
    Continuous (affinePreprocess A b) :=
  A.continuous.add continuous_const

theorem continuous_affinePreprocessInv (A : E ≃L[ℝ] F) (b : F) :
    Continuous (affinePreprocessInv A b) :=
  A.symm.continuous.comp (continuous_id.sub continuous_const)

/-- The homeomorphism `E ≃ₜ F` given by affine coordinate preprocessing `x ↦ A x + b`. -/
def affinePreprocessHomeomorph (A : E ≃L[ℝ] F) (b : F) : E ≃ₜ F where
  toFun := affinePreprocess A b
  invFun := affinePreprocessInv A b
  left_inv := affinePreprocessInv_affinePreprocess A b
  right_inv := affinePreprocess_affinePreprocessInv A b
  continuous_toFun := continuous_affinePreprocess A b
  continuous_invFun := continuous_affinePreprocessInv A b

@[simp]
theorem affinePreprocessHomeomorph_apply (A : E ≃L[ℝ] F) (b : F) (x : E) :
    affinePreprocessHomeomorph A b x = affinePreprocess A b x :=
  rfl

@[simp]
theorem affinePreprocessHomeomorph_symm_apply (A : E ≃L[ℝ] F) (b : F) (y : F) :
    (affinePreprocessHomeomorph A b).symm y = affinePreprocessInv A b y :=
  rfl

@[simp]
theorem affinePreprocessHomeomorph_refl_zero :
    affinePreprocessHomeomorph (ContinuousLinearEquiv.refl ℝ E) (0 : E) = Homeomorph.refl E := by
  ext x
  simp only [affinePreprocessHomeomorph_apply, affinePreprocess_def,
    ContinuousLinearEquiv.refl_apply, add_zero, Homeomorph.refl_apply, id_eq]

theorem affinePreprocessHomeomorph_trans {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (A₁ : E ≃L[ℝ] F) (b₁ : F) (A₂ : F ≃L[ℝ] G) (b₂ : G) :
    (affinePreprocessHomeomorph A₁ b₁).trans (affinePreprocessHomeomorph A₂ b₂) =
      affinePreprocessHomeomorph (A₁.trans A₂) (A₂ b₁ + b₂) := by
  ext x
  simp only [Homeomorph.trans_apply, affinePreprocessHomeomorph_apply, affinePreprocess_def,
    map_add, ContinuousLinearEquiv.trans_apply, add_assoc]

/-- Chain rule for affine coordinate preprocessing: if `x` has derivative `v` at `t`, then
`s ↦ affinePreprocess A b (x s)` has derivative `A v` at `t`. -/
theorem _root_.HasDerivAt.affinePreprocess {x : ℝ → E} {v : E} {t : ℝ}
    (hx : HasDerivAt x v t) (A : E ≃L[ℝ] F) (b : F) :
    HasDerivAt (fun s ↦ affinePreprocess A b (x s)) (A v) t := by
  simpa only [affinePreprocess_def, Function.comp_def, ContinuousLinearEquiv.coe_coe] using
    ((A : E →L[ℝ] F).hasFDerivAt.comp_hasDerivAt t hx).add_const b

/-- Dynamical covariance under affine coordinate preprocessing: if `x` is a solution of the ODE
`x' = f x` at `t`, then the transformed trajectory `y s = affinePreprocess A b (x s)` satisfies
`y' = affineTransformedField A b f y` at `t`. -/
theorem _root_.HasDerivAt.affine_coord_change {x : ℝ → E} {f : E → E} {t : ℝ}
    (hx : HasDerivAt x (f (x t)) t) (A : E ≃L[ℝ] F) (b : F) :
    HasDerivAt (fun s ↦ affinePreprocess A b (x s))
      (affineTransformedField A b f (affinePreprocess A b (x t))) t := by
  simpa only [affineTransformedField_affinePreprocess] using hx.affinePreprocess A b

/-- Asymptotic phase equivalence is invariant under conjugation by an affine coordinate
preprocessing map. -/
theorem asymptoticallyInPhase_affinePreprocess_iff (A : E ≃L[ℝ] F) (b : F)
    (Φ : ℝ → E → E) (x₁ x₂ : E) :
    AsymptoticallyInPhase
      (fun t y ↦ affinePreprocess A b (Φ t (affinePreprocessInv A b y)))
      (affinePreprocess A b x₁) (affinePreprocess A b x₂) ↔
      AsymptoticallyInPhase Φ x₁ x₂ := by
  simp only [asymptoticallyInPhase_iff, affinePreprocessInv_affinePreprocess, affinePreprocess_sub]
  constructor
  · intro h
    have hle : ∀ t, ‖Φ t x₁ - Φ t x₂‖ ≤ ‖(A.symm : F →L[ℝ] E)‖ * ‖A (Φ t x₁ - Φ t x₂)‖ := fun t ↦ by
      calc
        ‖Φ t x₁ - Φ t x₂‖
            = ‖(A.symm : F →L[ℝ] E) (A (Φ t x₁ - Φ t x₂))‖ := by
                rw [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
        _ ≤ ‖(A.symm : F →L[ℝ] E)‖ * ‖A (Φ t x₁ - Φ t x₂)‖ :=
            ContinuousLinearMap.le_opNorm _ _
    exact squeeze_zero (fun t ↦ norm_nonneg _) hle
      (by simpa only [mul_zero] using h.const_mul ‖(A.symm : F →L[ℝ] E)‖)
  · intro h
    refine squeeze_zero (fun t ↦ norm_nonneg _)
      (fun t ↦ ContinuousLinearMap.le_opNorm (A : E →L[ℝ] F) (Φ t x₁ - Φ t x₂)) ?_
    simpa only [mul_zero] using h.const_mul ‖(A : E →L[ℝ] F)‖

end AffineCovariance

end Dynamics
