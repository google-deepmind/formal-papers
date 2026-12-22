module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Semigroups.CauchyProblem.Basic
public import TauCeti.Analysis.Semigroups.Dissipative.Basic
public import TauCeti.Analysis.Semigroups.GrowthBound

import Mathlib.Algebra.Module.Projective
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Semigroups.CauchyProblem.Uniqueness
import TauCeti.Analysis.Semigroups.Dissipative.Hilbert
import TauCeti.Analysis.Semigroups.Generation.BoundedPerturbation
import TauCeti.Analysis.Semigroups.Generation.LumerPhillips
import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# Linear Second-Order Evolution Equations in Real Hilbert Spaces

This module develops the abstract Cauchy problem for linear damped second-order evolution equations
$$u''(t) + L_1 u(t) + P(j(u(t))) + D(u'(t)) = 0, \qquad u(0) = u_0 \in V, \quad u'(0) = u_1 \in H$$
on real Hilbert spaces `(V, H)` linked by an injective continuous linear map `j : V →L[ℝ] H` and a
surjective partial linear operator `L₁ : V →ₗ.[ℝ] H` satisfying `⟪L₁ u, j w⟫_ℝ = ⟪(u : V), w⟫_ℝ`.

Identifying `L₁` as a left-inverse of `j.adjoint`, proving maximal dissipativity of the principal
skew-symmetric operator `(u, j v) ↦ (v, -L₁ u)` on `PhaseSpace V H := WithLp 2 (V × H)`, and adding
bounded stiffness and damping perturbations `P, D : H →L[ℝ] H` yields global well-posedness of
variational weak solutions along with exact energy, time-weighted, equipartition, and
time-primitive identities under standard Lean axioms.

## Main declarations

* `SecondOrderEvolution.stiffnessForm`, `SecondOrderEvolution.totalEnergy`: perturbed stiffness
  bilinear form and total mechanical energy.
* `SecondOrderEvolution.PhaseSpace`, `SecondOrderEvolution.principalGenerator`,
  `SecondOrderEvolution.isMDissipative_principalGenerator`,
  `SecondOrderEvolution.dampingPerturbation`, `SecondOrderEvolution.evolutionSemigroup`:
  phase-space Lumer–Phillips and bounded-perturbation semigroup generation.
* `SecondOrderEvolution.IsWeakSolution`, `SecondOrderEvolution.velocity`,
  `SecondOrderEvolution.weakSolution`, `SecondOrderEvolution.isWeakSolution_weakSolution`,
  `SecondOrderEvolution.IsWeakSolution.unique`: variational weak solutions, existence, and
  uniqueness on `[0, ∞)`.
* `SecondOrderEvolution.IsWeakSolution.energy_dissipation`,
  `SecondOrderEvolution.IsWeakSolution.weighted_energy_eq`,
  `SecondOrderEvolution.IsWeakSolution.quadratic_weighted_energy_le`,
  `SecondOrderEvolution.IsWeakSolution.equipartition_eq`,
  `SecondOrderEvolution.IsWeakSolution.weighted_equipartition_eq`,
  `SecondOrderEvolution.timePrimitive`, `SecondOrderEvolution.IsWeakSolution.timePrimitive_weak_eq`,
  `SecondOrderEvolution.IsWeakSolution.timePrimitive_energy_eq`: energy, multiplier, and
  time-primitive identities.
* `SecondOrderEvolution.scalarDampedSolution`,
  `SecondOrderEvolution.scalarDampedSolution_energy_pos_and_strict_decay`: scalar damped oscillator
  non-vacuity benchmark on `ℝ`.

## References

* Ryo Ikehata, *A role of potential on L^{2}-estimates for some evolution equations*,
  arXiv:2211.03389 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Set Filter TauCeti.Semigroups
open scoped InnerProductSpace Topology NNReal

universe u v

namespace SecondOrderEvolution

/-! ### 1. Stiffness bilinear form and total mechanical energy -/

section StiffnessAndEnergy

variable {V : Type u} {H : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Perturbed stiffness bilinear form `a_P(u, w) = ⟪u, w⟫_ℝ + ⟪P (j u), j w⟫_ℝ` on `V`. -/
def stiffnessForm (j : V →L[ℝ] H) (P : H →L[ℝ] H) (u w : V) : ℝ :=
  ⟪u, w⟫_ℝ + ⟪P (j u), j w⟫_ℝ

theorem stiffnessForm_def (j : V →L[ℝ] H) (P : H →L[ℝ] H) (u w : V) :
    stiffnessForm j P u w = ⟪u, w⟫_ℝ + ⟪P (j u), j w⟫_ℝ := by rfl

@[simp] theorem stiffnessForm_zero_left (j : V →L[ℝ] H) (P : H →L[ℝ] H) (w : V) :
    stiffnessForm j P 0 w = 0 := by simp [stiffnessForm]

@[simp] theorem stiffnessForm_zero_right (j : V →L[ℝ] H) (P : H →L[ℝ] H) (u : V) :
    stiffnessForm j P u 0 = 0 := by simp [stiffnessForm]

@[simp] theorem stiffnessForm_zero_perturbation (j : V →L[ℝ] H) (u w : V) :
    stiffnessForm j 0 u w = ⟪u, w⟫_ℝ := by simp [stiffnessForm]

/-- Left additivity of `stiffnessForm j P`. -/
theorem stiffnessForm_add_left (j : V →L[ℝ] H) (P : H →L[ℝ] H) (u₁ u₂ w : V) :
    stiffnessForm j P (u₁ + u₂) w = stiffnessForm j P u₁ w + stiffnessForm j P u₂ w := by
  simp only [stiffnessForm, map_add, inner_add_left]; ring

/-- Right additivity of `stiffnessForm j P`. -/
theorem stiffnessForm_add_right (j : V →L[ℝ] H) (P : H →L[ℝ] H) (u w₁ w₂ : V) :
    stiffnessForm j P u (w₁ + w₂) = stiffnessForm j P u w₁ + stiffnessForm j P u w₂ := by
  simp only [stiffnessForm, map_add, inner_add_right]; ring

/-- Left real-scalar homogeneity of `stiffnessForm j P`. -/
theorem stiffnessForm_smul_left (j : V →L[ℝ] H) (P : H →L[ℝ] H) (c : ℝ) (u w : V) :
    stiffnessForm j P (c • u) w = c * stiffnessForm j P u w := by
  simp only [stiffnessForm, map_smul, real_inner_smul_left]; ring

/-- Right real-scalar homogeneity of `stiffnessForm j P`. -/
theorem stiffnessForm_smul_right (j : V →L[ℝ] H) (P : H →L[ℝ] H) (c : ℝ) (u w : V) :
    stiffnessForm j P u (c • w) = c * stiffnessForm j P u w := by
  simp only [stiffnessForm, map_smul, real_inner_smul_right]; ring

/-- Symmetry of `stiffnessForm j P` whenever `P` is symmetric on `H`. -/
theorem stiffnessForm_comm {j : V →L[ℝ] H} {P : H →L[ℝ] H}
    (hP_symm : ∀ x y : H, ⟪P x, y⟫_ℝ = ⟪x, P y⟫_ℝ) (u w : V) :
    stiffnessForm j P u w = stiffnessForm j P w u := by
  rw [stiffnessForm, stiffnessForm, real_inner_comm w u, hP_symm, real_inner_comm (P (j w))]

/-- Boundedness of the perturbed stiffness bilinear form on `V × V`. -/
theorem abs_stiffnessForm_le (j : V →L[ℝ] H) (P : H →L[ℝ] H) (u w : V) :
    |stiffnessForm j P u w| ≤ (1 + ‖P‖ * ‖j‖ ^ 2) * ‖u‖ * ‖w‖ := by
  calc |stiffnessForm j P u w|
      ≤ ‖u‖ * ‖w‖ + ‖P (j u)‖ * ‖j w‖ := (abs_add_le _ _).trans
          (add_le_add (abs_real_inner_le_norm u w) (abs_real_inner_le_norm _ _))
    _ ≤ ‖u‖ * ‖w‖ + (‖P‖ * (‖j‖ * ‖u‖)) * (‖j‖ * ‖w‖) := by
        gcongr
        · exact (P.le_opNorm _).trans (mul_le_mul_of_nonneg_left (j.le_opNorm u) (norm_nonneg P))
        · exact j.le_opNorm w
    _ = (1 + ‖P‖ * ‖j‖ ^ 2) * ‖u‖ * ‖w‖ := by ring

/-- Joint continuity of `stiffnessForm j P` on `V × V`. -/
theorem continuous_stiffnessForm (j : V →L[ℝ] H) (P : H →L[ℝ] H) :
    Continuous (fun p : V × V ↦ stiffnessForm j P p.1 p.2) := by
  unfold stiffnessForm; fun_prop

/-- Operator representation of `stiffnessForm j P` on the domain of `L₁`. -/
theorem stiffnessForm_eq_inner_of_mem_domain {j : V →L[ℝ] H} {L₁ : V →ₗ.[ℝ] H}
    (hsymm : ∀ (u : L₁.domain) (w : V), ⟪L₁ u, j w⟫_ℝ = ⟪(u : V), w⟫_ℝ)
    (P : H →L[ℝ] H) (u : L₁.domain) (w : V) :
    stiffnessForm j P (u : V) w = ⟪L₁ u + P (j (u : V)), j w⟫_ℝ := by
  rw [stiffnessForm, inner_add_left, hsymm u w]

private def stiffnessCLM (j : V →L[ℝ] H) (P : H →L[ℝ] H) (φ : V) : V →L[ℝ] ℝ :=
  innerSL ℝ φ + (innerSL ℝ (j φ)).comp (P.comp j)

private lemma stiffnessCLM_apply (j : V →L[ℝ] H) (P : H →L[ℝ] H) (φ v : V) :
    stiffnessCLM j P φ v = stiffnessForm j P v φ := by
  simp [stiffnessCLM, stiffnessForm, real_inner_comm]

private lemma hasDerivWithinAt_stiffnessForm_diag (j : V →L[ℝ] H) {P : H →L[ℝ] H}
    (hP_symm : ∀ x y : H, ⟪P x, y⟫_ℝ = ⟪x, P y⟫_ℝ) {f : ℝ → V} {f' : V} {s : Set ℝ} {t : ℝ}
    (hf : HasDerivWithinAt f f' s t) :
    HasDerivWithinAt (fun r ↦ stiffnessForm j P (f r) (f r))
      (2 * stiffnessForm j P (f t) f') s t := by
  have hjf := j.hasFDerivAt.comp_hasDerivWithinAt t hf
  refine ((hf.inner ℝ hf).add
    ((P.hasFDerivAt.comp_hasDerivWithinAt t hjf).inner ℝ hjf)).congr_deriv ?_
  simp only [Function.comp_apply, stiffnessForm]
  rw [real_inner_comm (f t) f', hP_symm (j f') (j (f t)), real_inner_comm (P (j (f t))) (j f')]
  ring

/-- Total mechanical energy `(1 / 2) * (‖v‖ ^ 2 + stiffnessForm j P u u)` of `(u, v) ∈ V × H`. -/
def totalEnergy (j : V →L[ℝ] H) (P : H →L[ℝ] H) (u : V) (v : H) : ℝ :=
  (1 / 2 : ℝ) * (‖v‖ ^ 2 + stiffnessForm j P u u)

theorem totalEnergy_def (j : V →L[ℝ] H) (P : H →L[ℝ] H) (u : V) (v : H) :
    totalEnergy j P u v = (1 / 2 : ℝ) * (‖v‖ ^ 2 + stiffnessForm j P u u) := by rfl

@[simp] theorem totalEnergy_zero (j : V →L[ℝ] H) (P : H →L[ℝ] H) :
    totalEnergy j P 0 0 = 0 := by simp [totalEnergy]

/-- Nonnegativity of `totalEnergy j P u v` whenever `0 ≤ stiffnessForm j P u u`. -/
theorem totalEnergy_nonneg {j : V →L[ℝ] H} {P : H →L[ℝ] H} {u : V} {v : H}
    (hu : 0 ≤ stiffnessForm j P u u) : 0 ≤ totalEnergy j P u v := by
  rw [totalEnergy]; positivity

/-- Joint continuity of `totalEnergy j P` on `V × H`. -/
theorem continuous_totalEnergy (j : V →L[ℝ] H) (P : H →L[ℝ] H) :
    Continuous (fun p : V × H ↦ totalEnergy j P p.1 p.2) :=
  continuous_const.mul ((continuous_snd.norm.pow 2).add
    ((continuous_stiffnessForm j P).comp (continuous_fst.prodMk continuous_fst)))

end StiffnessAndEnergy

/-! ### 2. Phase space, principal skew-symmetric operator, and semigroup generation -/

/-- Product Hilbert phase space `WithLp 2 (V × H)` for second-order evolution equations. -/
abbrev PhaseSpace (V : Type u) (H : Type v) : Type (max u v) := WithLp 2 (V × H)

section Generation

variable {V : Type u} {H : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private def phaseFst : PhaseSpace V H →L[ℝ] V :=
  (ContinuousLinearMap.fst ℝ V H).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ V H).toContinuousLinearMap

private def phaseSnd : PhaseSpace V H →L[ℝ] H :=
  (ContinuousLinearMap.snd ℝ V H).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ V H).toContinuousLinearMap

private lemma phaseSpace_ext {x y : PhaseSpace V H} (h1 : (WithLp.ofLp x).1 = (WithLp.ofLp y).1)
    (h2 : (WithLp.ofLp x).2 = (WithLp.ofLp y).2) : x = y :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ V H).injective (Prod.ext h1 h2)

private noncomputable def rangeSection (j : V →L[ℝ] H) :
    LinearMap.range (j : V →ₗ[ℝ] H) →ₗ[ℝ] V :=
  Classical.choose <| LinearMap.exists_rightInverse_of_surjective
    (j : V →ₗ[ℝ] H).rangeRestrict (LinearMap.range_rangeRestrict _)

private lemma rangeSection_apply_self {j : V →L[ℝ] H} (hj_inj : Function.Injective j) (v : V) :
    rangeSection j ⟨j v, LinearMap.mem_range_self _ v⟩ = v :=
  hj_inj <| congrArg Subtype.val <| LinearMap.congr_fun
    (Classical.choose_spec <| LinearMap.exists_rightInverse_of_surjective
      (j : V →ₗ[ℝ] H).rangeRestrict (LinearMap.range_rangeRestrict _))
    ⟨j v, LinearMap.mem_range_self _ v⟩

/-- Unbounded principal phase-space operator on `PhaseSpace V H` with domain
`{(u, y) | u ∈ L₁.domain ∧ y ∈ Set.range j}` sending `(u, j v) ↦ (v, -L₁ u)`. -/
def principalGenerator (j : V →L[ℝ] H) (L₁ : V →ₗ.[ℝ] H) :
    PhaseSpace V H →ₗ.[ℝ] PhaseSpace V H :=
  let dom : Submodule ℝ (PhaseSpace V H) :=
    L₁.domain.comap (phaseFst (V := V) (H := H)).toLinearMap ⊓
      (LinearMap.range (j : V →ₗ[ℝ] H)).comap (phaseSnd (V := V) (H := H)).toLinearMap
  let fstDom : dom →ₗ[ℝ] L₁.domain :=
    ((phaseFst (V := V) (H := H)).toLinearMap.comp dom.subtype).codRestrict L₁.domain
      (fun z ↦ z.property.1)
  let sndRng : dom →ₗ[ℝ] LinearMap.range (j : V →ₗ[ℝ] H) :=
    ((phaseSnd (V := V) (H := H)).toLinearMap.comp dom.subtype).codRestrict
      (LinearMap.range (j : V →ₗ[ℝ] H)) (fun z ↦ z.property.2)
  { domain := dom
    toFun := (WithLp.prodContinuousLinearEquiv 2 ℝ V H).symm.toLinearMap.comp <|
      ((rangeSection j).comp sndRng).prod (-L₁.toFun.comp fstDom) }

@[simp]
theorem mem_principalGenerator_domain (j : V →L[ℝ] H) (L₁ : V →ₗ.[ℝ] H) (z : PhaseSpace V H) :
    z ∈ (principalGenerator j L₁).domain ↔
      (WithLp.ofLp z).1 ∈ L₁.domain ∧ (WithLp.ofLp z).2 ∈ Set.range j := Iff.rfl

/-- Explicit evaluation of `principalGenerator j L₁` on `(u, j v)` when `j` is injective. -/
theorem principalGenerator_apply_mk {j : V →L[ℝ] H} (hj_inj : Function.Injective j)
    (L₁ : V →ₗ.[ℝ] H) (u : L₁.domain) (v : V) :
    principalGenerator j L₁
        ⟨WithLp.toLp 2 ((u : V), j v),
          (mem_principalGenerator_domain j L₁ _).mpr ⟨u.property, ⟨v, rfl⟩⟩⟩ =
      WithLp.toLp 2 (v, -L₁ u) := by
  change WithLp.toLp 2 (rangeSection j ⟨j v, _⟩, -L₁ u) = WithLp.toLp 2 (v, -L₁ u)
  rw [rangeSection_apply_self hj_inj v]

/-- Density of `(principalGenerator j L₁).domain` from density of `L₁.domain` and `Set.range j`. -/
theorem dense_principalGenerator_domain {j : V →L[ℝ] H} {L₁ : V →ₗ.[ℝ] H}
    (hdense : Dense (L₁.domain : Set V)) (hj_dense : DenseRange j) :
    Dense ((principalGenerator j L₁).domain : Set (PhaseSpace V H)) := by
  have himg : ((principalGenerator j L₁).domain : Set (PhaseSpace V H)) =
      (WithLp.prodContinuousLinearEquiv 2 ℝ V H).symm '' ((L₁.domain : Set V) ×ˢ Set.range j) := by
    ext z
    simp only [SetLike.mem_coe, mem_principalGenerator_domain, mem_image, mem_prod, mem_range]
    exact ⟨fun ⟨h1, v, hv⟩ ↦ ⟨WithLp.ofLp z, ⟨h1, v, hv⟩, rfl⟩,
      by rintro ⟨⟨a, b⟩, ⟨h1, v, rfl⟩, rfl⟩; exact ⟨h1, v, rfl⟩⟩
  rw [himg]
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ V H).symm.surjective.denseRange.dense_image
    (WithLp.prodContinuousLinearEquiv 2 ℝ V H).symm.continuous (hdense.prod hj_dense)

/-- Skew-symmetry of `principalGenerator j L₁` on `PhaseSpace V H`. -/
theorem inner_principalGenerator_self {j : V →L[ℝ] H} (hj_inj : Function.Injective j)
    {L₁ : V →ₗ.[ℝ] H} (hsymm : ∀ (u : L₁.domain) (w : V), ⟪L₁ u, j w⟫_ℝ = ⟪(u : V), w⟫_ℝ)
    (z : (principalGenerator j L₁).domain) :
    ⟪principalGenerator j L₁ z, (z : PhaseSpace V H)⟫_ℝ = 0 := by
  obtain ⟨hu, v, hv⟩ := (mem_principalGenerator_domain j L₁ z.val).mp z.property
  have hz : z = ⟨WithLp.toLp 2 ((⟨(WithLp.ofLp z.val).1, hu⟩ : L₁.domain), j v),
      (mem_principalGenerator_domain j L₁ _).mpr ⟨hu, ⟨v, rfl⟩⟩⟩ :=
    Subtype.ext (phaseSpace_ext rfl hv.symm)
  rw [hz, principalGenerator_apply_mk hj_inj L₁ ⟨(WithLp.ofLp z.val).1, hu⟩ v,
    WithLp.prod_inner_apply]
  simp only [inner_neg_left, hsymm ⟨(WithLp.ofLp z.val).1, hu⟩ v, real_inner_comm v]; ring

/-- Dissipativity of `principalGenerator j L₁` on `PhaseSpace V H`. -/
theorem isDissipative_principalGenerator {j : V →L[ℝ] H} (hj_inj : Function.Injective j)
    {L₁ : V →ₗ.[ℝ] H} (hsymm : ∀ (u : L₁.domain) (w : V), ⟪L₁ u, j w⟫_ℝ = ⟪(u : V), w⟫_ℝ) :
    IsDissipative (principalGenerator j L₁) :=
  (isDissipative_iff_real_inner_nonpos _).mpr fun z ↦
    (inner_principalGenerator_self hj_inj hsymm z).le

/-- Bounded phase-space perturbation `(u, y) ↦ (0, -P (j u) - D y)`. -/
def dampingPerturbation (j : V →L[ℝ] H) (P D : H →L[ℝ] H) :
    PhaseSpace V H →L[ℝ] PhaseSpace V H :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ V H).symm.toContinuousLinearMap.comp <|
    (ContinuousLinearMap.inr ℝ V H).comp (-P.comp (j.comp phaseFst) - D.comp phaseSnd)

@[simp]
theorem dampingPerturbation_apply (j : V →L[ℝ] H) (P D : H →L[ℝ] H) (u : V) (y : H) :
    dampingPerturbation j P D (WithLp.toLp 2 (u, y)) =
      WithLp.toLp 2 (0, -P (j u) - D y) := by rfl

/-- Surjectivity and symmetry of `L₁` imply that `j` has dense range in `H`. -/
theorem denseRange_of_symm_surjective [CompleteSpace H] {j : V →L[ℝ] H} {L₁ : V →ₗ.[ℝ] H}
    (hsymm : ∀ (u : L₁.domain) (w : V), ⟪L₁ u, j w⟫_ℝ = ⟪(u : V), w⟫_ℝ)
    (hsurj : Function.Surjective L₁) : DenseRange j := by
  let K : Submodule ℝ H := LinearMap.range (j : V →ₗ[ℝ] H)
  suffices hK : K.topologicalClosure = ⊤ by
    rw [denseRange_iff_closure_range]; exact congrArg SetLike.coe hK
  rw [← Submodule.orthogonal_orthogonal_eq_closure]
  have horth : Kᗮ = ⊥ := (Submodule.eq_bot_iff _).mpr fun h hh ↦ by
    obtain ⟨u, rfl⟩ := hsurj h
    have hu0 : ⟪(u : V), (u : V)⟫_ℝ = 0 := by
      rw [← hsymm u (u : V), real_inner_comm]
      exact (Submodule.mem_orthogonal K (L₁ u)).mp hh (j (u : V)) (LinearMap.mem_range_self _ _)
    exact (congrArg L₁ (Subtype.ext (inner_self_eq_zero.mp hu0))).trans L₁.map_zero
  rw [horth, Submodule.bot_orthogonal_eq_top]

/-- Injectivity of `j` and surjectivity of `L₁` imply density of `L₁.domain` in `V`. -/
theorem dense_domain_of_symm_surjective [CompleteSpace V] {j : V →L[ℝ] H}
    (hj_inj : Function.Injective j) {L₁ : V →ₗ.[ℝ] H}
    (hsymm : ∀ (u : L₁.domain) (w : V), ⟪L₁ u, j w⟫_ℝ = ⟪(u : V), w⟫_ℝ)
    (hsurj : Function.Surjective L₁) : Dense (L₁.domain : Set V) := by
  suffices hM : L₁.domain.topologicalClosure = ⊤ by
    rw [dense_iff_closure_eq]; exact congrArg SetLike.coe hM
  rw [← Submodule.orthogonal_orthogonal_eq_closure]
  have horth : L₁.domainᗮ = ⊥ := (Submodule.eq_bot_iff _).mpr fun w hw ↦ by
    obtain ⟨u, hu⟩ := hsurj (j w)
    have hjw0 : ⟪j w, j w⟫_ℝ = 0 := calc
      ⟪j w, j w⟫_ℝ = ⟪L₁ u, j w⟫_ℝ := by rw [hu]
      _ = ⟪(u : V), w⟫_ℝ := hsymm u w
      _ = 0 := (Submodule.mem_orthogonal L₁.domain w).mp hw (u : V) u.property
    exact hj_inj (by rw [inner_self_eq_zero.mp hjw0, map_zero])
  rw [horth, Submodule.bot_orthogonal_eq_top]

variable [CompleteSpace V] [CompleteSpace H]

/-- Every element of `H` maps under `j.adjoint` into `L₁.domain`. -/
theorem adjoint_mem_domain {j : V →L[ℝ] H} {L₁ : V →ₗ.[ℝ] H}
    (hsymm : ∀ (u : L₁.domain) (w : V), ⟪L₁ u, j w⟫_ℝ = ⟪(u : V), w⟫_ℝ)
    (hsurj : Function.Surjective L₁) (h : H) : j.adjoint h ∈ L₁.domain := by
  obtain ⟨u, rfl⟩ := hsurj h
  have heq : j.adjoint (L₁ u) = (u : V) :=
    ext_inner_right ℝ fun w ↦ by rw [ContinuousLinearMap.adjoint_inner_left, hsymm u w]
  exact heq ▸ u.property

/-- The operator `L₁` is a left inverse to `j.adjoint`. -/
@[simp]
theorem map_adjoint {j : V →L[ℝ] H} {L₁ : V →ₗ.[ℝ] H}
    (hsymm : ∀ (u : L₁.domain) (w : V), ⟪L₁ u, j w⟫_ℝ = ⟪(u : V), w⟫_ℝ)
    (hsurj : Function.Surjective L₁) (h : H) :
    L₁ ⟨j.adjoint h, adjoint_mem_domain hsymm hsurj h⟩ = h := by
  obtain ⟨u, hu⟩ := hsurj h
  have hsub : (⟨j.adjoint h, adjoint_mem_domain hsymm hsurj h⟩ : L₁.domain) = u :=
    Subtype.ext <| ext_inner_right ℝ fun w ↦ by
      rw [ContinuousLinearMap.adjoint_inner_left, ← hu, hsymm u w]
  rw [hsub, hu]

/-- Every vector in `L₁.domain` equals `j.adjoint (L₁ u)`. -/
theorem eq_adjoint_apply_of_mem_domain {j : V →L[ℝ] H} {L₁ : V →ₗ.[ℝ] H}
    (hsymm : ∀ (u : L₁.domain) (w : V), ⟪L₁ u, j w⟫_ℝ = ⟪(u : V), w⟫_ℝ) (u : L₁.domain) :
    (u : V) = j.adjoint (L₁ u) :=
  ext_inner_right ℝ fun w ↦ by rw [ContinuousLinearMap.adjoint_inner_left, hsymm u w]

private lemma surjective_id_add_comp_adjoint (j : V →L[ℝ] H) :
    Function.Surjective (ContinuousLinearMap.id ℝ H + j.comp j.adjoint) := by
  let Q : H →L[ℝ] H := ContinuousLinearMap.id ℝ H + j.comp j.adjoint
  have hcoerc : ∀ h : H, ‖h‖ ^ 2 ≤ ⟪Q h, h⟫_ℝ := fun h ↦ by
    have hadj : ⟪j (j.adjoint h), h⟫_ℝ = ‖j.adjoint h‖ ^ 2 := by
      rw [← ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
    change ‖h‖ ^ 2 ≤ ⟪h + j (j.adjoint h), h⟫_ℝ
    rw [inner_add_left, real_inner_self_eq_norm_sq, hadj]; linarith [sq_nonneg ‖j.adjoint h‖]
  have hanti : AntilipschitzWith 1 Q := AntilipschitzWith.of_le_mul_dist fun x y ↦ by
    simp only [NNReal.coe_one, one_mul, dist_eq_norm, ← map_sub]
    rcases eq_or_ne (x - y) 0 with h0 | hne
    · simp [h0]
    · nlinarith [norm_pos_iff.mpr hne, (hcoerc (x - y)).trans (real_inner_le_norm _ _)]
  let K : Submodule ℝ H := LinearMap.range (Q : H →ₗ[ℝ] H)
  have hclosed : IsClosed (K : Set H) := hanti.isClosed_range Q.uniformContinuous
  have horth : Kᗮ = ⊥ := (Submodule.eq_bot_iff _).mpr fun y hy ↦ by
    have hy0 := (Submodule.mem_orthogonal K y).mp hy (Q y) (LinearMap.mem_range_self _ y)
    exact norm_le_zero_iff.mp (by nlinarith [hcoerc y, norm_nonneg y])
  have htop : K = ⊤ := by
    rw [← hclosed.submodule_topologicalClosure_eq, ← Submodule.orthogonal_orthogonal_eq_closure,
      horth, Submodule.bot_orthogonal_eq_top]
  exact fun g ↦ (htop ▸ Submodule.mem_top : g ∈ K)

/-- Maximal dissipativity of `principalGenerator j L₁` on `PhaseSpace V H`. -/
theorem isMDissipative_principalGenerator {j : V →L[ℝ] H} (hj_inj : Function.Injective j)
    {L₁ : V →ₗ.[ℝ] H} (hsymm : ∀ (u : L₁.domain) (w : V), ⟪L₁ u, j w⟫_ℝ = ⟪(u : V), w⟫_ℝ)
    (hsurj : Function.Surjective L₁) : IsMDissipative (principalGenerator j L₁) := by
  refine (isDissipative_principalGenerator hj_inj hsymm).isMDissipative one_pos fun w ↦ ?_
  let f : V := (WithLp.ofLp w).1
  let g : H := (WithLp.ofLp w).2
  obtain ⟨h, hh⟩ := surjective_id_add_comp_adjoint j (g + j f)
  let u : L₁.domain := ⟨j.adjoint h, adjoint_mem_domain hsymm hsurj h⟩
  let v : V := (u : V) - f
  refine ⟨⟨WithLp.toLp 2 ((u : V), j v),
      (mem_principalGenerator_domain j L₁ _).mpr ⟨u.property, ⟨v, rfl⟩⟩⟩, ?_⟩
  change (1 : ℝ) • WithLp.toLp 2 ((u : V), j v) - principalGenerator j L₁ _ = w
  rw [principalGenerator_apply_mk hj_inj L₁ u v, one_smul]
  refine phaseSpace_ext (sub_sub_cancel (u : V) f) ?_
  change j ((u : V) - f) - -L₁ u = g
  have hh' : h + j (j.adjoint h) = g + j f := hh
  rw [map_sub, map_adjoint hsymm hsurj h]
  calc j (j.adjoint h) - j f - -h = (h + j (j.adjoint h)) - j f := by abel
    _ = (g + j f) - j f := by rw [hh']
    _ = g := add_sub_cancel_right g (j f)

/-- Unperturbed contraction semigroup on `PhaseSpace V H` generated by `principalGenerator j L₁`. -/
def principalSemigroup (j : V →L[ℝ] H) (L₁ : V →ₗ.[ℝ] H) (hj_inj : Function.Injective j)
    (hsymm : ∀ (u : L₁.domain) (w : V), ⟪L₁ u, j w⟫_ℝ = ⟪(u : V), w⟫_ℝ)
    (hsurj : Function.Surjective L₁) : ContractionSemigroup (PhaseSpace V H) :=
  (isMDissipative_principalGenerator hj_inj hsymm hsurj).yosidaLimitSemigroup
    (dense_principalGenerator_domain (dense_domain_of_symm_surjective hj_inj hsymm hsurj)
      (denseRange_of_symm_surjective hsymm hsurj))

@[simp]
theorem principalSemigroup_generator (j : V →L[ℝ] H) (L₁ : V →ₗ.[ℝ] H)
    (hj_inj : Function.Injective j)
    (hsymm : ∀ (u : L₁.domain) (w : V), ⟪L₁ u, j w⟫_ℝ = ⟪(u : V), w⟫_ℝ)
    (hsurj : Function.Surjective L₁) :
    (principalSemigroup j L₁ hj_inj hsymm hsurj).toStronglyContinuousSemigroup.generator =
      principalGenerator j L₁ :=
  IsMDissipative.yosidaLimitSemigroup_generator _ _

/-- Strongly continuous evolution semigroup on `PhaseSpace V H` generated by
`dampingPerturbation j P D +ᵥ principalGenerator j L₁`. -/
def evolutionSemigroup (j : V →L[ℝ] H) (L₁ : V →ₗ.[ℝ] H) (P D : H →L[ℝ] H)
    (hj_inj : Function.Injective j)
    (hsymm : ∀ (u : L₁.domain) (w : V), ⟪L₁ u, j w⟫_ℝ = ⟪(u : V), w⟫_ℝ)
    (hsurj : Function.Surjective L₁) : StronglyContinuousSemigroup (PhaseSpace V H) :=
  Classical.choose <| (principalSemigroup j L₁ hj_inj hsymm hsurj).exists_generator_eq_vadd
    (dampingPerturbation j P D)

/-- Generator identification for `evolutionSemigroup`. -/
theorem evolutionSemigroup_generator (j : V →L[ℝ] H) (L₁ : V →ₗ.[ℝ] H) (P D : H →L[ℝ] H)
    (hj_inj : Function.Injective j)
    (hsymm : ∀ (u : L₁.domain) (w : V), ⟪L₁ u, j w⟫_ℝ = ⟪(u : V), w⟫_ℝ)
    (hsurj : Function.Surjective L₁) :
    (evolutionSemigroup j L₁ P D hj_inj hsymm hsurj).generator =
      (dampingPerturbation j P D : PhaseSpace V H →ₗ[ℝ] PhaseSpace V H) +ᵥ
        principalGenerator j L₁ :=
  (Classical.choose_spec <| (principalSemigroup j L₁ hj_inj hsymm hsurj).exists_generator_eq_vadd
    (dampingPerturbation j P D)).1.trans
    (congrArg _ (principalSemigroup_generator j L₁ hj_inj hsymm hsurj))

/-- Domain of `evolutionSemigroup` coincides with `(principalGenerator j L₁).domain`. -/
theorem evolutionSemigroup_domain (j : V →L[ℝ] H) (L₁ : V →ₗ.[ℝ] H) (P D : H →L[ℝ] H)
    (hj_inj : Function.Injective j)
    (hsymm : ∀ (u : L₁.domain) (w : V), ⟪L₁ u, j w⟫_ℝ = ⟪(u : V), w⟫_ℝ)
    (hsurj : Function.Surjective L₁) :
    (evolutionSemigroup j L₁ P D hj_inj hsymm hsurj).domain =
      (principalGenerator j L₁).domain := by
  rw [← StronglyContinuousSemigroup.generator_domain, evolutionSemigroup_generator,
    LinearPMap.vadd_domain]

/-- Exponential growth bound `(‖dampingPerturbation j P D‖, 1)` for `evolutionSemigroup`. -/
theorem evolutionSemigroup_hasGrowthBound (j : V →L[ℝ] H) (L₁ : V →ₗ.[ℝ] H) (P D : H →L[ℝ] H)
    (hj_inj : Function.Injective j)
    (hsymm : ∀ (u : L₁.domain) (w : V), ⟪L₁ u, j w⟫_ℝ = ⟪(u : V), w⟫_ℝ)
    (hsurj : Function.Surjective L₁) :
    (evolutionSemigroup j L₁ P D hj_inj hsymm hsurj).HasGrowthBound
      ‖dampingPerturbation j P D‖ 1 :=
  (Classical.choose_spec <| (principalSemigroup j L₁ hj_inj hsymm hsurj).exists_generator_eq_vadd
    (dampingPerturbation j P D)).2

private lemma evolutionSemigroup_generator_unpack {j : V →L[ℝ] H} {L₁ : V →ₗ.[ℝ] H}
    {P D : H →L[ℝ] H} (hj_inj : Function.Injective j)
    (hsymm : ∀ (u : L₁.domain) (w : V), ⟪L₁ u, j w⟫_ℝ = ⟪(u : V), w⟫_ℝ)
    (hsurj : Function.Surjective L₁) {z : PhaseSpace V H}
    (hz : z ∈ (evolutionSemigroup j L₁ P D hj_inj hsymm hsurj).generator.domain) :
    ∃ (hu : (WithLp.ofLp z).1 ∈ L₁.domain) (v : V), j v = (WithLp.ofLp z).2 ∧
      (evolutionSemigroup j L₁ P D hj_inj hsymm hsurj).generator ⟨z, hz⟩ =
        WithLp.toLp 2 (v, -L₁ ⟨(WithLp.ofLp z).1, hu⟩ - P (j (WithLp.ofLp z).1) -
          D (WithLp.ofLp z).2) := by
  have hz_dom : z ∈ (principalGenerator j L₁).domain := by
    rwa [evolutionSemigroup_generator, LinearPMap.vadd_domain] at hz
  obtain ⟨hu, v, hv⟩ := (mem_principalGenerator_domain j L₁ z).mp hz_dom
  refine ⟨hu, v, hv, ?_⟩
  rw [LinearPMap.congr_fun (evolutionSemigroup_generator j L₁ P D hj_inj hsymm hsurj) hz
      (by rw [LinearPMap.vadd_domain]; exact hz_dom), LinearPMap.vadd_apply]
  have harg : (⟨z, hz_dom⟩ : (principalGenerator j L₁).domain) =
      ⟨WithLp.toLp 2 ((⟨(WithLp.ofLp z).1, hu⟩ : L₁.domain), j v),
        (mem_principalGenerator_domain j L₁ _).mpr ⟨hu, ⟨v, rfl⟩⟩⟩ :=
    Subtype.ext (phaseSpace_ext rfl hv.symm)
  rw [harg, principalGenerator_apply_mk hj_inj L₁ _ v]
  refine phaseSpace_ext (by simp [dampingPerturbation]) ?_
  simp only [ContinuousLinearMap.coe_coe, dampingPerturbation_apply, WithLp.ofLp_add,
    Prod.snd_add, hv]
  abel

end Generation

/-! ### 3. Variational weak solutions, existence, and uniqueness -/

section CalculusHelpers

private lemma intble_Ici {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : ContinuousOn f (Ici 0)) {t : ℝ} (ht : 0 ≤ t) : IntervalIntegrable f volume 0 t :=
  (hf.mono (uIcc_of_le ht ▸ Icc_subset_Ici_self)).intervalIntegrable

private lemma hasDerivWithinAt_integral_Ici {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E} (hf : ContinuousOn f (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun r ↦ ∫ s in (0 : ℝ)..r, f s) (f t) (Ici 0) t := by
  rcases ht.eq_or_lt with rfl | ht
  · exact intervalIntegral.integral_hasDerivWithinAt_right (intble_Ici hf le_rfl)
      ((hf.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ioi 0)
      ((hf 0 self_mem_Ici).mono Ioi_subset_Ici_self)
  · exact (intervalIntegral.integral_hasDerivAt_right (intble_Ici hf ht.le)
      ((hf.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t ht)
      ((hf t ht.le).continuousAt (Ici_mem_nhds ht))).hasDerivWithinAt

private lemma integral_eq_sub_of_hasDerivWithinAt_Ici {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f f' : ℝ → E} {t : ℝ} (ht : 0 ≤ t)
    (hf : ∀ s : ℝ, 0 ≤ s → HasDerivWithinAt f (f' s) (Ici 0) s) (hf' : ContinuousOn f' (Ici 0)) :
    ∫ s in (0 : ℝ)..t, f' s = f t - f 0 := by
  have hf_cont : ContinuousOn f (Ici 0) := fun s hs ↦ (hf s hs).continuousWithinAt
  exact intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht
    (hf_cont.mono Icc_subset_Ici_self)
    (fun s hs ↦ ((hf s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)).hasDerivWithinAt)
    (intble_Ici hf' ht)

private lemma continuous_realOperator_uncurry {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (S : StronglyContinuousSemigroup X) :
    Continuous (fun p : X × ℝ ↦ S.realOperator p.2 p.1) :=
  continuous_iff_continuousAt.mpr fun _ ↦
    S.tendsto_realOperator_apply continuous_snd.continuousAt continuous_fst.continuousAt

end CalculusHelpers

section WeakSolutions

variable {V : Type u} {H : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Variational weak solution of `u''(t) + L₁ u(t) + P (j (u(t))) + D (u'(t)) = 0` on `[0, ∞)`
with initial displacement `u₀ ∈ V` and initial velocity `u₁ ∈ H`. -/
def IsWeakSolution (j : V →L[ℝ] H) (P D : H →L[ℝ] H) (u₀ : V) (u₁ : H) (u : ℝ → V) : Prop :=
  ContinuousOn u (Ici 0) ∧ u 0 = u₀ ∧
    ∃ u_t : ℝ → H, ContinuousOn u_t (Ici 0) ∧ u_t 0 = u₁ ∧
      (∀ t ≥ 0, HasDerivWithinAt (fun s ↦ j (u s)) (u_t t) (Ici 0) t) ∧
      ∀ (φ : V) (t : ℝ), 0 ≤ t →
        ⟪u_t t, j φ⟫_ℝ - ⟪u₁, j φ⟫_ℝ +
          ∫ s in (0 : ℝ)..t, (stiffnessForm j P (u s) φ + ⟪D (u_t s), j φ⟫_ℝ) = 0

theorem isWeakSolution_def (j : V →L[ℝ] H) (P D : H →L[ℝ] H) (u₀ : V) (u₁ : H) (u : ℝ → V) :
    IsWeakSolution j P D u₀ u₁ u =
      (ContinuousOn u (Ici 0) ∧ u 0 = u₀ ∧
        ∃ u_t : ℝ → H, ContinuousOn u_t (Ici 0) ∧ u_t 0 = u₁ ∧
          (∀ t ≥ 0, HasDerivWithinAt (fun s ↦ j (u s)) (u_t t) (Ici 0) t) ∧
          ∀ (φ : V) (t : ℝ), 0 ≤ t →
            ⟪u_t t, j φ⟫_ℝ - ⟪u₁, j φ⟫_ℝ +
              ∫ s in (0 : ℝ)..t, (stiffnessForm j P (u s) φ + ⟪D (u_t s), j φ⟫_ℝ) = 0) := by rfl

theorem isWeakSolution_iff {j : V →L[ℝ] H} {P D : H →L[ℝ] H} {u₀ : V} {u₁ : H} {u : ℝ → V} :
    IsWeakSolution j P D u₀ u₁ u ↔
      ContinuousOn u (Ici 0) ∧ u 0 = u₀ ∧
        ∃ u_t : ℝ → H, ContinuousOn u_t (Ici 0) ∧ u_t 0 = u₁ ∧
          (∀ t ≥ 0, HasDerivWithinAt (fun s ↦ j (u s)) (u_t t) (Ici 0) t) ∧
          ∀ (φ : V) (t : ℝ), 0 ≤ t →
            ⟪u_t t, j φ⟫_ℝ - ⟪u₁, j φ⟫_ℝ +
              ∫ s in (0 : ℝ)..t, (stiffnessForm j P (u s) φ + ⟪D (u_t s), j φ⟫_ℝ) = 0 := Iff.rfl

/-- Embedded velocity `t ↦ derivWithin (fun s ↦ j (u s)) (Set.Ici 0) t` in `H`. -/
def velocity (j : V →L[ℝ] H) (u : ℝ → V) (t : ℝ) : H :=
  derivWithin (fun s ↦ j (u s)) (Ici 0) t

theorem velocity_def (j : V →L[ℝ] H) (u : ℝ → V) (t : ℝ) :
    velocity j u t = derivWithin (fun s ↦ j (u s)) (Ici 0) t := by rfl

/-- Any derivative witness of `s ↦ j (u s)` within `[0, ∞)` coincides with `velocity j u`. -/
theorem velocity_eq_of_hasDerivWithinAt {j : V →L[ℝ] H} {u : ℝ → V} {v : H} {t : ℝ}
    (ht : 0 ≤ t) (hd : HasDerivWithinAt (fun s ↦ j (u s)) v (Ici 0) t) :
    velocity j u t = v :=
  hd.derivWithin (uniqueDiffOn_Ici 0 t ht)

/-- Continuity of a weak solution on `[0, ∞)`. -/
theorem IsWeakSolution.continuousOn {j : V →L[ℝ] H} {P D : H →L[ℝ] H} {u₀ : V} {u₁ : H}
    {u : ℝ → V} (hu : IsWeakSolution j P D u₀ u₁ u) : ContinuousOn u (Ici 0) := hu.1

/-- Initial displacement of a weak solution at `t = 0`. -/
theorem IsWeakSolution.apply_zero {j : V →L[ℝ] H} {P D : H →L[ℝ] H} {u₀ : V} {u₁ : H}
    {u : ℝ → V} (hu : IsWeakSolution j P D u₀ u₁ u) : u 0 = u₀ := hu.2.1

/-- Continuity of the embedded velocity `velocity j u` on `[0, ∞)`. -/
theorem IsWeakSolution.continuousOn_velocity {j : V →L[ℝ] H} {P D : H →L[ℝ] H} {u₀ : V} {u₁ : H}
    {u : ℝ → V} (hu : IsWeakSolution j P D u₀ u₁ u) : ContinuousOn (velocity j u) (Ici 0) := by
  obtain ⟨u_t, hcont, -, hderiv, -⟩ := hu.2.2
  exact hcont.congr fun t ht ↦ velocity_eq_of_hasDerivWithinAt ht (hderiv t ht)

/-- Initial embedded velocity `velocity j u 0 = u₁`. -/
theorem IsWeakSolution.velocity_zero {j : V →L[ℝ] H} {P D : H →L[ℝ] H} {u₀ : V} {u₁ : H}
    {u : ℝ → V} (hu : IsWeakSolution j P D u₀ u₁ u) : velocity j u 0 = u₁ := by
  obtain ⟨u_t, -, h0, hderiv, -⟩ := hu.2.2
  rw [velocity_eq_of_hasDerivWithinAt le_rfl (hderiv 0 le_rfl), h0]

/-- Differentiability within `[0, ∞)` of `s ↦ j (u s)` with derivative `velocity j u t`. -/
theorem IsWeakSolution.hasDerivWithinAt_embed {j : V →L[ℝ] H} {P D : H →L[ℝ] H} {u₀ : V} {u₁ : H}
    {u : ℝ → V} (hu : IsWeakSolution j P D u₀ u₁ u) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ j (u s)) (velocity j u t) (Ici 0) t := by
  obtain ⟨u_t, -, -, hderiv, -⟩ := hu.2.2
  exact velocity_eq_of_hasDerivWithinAt ht (hderiv t ht) ▸ hderiv t ht

/-- Variational equation stated directly in terms of `velocity j u`. -/
theorem IsWeakSolution.weak_eq {j : V →L[ℝ] H} {P D : H →L[ℝ] H} {u₀ : V} {u₁ : H}
    {u : ℝ → V} (hu : IsWeakSolution j P D u₀ u₁ u) (φ : V) {t : ℝ} (ht : 0 ≤ t) :
    ⟪velocity j u t, j φ⟫_ℝ - ⟪u₁, j φ⟫_ℝ +
      ∫ s in (0 : ℝ)..t, (stiffnessForm j P (u s) φ + ⟪D (velocity j u s), j φ⟫_ℝ) = 0 := by
  obtain ⟨u_t, -, -, hderiv, hweak⟩ := hu.2.2
  rw [velocity_eq_of_hasDerivWithinAt ht (hderiv t ht)]
  convert hweak φ t ht using 2
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  have hs0 : 0 ≤ s := (uIcc_of_le ht ▸ hs).1
  rw [velocity_eq_of_hasDerivWithinAt hs0 (hderiv s hs0)]

/-- Time primitive `t ↦ ∫ s in (0 : ℝ)..t, u s` of a trajectory `u : ℝ → V`. -/
def timePrimitive (u : ℝ → V) (t : ℝ) : V := ∫ s in (0 : ℝ)..t, u s

theorem timePrimitive_def (u : ℝ → V) (t : ℝ) : timePrimitive u t = ∫ s in (0 : ℝ)..t, u s := by rfl

@[simp] theorem timePrimitive_zero (u : ℝ → V) : timePrimitive u 0 = 0 := by simp [timePrimitive]

end WeakSolutions

section WellPosedness

variable {V : Type u} {H : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma integral_stiffness_add_damping (j : V →L[ℝ] H) (P D : H →L[ℝ] H) {u : ℝ → V}
    {y : ℝ → H} (hu : ContinuousOn u (Ici 0)) (hy : ContinuousOn y (Ici 0)) (φ : V) {t : ℝ}
    (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, (stiffnessForm j P (u s) φ + ⟪D (y s), j φ⟫_ℝ) =
      stiffnessForm j P (∫ s in (0 : ℝ)..t, u s) φ + ⟪D (∫ s in (0 : ℝ)..t, y s), j φ⟫_ℝ := by
  let fS := stiffnessCLM j P φ
  let fD : H →L[ℝ] ℝ := (innerSL ℝ (j φ)).comp D
  have hc : ∀ s, stiffnessForm j P (u s) φ + ⟪D (y s), j φ⟫_ℝ = fS (u s) + fD (y s) := fun s ↦ by
    simp [fS, fD, stiffnessCLM_apply, real_inner_comm]
  have hfS : ContinuousOn (fun s ↦ fS (u s)) (Ici 0) := fS.continuous.comp_continuousOn hu
  have hfD : ContinuousOn (fun s ↦ fD (y s)) (Ici 0) := fD.continuous.comp_continuousOn hy
  simp_rw [hc]
  rw [intervalIntegral.integral_add (intble_Ici hfS ht) (intble_Ici hfD ht),
    fS.intervalIntegral_comp_comm (intble_Ici hu ht),
    fD.intervalIntegral_comp_comm (intble_Ici hy ht), stiffnessCLM_apply]
  simp [fD, real_inner_comm]

/-- Canonical weak solution trajectory constructed from `evolutionSemigroup`. -/
def weakSolution (j : V →L[ℝ] H) (L₁ : V →ₗ.[ℝ] H) (P D : H →L[ℝ] H)
    (hj_inj : Function.Injective j)
    (hsymm : ∀ (u : L₁.domain) (w : V), ⟪L₁ u, j w⟫_ℝ = ⟪(u : V), w⟫_ℝ)
    (hsurj : Function.Surjective L₁) (u₀ : V) (u₁ : H) (t : ℝ) : V :=
  (WithLp.ofLp ((evolutionSemigroup j L₁ P D hj_inj hsymm hsurj).realOperator t
    (WithLp.toLp 2 (u₀, u₁)))).1

theorem weakSolution_def (j : V →L[ℝ] H) (L₁ : V →ₗ.[ℝ] H) (P D : H →L[ℝ] H)
    (hj_inj : Function.Injective j)
    (hsymm : ∀ (u : L₁.domain) (w : V), ⟪L₁ u, j w⟫_ℝ = ⟪(u : V), w⟫_ℝ)
    (hsurj : Function.Surjective L₁) (u₀ : V) (u₁ : H) (t : ℝ) :
    weakSolution j L₁ P D hj_inj hsymm hsurj u₀ u₁ t =
      (WithLp.ofLp ((evolutionSemigroup j L₁ P D hj_inj hsymm hsurj).realOperator t
        (WithLp.toLp 2 (u₀, u₁)))).1 := by rfl

@[simp]
theorem weakSolution_zero (j : V →L[ℝ] H) (L₁ : V →ₗ.[ℝ] H) (P D : H →L[ℝ] H)
    (hj_inj : Function.Injective j)
    (hsymm : ∀ (u : L₁.domain) (w : V), ⟪L₁ u, j w⟫_ℝ = ⟪(u : V), w⟫_ℝ)
    (hsurj : Function.Surjective L₁) (u₀ : V) (u₁ : H) :
    weakSolution j L₁ P D hj_inj hsymm hsurj u₀ u₁ 0 = u₀ := by simp [weakSolution]

private lemma weakSolution_orbit_spec (j : V →L[ℝ] H) (L₁ : V →ₗ.[ℝ] H) (P D : H →L[ℝ] H)
    (hj_inj : Function.Injective j)
    (hsymm : ∀ (u : L₁.domain) (w : V), ⟪L₁ u, j w⟫_ℝ = ⟪(u : V), w⟫_ℝ)
    (hsurj : Function.Surjective L₁) (u₀ : V) (u₁ : H) :
    IsWeakSolution j P D u₀ u₁ (weakSolution j L₁ P D hj_inj hsymm hsurj u₀ u₁) ∧
      ∀ t : ℝ, 0 ≤ t → velocity j (weakSolution j L₁ P D hj_inj hsymm hsurj u₀ u₁) t =
        (WithLp.ofLp ((evolutionSemigroup j L₁ P D hj_inj hsymm hsurj).realOperator t
          (WithLp.toLp 2 (u₀, u₁)))).2 := by
  let S := evolutionSemigroup j L₁ P D hj_inj hsymm hsurj
  let z₀ : PhaseSpace V H := WithLp.toLp 2 (u₀, u₁)
  let z : ℝ → PhaseSpace V H := fun t ↦ S.realOperator t z₀
  let u : ℝ → V := fun t ↦ phaseFst (z t)
  let y : ℝ → H := fun t ↦ phaseSnd (z t)
  have hz_cont := S.realOperator_continuousOn_Ici z₀
  have hu_cont : ContinuousOn u (Ici 0) := phaseFst.continuous.comp_continuousOn hz_cont
  have hy_cont : ContinuousOn y (Ici 0) := phaseSnd.continuous.comp_continuousOn hz_cont
  have hmild := S.isMildSolution_realOperator z₀
  have hcomp : ∀ t : ℝ, 0 ≤ t → ∃ hU : (∫ s in (0 : ℝ)..t, u s) ∈ L₁.domain,
      (∫ s in (0 : ℝ)..t, y s = j (u t - u₀)) ∧
      (-L₁ ⟨∫ s in (0 : ℝ)..t, u s, hU⟩ - P (j (∫ s in (0 : ℝ)..t, u s)) -
        D (∫ s in (0 : ℝ)..t, y s) = y t - u₁) := fun t ht ↦ by
    have hz_int := intble_Ici hz_cont ht
    have hint_fst : (WithLp.ofLp (∫ s in Ioc 0 t, z s)).1 = ∫ s in (0 : ℝ)..t, u s := by
      rw [← intervalIntegral.integral_of_le ht]
      exact (phaseFst.intervalIntegral_comp_comm hz_int).symm
    have hint_snd : (WithLp.ofLp (∫ s in Ioc 0 t, z s)).2 = ∫ s in (0 : ℝ)..t, y s := by
      rw [← intervalIntegral.integral_of_le ht]
      exact (phaseSnd.intervalIntegral_comp_comm hz_int).symm
    obtain ⟨hU', v, hv, hgen⟩ :=
      evolutionSemigroup_generator_unpack hj_inj hsymm hsurj (hmild.integral_mem_domain ht)
    have hmap := hgen.symm.trans (hmild.map_integral_eq_sub ht)
    have h1 : v = u t - u₀ := congrArg (fun p ↦ (WithLp.ofLp p).1) hmap
    have h2 := congrArg (fun p ↦ (WithLp.ofLp p).2) hmap
    have hU : (∫ s in (0 : ℝ)..t, u s) ∈ L₁.domain := hint_fst ▸ hU'
    have hsub : (⟨(WithLp.ofLp (∫ s in Ioc 0 t, z s)).1, hU'⟩ : L₁.domain) =
        ⟨∫ s in (0 : ℝ)..t, u s, hU⟩ := Subtype.ext hint_fst
    refine ⟨hU, by rw [← hint_snd, ← hv, h1], ?_⟩
    change -L₁ ⟨_, hU'⟩ - P (j (WithLp.ofLp (∫ s in Ioc 0 t, z s)).1) -
        D (WithLp.ofLp (∫ s in Ioc 0 t, z s)).2 = y t - u₁ at h2
    rwa [hsub, hint_fst, hint_snd] at h2
  have hderiv : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt (fun s ↦ j (u s)) (y t) (Ici 0) t :=
    fun t ht ↦ ((hasDerivWithinAt_integral_Ici hy_cont ht).const_add (j u₀)).congr_of_eventuallyEq
      (eventually_nhdsWithin_iff.mpr <| Eventually.of_forall fun s hs ↦ by
        obtain ⟨_, hy_eq, _⟩ := hcomp s hs; simp [hy_eq, map_sub])
      (by obtain ⟨_, hy_eq, _⟩ := hcomp t ht; simp [hy_eq, map_sub])
  refine ⟨⟨hu_cont, weakSolution_zero j L₁ P D hj_inj hsymm hsurj u₀ u₁, y, hy_cont,
    by simp [y, phaseSnd, z, z₀], hderiv, fun φ t ht ↦ ?_⟩,
    fun t ht ↦ velocity_eq_of_hasDerivWithinAt ht (hderiv t ht)⟩
  obtain ⟨hU, -, h2⟩ := hcomp t ht
  have hpair := congrArg (fun h ↦ ⟪h, j φ⟫_ℝ) h2
  simp only [inner_sub_left, inner_neg_left, hsymm _ φ] at hpair
  change ⟪y t, j φ⟫_ℝ - ⟪u₁, j φ⟫_ℝ +
      ∫ s in (0 : ℝ)..t, (stiffnessForm j P (u s) φ + ⟪D (y s), j φ⟫_ℝ) = 0
  rw [integral_stiffness_add_damping j P D hu_cont hy_cont φ ht, stiffnessForm]
  linarith

/-- Existence of weak solutions: `weakSolution` satisfies `IsWeakSolution` for all `(u₀, u₁)`. -/
theorem isWeakSolution_weakSolution (j : V →L[ℝ] H) (L₁ : V →ₗ.[ℝ] H) (P D : H →L[ℝ] H)
    (hj_inj : Function.Injective j)
    (hsymm : ∀ (u : L₁.domain) (w : V), ⟪L₁ u, j w⟫_ℝ = ⟪(u : V), w⟫_ℝ)
    (hsurj : Function.Surjective L₁) (u₀ : V) (u₁ : H) :
    IsWeakSolution j P D u₀ u₁ (weakSolution j L₁ P D hj_inj hsymm hsurj u₀ u₁) :=
  (weakSolution_orbit_spec j L₁ P D hj_inj hsymm hsurj u₀ u₁).1

/-- The embedded velocity of `weakSolution` equals the second component of the phase-space orbit. -/
theorem velocity_weakSolution (j : V →L[ℝ] H) (L₁ : V →ₗ.[ℝ] H) (P D : H →L[ℝ] H)
    (hj_inj : Function.Injective j)
    (hsymm : ∀ (u : L₁.domain) (w : V), ⟪L₁ u, j w⟫_ℝ = ⟪(u : V), w⟫_ℝ)
    (hsurj : Function.Surjective L₁) (u₀ : V) (u₁ : H) {t : ℝ} (ht : 0 ≤ t) :
    velocity j (weakSolution j L₁ P D hj_inj hsymm hsurj u₀ u₁) t =
      (WithLp.ofLp ((evolutionSemigroup j L₁ P D hj_inj hsymm hsurj).realOperator t
        (WithLp.toLp 2 (u₀, u₁)))).2 :=
  (weakSolution_orbit_spec j L₁ P D hj_inj hsymm hsurj u₀ u₁).2 t ht

/-- Every variational weak solution lifts to a mild solution on `PhaseSpace V H`. -/
theorem IsWeakSolution.isMildSolution_phaseSpace {j : V →L[ℝ] H} {L₁ : V →ₗ.[ℝ] H}
    {P D : H →L[ℝ] H} (hj_inj : Function.Injective j)
    (hsymm : ∀ (u : L₁.domain) (w : V), ⟪L₁ u, j w⟫_ℝ = ⟪(u : V), w⟫_ℝ)
    (hsurj : Function.Surjective L₁) {u₀ : V} {u₁ : H} {u : ℝ → V}
    (hu : IsWeakSolution j P D u₀ u₁ u) :
    IsMildSolution (evolutionSemigroup j L₁ P D hj_inj hsymm hsurj).generator
      (WithLp.toLp 2 (u₀, u₁)) (fun t ↦ WithLp.toLp 2 (u t, velocity j u t)) := by
  let S := evolutionSemigroup j L₁ P D hj_inj hsymm hsurj
  let y := velocity j u
  let z : ℝ → PhaseSpace V H := fun t ↦ WithLp.toLp 2 (u t, y t)
  have hz_cont : ContinuousOn z (Ici 0) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ V H).symm.continuous.comp_continuousOn
      (hu.continuousOn.prodMk hu.continuousOn_velocity)
  rw [isMildSolution_iff]
  refine ⟨inferInstance, hz_cont, phaseSpace_ext hu.apply_zero hu.velocity_zero, fun t ht ↦ ?_⟩
  have hz_int := intble_Ici hz_cont ht
  let U_int : V := ∫ s in (0 : ℝ)..t, u s
  let Y_int : H := ∫ s in (0 : ℝ)..t, y s
  have hint_eq : ∫ s in Ioc 0 t, z s = WithLp.toLp 2 (U_int, Y_int) := by
    rw [← intervalIntegral.integral_of_le ht]
    exact phaseSpace_ext (phaseFst.intervalIntegral_comp_comm hz_int).symm
      (phaseSnd.intervalIntegral_comp_comm hz_int).symm
  have hY_eq : Y_int = j (u t - u₀) := by
    rw [map_sub, ← hu.apply_zero]
    exact integral_eq_sub_of_hasDerivWithinAt_Ici ht (fun _ hs ↦ hu.hasDerivWithinAt_embed hs)
      hu.continuousOn_velocity
  let h_rhs : H := -(y t - u₁ + P (j U_int) + D Y_int)
  have hU_adj : U_int = j.adjoint h_rhs := ext_inner_right ℝ fun φ ↦ by
    have hweak := hu.weak_eq φ ht
    rw [integral_stiffness_add_damping j P D hu.continuousOn hu.continuousOn_velocity φ ht,
      stiffnessForm] at hweak
    rw [ContinuousLinearMap.adjoint_inner_left]
    simp only [h_rhs, inner_neg_left, inner_add_left, inner_sub_left]; linarith
  have hU_mem : U_int ∈ L₁.domain := hU_adj ▸ adjoint_mem_domain hsymm hsurj h_rhs
  have hL1_U : L₁ ⟨U_int, hU_mem⟩ = h_rhs := by
    have hsub : (⟨U_int, hU_mem⟩ : L₁.domain) =
        ⟨j.adjoint h_rhs, adjoint_mem_domain hsymm hsurj h_rhs⟩ := Subtype.ext hU_adj
    rw [hsub, map_adjoint hsymm hsurj h_rhs]
  have hdom_S : (∫ s in Ioc 0 t, z s) ∈ S.generator.domain := by
    rw [evolutionSemigroup_generator, LinearPMap.vadd_domain, hint_eq]
    exact (mem_principalGenerator_domain j L₁ _).mpr ⟨hU_mem, ⟨u t - u₀, hY_eq.symm⟩⟩
  refine ⟨hdom_S, ?_⟩
  obtain ⟨hU', v, hv, hgen⟩ := evolutionSemigroup_generator_unpack hj_inj hsymm hsurj hdom_S
  rw [hgen]
  have hv_eq : v = u t - u₀ := hj_inj (by rw [hv, hint_eq]; exact hY_eq)
  have hsub_U : (⟨(WithLp.ofLp (∫ s in Ioc 0 t, z s)).1, hU'⟩ : L₁.domain) =
      ⟨U_int, hU_mem⟩ := Subtype.ext (by simp [hint_eq])
  refine phaseSpace_ext hv_eq ?_
  change -L₁ ⟨_, hU'⟩ - P (j (WithLp.ofLp (∫ s in Ioc 0 t, z s)).1) -
      D (WithLp.ofLp (∫ s in Ioc 0 t, z s)).2 = y t - u₁
  rw [hsub_U, hL1_U, hint_eq]; dsimp only [WithLp.ofLp_toLp, h_rhs]; abel

/-- Semigroup orbit representation of any variational weak solution on `[0, ∞)`. -/
theorem IsWeakSolution.eq_evolutionSemigroup {j : V →L[ℝ] H} {L₁ : V →ₗ.[ℝ] H}
    {P D : H →L[ℝ] H} (hj_inj : Function.Injective j)
    (hsymm : ∀ (u : L₁.domain) (w : V), ⟪L₁ u, j w⟫_ℝ = ⟪(u : V), w⟫_ℝ)
    (hsurj : Function.Surjective L₁) {u₀ : V} {u₁ : H} {u : ℝ → V}
    (hu : IsWeakSolution j P D u₀ u₁ u) {t : ℝ} (ht : 0 ≤ t) :
    WithLp.toLp 2 (u t, velocity j u t) =
      (evolutionSemigroup j L₁ P D hj_inj hsymm hsurj).realOperator t (WithLp.toLp 2 (u₀, u₁)) :=
  IsMildSolution.unique (hu.isMildSolution_phaseSpace hj_inj hsymm hsurj)
    ((evolutionSemigroup j L₁ P D hj_inj hsymm hsurj).isMildSolution_realOperator _) ht

/-- Uniqueness of variational weak solutions on `[0, ∞)`. -/
theorem IsWeakSolution.unique {j : V →L[ℝ] H} {L₁ : V →ₗ.[ℝ] H} {P D : H →L[ℝ] H}
    (hj_inj : Function.Injective j)
    (hsymm : ∀ (u : L₁.domain) (w : V), ⟪L₁ u, j w⟫_ℝ = ⟪(u : V), w⟫_ℝ)
    (hsurj : Function.Surjective L₁) {u₀ : V} {u₁ : H} {u v : ℝ → V}
    (hu : IsWeakSolution j P D u₀ u₁ u) (hv : IsWeakSolution j P D u₀ u₁ v) :
    EqOn u v (Ici 0) := fun _ ht ↦
  congrArg (fun p ↦ (WithLp.ofLp p).1) <|
    (hu.eq_evolutionSemigroup hj_inj hsymm hsurj ht).trans
      (hv.eq_evolutionSemigroup hj_inj hsymm hsurj ht).symm

/-- Uniqueness of the embedded velocity of variational weak solutions on `[0, ∞)`. -/
theorem IsWeakSolution.velocity_unique {j : V →L[ℝ] H} {L₁ : V →ₗ.[ℝ] H} {P D : H →L[ℝ] H}
    (hj_inj : Function.Injective j)
    (hsymm : ∀ (u : L₁.domain) (w : V), ⟪L₁ u, j w⟫_ℝ = ⟪(u : V), w⟫_ℝ)
    (hsurj : Function.Surjective L₁) {u₀ : V} {u₁ : H} {u v : ℝ → V}
    (hu : IsWeakSolution j P D u₀ u₁ u) (hv : IsWeakSolution j P D u₀ u₁ v) :
    EqOn (velocity j u) (velocity j v) (Ici 0) := fun _ ht ↦
  congrArg (fun p ↦ (WithLp.ofLp p).2) <|
    (hu.eq_evolutionSemigroup hj_inj hsymm hsurj ht).trans
      (hv.eq_evolutionSemigroup hj_inj hsymm hsurj ht).symm

end WellPosedness

/-! ### 4. Exact energy, multiplier, and time-primitive identities -/

section TimePrimitiveBasic

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Commutation of `j : V →L[ℝ] H` with `timePrimitive` for trajectories continuous on `[0, ∞)`. -/
theorem map_timePrimitive {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (j : V →L[ℝ] H) {u : ℝ → V} (hu : ContinuousOn u (Ici 0)) {t : ℝ}
    (ht : 0 ≤ t) : j (timePrimitive u t) = ∫ s in (0 : ℝ)..t, j (u s) :=
  (j.intervalIntegral_comp_comm (intble_Ici hu ht)).symm

/-- Differentiability of `timePrimitive u` within `[0, ∞)` for `u` continuous on `[0, ∞)`. -/
theorem hasDerivWithinAt_timePrimitive {u : ℝ → V} (hu : ContinuousOn u (Ici 0)) {t : ℝ}
    (ht : 0 ≤ t) : HasDerivWithinAt (timePrimitive u) (u t) (Ici 0) t :=
  hasDerivWithinAt_integral_Ici hu ht

end TimePrimitiveBasic

section EnergyAndMultipliers

variable {V : Type u} {H : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma classical_orbit_derivs (j : V →L[ℝ] H) (L₁ : V →ₗ.[ℝ] H) (P D : H →L[ℝ] H)
    (hj_inj : Function.Injective j)
    (hsymm : ∀ (u : L₁.domain) (w : V), ⟪L₁ u, j w⟫_ℝ = ⟪(u : V), w⟫_ℝ)
    (hsurj : Function.Surjective L₁) {z₀ : PhaseSpace V H}
    (hz₀ : z₀ ∈ (evolutionSemigroup j L₁ P D hj_inj hsymm hsurj).domain) {s : ℝ} (hs : 0 ≤ s) :
    let S := evolutionSemigroup j L₁ P D hj_inj hsymm hsurj
    ∃ (hu_dom : phaseFst (S.realOperator s z₀) ∈ L₁.domain) (v : V),
      j v = phaseSnd (S.realOperator s z₀) ∧
      HasDerivWithinAt (fun r ↦ phaseFst (S.realOperator r z₀)) v (Ici 0) s ∧
      HasDerivWithinAt (fun r ↦ phaseSnd (S.realOperator r z₀))
        (-L₁ ⟨phaseFst (S.realOperator s z₀), hu_dom⟩ -
          P (j (phaseFst (S.realOperator s z₀))) - D (phaseSnd (S.realOperator s z₀)))
        (Ici 0) s := by
  let S := evolutionSemigroup j L₁ P D hj_inj hsymm hsurj
  have hclass := S.isClassicalSolution_realOperator ⟨z₀, hz₀⟩
  obtain ⟨hu_dom, v, hv, hgen⟩ :=
    evolutionSemigroup_generator_unpack hj_inj hsymm hsurj (hclass.mem_domain hs)
  have hd := hgen ▸ hclass.hasDerivWithinAt hs
  exact ⟨hu_dom, v, hv,
    ((phaseFst (V := V) (H := H)).hasFDerivAt.comp_hasDerivWithinAt s hd).congr
      (fun _ _ ↦ rfl) rfl,
    ((phaseSnd (V := V) (H := H)).hasFDerivAt.comp_hasDerivWithinAt s hd).congr
      (fun _ _ ↦ rfl) rfl⟩

private lemma eq_of_continuous_eq_on_domain (S : StronglyContinuousSemigroup (PhaseSpace V H))
    {F G : PhaseSpace V H → ℝ} (hF : Continuous F) (hG : Continuous G)
    (hdom : ∀ z₀ ∈ (S.domain : Set (PhaseSpace V H)), F z₀ = G z₀) (z₀ : PhaseSpace V H) :
    F z₀ = G z₀ :=
  (isClosed_eq hF hG).closure_subset_iff.mpr hdom (S.dense_domain.closure_eq ▸ mem_univ z₀)

/-- Exact energy dissipation identity for any variational weak solution on `[0, ∞)`. -/
theorem IsWeakSolution.energy_dissipation {j : V →L[ℝ] H} {L₁ : V →ₗ.[ℝ] H} {P D : H →L[ℝ] H}
    (hj_inj : Function.Injective j)
    (hsymm : ∀ (u : L₁.domain) (w : V), ⟪L₁ u, j w⟫_ℝ = ⟪(u : V), w⟫_ℝ)
    (hsurj : Function.Surjective L₁) (hP_symm : ∀ x y : H, ⟪P x, y⟫_ℝ = ⟪x, P y⟫_ℝ)
    {u₀ : V} {u₁ : H} {u : ℝ → V} (hu : IsWeakSolution j P D u₀ u₁ u) {t : ℝ} (ht : 0 ≤ t) :
    totalEnergy j P (u t) (velocity j u t) +
        ∫ s in (0 : ℝ)..t, ⟪D (velocity j u s), velocity j u s⟫_ℝ =
      totalEnergy j P u₀ u₁ := by
  let S := evolutionSemigroup j L₁ P D hj_inj hsymm hsurj
  have hjoint := continuous_realOperator_uncurry S
  let LHS : PhaseSpace V H → ℝ := fun z₀ ↦
    totalEnergy j P (phaseFst (S.realOperator t z₀)) (phaseSnd (S.realOperator t z₀)) +
      ∫ s in (0 : ℝ)..t, ⟪D (phaseSnd (S.realOperator s z₀)), phaseSnd (S.realOperator s z₀)⟫_ℝ
  let RHS : PhaseSpace V H → ℝ := fun z₀ ↦ totalEnergy j P (phaseFst z₀) (phaseSnd z₀)
  have hLHS_cont : Continuous LHS :=
    ((continuous_totalEnergy j P).comp
      ((phaseFst.continuous.comp (S.realOperator t).continuous).prodMk
        (phaseSnd.continuous.comp (S.realOperator t).continuous))).add <|
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (Continuous.inner (D.continuous.comp (phaseSnd.continuous.comp hjoint))
          (phaseSnd.continuous.comp hjoint)) 0 t
  have hRHS_cont : Continuous RHS :=
    (continuous_totalEnergy j P).comp (phaseFst.continuous.prodMk phaseSnd.continuous)
  have hspec := eq_of_continuous_eq_on_domain S hLHS_cont hRHS_cont (fun z₀ hz₀ ↦ ?_)
    (WithLp.toLp 2 (u₀, u₁))
  · have horb := fun s hs ↦ hu.eq_evolutionSemigroup hj_inj hsymm hsurj (t := s) hs
    have h1 : phaseFst (S.realOperator t (WithLp.toLp 2 (u₀, u₁))) = u t :=
      congrArg phaseFst (horb t ht).symm
    have h2 : phaseSnd (S.realOperator t (WithLp.toLp 2 (u₀, u₁))) = velocity j u t :=
      congrArg phaseSnd (horb t ht).symm
    have h01 : phaseFst (WithLp.toLp 2 (u₀, u₁)) = u₀ := rfl
    have h02 : phaseSnd (WithLp.toLp 2 (u₀, u₁)) = u₁ := rfl
    have hint : ∫ s in (0 : ℝ)..t,
        ⟪D (phaseSnd (S.realOperator s (WithLp.toLp 2 (u₀, u₁)))),
          phaseSnd (S.realOperator s (WithLp.toLp 2 (u₀, u₁)))⟫_ℝ =
        ∫ s in (0 : ℝ)..t, ⟪D (velocity j u s), velocity j u s⟫_ℝ :=
      intervalIntegral.integral_congr fun s hs ↦ by
        have hs2 : phaseSnd (S.realOperator s (WithLp.toLp 2 (u₀, u₁))) = velocity j u s :=
          congrArg phaseSnd (horb s (uIcc_of_le ht ▸ hs).1).symm
        rw [hs2]
    dsimp only [LHS, RHS] at hspec
    rwa [h1, h2, h01, h02, hint] at hspec
  · let u_z := fun s ↦ phaseFst (S.realOperator s z₀)
    let y_z := fun s ↦ phaseSnd (S.realOperator s z₀)
    have hE_deriv : ∀ s : ℝ, 0 ≤ s → HasDerivWithinAt (fun r ↦ totalEnergy j P (u_z r) (y_z r))
        (-⟪D (y_z s), y_z s⟫_ℝ) (Ici 0) s := fun s hs ↦ by
      obtain ⟨hu_dom, v, hv, hdu, hdy⟩ :=
        classical_orbit_derivs j L₁ P D hj_inj hsymm hsurj hz₀ hs
      have hky : HasDerivWithinAt (fun r ↦ ‖y_z r‖ ^ 2)
          (2 * ⟪y_z s, -L₁ ⟨u_z s, hu_dom⟩ - P (j (u_z s)) - D (y_z s)⟫_ℝ) (Ici 0) s := by
        have h := hdy.inner ℝ hdy
        simp only [real_inner_self_eq_norm_sq] at h
        exact h.congr_deriv (by rw [real_inner_comm (y_z s) _]; ring)
      refine ((hky.add (hasDerivWithinAt_stiffnessForm_diag j hP_symm hdu)).const_mul
        (1 / 2 : ℝ)).congr_deriv ?_
      change (1 / 2 : ℝ) * (2 * ⟪y_z s, -L₁ ⟨u_z s, hu_dom⟩ - P (j (u_z s)) - D (y_z s)⟫_ℝ +
          2 * stiffnessForm j P (u_z s) v) = -⟪D (y_z s), y_z s⟫_ℝ
      rw [show y_z s = j v from hv.symm, inner_sub_right, inner_sub_right, inner_neg_right,
        real_inner_comm (L₁ _) (j v), hsymm _ v, real_inner_comm (P _) (j v),
        real_inner_comm (D (j v)) (j v), stiffnessForm]
      ring
    have hy_cont := phaseSnd.continuous.comp_continuousOn (S.realOperator_continuousOn_Ici z₀)
    have hftc := integral_eq_sub_of_hasDerivWithinAt_Ici ht hE_deriv
      (ContinuousOn.inner (D.continuous.comp_continuousOn hy_cont) hy_cont).neg
    rw [intervalIntegral.integral_neg] at hftc
    have h0 : totalEnergy j P (u_z 0) (y_z 0) = RHS z₀ := by simp [u_z, y_z, RHS]
    dsimp only [LHS, u_z, y_z] at hftc h0 ⊢; linarith

/-- Differentiability of `totalEnergy` along any variational weak solution on `[0, ∞)`. -/
theorem IsWeakSolution.hasDerivWithinAt_totalEnergy {j : V →L[ℝ] H} {L₁ : V →ₗ.[ℝ] H}
    {P D : H →L[ℝ] H} (hj_inj : Function.Injective j)
    (hsymm : ∀ (u : L₁.domain) (w : V), ⟪L₁ u, j w⟫_ℝ = ⟪(u : V), w⟫_ℝ)
    (hsurj : Function.Surjective L₁) (hP_symm : ∀ x y : H, ⟪P x, y⟫_ℝ = ⟪x, P y⟫_ℝ)
    {u₀ : V} {u₁ : H} {u : ℝ → V} (hu : IsWeakSolution j P D u₀ u₁ u) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ totalEnergy j P (u s) (velocity j u s))
      (-⟪D (velocity j u t), velocity j u t⟫_ℝ) (Ici 0) t := by
  have hdiss_cont : ContinuousOn (fun s ↦ ⟪D (velocity j u s), velocity j u s⟫_ℝ) (Ici 0) :=
    ContinuousOn.inner (D.continuous.comp_continuousOn hu.continuousOn_velocity)
      hu.continuousOn_velocity
  refine ((hasDerivWithinAt_integral_Ici hdiss_cont ht).const_sub
    (totalEnergy j P u₀ u₁)).congr_of_eventuallyEq
    (eventually_nhdsWithin_iff.mpr <| Eventually.of_forall fun s (hs : 0 ≤ s) ↦ ?_) ?_
  · have h := hu.energy_dissipation hj_inj hsymm hsurj hP_symm hs
    change totalEnergy j P (u s) (velocity j u s) =
      totalEnergy j P u₀ u₁ - ∫ r in (0 : ℝ)..s, ⟪D (velocity j u r), velocity j u r⟫_ℝ
    linarith
  · linarith [hu.energy_dissipation hj_inj hsymm hsurj hP_symm ht]

/-- Linearly time-weighted `(1 + s)` energy identity for variational weak solutions on `[0, ∞)`. -/
theorem IsWeakSolution.weighted_energy_eq {j : V →L[ℝ] H} {L₁ : V →ₗ.[ℝ] H} {P D : H →L[ℝ] H}
    (hj_inj : Function.Injective j)
    (hsymm : ∀ (u : L₁.domain) (w : V), ⟪L₁ u, j w⟫_ℝ = ⟪(u : V), w⟫_ℝ)
    (hsurj : Function.Surjective L₁) (hP_symm : ∀ x y : H, ⟪P x, y⟫_ℝ = ⟪x, P y⟫_ℝ)
    {u₀ : V} {u₁ : H} {u : ℝ → V} (hu : IsWeakSolution j P D u₀ u₁ u) {t : ℝ} (ht : 0 ≤ t) :
    (1 + t) * totalEnergy j P (u t) (velocity j u t) +
        ∫ s in (0 : ℝ)..t, (1 + s) * ⟪D (velocity j u s), velocity j u s⟫_ℝ =
      totalEnergy j P u₀ u₁ + ∫ s in (0 : ℝ)..t, totalEnergy j P (u s) (velocity j u s) := by
  let E := fun s ↦ totalEnergy j P (u s) (velocity j u s)
  have hE_cont : ContinuousOn E (Ici 0) :=
    (continuous_totalEnergy j P).comp_continuousOn (hu.continuousOn.prodMk hu.continuousOn_velocity)
  have hd_cont : ContinuousOn (fun s ↦ (1 + s) * ⟪D (velocity j u s), velocity j u s⟫_ℝ) (Ici 0) :=
    (continuousOn_const.add continuousOn_id).mul
      (ContinuousOn.inner (D.continuous.comp_continuousOn hu.continuousOn_velocity)
        hu.continuousOn_velocity)
  have hderiv : ∀ s : ℝ, 0 ≤ s → HasDerivWithinAt (fun r ↦ (1 + r) * E r)
      (E s - (1 + s) * ⟪D (velocity j u s), velocity j u s⟫_ℝ) (Ici 0) s := fun s hs ↦ by
    have h1 : HasDerivWithinAt (fun r : ℝ ↦ 1 + r) 1 (Ici 0) s := by
      simpa using (hasDerivWithinAt_id s (Ici 0)).const_add 1
    exact (h1.mul (hu.hasDerivWithinAt_totalEnergy hj_inj hsymm hsurj hP_symm hs)).congr_deriv
      (by ring)
  have hftc := integral_eq_sub_of_hasDerivWithinAt_Ici ht hderiv (hE_cont.sub hd_cont)
  rw [intervalIntegral.integral_sub (intble_Ici hE_cont ht) (intble_Ici hd_cont ht)] at hftc
  have hE0 : (1 + (0 : ℝ)) * E 0 = totalEnergy j P u₀ u₁ := by
    simp [E, hu.apply_zero, hu.velocity_zero]
  linarith

/-- Quadratically time-weighted `(1 + t) ^ 2` energy inequality under accretive damping. -/
theorem IsWeakSolution.quadratic_weighted_energy_le {j : V →L[ℝ] H} {L₁ : V →ₗ.[ℝ] H}
    {P D : H →L[ℝ] H} (hj_inj : Function.Injective j)
    (hsymm : ∀ (u : L₁.domain) (w : V), ⟪L₁ u, j w⟫_ℝ = ⟪(u : V), w⟫_ℝ)
    (hsurj : Function.Surjective L₁) (hP_symm : ∀ x y : H, ⟪P x, y⟫_ℝ = ⟪x, P y⟫_ℝ)
    (hD_nonneg : ∀ y : H, 0 ≤ ⟪D y, y⟫_ℝ) {u₀ : V} {u₁ : H} {u : ℝ → V}
    (hu : IsWeakSolution j P D u₀ u₁ u) {t : ℝ} (ht : 0 ≤ t) :
    (1 + t) ^ 2 * totalEnergy j P (u t) (velocity j u t) ≤
      totalEnergy j P u₀ u₁ +
        2 * ∫ s in (0 : ℝ)..t, (1 + s) * totalEnergy j P (u s) (velocity j u s) := by
  let E := fun s ↦ totalEnergy j P (u s) (velocity j u s)
  have hE_cont : ContinuousOn (fun s ↦ 2 * ((1 + s) * E s)) (Ici 0) :=
    continuousOn_const.mul <| (continuousOn_const.add continuousOn_id).mul <|
      (continuous_totalEnergy j P).comp_continuousOn
        (hu.continuousOn.prodMk hu.continuousOn_velocity)
  have hd_cont : ContinuousOn (fun s ↦ (1 + s) ^ 2 * ⟪D (velocity j u s), velocity j u s⟫_ℝ)
      (Ici 0) := ((continuousOn_const.add continuousOn_id).pow 2).mul
      (ContinuousOn.inner (D.continuous.comp_continuousOn hu.continuousOn_velocity)
        hu.continuousOn_velocity)
  have hderiv : ∀ s : ℝ, 0 ≤ s → HasDerivWithinAt (fun r ↦ (1 + r) ^ 2 * E r)
      (2 * ((1 + s) * E s) - (1 + s) ^ 2 * ⟪D (velocity j u s), velocity j u s⟫_ℝ) (Ici 0) s :=
    fun s hs ↦ by
      have h1 : HasDerivWithinAt (fun r : ℝ ↦ 1 + r) 1 (Ici 0) s := by
        simpa using (hasDerivWithinAt_id s (Ici 0)).const_add 1
      have hsq : HasDerivWithinAt (fun r : ℝ ↦ (1 + r) ^ 2) (1 * (1 + s) + (1 + s) * 1)
          (Ici 0) s := by simp only [sq]; exact (h1.mul h1).congr (fun _ _ ↦ rfl) rfl
      exact (hsq.mul (hu.hasDerivWithinAt_totalEnergy hj_inj hsymm hsurj hP_symm hs)).congr_deriv
        (by ring)
  have hftc := integral_eq_sub_of_hasDerivWithinAt_Ici ht hderiv (hE_cont.sub hd_cont)
  rw [intervalIntegral.integral_sub (intble_Ici hE_cont ht) (intble_Ici hd_cont ht),
    intervalIntegral.integral_const_mul] at hftc
  have hnonneg : 0 ≤ ∫ s in (0 : ℝ)..t, (1 + s) ^ 2 * ⟪D (velocity j u s), velocity j u s⟫_ℝ :=
    intervalIntegral.integral_nonneg ht fun s _ ↦
      mul_nonneg (sq_nonneg _) (hD_nonneg (velocity j u s))
  have hE0 : (1 + (0 : ℝ)) ^ 2 * E 0 = totalEnergy j P u₀ u₁ := by
    simp [E, hu.apply_zero, hu.velocity_zero]
  linarith

/-- Equipartition multiplier identity for scalar damping `D = γ • id`. -/
theorem IsWeakSolution.equipartition_eq {j : V →L[ℝ] H} {L₁ : V →ₗ.[ℝ] H} {P : H →L[ℝ] H}
    (hj_inj : Function.Injective j)
    (hsymm : ∀ (u : L₁.domain) (w : V), ⟪L₁ u, j w⟫_ℝ = ⟪(u : V), w⟫_ℝ)
    (hsurj : Function.Surjective L₁) {γ : ℝ} {u₀ : V} {u₁ : H} {u : ℝ → V}
    (hu : IsWeakSolution j P (γ • ContinuousLinearMap.id ℝ H) u₀ u₁ u) {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t, stiffnessForm j P (u s) (u s)) + (γ / 2) * ‖j (u t)‖ ^ 2 =
      (∫ s in (0 : ℝ)..t, ‖velocity j u s‖ ^ 2) + ⟪u₁, j u₀⟫_ℝ -
        ⟪velocity j u t, j (u t)⟫_ℝ + (γ / 2) * ‖j u₀‖ ^ 2 := by
  let D : H →L[ℝ] H := γ • ContinuousLinearMap.id ℝ H
  let S := evolutionSemigroup j L₁ P D hj_inj hsymm hsurj
  have hjoint := continuous_realOperator_uncurry S
  let LHS : PhaseSpace V H → ℝ := fun z₀ ↦
    (∫ s in (0 : ℝ)..t,
        stiffnessForm j P (phaseFst (S.realOperator s z₀)) (phaseFst (S.realOperator s z₀))) +
      (γ / 2) * ‖j (phaseFst (S.realOperator t z₀))‖ ^ 2
  let RHS : PhaseSpace V H → ℝ := fun z₀ ↦
    (∫ s in (0 : ℝ)..t, ‖phaseSnd (S.realOperator s z₀)‖ ^ 2) + ⟪phaseSnd z₀, j (phaseFst z₀)⟫_ℝ -
      ⟪phaseSnd (S.realOperator t z₀), j (phaseFst (S.realOperator t z₀))⟫_ℝ +
      (γ / 2) * ‖j (phaseFst z₀)‖ ^ 2
  have hLHS_cont : Continuous LHS :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (show Continuous (Function.uncurry fun z₀ s ↦
          stiffnessForm j P (phaseFst (S.realOperator s z₀)) (phaseFst (S.realOperator s z₀))) from
        (continuous_stiffnessForm j P).comp
          ((phaseFst.continuous.comp hjoint).prodMk (phaseFst.continuous.comp hjoint))) 0 t).add
      (continuous_const.mul ((j.continuous.comp
        (phaseFst.continuous.comp (S.realOperator t).continuous)).norm.pow 2))
  have hRHS_cont : Continuous RHS :=
    (((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (show Continuous (Function.uncurry fun z₀ s ↦ ‖phaseSnd (S.realOperator s z₀)‖ ^ 2) from
        (phaseSnd.continuous.comp hjoint).norm.pow 2) 0 t).add
      (Continuous.inner phaseSnd.continuous (j.continuous.comp phaseFst.continuous))).sub
      (Continuous.inner (phaseSnd.continuous.comp (S.realOperator t).continuous)
        (j.continuous.comp (phaseFst.continuous.comp (S.realOperator t).continuous)))).add
      (continuous_const.mul ((j.continuous.comp phaseFst.continuous).norm.pow 2))
  have hspec := eq_of_continuous_eq_on_domain S hLHS_cont hRHS_cont (fun z₀ hz₀ ↦ ?_)
    (WithLp.toLp 2 (u₀, u₁))
  · have horb := fun s hs ↦ hu.eq_evolutionSemigroup hj_inj hsymm hsurj (t := s) hs
    have h1 : phaseFst (S.realOperator t (WithLp.toLp 2 (u₀, u₁))) = u t :=
      congrArg phaseFst (horb t ht).symm
    have h2 : phaseSnd (S.realOperator t (WithLp.toLp 2 (u₀, u₁))) = velocity j u t :=
      congrArg phaseSnd (horb t ht).symm
    have h01 : phaseFst (WithLp.toLp 2 (u₀, u₁)) = u₀ := rfl
    have h02 : phaseSnd (WithLp.toLp 2 (u₀, u₁)) = u₁ := rfl
    have hint1 : ∫ s in (0 : ℝ)..t,
        stiffnessForm j P (phaseFst (S.realOperator s (WithLp.toLp 2 (u₀, u₁))))
          (phaseFst (S.realOperator s (WithLp.toLp 2 (u₀, u₁)))) =
        ∫ s in (0 : ℝ)..t, stiffnessForm j P (u s) (u s) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        have hs1 : phaseFst (S.realOperator s (WithLp.toLp 2 (u₀, u₁))) = u s :=
          congrArg phaseFst (horb s (uIcc_of_le ht ▸ hs).1).symm
        rw [hs1]
    have hint2 : ∫ s in (0 : ℝ)..t, ‖phaseSnd (S.realOperator s (WithLp.toLp 2 (u₀, u₁)))‖ ^ 2 =
        ∫ s in (0 : ℝ)..t, ‖velocity j u s‖ ^ 2 :=
      intervalIntegral.integral_congr fun s hs ↦ by
        have hs2 : phaseSnd (S.realOperator s (WithLp.toLp 2 (u₀, u₁))) = velocity j u s :=
          congrArg phaseSnd (horb s (uIcc_of_le ht ▸ hs).1).symm
        rw [hs2]
    dsimp only [LHS, RHS] at hspec
    rwa [h1, h2, h01, h02, hint1, hint2] at hspec
  · let u_z := fun s ↦ phaseFst (S.realOperator s z₀)
    let y_z := fun s ↦ phaseSnd (S.realOperator s z₀)
    let M_z := fun s ↦ ⟪y_z s, j (u_z s)⟫_ℝ + (γ / 2) * ‖j (u_z s)‖ ^ 2
    have hM_deriv : ∀ s : ℝ, 0 ≤ s →
        HasDerivWithinAt M_z (‖y_z s‖ ^ 2 - stiffnessForm j P (u_z s) (u_z s)) (Ici 0) s :=
      fun s hs ↦ by
        obtain ⟨hu_dom, v, hv, hdu, hdy⟩ :=
          classical_orbit_derivs j L₁ P D hj_inj hsymm hsurj hz₀ hs
        have hju : HasDerivWithinAt (fun r ↦ j (u_z r)) (j v) (Ici 0) s :=
          (j.hasFDerivAt.comp_hasDerivWithinAt s hdu).congr (fun _ _ ↦ rfl) rfl
        have hsq := (hju.inner ℝ hju).const_mul (γ / 2)
        simp only [real_inner_self_eq_norm_sq] at hsq
        refine ((hdy.inner ℝ hju).add hsq).congr_deriv ?_
        have hDy : D (y_z s) = γ • y_z s := rfl
        change (⟪y_z s, j v⟫_ℝ + ⟪-L₁ ⟨u_z s, hu_dom⟩ - P (j (u_z s)) - D (y_z s), j (u_z s)⟫_ℝ) +
            (γ / 2) * (⟪j (u_z s), j v⟫_ℝ + ⟪j v, j (u_z s)⟫_ℝ) = _
        rw [hDy, inner_sub_left, inner_sub_left, inner_neg_left, real_inner_smul_left,
          hsymm _ (u_z s), hv, real_inner_self_eq_norm_sq, real_inner_comm (y_z s) (j (u_z s)),
          stiffnessForm]
        ring
    have hu_c : ContinuousOn u_z (Ici 0) :=
      phaseFst.continuous.comp_continuousOn (S.realOperator_continuousOn_Ici z₀)
    have hy_c : ContinuousOn (fun s ↦ ‖y_z s‖ ^ 2) (Ici 0) :=
      (phaseSnd.continuous.comp_continuousOn (S.realOperator_continuousOn_Ici z₀)).norm.pow 2
    have hst_c : ContinuousOn (fun s ↦ stiffnessForm j P (u_z s) (u_z s)) (Ici 0) :=
      (continuous_stiffnessForm j P).comp_continuousOn (hu_c.prodMk hu_c)
    have hftc := integral_eq_sub_of_hasDerivWithinAt_Ici ht hM_deriv (hy_c.sub hst_c)
    rw [intervalIntegral.integral_sub (intble_Ici hy_c ht) (intble_Ici hst_c ht)] at hftc
    have hM0 : M_z 0 = ⟪phaseSnd z₀, j (phaseFst z₀)⟫_ℝ + (γ / 2) * ‖j (phaseFst z₀)‖ ^ 2 := by
      simp [M_z, u_z, y_z]
    dsimp only [LHS, RHS, u_z, y_z, M_z] at hftc hM0 ⊢; linarith

/-- Time-weighted `(1 + s)` equipartition identity for scalar damping `D = γ • id`. -/
theorem IsWeakSolution.weighted_equipartition_eq {j : V →L[ℝ] H} {L₁ : V →ₗ.[ℝ] H}
    {P : H →L[ℝ] H} (hj_inj : Function.Injective j)
    (hsymm : ∀ (u : L₁.domain) (w : V), ⟪L₁ u, j w⟫_ℝ = ⟪(u : V), w⟫_ℝ)
    (hsurj : Function.Surjective L₁) {γ : ℝ} {u₀ : V} {u₁ : H} {u : ℝ → V}
    (hu : IsWeakSolution j P (γ • ContinuousLinearMap.id ℝ H) u₀ u₁ u) {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t, (1 + s) * stiffnessForm j P (u s) (u s)) +
        (γ * (1 + t) / 2) * ‖j (u t)‖ ^ 2 =
      (∫ s in (0 : ℝ)..t, (1 + s) * ‖velocity j u s‖ ^ 2) + (1 / 2) * ‖j (u t)‖ ^ 2 +
        ((γ - 1) / 2) * ‖j u₀‖ ^ 2 + ⟪u₁, j u₀⟫_ℝ - (1 + t) * ⟪velocity j u t, j (u t)⟫_ℝ +
        (γ / 2) * ∫ s in (0 : ℝ)..t, ‖j (u s)‖ ^ 2 := by
  let M := fun s ↦ ⟪velocity j u s, j (u s)⟫_ℝ + (γ / 2) * ‖j (u s)‖ ^ 2
  let diff := fun s ↦ ‖velocity j u s‖ ^ 2 - stiffnessForm j P (u s) (u s)
  have hv_c : ContinuousOn (fun s ↦ ‖velocity j u s‖ ^ 2) (Ici 0) :=
    hu.continuousOn_velocity.norm.pow 2
  have hst_c : ContinuousOn (fun s ↦ stiffnessForm j P (u s) (u s)) (Ici 0) :=
    (continuous_stiffnessForm j P).comp_continuousOn (hu.continuousOn.prodMk hu.continuousOn)
  have hM_eq : ∀ r : ℝ, 0 ≤ r →
      (⟪u₁, j u₀⟫_ℝ + (γ / 2) * ‖j u₀‖ ^ 2) + ∫ τ in (0 : ℝ)..r, diff τ = M r := fun r hr ↦ by
    have heq := hu.equipartition_eq hj_inj hsymm hsurj hr
    dsimp only [diff, M]
    rw [intervalIntegral.integral_sub (intble_Ici hv_c hr) (intble_Ici hst_c hr)]; linarith
  have hM_deriv : ∀ s : ℝ, 0 ≤ s → HasDerivWithinAt M (diff s) (Ici 0) s := fun s hs ↦
    ((hasDerivWithinAt_integral_Ici (hv_c.sub hst_c) hs).const_add _).congr_of_eventuallyEq
      (eventually_nhdsWithin_iff.mpr <| Eventually.of_forall fun r hr ↦ (hM_eq r hr).symm)
      (hM_eq s hs).symm
  let F := fun s ↦ (1 + s) * M s - (1 / 2 : ℝ) * ‖j (u s)‖ ^ 2
  have hF_deriv : ∀ s : ℝ, 0 ≤ s → HasDerivWithinAt F
      ((γ / 2) * ‖j (u s)‖ ^ 2 + (1 + s) * ‖velocity j u s‖ ^ 2 -
        (1 + s) * stiffnessForm j P (u s) (u s)) (Ici 0) s := fun s hs ↦ by
    have h1 : HasDerivWithinAt (fun r : ℝ ↦ 1 + r) 1 (Ici 0) s := by
      simpa using (hasDerivWithinAt_id s (Ici 0)).const_add 1
    have hju := hu.hasDerivWithinAt_embed hs
    have hhalf := (hju.inner ℝ hju).const_mul (1 / 2 : ℝ)
    simp only [real_inner_self_eq_norm_sq] at hhalf
    refine ((h1.mul (hM_deriv s hs)).sub hhalf).congr_deriv ?_
    simp only [M, diff]; rw [real_inner_comm (velocity j u s) (j (u s))]; ring
  have hc1 : ContinuousOn (fun s ↦ (γ / 2) * ‖j (u s)‖ ^ 2) (Ici 0) :=
    continuousOn_const.mul ((j.continuous.comp_continuousOn hu.continuousOn).norm.pow 2)
  have hc2 : ContinuousOn (fun s ↦ (1 + s) * ‖velocity j u s‖ ^ 2) (Ici 0) :=
    (continuousOn_const.add continuousOn_id).mul hv_c
  have hc3 : ContinuousOn (fun s ↦ (1 + s) * stiffnessForm j P (u s) (u s)) (Ici 0) :=
    (continuousOn_const.add continuousOn_id).mul hst_c
  have hftc := integral_eq_sub_of_hasDerivWithinAt_Ici ht hF_deriv ((hc1.add hc2).sub hc3)
  rw [intervalIntegral.integral_sub ((intble_Ici hc1 ht).add (intble_Ici hc2 ht))
    (intble_Ici hc3 ht), intervalIntegral.integral_add (intble_Ici hc1 ht) (intble_Ici hc2 ht),
    intervalIntegral.integral_const_mul] at hftc
  have hF0 : F 0 = ⟪u₁, j u₀⟫_ℝ + ((γ - 1) / 2) * ‖j u₀‖ ^ 2 := by
    simp only [F, M, hu.apply_zero, hu.velocity_zero]; ring
  have hFt : F t = (1 + t) * ⟪velocity j u t, j (u t)⟫_ℝ +
      (γ * (1 + t) / 2) * ‖j (u t)‖ ^ 2 - (1 / 2) * ‖j (u t)‖ ^ 2 := by simp only [F, M]; ring
  linarith

/-- Time-integrated weak elliptic equation satisfied by `timePrimitive u` for `D = γ • id`. -/
theorem IsWeakSolution.timePrimitive_weak_eq {j : V →L[ℝ] H} {P : H →L[ℝ] H} {γ : ℝ}
    {u₀ : V} {u₁ : H} {u : ℝ → V}
    (hu : IsWeakSolution j P (γ • ContinuousLinearMap.id ℝ H) u₀ u₁ u) (φ : V) {t : ℝ}
    (ht : 0 ≤ t) :
    ⟪velocity j u t, j φ⟫_ℝ + γ * ⟪j (u t), j φ⟫_ℝ + stiffnessForm j P (timePrimitive u t) φ =
      ⟪u₁ + γ • j u₀, j φ⟫_ℝ := by
  have hweak := hu.weak_eq φ ht
  rw [integral_stiffness_add_damping j P (γ • ContinuousLinearMap.id ℝ H) hu.continuousOn
    hu.continuousOn_velocity φ ht, ← timePrimitive_def] at hweak
  have hint_vel : ∫ s in (0 : ℝ)..t, velocity j u s = j (u t) - j u₀ := by
    rw [← hu.apply_zero]
    exact integral_eq_sub_of_hasDerivWithinAt_Ici ht (fun _ hs ↦ hu.hasDerivWithinAt_embed hs)
      hu.continuousOn_velocity
  rw [hint_vel] at hweak
  change ⟪velocity j u t, j φ⟫_ℝ - ⟪u₁, j φ⟫_ℝ +
      (stiffnessForm j P (timePrimitive u t) φ + ⟪γ • (j (u t) - j u₀), j φ⟫_ℝ) = 0 at hweak
  rw [real_inner_smul_left, inner_sub_left] at hweak
  rw [inner_add_left, real_inner_smul_left]; linarith

/-- Time-primitive energy identity under scalar damping `D = γ • id` and symmetric `P`. -/
theorem IsWeakSolution.timePrimitive_energy_eq {j : V →L[ℝ] H} {P : H →L[ℝ] H}
    (hP_symm : ∀ x y : H, ⟪P x, y⟫_ℝ = ⟪x, P y⟫_ℝ) {γ : ℝ} {u₀ : V} {u₁ : H} {u : ℝ → V}
    (hu : IsWeakSolution j P (γ • ContinuousLinearMap.id ℝ H) u₀ u₁ u) {t : ℝ} (ht : 0 ≤ t) :
    (1 / 2 : ℝ) * ‖j (u t)‖ ^ 2 +
        (1 / 2 : ℝ) * stiffnessForm j P (timePrimitive u t) (timePrimitive u t) +
        γ * (∫ s in (0 : ℝ)..t, ‖j (u s)‖ ^ 2) =
      (1 / 2 : ℝ) * ‖j u₀‖ ^ 2 + ⟪u₁ + γ • j u₀, j (timePrimitive u t)⟫_ℝ := by
  let w := timePrimitive u
  let Φ := fun s ↦ (1 / 2 : ℝ) * ‖j (u s)‖ ^ 2 + (1 / 2 : ℝ) * stiffnessForm j P (w s) (w s) -
      ⟪u₁ + γ • j u₀, j (w s)⟫_ℝ
  have hΦ_deriv : ∀ s : ℝ, 0 ≤ s → HasDerivWithinAt Φ (-γ * ‖j (u s)‖ ^ 2) (Ici 0) s :=
    fun s hs ↦ by
      have hju := hu.hasDerivWithinAt_embed hs
      have hw := hasDerivWithinAt_timePrimitive hu.continuousOn hs
      have hjw := j.hasFDerivAt.comp_hasDerivWithinAt s hw
      have d1 := (hju.inner ℝ hju).const_mul (1 / 2 : ℝ)
      simp only [real_inner_self_eq_norm_sq] at d1
      have d2 := (hasDerivWithinAt_stiffnessForm_diag j hP_symm hw).const_mul (1 / 2 : ℝ)
      have d3 := (innerSL ℝ (u₁ + γ • j u₀)).hasFDerivAt.comp_hasDerivWithinAt s hjw
      refine ((d1.add d2).sub d3).congr_deriv ?_
      have heq := hu.timePrimitive_weak_eq (u s) hs
      rw [real_inner_self_eq_norm_sq] at heq
      simp only [innerSL_apply_apply]
      rw [real_inner_comm (velocity j u s) (j (u s))]
      linarith
  have hcont : ContinuousOn (fun s ↦ -γ * ‖j (u s)‖ ^ 2) (Ici 0) :=
    continuousOn_const.mul ((j.continuous.comp_continuousOn hu.continuousOn).norm.pow 2)
  have hftc := integral_eq_sub_of_hasDerivWithinAt_Ici ht hΦ_deriv hcont
  rw [intervalIntegral.integral_const_mul] at hftc
  have hΦ0 : Φ 0 = (1 / 2 : ℝ) * ‖j u₀‖ ^ 2 := by simp [Φ, w, hu.apply_zero]
  dsimp only [Φ, w] at hftc hΦ0; linarith

end EnergyAndMultipliers

/-! ### 5. Concrete scalar damped-oscillator benchmark -/

section ScalarBenchmark

/-- Globally defined identity operator on `ℝ` packaged as a `LinearPMap`. -/
def scalarIdentityPMap : ℝ →ₗ.[ℝ] ℝ where
  domain := ⊤
  toFun := LinearMap.id.comp (Submodule.subtype ⊤)

private lemma scalarIdentityPMap_symm (u : scalarIdentityPMap.domain) (w : ℝ) :
    ⟪scalarIdentityPMap u, ContinuousLinearMap.id ℝ ℝ w⟫_ℝ = ⟪(u : ℝ), w⟫_ℝ := rfl

private lemma scalarIdentityPMap_surj : Function.Surjective scalarIdentityPMap :=
  fun y ↦ ⟨⟨y, Submodule.mem_top⟩, rfl⟩

/-- Canonical weak solution of the scalar damped oscillator `u'' + u' + u = 0`, `u(0) = 1`,
`u'(0) = 0` on `V = H = ℝ`. -/
def scalarDampedSolution : ℝ → ℝ :=
  weakSolution (ContinuousLinearMap.id ℝ ℝ) scalarIdentityPMap 0
    ((1 : ℝ) • ContinuousLinearMap.id ℝ ℝ) Function.injective_id
    scalarIdentityPMap_symm scalarIdentityPMap_surj 1 0

/-- Non-vacuity benchmark on `V = H = ℝ`: `scalarDampedSolution` is a weak solution with initial
energy `1 / 2`, strictly positive energy on `[0, ∞)`, and strict decay `E(t) < E(0)` on `(0, ∞)`. -/
theorem scalarDampedSolution_energy_pos_and_strict_decay :
    IsWeakSolution (ContinuousLinearMap.id ℝ ℝ) 0 ((1 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
        1 0 scalarDampedSolution ∧
      totalEnergy (ContinuousLinearMap.id ℝ ℝ) 0 (scalarDampedSolution 0)
        (velocity (ContinuousLinearMap.id ℝ ℝ) scalarDampedSolution 0) = 1 / 2 ∧
      (∀ t : ℝ, 0 ≤ t →
        0 < totalEnergy (ContinuousLinearMap.id ℝ ℝ) 0 (scalarDampedSolution t)
          (velocity (ContinuousLinearMap.id ℝ ℝ) scalarDampedSolution t)) ∧
      ∀ t : ℝ, 0 < t →
        totalEnergy (ContinuousLinearMap.id ℝ ℝ) 0 (scalarDampedSolution t)
          (velocity (ContinuousLinearMap.id ℝ ℝ) scalarDampedSolution t) <
        totalEnergy (ContinuousLinearMap.id ℝ ℝ) 0 (scalarDampedSolution 0)
          (velocity (ContinuousLinearMap.id ℝ ℝ) scalarDampedSolution 0) := by
  let j := ContinuousLinearMap.id ℝ ℝ
  let D := (1 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  let u := scalarDampedSolution
  let E := fun s ↦ totalEnergy j 0 (u s) (velocity j u s)
  have hu : IsWeakSolution j 0 D 1 0 u :=
    isWeakSolution_weakSolution j scalarIdentityPMap 0 D Function.injective_id
      scalarIdentityPMap_symm scalarIdentityPMap_surj 1 0
  have hP0 : ∀ x y : ℝ, ⟪(0 : ℝ →L[ℝ] ℝ) x, y⟫_ℝ = ⟪x, (0 : ℝ →L[ℝ] ℝ) y⟫_ℝ := by simp
  have hE0_val : totalEnergy j 0 1 0 = 1 / 2 := by simp [totalEnergy, inner]
  have hE0 : E 0 = 1 / 2 := by simpa [E, hu.apply_zero, hu.velocity_zero] using hE0_val
  have hD_norm : ∀ s, ⟪D (velocity j u s), velocity j u s⟫_ℝ = ‖velocity j u s‖ ^ 2 := fun s ↦ by
    change ⟪(1 : ℝ) • velocity j u s, velocity j u s⟫_ℝ = _
    rw [one_smul, real_inner_self_eq_norm_sq]
  refine ⟨hu, hE0, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hderiv : ∀ s : ℝ, 0 ≤ s → HasDerivWithinAt (fun r ↦ Real.exp (2 * r) * E r)
        (Real.exp (2 * s) * ‖u s‖ ^ 2) (Ici 0) s := fun s hs ↦ by
      have hexp : HasDerivWithinAt (fun r ↦ Real.exp (2 * r)) (Real.exp (2 * s) * 2) (Ici 0) s :=
        ((Real.hasDerivAt_exp (2 * s)).comp s
          (by simpa using (hasDerivAt_id s).const_mul 2)).hasDerivWithinAt
      refine (hexp.mul (hu.hasDerivWithinAt_totalEnergy Function.injective_id
        scalarIdentityPMap_symm scalarIdentityPMap_surj hP0 hs)).congr_deriv ?_
      rw [hD_norm s]
      simp only [totalEnergy, stiffnessForm_zero_perturbation, real_inner_self_eq_norm_sq]; ring
    have hcont : ContinuousOn (fun s ↦ Real.exp (2 * s) * ‖u s‖ ^ 2) (Ici 0) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        (hu.continuousOn.norm.pow 2)
    have hftc : ∫ s in (0 : ℝ)..t, Real.exp (2 * s) * ‖u s‖ ^ 2 =
        Real.exp (2 * t) * E t - Real.exp (2 * (0 : ℝ)) * E 0 :=
      integral_eq_sub_of_hasDerivWithinAt_Ici ht hderiv hcont
    have hnonneg : 0 ≤ ∫ s in (0 : ℝ)..t, Real.exp (2 * s) * ‖u s‖ ^ 2 :=
      intervalIntegral.integral_nonneg ht fun _ _ ↦ mul_nonneg (Real.exp_nonneg _) (sq_nonneg _)
    have h0 : Real.exp (2 * (0 : ℝ)) * E 0 = 1 / 2 := by simp [hE0]
    have hge : 1 / 2 ≤ Real.exp (2 * t) * E t := by rw [← h0, ← sub_nonneg, ← hftc]; exact hnonneg
    exact pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) hge) (Real.exp_nonneg (2 * t))
  · have hdiss : E t + ∫ s in (0 : ℝ)..t, ⟪D (velocity j u s), velocity j u s⟫_ℝ =
        totalEnergy j 0 1 0 :=
      hu.energy_dissipation Function.injective_id scalarIdentityPMap_symm scalarIdentityPMap_surj
        hP0 ht.le
    simp_rw [hD_norm] at hdiss
    have hint_nonneg : 0 ≤ ∫ s in (0 : ℝ)..t, ‖velocity j u s‖ ^ 2 :=
      intervalIntegral.integral_nonneg ht.le fun _ _ ↦ sq_nonneg _
    refine lt_of_le_of_ne (by change E t ≤ E 0; linarith [hE0, hE0_val]) fun heq ↦ ?_
    have hint_zero : ∫ s in (0 : ℝ)..t, ‖velocity j u s‖ ^ 2 = 0 := by
      change E t = E 0 at heq; linarith [hE0, hE0_val]
    have hae : ∀ᵐ r ∂volume.restrict (Ioc 0 t ∪ Ioc t 0), ‖velocity j u r‖ ^ 2 = 0 :=
      (intervalIntegral.integral_eq_zero_iff_of_nonneg_ae
        (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (intble_Ici (hu.continuousOn_velocity.norm.pow 2) ht.le)).mp hint_zero
    have hae_Ioc : ∀ᵐ r ∂volume, r ∈ Ioc 0 t → velocity j u r = 0 := by
      rw [ae_restrict_iff' (measurableSet_Ioc.union measurableSet_Ioc)] at hae
      filter_upwards [hae] with r hr hr_mem
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hr (Or.inl hr_mem)))
    have hu_const : ∀ s ∈ Icc 0 t, u s = 1 := fun s hs ↦ by
      have hftc := integral_eq_sub_of_hasDerivWithinAt_Ici hs.1
        (fun _ hr ↦ hu.hasDerivWithinAt_embed hr) hu.continuousOn_velocity
      have h0_int : ∫ r in (0 : ℝ)..s, velocity j u r = ∫ _ in (0 : ℝ)..s, (0 : ℝ) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [hae_Ioc] with r hr hr_mem
        exact hr ⟨(uIoc_of_le hs.1 ▸ hr_mem).1, (uIoc_of_le hs.1 ▸ hr_mem).2.trans hs.2⟩
      rw [h0_int, intervalIntegral.integral_zero] at hftc
      simp only [j, ContinuousLinearMap.id_apply, hu.apply_zero] at hftc; linarith
    have hvel_t : velocity j u t = 0 := by
      have hd1 : HasDerivWithinAt u (velocity j u t) (Icc 0 t) t :=
        (hu.hasDerivWithinAt_embed ht.le).mono Icc_subset_Ici_self
      have hd0 := (hasDerivWithinAt_const t (Icc 0 t) (1 : ℝ)).congr hu_const
        (hu_const t ⟨ht.le, le_rfl⟩)
      have hud := uniqueDiffOn_Icc ht t ⟨ht.le, le_rfl⟩
      rw [← hd1.derivWithin hud, hd0.derivWithin hud]
    have hprim_t : timePrimitive u t = t := by
      rw [timePrimitive]
      calc ∫ s in (0 : ℝ)..t, u s = ∫ _ in (0 : ℝ)..t, (1 : ℝ) :=
            intervalIntegral.integral_congr fun s hs ↦ hu_const s (uIcc_of_le ht.le ▸ hs)
        _ = t := by simp
    have hweak_prim := hu.timePrimitive_weak_eq 1 ht.le
    rw [hvel_t, hu_const t ⟨ht.le, le_rfl⟩, hprim_t] at hweak_prim
    simp only [j, ContinuousLinearMap.id_apply, stiffnessForm_zero_perturbation, inner,
      star_trivial, RCLike.re_to_real, one_mul, zero_add, one_smul] at hweak_prim
    linarith

end ScalarBenchmark

end SecondOrderEvolution

end
