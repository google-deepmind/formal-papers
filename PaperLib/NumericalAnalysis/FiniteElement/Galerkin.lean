module

public import TauCeti.Analysis.InnerProductSpace.GelfandTriple
public import TauCeti.Analysis.InnerProductSpace.LaxMilgram

import TauCeti.Analysis.Normed.Operator.Coercive

/-!
# Galerkin Projections, Céa's Lemma, Variational Crimes, and Aubin–Nitsche Duality

This module develops the abstract Hilbert-space and normed-space theory of coercive Galerkin
approximations, symmetric Ritz energy minimization, Céa's quasi-optimality lemma and its
non-symmetric sharpness, Strang's first and second variational crime lemmas for quadrature and
nonconforming discretizations, and the Aubin–Nitsche pivot-space duality estimate.

## Main declarations

* `IsCoercive.restrictSubmodule`: coercivity of the subspace restriction
  `B.bilinearComp W.subtypeL W.subtypeL` on a linear subspace `W` of `V`.
* `IsCoercive.flip`: coercivity of the transposed bilinear form `B.flip`.
* `IsCoercive.galerkinSolution`: the continuous linear discrete Lax–Milgram solution operator
  `StrongDual ℝ V →L[ℝ] W` on a complete subspace `W`.
* `IsCoercive.galerkinProjector`: the continuous linear Galerkin projection operator `V →L[ℝ] V`
  sending `u` to the discrete solution of `w ↦ B u w` in `W`.
* `ContinuousLinearMap.dirichletEnergy`: the quadratic Dirichlet energy functional
  `J(v) = (1 / 2) * B v v - ℓ v`.
* `IsCoercive.norm_solutionOfFunctional_le`, `IsCoercive.norm_galerkinProjector_apply_le`,
  `IsCoercive.norm_galerkinProjector_le`: Lax–Milgram stability and Galerkin projector norm bounds.
* `IsCoercive.dirichletEnergy_sub_galerkinSolution`,
  `IsCoercive.dirichletEnergy_galerkinSolution_le`,
  `IsCoercive.dirichletEnergy_eq_galerkinSolution_iff`,
  `IsCoercive.apply_sub_self_eq_add_of_symm`: symmetric Ritz variational principle, strict global
  uniqueness on `W`, and exact `B`-Pythagorean error identity.
* `IsCoercive.norm_sub_galerkinProjector_le`,
  `IsCoercive.norm_sub_galerkinProjector_le_mul_infDist`,
  `IsCoercive.norm_sub_galerkinProjector_le_sqrt`,
  `IsCoercive.norm_sub_galerkinProjector_le_sqrt_mul_infDist`: Céa's quasi-optimality lemma and
  its `√(M / α)` improvement for symmetric forms.
* `ContinuousLinearMap.planarSkewAdvectionBilin`,
  `ContinuousLinearMap.isCoercive_planarSkewAdvectionBilin`,
  `ContinuousLinearMap.norm_planarSkewAdvectionBilin`,
  `ContinuousLinearMap.galerkinProjector_planarSkewAdvectionBilin_single_one`,
  `ContinuousLinearMap.sqrt_norm_lt_norm_sub_galerkinProjector_planarSkewAdvectionBilin`,
  `ContinuousLinearMap.exists_isCoercive_planar`,
  `ContinuousLinearMap.exists_not_isCoercive_planar`: planar skew-advection sharpness witness
  attaining `M / α` while strictly exceeding `√(M / α)`, plus nontrivial positive and negative
  `IsCoercive` witnesses.
* `LinearMap.exists_norm_le_one_strang_first`, `LinearMap.norm_sub_le_strang_first`: Strang's
  first lemma for conforming quadrature and consistency perturbations.
* `LinearMap.exists_norm_le_one_strang_second`, `LinearMap.norm_sub_le_strang_second`: the
  Berger–Scott–Strang second lemma for nonconforming discretizations on seminormed broken spaces.
* `IsCoercive.adjointDualSolution`, `IsCoercive.abs_inner_sub_galerkinProjector_le`,
  `IsCoercive.norm_map_sub_galerkinProjector_le`,
  `IsCoercive.norm_map_sub_galerkinProjector_le_of_mem`,
  `IsCoercive.norm_map_sub_galerkinProjector_le_of_symm`: Aubin–Nitsche pivot-space adjoint
  solution and superlinear error bounds via `ContinuousLinearMap.gelfandDual`.
-/

public section

noncomputable section

open scoped InnerProductSpace

namespace ContinuousLinearMap

section DirichletEnergy

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]

/-- The quadratic Dirichlet energy functional `J(v) = (1 / 2) * B v v - ℓ v` associated with a
continuous bilinear form `B : V →L[ℝ] V →L[ℝ] ℝ` and a continuous linear functional
`ℓ : StrongDual ℝ V`. -/
def dirichletEnergy (B : V →L[ℝ] V →L[ℝ] ℝ) (ℓ : StrongDual ℝ V) (v : V) : ℝ :=
  (1 / 2 : ℝ) * B v v - ℓ v

/-- Definitional unfolding of `ContinuousLinearMap.dirichletEnergy`. -/
theorem dirichletEnergy_def (B : V →L[ℝ] V →L[ℝ] ℝ) (ℓ : StrongDual ℝ V) (v : V) :
    B.dirichletEnergy ℓ v = (1 / 2 : ℝ) * B v v - ℓ v := by
  rfl

/-- Evaluating `ContinuousLinearMap.dirichletEnergy` at `0` yields `0`. -/
@[simp, grind =]
theorem dirichletEnergy_zero_right (B : V →L[ℝ] V →L[ℝ] ℝ) (ℓ : StrongDual ℝ V) :
    B.dirichletEnergy ℓ 0 = 0 := by simp [dirichletEnergy_def]

/-- With zero forcing `ℓ = 0`, `ContinuousLinearMap.dirichletEnergy` reduces to `(1 / 2) * B v v`.
-/
@[simp, grind =]
theorem dirichletEnergy_zero_left (B : V →L[ℝ] V →L[ℝ] ℝ) (v : V) :
    B.dirichletEnergy 0 v = (1 / 2 : ℝ) * B v v := by simp [dirichletEnergy_def]

/-- With zero bilinear form `B = 0`, `ContinuousLinearMap.dirichletEnergy` reduces to `-ℓ v`. -/
@[simp, grind =]
theorem dirichletEnergy_zero_bilin (ℓ : StrongDual ℝ V) (v : V) :
    (0 : V →L[ℝ] V →L[ℝ] ℝ).dirichletEnergy ℓ v = -ℓ v := by simp [dirichletEnergy_def]

/-- Negation formula `B.dirichletEnergy ℓ (-v) = (1 / 2) * B v v + ℓ v`. -/
@[simp, grind =]
theorem dirichletEnergy_neg (B : V →L[ℝ] V →L[ℝ] ℝ) (ℓ : StrongDual ℝ V) (v : V) :
    B.dirichletEnergy ℓ (-v) = (1 / 2 : ℝ) * B v v + ℓ v := by
  simp [dirichletEnergy_def, sub_eq_add_neg]

end DirichletEnergy

end ContinuousLinearMap

namespace IsCoercive

section Seminormed

variable {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
  {B : V →L[ℝ] V →L[ℝ] ℝ}

/-- Restricting a coercive continuous bilinear form `B` to any linear subspace `W` of `V` preserves
coercivity with the same coercivity constant. -/
theorem restrictSubmodule (hB : IsCoercive B) (W : Submodule ℝ V) :
    IsCoercive (B.bilinearComp W.subtypeL W.subtypeL) := by
  obtain ⟨α, hα, hcoer⟩ := hB
  refine ⟨α, hα, fun w ↦ ?_⟩
  change α * ‖(w : V)‖ * ‖(w : V)‖ ≤ (B.bilinearComp W.subtypeL W.subtypeL) w w
  simpa only [ContinuousLinearMap.bilinearComp_apply, Submodule.subtypeL_apply] using hcoer w.val

/-- The transposed continuous bilinear form `B.flip` of a coercive bilinear form `B` is coercive
with the same coercivity constant. -/
theorem flip (hB : IsCoercive B) : IsCoercive B.flip := by
  obtain ⟨α, hα, hcoer⟩ := hB
  exact ⟨α, hα, fun v ↦ by simpa only [ContinuousLinearMap.flip_apply] using hcoer v⟩

end Seminormed

section CompleteHilbert

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  {B : V →L[ℝ] V →L[ℝ] ℝ}

/-- **Lax–Milgram a priori stability bound**: if `B v v ≥ α * ‖v‖ ^ 2` for all `v : V` with
`α > 0`, then the Lax–Milgram solution `hB.solutionOfFunctional ℓ` satisfies
`‖hB.solutionOfFunctional ℓ‖ ≤ ‖ℓ‖ / α`. -/
theorem norm_solutionOfFunctional_le (hB : IsCoercive B) {α : ℝ} (hα : 0 < α)
    (hcoer : ∀ v : V, α * ‖v‖ ^ 2 ≤ B v v) (ℓ : StrongDual ℝ V) :
    ‖hB.solutionOfFunctional ℓ‖ ≤ ‖ℓ‖ / α := by
  set u := hB.solutionOfFunctional ℓ
  rcases eq_or_lt_of_le (norm_nonneg u) with hu | hu
  · rw [← hu]
    positivity
  · have h1 : α * ‖u‖ ^ 2 ≤ B u u := hcoer u
    have h2 : B u u = ℓ u := hB.apply_solutionOfFunctional_eq ℓ u
    have h3 : ℓ u ≤ ‖ℓ‖ * ‖u‖ :=
      (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using ℓ.le_opNorm u)
    have h4 : α * ‖u‖ * ‖u‖ ≤ ‖ℓ‖ * ‖u‖ := by
      calc
        α * ‖u‖ * ‖u‖ = α * ‖u‖ ^ 2 := by ring
        _ ≤ B u u := h1
        _ = ℓ u := h2
        _ ≤ ‖ℓ‖ * ‖u‖ := h3
    rw [le_div_iff₀ hα, mul_comm]
    exact le_of_mul_le_mul_right h4 hu

end CompleteHilbert

section Galerkin

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {B : V →L[ℝ] V →L[ℝ] ℝ}

/-- The discrete Galerkin solution map `StrongDual ℝ V →L[ℝ] W` on a complete linear subspace `W`
of `V`, sending each continuous linear functional `ℓ` to the unique `u_W : W` satisfying
`B u_W w = ℓ w` for all `w ∈ W`. -/
def galerkinSolution (hB : IsCoercive B) (W : Submodule ℝ V) [CompleteSpace W] :
    StrongDual ℝ V →L[ℝ] W :=
  (hB.restrictSubmodule W).solutionOfFunctional.comp
    ((ContinuousLinearMap.compL ℝ W V ℝ).flip W.subtypeL)

/-- Definitional unfolding of `IsCoercive.galerkinSolution` as the Lax–Milgram solution of the
restricted functional `ℓ.comp W.subtypeL` with respect to `hB.restrictSubmodule W`. -/
theorem galerkinSolution_def (hB : IsCoercive B) (W : Submodule ℝ V) [CompleteSpace W]
    (ℓ : StrongDual ℝ V) :
    hB.galerkinSolution W ℓ =
      (hB.restrictSubmodule W).solutionOfFunctional (ℓ.comp W.subtypeL) := by
  rfl

/-- The discrete Galerkin solution satisfies the restricted variational equation on `W`. -/
@[simp, grind =]
theorem apply_galerkinSolution_eq (hB : IsCoercive B) (W : Submodule ℝ V) [CompleteSpace W]
    (ℓ : StrongDual ℝ V) {w : V} (hw : w ∈ W) :
    B (hB.galerkinSolution W ℓ) w = ℓ w := by
  rw [galerkinSolution_def]
  have h := (hB.restrictSubmodule W).apply_solutionOfFunctional_eq (ℓ.comp W.subtypeL) ⟨w, hw⟩
  simpa only [ContinuousLinearMap.bilinearComp_apply, Submodule.subtypeL_apply,
    ContinuousLinearMap.comp_apply] using h

/-- Uniqueness of the discrete Galerkin solution in `W`. -/
theorem eq_galerkinSolution (hB : IsCoercive B) (W : Submodule ℝ V) [CompleteSpace W]
    {ℓ : StrongDual ℝ V} {u_W : W} (hu : ∀ w ∈ W, B u_W w = ℓ w) :
    u_W = hB.galerkinSolution W ℓ := by
  rw [galerkinSolution_def]
  refine (hB.restrictSubmodule W).eq_solutionOfFunctional fun w ↦ ?_
  simpa only [ContinuousLinearMap.bilinearComp_apply, Submodule.subtypeL_apply,
    ContinuousLinearMap.comp_apply] using hu w.val w.property

/-- Existence and uniqueness of the discrete Galerkin solution `u_W ∈ W` solving `B u_W w = ℓ w`
for all `w ∈ W`. -/
theorem existsUnique_mem_forall_eq (hB : IsCoercive B) (W : Submodule ℝ V) [CompleteSpace W]
    (ℓ : StrongDual ℝ V) :
    ∃! u_W : V, u_W ∈ W ∧ ∀ w ∈ W, B u_W w = ℓ w := by
  refine ⟨hB.galerkinSolution W ℓ, ⟨(hB.galerkinSolution W ℓ).property,
    fun w hw ↦ hB.apply_galerkinSolution_eq W ℓ hw⟩, ?_⟩
  rintro v ⟨hvW, hv⟩
  exact congrArg Subtype.val (hB.eq_galerkinSolution W (u_W := ⟨v, hvW⟩) hv)

/-- The continuous linear Galerkin projection operator `P_W : V →L[ℝ] V` onto a complete subspace
`W` of `V`, sending `u : V` to the unique element `P_W u ∈ W` satisfying `B (P_W u) w = B u w` for
all `w ∈ W`. -/
def galerkinProjector (hB : IsCoercive B) (W : Submodule ℝ V) [CompleteSpace W] :
    V →L[ℝ] V :=
  W.subtypeL.comp ((hB.galerkinSolution W).comp B)

/-- Definitional unfolding of `IsCoercive.galerkinProjector` in terms of
`IsCoercive.galerkinSolution`. -/
theorem galerkinProjector_def (hB : IsCoercive B) (W : Submodule ℝ V) [CompleteSpace W] (u : V) :
    hB.galerkinProjector W u = hB.galerkinSolution W (B u) := by
  rfl

/-- Every Galerkin projection lies in the trial/test subspace `W`. -/
@[simp]
theorem galerkinProjector_mem (hB : IsCoercive B) (W : Submodule ℝ V) [CompleteSpace W] (u : V) :
    hB.galerkinProjector W u ∈ W :=
  (hB.galerkinSolution W (B u)).property

/-- Defining variational identity `B (P_W u) w = B u w` for all `w ∈ W`. -/
@[simp, grind =]
theorem apply_galerkinProjector_eq (hB : IsCoercive B) (W : Submodule ℝ V) [CompleteSpace W]
    (u : V) {w : V} (hw : w ∈ W) :
    B (hB.galerkinProjector W u) w = B u w := by
  rw [galerkinProjector_def]
  exact hB.apply_galerkinSolution_eq W (B u) hw

/-- Uniqueness characterization of `IsCoercive.galerkinProjector`: any `p ∈ W` satisfying
`B p w = B u w` for all `w ∈ W` equals `hB.galerkinProjector W u`. -/
theorem eq_galerkinProjector (hB : IsCoercive B) (W : Submodule ℝ V) [CompleteSpace W]
    {u p : V} (hpW : p ∈ W) (hp : ∀ w ∈ W, B p w = B u w) :
    p = hB.galerkinProjector W u := by
  rw [galerkinProjector_def]
  exact congrArg Subtype.val (hB.eq_galerkinSolution W (u_W := ⟨p, hpW⟩) hp)

/-- **Galerkin orthogonality** for `IsCoercive.galerkinProjector`: the projection error
`u - P_W u` is left `B`-orthogonal to every test vector `w ∈ W`. -/
theorem apply_sub_galerkinProjector_eq_zero (hB : IsCoercive B) (W : Submodule ℝ V)
    [CompleteSpace W] (u : V) {w : V} (hw : w ∈ W) :
    B (u - hB.galerkinProjector W u) w = 0 := by
  rw [map_sub, sub_apply, hB.apply_galerkinProjector_eq W u hw, sub_self]

/-- On a complete ambient Hilbert space `V`, the discrete Galerkin solution `u_W` for `ℓ` coincides
with the Galerkin projection `P_W u` of the exact Lax–Milgram solution
`u = hB.solutionOfFunctional ℓ`. -/
theorem coe_galerkinSolution_eq_galerkinProjector [CompleteSpace V] (hB : IsCoercive B)
    (W : Submodule ℝ V) [CompleteSpace W] (ℓ : StrongDual ℝ V) :
    (hB.galerkinSolution W ℓ : V) = hB.galerkinProjector W (hB.solutionOfFunctional ℓ) := by
  refine hB.eq_galerkinProjector W (hB.galerkinSolution W ℓ).property fun w hw ↦ ?_
  rw [hB.apply_galerkinSolution_eq W ℓ hw, hB.apply_solutionOfFunctional_eq]

/-- **Galerkin orthogonality** between the exact Lax–Milgram solution and the discrete Galerkin
solution on `W`. -/
theorem apply_solutionOfFunctional_sub_galerkinSolution_eq_zero [CompleteSpace V]
    (hB : IsCoercive B) (W : Submodule ℝ V) [CompleteSpace W] (ℓ : StrongDual ℝ V)
    {w : V} (hw : w ∈ W) :
    B (hB.solutionOfFunctional ℓ - hB.galerkinSolution W ℓ) w = 0 := by
  rw [hB.coe_galerkinSolution_eq_galerkinProjector W ℓ]
  exact hB.apply_sub_galerkinProjector_eq_zero W (hB.solutionOfFunctional ℓ) hw

/-- The Galerkin projector fixes every element of `W`. -/
@[simp]
theorem galerkinProjector_of_mem (hB : IsCoercive B) (W : Submodule ℝ V) [CompleteSpace W]
    {w : V} (hw : w ∈ W) :
    hB.galerkinProjector W w = w :=
  (hB.eq_galerkinProjector W hw fun _ _ ↦ rfl).symm

/-- Fixed-point characterization of `IsCoercive.galerkinProjector`: `P_W v = v` if and only if
`v ∈ W`. -/
theorem galerkinProjector_eq_self_iff (hB : IsCoercive B) (W : Submodule ℝ V) [CompleteSpace W]
    (v : V) :
    hB.galerkinProjector W v = v ↔ v ∈ W :=
  ⟨fun hv ↦ hv ▸ hB.galerkinProjector_mem W v, hB.galerkinProjector_of_mem W⟩

/-- Idempotence `P_W (P_W v) = P_W v` of the Galerkin projector. -/
@[simp high]
theorem galerkinProjector_idem (hB : IsCoercive B) (W : Submodule ℝ V) [CompleteSpace W] (v : V) :
    hB.galerkinProjector W (hB.galerkinProjector W v) = hB.galerkinProjector W v :=
  hB.galerkinProjector_of_mem W (hB.galerkinProjector_mem W v)

/-- Pointwise stability bound `‖P_W v‖ ≤ (‖B‖ / α) * ‖v‖` for the Galerkin projector of a form with
coercivity constant `α > 0`. -/
theorem norm_galerkinProjector_apply_le (hB : IsCoercive B) (W : Submodule ℝ V) [CompleteSpace W]
    {α : ℝ} (hα : 0 < α) (hcoer : ∀ v : V, α * ‖v‖ ^ 2 ≤ B v v) (v : V) :
    ‖hB.galerkinProjector W v‖ ≤ (‖B‖ / α) * ‖v‖ := by
  set p := hB.galerkinProjector W v
  rcases eq_or_lt_of_le (norm_nonneg p) with hp | hp
  · rw [← hp]
    positivity
  · have h1 : α * ‖p‖ ^ 2 ≤ B p p := hcoer p
    have h2 : B p p = B v p := hB.apply_galerkinProjector_eq W v (hB.galerkinProjector_mem W v)
    have h3 : B v p ≤ ‖B‖ * ‖v‖ * ‖p‖ :=
      (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using B.le_opNorm₂ v p)
    have h4 : α * ‖p‖ * ‖p‖ ≤ ‖B‖ * ‖v‖ * ‖p‖ := by
      calc
        α * ‖p‖ * ‖p‖ = α * ‖p‖ ^ 2 := by ring
        _ ≤ B p p := h1
        _ = B v p := h2
        _ ≤ ‖B‖ * ‖v‖ * ‖p‖ := h3
    have h5 : α * ‖p‖ ≤ ‖B‖ * ‖v‖ := le_of_mul_le_mul_right h4 hp
    rw [div_mul_eq_mul_div, le_div_iff₀ hα]
    linarith

/-- Operator-norm bound `‖P_W‖ ≤ ‖B‖ / α` for the Galerkin projector. -/
theorem norm_galerkinProjector_le (hB : IsCoercive B) (W : Submodule ℝ V) [CompleteSpace W]
    {α : ℝ} (hα : 0 < α) (hcoer : ∀ v : V, α * ‖v‖ ^ 2 ≤ B v v) :
    ‖hB.galerkinProjector W‖ ≤ ‖B‖ / α :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    (hB.norm_galerkinProjector_apply_le W hα hcoer)

/-! ### Symmetric Ritz Variational Principle and `B`-Pythagoras Identity -/

/-- **Quadratic Dirichlet energy increment identity**: when `B` is symmetric, for every `w ∈ W` the
Dirichlet energy increment above the discrete Galerkin solution `u_W` equals
`(1 / 2) * B (w - u_W) (w - u_W)`. -/
theorem dirichletEnergy_sub_galerkinSolution (hB : IsCoercive B) (W : Submodule ℝ V)
    [CompleteSpace W] (hSymm : ∀ x y : V, B x y = B y x) (ℓ : StrongDual ℝ V)
    {w : V} (hw : w ∈ W) :
    B.dirichletEnergy ℓ w - B.dirichletEnergy ℓ (hB.galerkinSolution W ℓ) =
      (1 / 2 : ℝ) * B (w - hB.galerkinSolution W ℓ) (w - hB.galerkinSolution W ℓ) := by
  let u_W : V := (hB.galerkinSolution W ℓ : V)
  let z : V := w - u_W
  have hzW : z ∈ W := W.sub_mem hw (hB.galerkinSolution W ℓ).property
  have hw_eq : w = u_W + z := (add_sub_cancel u_W w).symm
  have hvar : B u_W z = ℓ z := hB.apply_galerkinSolution_eq W ℓ hzW
  have hsym : B z u_W = B u_W z := hSymm z u_W
  change B.dirichletEnergy ℓ w - B.dirichletEnergy ℓ u_W = (1 / 2 : ℝ) * B z z
  rw [ContinuousLinearMap.dirichletEnergy_def, ContinuousLinearMap.dirichletEnergy_def, hw_eq]
  simp only [map_add, add_apply]
  linarith

/-- **Quantitative Ritz coercivity lower bound**: for a symmetric coercive form with constant
`α > 0`, `(α / 2) * ‖w - u_W‖ ^ 2 ≤ J(w) - J(u_W)` for all `w ∈ W`. -/
theorem half_mul_norm_sq_le_dirichletEnergy_sub_galerkinSolution (hB : IsCoercive B)
    (W : Submodule ℝ V) [CompleteSpace W] (hSymm : ∀ x y : V, B x y = B y x)
    {α : ℝ} (hcoer : ∀ v : V, α * ‖v‖ ^ 2 ≤ B v v) (ℓ : StrongDual ℝ V)
    {w : V} (hw : w ∈ W) :
    (α / 2) * ‖w - (hB.galerkinSolution W ℓ : V)‖ ^ 2 ≤
      B.dirichletEnergy ℓ w - B.dirichletEnergy ℓ (hB.galerkinSolution W ℓ) := by
  rw [hB.dirichletEnergy_sub_galerkinSolution W hSymm ℓ hw]
  linarith [hcoer (w - hB.galerkinSolution W ℓ)]

/-- **Ritz variational minimization**: when `B` is symmetric and coercive, the discrete Galerkin
solution `u_W` minimizes `B.dirichletEnergy ℓ` over `W`. -/
theorem dirichletEnergy_galerkinSolution_le (hB : IsCoercive B) (W : Submodule ℝ V)
    [CompleteSpace W] (hSymm : ∀ x y : V, B x y = B y x) (ℓ : StrongDual ℝ V)
    {w : V} (hw : w ∈ W) :
    B.dirichletEnergy ℓ (hB.galerkinSolution W ℓ) ≤ B.dirichletEnergy ℓ w := by
  have hinc := hB.dirichletEnergy_sub_galerkinSolution W hSymm ℓ hw
  have hnonneg : 0 ≤ B (w - hB.galerkinSolution W ℓ) (w - hB.galerkinSolution W ℓ) :=
    hB.apply_self_nonneg _
  linarith

/-- **Strict uniqueness in the Ritz variational principle**: for `w ∈ W`, equality
`J(w) = J(u_W)` holds if and only if `w = u_W`. -/
theorem dirichletEnergy_eq_galerkinSolution_iff (hB : IsCoercive B) (W : Submodule ℝ V)
    [CompleteSpace W] (hSymm : ∀ x y : V, B x y = B y x) (ℓ : StrongDual ℝ V)
    {w : V} (hw : w ∈ W) :
    B.dirichletEnergy ℓ w = B.dirichletEnergy ℓ (hB.galerkinSolution W ℓ) ↔
      w = hB.galerkinSolution W ℓ := by
  constructor
  · intro heq
    have hinc := hB.dirichletEnergy_sub_galerkinSolution W hSymm ℓ hw
    have hBzero : B (w - hB.galerkinSolution W ℓ) (w - hB.galerkinSolution W ℓ) = 0 := by linarith
    by_contra hne
    have hpos : 0 < B (w - hB.galerkinSolution W ℓ) (w - hB.galerkinSolution W ℓ) :=
      hB.apply_self_pos (sub_ne_zero.mpr hne)
    linarith
  · rintro rfl
    rfl

/-- **`B`-Pythagorean identity** for a symmetric coercive bilinear form: for every `u : V` and
`w ∈ W`, `B (u - w) (u - w) = B (u - P_W u) (u - P_W u) + B (P_W u - w) (P_W u - w)`. -/
theorem apply_sub_self_eq_add_of_symm (hB : IsCoercive B) (W : Submodule ℝ V) [CompleteSpace W]
    (hSymm : ∀ x y : V, B x y = B y x) (u : V) {w : V} (hw : w ∈ W) :
    B (u - w) (u - w) =
      B (u - hB.galerkinProjector W u) (u - hB.galerkinProjector W u) +
        B (hB.galerkinProjector W u - w) (hB.galerkinProjector W u - w) := by
  set e : V := u - hB.galerkinProjector W u
  set z : V := hB.galerkinProjector W u - w
  have hzW : z ∈ W := W.sub_mem (hB.galerkinProjector_mem W u) hw
  have hdecomp : u - w = e + z := by simp [e, z]
  have horth1 : B e z = 0 := hB.apply_sub_galerkinProjector_eq_zero W u hzW
  have horth2 : B z e = 0 := by rw [hSymm z e, horth1]
  rw [hdecomp]
  simp only [map_add, add_apply, horth1, horth2]
  ring

/-- **Energy-norm best approximation**: for a symmetric coercive bilinear form `B`, the Galerkin
projection `P_W u` minimizes `w ↦ B (u - w) (u - w)` over all `w ∈ W`. -/
theorem apply_sub_galerkinProjector_self_le (hB : IsCoercive B) (W : Submodule ℝ V)
    [CompleteSpace W] (hSymm : ∀ x y : V, B x y = B y x) (u : V) {w : V} (hw : w ∈ W) :
    B (u - hB.galerkinProjector W u) (u - hB.galerkinProjector W u) ≤ B (u - w) (u - w) := by
  rw [hB.apply_sub_self_eq_add_of_symm W hSymm u hw]
  linarith [hB.apply_self_nonneg (hB.galerkinProjector W u - w)]

/-! ### Céa's Quasi-Optimality Lemma and Symmetric Square-Root Improvement -/

private lemma abs_apply_le_opNorm_mul (x y : V) : |B x y| ≤ ‖B‖ * ‖x‖ * ‖y‖ := by
  simpa only [Real.norm_eq_abs] using B.le_opNorm₂ x y

private lemma le_mul_infDist_of_forall_mem {d C : ℝ} (hC : 0 ≤ C) (x : V) (W : Submodule ℝ V)
    (h : ∀ w ∈ W, d ≤ C * ‖x - w‖) :
    d ≤ C * Metric.infDist x (W : Set V) := by
  rcases eq_or_lt_of_le hC with rfl | hCpos
  · simpa using h 0 W.zero_mem
  · rw [← div_le_iff₀' hCpos, Metric.le_infDist ⟨0, W.zero_mem⟩]
    intro w hw
    rw [div_le_iff₀' hCpos, dist_eq_norm]
    exact h w hw

/-- **Céa's quasi-optimality lemma** (pointwise form with explicit continuity constant `M`): if `B`
has coercivity constant `α > 0` and continuity bound `|B x y| ≤ M * ‖x‖ * ‖y‖` with `M ≥ 0`, then
`‖u - P_W u‖ ≤ (M / α) * ‖u - w‖` for every `u : V` and `w ∈ W`. -/
theorem norm_sub_galerkinProjector_le_of_bound (hB : IsCoercive B) (W : Submodule ℝ V)
    [CompleteSpace W] {α M : ℝ} (hα : 0 < α) (hcoer : ∀ v : V, α * ‖v‖ ^ 2 ≤ B v v)
    (hM : 0 ≤ M) (hbdd : ∀ x y : V, |B x y| ≤ M * ‖x‖ * ‖y‖) (u : V) {w : V} (hw : w ∈ W) :
    ‖u - hB.galerkinProjector W u‖ ≤ (M / α) * ‖u - w‖ := by
  set e : V := u - hB.galerkinProjector W u
  rcases eq_or_lt_of_le (norm_nonneg e) with he | he
  · rw [← he]
    exact mul_nonneg (div_nonneg hM hα.le) (norm_nonneg _)
  · have hpw : hB.galerkinProjector W u - w ∈ W := W.sub_mem (hB.galerkinProjector_mem W u) hw
    have horth : B e (hB.galerkinProjector W u - w) = 0 :=
      hB.apply_sub_galerkinProjector_eq_zero W u hpw
    have heq : B e e = B e (u - w) := by
      have hsub : e = (u - w) - (hB.galerkinProjector W u - w) := by simp [e]
      nth_rw 2 [hsub]
      rw [map_sub, horth, sub_zero]
    have h1 : α * ‖e‖ * ‖e‖ ≤ M * ‖u - w‖ * ‖e‖ := by
      calc
        α * ‖e‖ * ‖e‖ = α * ‖e‖ ^ 2 := by ring
        _ ≤ B e e := hcoer e
        _ = B e (u - w) := heq
        _ ≤ |B e (u - w)| := le_abs_self _
        _ ≤ M * ‖e‖ * ‖u - w‖ := hbdd e (u - w)
        _ = M * ‖u - w‖ * ‖e‖ := by ring
    have h2 : α * ‖e‖ ≤ M * ‖u - w‖ := le_of_mul_le_mul_right h1 he
    rw [div_mul_eq_mul_div, le_div_iff₀ hα]
    linarith

/-- **Céa's quasi-optimality lemma** (distance form with explicit continuity constant `M`):
`‖u - P_W u‖ ≤ (M / α) * Metric.infDist u W`. -/
theorem norm_sub_galerkinProjector_le_mul_infDist_of_bound (hB : IsCoercive B) (W : Submodule ℝ V)
    [CompleteSpace W] {α M : ℝ} (hα : 0 < α) (hcoer : ∀ v : V, α * ‖v‖ ^ 2 ≤ B v v)
    (hM : 0 ≤ M) (hbdd : ∀ x y : V, |B x y| ≤ M * ‖x‖ * ‖y‖) (u : V) :
    ‖u - hB.galerkinProjector W u‖ ≤ (M / α) * Metric.infDist u (W : Set V) :=
  le_mul_infDist_of_forall_mem (div_nonneg hM hα.le) u W fun _ hw ↦
    hB.norm_sub_galerkinProjector_le_of_bound W hα hcoer hM hbdd u hw

/-- **Céa's quasi-optimality lemma** in terms of the operator norm `‖B‖`: for every `u : V` and
`w ∈ W`, `‖u - P_W u‖ ≤ (‖B‖ / α) * ‖u - w‖`. -/
theorem norm_sub_galerkinProjector_le (hB : IsCoercive B) (W : Submodule ℝ V) [CompleteSpace W]
    {α : ℝ} (hα : 0 < α) (hcoer : ∀ v : V, α * ‖v‖ ^ 2 ≤ B v v) (u : V) {w : V} (hw : w ∈ W) :
    ‖u - hB.galerkinProjector W u‖ ≤ (‖B‖ / α) * ‖u - w‖ :=
  hB.norm_sub_galerkinProjector_le_of_bound W hα hcoer (norm_nonneg B)
    abs_apply_le_opNorm_mul u hw

/-- **Céa's quasi-optimality lemma** (distance form with `‖B‖`):
`‖u - P_W u‖ ≤ (‖B‖ / α) * Metric.infDist u W`. -/
theorem norm_sub_galerkinProjector_le_mul_infDist (hB : IsCoercive B) (W : Submodule ℝ V)
    [CompleteSpace W] {α : ℝ} (hα : 0 < α) (hcoer : ∀ v : V, α * ‖v‖ ^ 2 ≤ B v v) (u : V) :
    ‖u - hB.galerkinProjector W u‖ ≤ (‖B‖ / α) * Metric.infDist u (W : Set V) :=
  hB.norm_sub_galerkinProjector_le_mul_infDist_of_bound W hα hcoer (norm_nonneg B)
    abs_apply_le_opNorm_mul u

/-- **Symmetric Céa lemma** (pointwise form with explicit continuity constant `M`): when `B` is
symmetric, the quasi-optimality constant improves from `M / α` to `√(M / α)`. -/
theorem norm_sub_galerkinProjector_le_sqrt_of_bound (hB : IsCoercive B) (W : Submodule ℝ V)
    [CompleteSpace W] (hSymm : ∀ x y : V, B x y = B y x) {α M : ℝ} (hα : 0 < α)
    (hcoer : ∀ v : V, α * ‖v‖ ^ 2 ≤ B v v) (hM : 0 ≤ M)
    (hbdd : ∀ x y : V, |B x y| ≤ M * ‖x‖ * ‖y‖) (u : V) {w : V} (hw : w ∈ W) :
    ‖u - hB.galerkinProjector W u‖ ≤ Real.sqrt (M / α) * ‖u - w‖ := by
  set e : V := u - hB.galerkinProjector W u
  have hchain : α * ‖e‖ ^ 2 ≤ M * ‖u - w‖ ^ 2 := by
    calc
      α * ‖e‖ ^ 2 ≤ B e e := hcoer e
      _ ≤ B (u - w) (u - w) := hB.apply_sub_galerkinProjector_self_le W hSymm u hw
      _ ≤ |B (u - w) (u - w)| := le_abs_self _
      _ ≤ M * ‖u - w‖ * ‖u - w‖ := hbdd (u - w) (u - w)
      _ = M * ‖u - w‖ ^ 2 := by ring
  have hdiv : ‖e‖ ^ 2 ≤ (M / α) * ‖u - w‖ ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hα]
    linarith
  have hrhs : 0 ≤ Real.sqrt (M / α) * ‖u - w‖ :=
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  rw [← sq_le_sq₀ (norm_nonneg e) hrhs, mul_pow, Real.sq_sqrt (div_nonneg hM hα.le)]
  exact hdiv

/-- **Symmetric Céa lemma** (distance form with explicit continuity constant `M`):
`‖u - P_W u‖ ≤ √(M / α) * Metric.infDist u W`. -/
theorem norm_sub_galerkinProjector_le_sqrt_mul_infDist_of_bound (hB : IsCoercive B)
    (W : Submodule ℝ V) [CompleteSpace W] (hSymm : ∀ x y : V, B x y = B y x) {α M : ℝ}
    (hα : 0 < α) (hcoer : ∀ v : V, α * ‖v‖ ^ 2 ≤ B v v) (hM : 0 ≤ M)
    (hbdd : ∀ x y : V, |B x y| ≤ M * ‖x‖ * ‖y‖) (u : V) :
    ‖u - hB.galerkinProjector W u‖ ≤ Real.sqrt (M / α) * Metric.infDist u (W : Set V) :=
  le_mul_infDist_of_forall_mem (Real.sqrt_nonneg _) u W fun _ hw ↦
    hB.norm_sub_galerkinProjector_le_sqrt_of_bound W hSymm hα hcoer hM hbdd u hw

/-- **Symmetric Céa lemma** in terms of `‖B‖`: `‖u - P_W u‖ ≤ √(‖B‖ / α) * ‖u - w‖` for all
`w ∈ W`. -/
theorem norm_sub_galerkinProjector_le_sqrt (hB : IsCoercive B) (W : Submodule ℝ V)
    [CompleteSpace W] (hSymm : ∀ x y : V, B x y = B y x) {α : ℝ} (hα : 0 < α)
    (hcoer : ∀ v : V, α * ‖v‖ ^ 2 ≤ B v v) (u : V) {w : V} (hw : w ∈ W) :
    ‖u - hB.galerkinProjector W u‖ ≤ Real.sqrt (‖B‖ / α) * ‖u - w‖ :=
  hB.norm_sub_galerkinProjector_le_sqrt_of_bound W hSymm hα hcoer (norm_nonneg B)
    abs_apply_le_opNorm_mul u hw

/-- **Symmetric Céa lemma** (distance form with `‖B‖`):
`‖u - P_W u‖ ≤ √(‖B‖ / α) * Metric.infDist u W`. -/
theorem norm_sub_galerkinProjector_le_sqrt_mul_infDist (hB : IsCoercive B) (W : Submodule ℝ V)
    [CompleteSpace W] (hSymm : ∀ x y : V, B x y = B y x) {α : ℝ} (hα : 0 < α)
    (hcoer : ∀ v : V, α * ‖v‖ ^ 2 ≤ B v v) (u : V) :
    ‖u - hB.galerkinProjector W u‖ ≤ Real.sqrt (‖B‖ / α) * Metric.infDist u (W : Set V) :=
  hB.norm_sub_galerkinProjector_le_sqrt_mul_infDist_of_bound W hSymm hα hcoer (norm_nonneg B)
    abs_apply_le_opNorm_mul u

end Galerkin

/-! ### Aubin–Nitsche Pivot-Space Duality Estimate -/

section AubinNitsche

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
  {B : V →L[ℝ] V →L[ℝ] ℝ}

/-- The **adjoint dual solution operator** `H →L[ℝ] V` associated with a coercive bilinear form `B`
on `V` and a continuous pivot-space embedding `ι : V →L[ℝ] H`: for each `g : H`,
`hB.adjointDualSolution ι g` is the unique `ψ_g : V` solving `B v ψ_g = ⟪g, ι v⟫_ℝ` for all
`v : V`. -/
def adjointDualSolution (hB : IsCoercive B) (ι : V →L[ℝ] H) : H →L[ℝ] V :=
  hB.flip.solutionOfFunctional.comp ι.gelfandDual

/-- Definitional unfolding of `IsCoercive.adjointDualSolution` via `IsCoercive.flip` and
`ContinuousLinearMap.gelfandDual`. -/
theorem adjointDualSolution_def (hB : IsCoercive B) (ι : V →L[ℝ] H) (g : H) :
    hB.adjointDualSolution ι g = hB.flip.solutionOfFunctional (ι.gelfandDual g) := by
  rfl

/-- Variational identity `B v (ψ_g) = ⟪g, ι v⟫_ℝ` characterizing `IsCoercive.adjointDualSolution`.
-/
@[simp, grind =]
theorem apply_adjointDualSolution_eq (hB : IsCoercive B) (ι : V →L[ℝ] H) (g : H) (v : V) :
    B v (hB.adjointDualSolution ι g) = ⟪g, ι v⟫_ℝ := by
  rw [adjointDualSolution_def]
  have h := hB.flip.apply_solutionOfFunctional_eq (ι.gelfandDual g) v
  simpa only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.gelfandDual_apply] using h

/-- Uniqueness of the adjoint dual solution `ψ_g : V` solving `B v ψ_g = ⟪g, ι v⟫_ℝ` for all
`v : V`. -/
theorem eq_adjointDualSolution (hB : IsCoercive B) (ι : V →L[ℝ] H) {g : H} {ψ : V}
    (hψ : ∀ v : V, B v ψ = ⟪g, ι v⟫_ℝ) :
    ψ = hB.adjointDualSolution ι g := by
  rw [adjointDualSolution_def]
  refine hB.flip.eq_solutionOfFunctional fun v ↦ ?_
  simpa only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.gelfandDual_apply] using hψ v

/-- **Aubin–Nitsche duality pairing bound** (with explicit continuity constant `M`): for every
`u : V`, `g : H`, and `w_star ∈ W`,
`|⟪g, ι (u - P_W u)⟫_ℝ| ≤ M * ‖u - P_W u‖ * ‖ψ_g - w_star‖`. -/
theorem abs_inner_sub_galerkinProjector_le_of_bound (hB : IsCoercive B) (W : Submodule ℝ V)
    [CompleteSpace W] (ι : V →L[ℝ] H) {M : ℝ} (hbdd : ∀ x y : V, |B x y| ≤ M * ‖x‖ * ‖y‖)
    (u : V) (g : H) {w_star : V} (hw : w_star ∈ W) :
    |⟪g, ι (u - hB.galerkinProjector W u)⟫_ℝ| ≤
      M * ‖u - hB.galerkinProjector W u‖ * ‖hB.adjointDualSolution ι g - w_star‖ := by
  let e : V := u - hB.galerkinProjector W u
  have horth : B e w_star = 0 := hB.apply_sub_galerkinProjector_eq_zero W u hw
  have hpair : ⟪g, ι e⟫_ℝ = B e (hB.adjointDualSolution ι g - w_star) := by
    rw [(B e).map_sub, hB.apply_adjointDualSolution_eq ι g e, horth, sub_zero]
  change |⟪g, ι e⟫_ℝ| ≤ M * ‖e‖ * ‖hB.adjointDualSolution ι g - w_star‖
  rw [hpair]
  exact hbdd e (hB.adjointDualSolution ι g - w_star)

/-- **Aubin–Nitsche duality pairing bound** in terms of `‖B‖`:
`|⟪g, ι (u - P_W u)⟫_ℝ| ≤ ‖B‖ * ‖u - P_W u‖ * ‖ψ_g - w_star‖` for all `w_star ∈ W`. -/
theorem abs_inner_sub_galerkinProjector_le (hB : IsCoercive B) (W : Submodule ℝ V)
    [CompleteSpace W] (ι : V →L[ℝ] H) (u : V) (g : H) {w_star : V} (hw : w_star ∈ W) :
    |⟪g, ι (u - hB.galerkinProjector W u)⟫_ℝ| ≤
      ‖B‖ * ‖u - hB.galerkinProjector W u‖ * ‖hB.adjointDualSolution ι g - w_star‖ :=
  hB.abs_inner_sub_galerkinProjector_le_of_bound W ι
    abs_apply_le_opNorm_mul u g hw

/-- **Aubin–Nitsche pivot-space error bound** (with explicit continuity constant `M`): if the
adjoint dual solution satisfies the regularity-approximation estimate
`Metric.infDist (ψ_g) W ≤ σ_W * ‖g‖` for all `g : H`, then
`‖ι (u - P_W u)‖ ≤ M * σ_W * ‖u - P_W u‖`. -/
theorem norm_map_sub_galerkinProjector_le_of_bound (hB : IsCoercive B) (W : Submodule ℝ V)
    [CompleteSpace W] (ι : V →L[ℝ] H) {M σ_W : ℝ} (hM : 0 ≤ M)
    (hbdd : ∀ x y : V, |B x y| ≤ M * ‖x‖ * ‖y‖) (hσ : 0 ≤ σ_W)
    (hadj : ∀ g : H, Metric.infDist (hB.adjointDualSolution ι g) (W : Set V) ≤ σ_W * ‖g‖)
    (u : V) :
    ‖ι (u - hB.galerkinProjector W u)‖ ≤ M * σ_W * ‖u - hB.galerkinProjector W u‖ := by
  let e : V := u - hB.galerkinProjector W u
  let g : H := ι e
  change ‖g‖ ≤ M * σ_W * ‖e‖
  rcases eq_or_lt_of_le (norm_nonneg g) with hg | hg
  · rw [← hg]
    positivity
  · have hpair_inf : |⟪g, g⟫_ℝ| ≤
        M * ‖e‖ * Metric.infDist (hB.adjointDualSolution ι g) (W : Set V) :=
      le_mul_infDist_of_forall_mem (mul_nonneg hM (norm_nonneg e)) (hB.adjointDualSolution ι g) W
        fun _ hw ↦ hB.abs_inner_sub_galerkinProjector_le_of_bound W ι hbdd u g hw
    have hsq : ‖g‖ * ‖g‖ ≤ M * σ_W * ‖e‖ * ‖g‖ := by
      calc
        ‖g‖ * ‖g‖ = |⟪g, g⟫_ℝ| := by
          rw [real_inner_self_eq_norm_mul_norm, abs_of_nonneg (by positivity)]
        _ ≤ M * ‖e‖ * Metric.infDist (hB.adjointDualSolution ι g) (W : Set V) := hpair_inf
        _ ≤ M * ‖e‖ * (σ_W * ‖g‖) :=
          mul_le_mul_of_nonneg_left (hadj g) (mul_nonneg hM (norm_nonneg e))
        _ = M * σ_W * ‖e‖ * ‖g‖ := by ring
    exact le_of_mul_le_mul_right hsq hg

/-- **Aubin–Nitsche pivot-space error bound** in terms of `‖B‖`:
`‖ι (u - P_W u)‖ ≤ ‖B‖ * σ_W * ‖u - P_W u‖`. -/
theorem norm_map_sub_galerkinProjector_le (hB : IsCoercive B) (W : Submodule ℝ V)
    [CompleteSpace W] (ι : V →L[ℝ] H) {σ_W : ℝ} (hσ : 0 ≤ σ_W)
    (hadj : ∀ g : H, Metric.infDist (hB.adjointDualSolution ι g) (W : Set V) ≤ σ_W * ‖g‖)
    (u : V) :
    ‖ι (u - hB.galerkinProjector W u)‖ ≤ ‖B‖ * σ_W * ‖u - hB.galerkinProjector W u‖ :=
  hB.norm_map_sub_galerkinProjector_le_of_bound W ι (norm_nonneg B)
    abs_apply_le_opNorm_mul hσ hadj u

/-- **Combined Céa and Aubin–Nitsche superlinear pivot-space estimate** (pointwise form with
explicit `M`): `‖ι (u - P_W u)‖ ≤ (M ^ 2 / α) * σ_W * ‖u - w‖` for every `w ∈ W`. -/
theorem norm_map_sub_galerkinProjector_le_of_mem_of_bound (hB : IsCoercive B) (W : Submodule ℝ V)
    [CompleteSpace W] (ι : V →L[ℝ] H) {α M σ_W : ℝ} (hα : 0 < α)
    (hcoer : ∀ v : V, α * ‖v‖ ^ 2 ≤ B v v) (hM : 0 ≤ M)
    (hbdd : ∀ x y : V, |B x y| ≤ M * ‖x‖ * ‖y‖) (hσ : 0 ≤ σ_W)
    (hadj : ∀ g : H, Metric.infDist (hB.adjointDualSolution ι g) (W : Set V) ≤ σ_W * ‖g‖)
    (u : V) {w : V} (hw : w ∈ W) :
    ‖ι (u - hB.galerkinProjector W u)‖ ≤ (M ^ 2 / α) * σ_W * ‖u - w‖ := by
  calc
    ‖ι (u - hB.galerkinProjector W u)‖
      ≤ M * σ_W * ‖u - hB.galerkinProjector W u‖ :=
        hB.norm_map_sub_galerkinProjector_le_of_bound W ι hM hbdd hσ hadj u
    _ ≤ M * σ_W * ((M / α) * ‖u - w‖) :=
        mul_le_mul_of_nonneg_left
          (hB.norm_sub_galerkinProjector_le_of_bound W hα hcoer hM hbdd u hw)
          (mul_nonneg hM hσ)
    _ = (M ^ 2 / α) * σ_W * ‖u - w‖ := by ring

/-- **Combined Céa and Aubin–Nitsche superlinear pivot-space estimate** (distance form with
explicit `M`): `‖ι (u - P_W u)‖ ≤ (M ^ 2 / α) * σ_W * Metric.infDist u W`. -/
theorem norm_map_sub_galerkinProjector_le_mul_infDist_of_bound (hB : IsCoercive B)
    (W : Submodule ℝ V) [CompleteSpace W] (ι : V →L[ℝ] H) {α M σ_W : ℝ} (hα : 0 < α)
    (hcoer : ∀ v : V, α * ‖v‖ ^ 2 ≤ B v v) (hM : 0 ≤ M)
    (hbdd : ∀ x y : V, |B x y| ≤ M * ‖x‖ * ‖y‖) (hσ : 0 ≤ σ_W)
    (hadj : ∀ g : H, Metric.infDist (hB.adjointDualSolution ι g) (W : Set V) ≤ σ_W * ‖g‖)
    (u : V) :
    ‖ι (u - hB.galerkinProjector W u)‖ ≤
      (M ^ 2 / α) * σ_W * Metric.infDist u (W : Set V) := by
  calc
    ‖ι (u - hB.galerkinProjector W u)‖
      ≤ M * σ_W * ‖u - hB.galerkinProjector W u‖ :=
        hB.norm_map_sub_galerkinProjector_le_of_bound W ι hM hbdd hσ hadj u
    _ ≤ M * σ_W * ((M / α) * Metric.infDist u (W : Set V)) :=
        mul_le_mul_of_nonneg_left
          (hB.norm_sub_galerkinProjector_le_mul_infDist_of_bound W hα hcoer hM hbdd u)
          (mul_nonneg hM hσ)
    _ = (M ^ 2 / α) * σ_W * Metric.infDist u (W : Set V) := by ring

/-- **Combined Céa and Aubin–Nitsche estimate** in terms of `‖B‖`: for every `w ∈ W`,
`‖ι (u - P_W u)‖ ≤ (‖B‖ ^ 2 / α) * σ_W * ‖u - w‖`. -/
theorem norm_map_sub_galerkinProjector_le_of_mem (hB : IsCoercive B) (W : Submodule ℝ V)
    [CompleteSpace W] (ι : V →L[ℝ] H) {α σ_W : ℝ} (hα : 0 < α)
    (hcoer : ∀ v : V, α * ‖v‖ ^ 2 ≤ B v v) (hσ : 0 ≤ σ_W)
    (hadj : ∀ g : H, Metric.infDist (hB.adjointDualSolution ι g) (W : Set V) ≤ σ_W * ‖g‖)
    (u : V) {w : V} (hw : w ∈ W) :
    ‖ι (u - hB.galerkinProjector W u)‖ ≤ (‖B‖ ^ 2 / α) * σ_W * ‖u - w‖ :=
  hB.norm_map_sub_galerkinProjector_le_of_mem_of_bound W ι hα hcoer (norm_nonneg B)
    abs_apply_le_opNorm_mul hσ hadj u hw

/-- **Combined Céa and Aubin–Nitsche distance estimate** in terms of `‖B‖`:
`‖ι (u - P_W u)‖ ≤ (‖B‖ ^ 2 / α) * σ_W * Metric.infDist u W`. -/
theorem norm_map_sub_galerkinProjector_le_mul_infDist (hB : IsCoercive B) (W : Submodule ℝ V)
    [CompleteSpace W] (ι : V →L[ℝ] H) {α σ_W : ℝ} (hα : 0 < α)
    (hcoer : ∀ v : V, α * ‖v‖ ^ 2 ≤ B v v) (hσ : 0 ≤ σ_W)
    (hadj : ∀ g : H, Metric.infDist (hB.adjointDualSolution ι g) (W : Set V) ≤ σ_W * ‖g‖)
    (u : V) :
    ‖ι (u - hB.galerkinProjector W u)‖ ≤
      (‖B‖ ^ 2 / α) * σ_W * Metric.infDist u (W : Set V) :=
  hB.norm_map_sub_galerkinProjector_le_mul_infDist_of_bound W ι hα hcoer (norm_nonneg B)
    abs_apply_le_opNorm_mul hσ hadj u

/-- **Symmetric Aubin–Nitsche superlinear estimate** (with explicit continuity constant `M`): when
`B` is symmetric, `‖ι (u - P_W u)‖ ≤ M * √(M / α) * σ_W * ‖u - w‖` for every `w ∈ W`. -/
theorem norm_map_sub_galerkinProjector_le_of_symm_of_bound (hB : IsCoercive B) (W : Submodule ℝ V)
    [CompleteSpace W] (ι : V →L[ℝ] H) (hSymm : ∀ x y : V, B x y = B y x) {α M σ_W : ℝ}
    (hα : 0 < α) (hcoer : ∀ v : V, α * ‖v‖ ^ 2 ≤ B v v) (hM : 0 ≤ M)
    (hbdd : ∀ x y : V, |B x y| ≤ M * ‖x‖ * ‖y‖) (hσ : 0 ≤ σ_W)
    (hadj : ∀ g : H, Metric.infDist (hB.adjointDualSolution ι g) (W : Set V) ≤ σ_W * ‖g‖)
    (u : V) {w : V} (hw : w ∈ W) :
    ‖ι (u - hB.galerkinProjector W u)‖ ≤ M * Real.sqrt (M / α) * σ_W * ‖u - w‖ := by
  calc
    ‖ι (u - hB.galerkinProjector W u)‖
      ≤ M * σ_W * ‖u - hB.galerkinProjector W u‖ :=
        hB.norm_map_sub_galerkinProjector_le_of_bound W ι hM hbdd hσ hadj u
    _ ≤ M * σ_W * (Real.sqrt (M / α) * ‖u - w‖) :=
        mul_le_mul_of_nonneg_left
          (hB.norm_sub_galerkinProjector_le_sqrt_of_bound W hSymm hα hcoer hM hbdd u hw)
          (mul_nonneg hM hσ)
    _ = M * Real.sqrt (M / α) * σ_W * ‖u - w‖ := by ring

/-- **Symmetric Aubin–Nitsche superlinear estimate** in terms of `‖B‖`: when `B` is symmetric,
`‖ι (u - P_W u)‖ ≤ ‖B‖ * √(‖B‖ / α) * σ_W * ‖u - w‖` for every `w ∈ W`. -/
theorem norm_map_sub_galerkinProjector_le_of_symm (hB : IsCoercive B) (W : Submodule ℝ V)
    [CompleteSpace W] (ι : V →L[ℝ] H) (hSymm : ∀ x y : V, B x y = B y x) {α σ_W : ℝ}
    (hα : 0 < α) (hcoer : ∀ v : V, α * ‖v‖ ^ 2 ≤ B v v) (hσ : 0 ≤ σ_W)
    (hadj : ∀ g : H, Metric.infDist (hB.adjointDualSolution ι g) (W : Set V) ≤ σ_W * ‖g‖)
    (u : V) {w : V} (hw : w ∈ W) :
    ‖ι (u - hB.galerkinProjector W u)‖ ≤ ‖B‖ * Real.sqrt (‖B‖ / α) * σ_W * ‖u - w‖ :=
  hB.norm_map_sub_galerkinProjector_le_of_symm_of_bound W ι hSymm hα hcoer (norm_nonneg B)
    abs_apply_le_opNorm_mul hσ hadj u hw

end AubinNitsche

end IsCoercive

/-! ### Planar Skew-Advection Sharpness Witness and Non-Coercive Witness -/

namespace ContinuousLinearMap

section PlanarSkewAdvection

/-- The non-symmetric coercive planar advection-diffusion bilinear form on
`EuclideanSpace ℝ (Fin 2)` given by
`a_γ(x, y) = x 0 * y 0 + γ * (x 1 * y 0 - x 0 * y 1) + x 1 * y 1`. -/
def planarSkewAdvectionBilin (γ : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) 0).smulRight (EuclideanSpace.proj (𝕜 := ℝ) 0) +
    γ • ((EuclideanSpace.proj (𝕜 := ℝ) 1).smulRight (EuclideanSpace.proj (𝕜 := ℝ) 0) -
      (EuclideanSpace.proj (𝕜 := ℝ) 0).smulRight (EuclideanSpace.proj (𝕜 := ℝ) 1)) +
    (EuclideanSpace.proj (𝕜 := ℝ) 1).smulRight (EuclideanSpace.proj (𝕜 := ℝ) 1)

/-- Definitional unfolding of `ContinuousLinearMap.planarSkewAdvectionBilin`. -/
theorem planarSkewAdvectionBilin_def (γ : ℝ) :
    planarSkewAdvectionBilin γ =
      (EuclideanSpace.proj (𝕜 := ℝ) 0).smulRight (EuclideanSpace.proj (𝕜 := ℝ) 0) +
        γ • ((EuclideanSpace.proj (𝕜 := ℝ) 1).smulRight (EuclideanSpace.proj (𝕜 := ℝ) 0) -
          (EuclideanSpace.proj (𝕜 := ℝ) 0).smulRight (EuclideanSpace.proj (𝕜 := ℝ) 1)) +
        (EuclideanSpace.proj (𝕜 := ℝ) 1).smulRight (EuclideanSpace.proj (𝕜 := ℝ) 1) := by
  rfl

/-- Coordinate formula for `ContinuousLinearMap.planarSkewAdvectionBilin`. -/
@[simp, grind =]
theorem planarSkewAdvectionBilin_apply (γ : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    planarSkewAdvectionBilin γ x y =
      x 0 * y 0 + γ * (x 1 * y 0 - x 0 * y 1) + x 1 * y 1 := by
  simp only [planarSkewAdvectionBilin_def, add_apply, smul_apply, sub_apply, smulRight_apply,
    EuclideanSpace.coe_proj, smul_eq_mul]

/-- On the diagonal, the skew-advection terms cancel so `planarSkewAdvectionBilin γ x x = ‖x‖ ^ 2`.
-/
@[grind =]
theorem planarSkewAdvectionBilin_apply_self (γ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    planarSkewAdvectionBilin γ x x = ‖x‖ ^ 2 := by
  rw [planarSkewAdvectionBilin_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  ring

/-- `planarSkewAdvectionBilin γ` is coercive with unit coercivity constant `α = 1`. -/
theorem isCoercive_planarSkewAdvectionBilin (γ : ℝ) :
    IsCoercive (planarSkewAdvectionBilin γ) := by
  refine ⟨1, one_pos, fun x ↦ ?_⟩
  rw [planarSkewAdvectionBilin_apply_self]
  linarith [sq_nonneg ‖x‖]

/-- The operator norm of `planarSkewAdvectionBilin γ` on `EuclideanSpace ℝ (Fin 2)` equals
`√(1 + γ ^ 2)`. -/
@[simp, grind =]
theorem norm_planarSkewAdvectionBilin (γ : ℝ) :
    ‖planarSkewAdvectionBilin γ‖ = Real.sqrt (1 + γ ^ 2) := by
  refine le_antisymm ?_ ?_
  · refine opNorm_le_bound₂ _ (Real.sqrt_nonneg _) fun x y ↦ ?_
    rw [Real.norm_eq_abs, planarSkewAdvectionBilin_apply]
    have hx : x 0 ^ 2 + x 1 ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have hy : y 0 ^ 2 + y 1 ^ 2 = ‖y‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have hsq : (x 0 * y 0 + γ * (x 1 * y 0 - x 0 * y 1) + x 1 * y 1) ^ 2 ≤
        (1 + γ ^ 2) * ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
      rw [← hx, ← hy]
      have hdiff : (1 + γ ^ 2) * (x 0 ^ 2 + x 1 ^ 2) * (y 0 ^ 2 + y 1 ^ 2) -
          (x 0 * y 0 + γ * (x 1 * y 0 - x 0 * y 1) + x 1 * y 1) ^ 2 =
          (x 0 * y 1 - x 1 * y 0 + γ * (x 0 * y 0 + x 1 * y 1)) ^ 2 := by ring
      linarith [sq_nonneg (x 0 * y 1 - x 1 * y 0 + γ * (x 0 * y 0 + x 1 * y 1))]
    have hrhs : 0 ≤ Real.sqrt (1 + γ ^ 2) * ‖x‖ * ‖y‖ := by positivity
    rw [← sq_le_sq₀ (abs_nonneg _) hrhs]
    calc
      |x 0 * y 0 + γ * (x 1 * y 0 - x 0 * y 1) + x 1 * y 1| ^ 2
        = (x 0 * y 0 + γ * (x 1 * y 0 - x 0 * y 1) + x 1 * y 1) ^ 2 := sq_abs _
      _ ≤ (1 + γ ^ 2) * ‖x‖ ^ 2 * ‖y‖ ^ 2 := hsq
      _ = (Real.sqrt (1 + γ ^ 2) * ‖x‖ * ‖y‖) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  · let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 1
    let v : EuclideanSpace ℝ (Fin 2) :=
      EuclideanSpace.single (0 : Fin 2) 1 + γ • EuclideanSpace.single (1 : Fin 2) 1
    have he0 : ‖e0‖ = 1 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp [e0]
    have hv_sq : ‖v‖ ^ 2 = 1 + γ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [v]
    have hv_norm : ‖v‖ = Real.sqrt (1 + γ ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg v), hv_sq]
    have hv_pos : 0 < Real.sqrt (1 + γ ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hval : planarSkewAdvectionBilin γ v e0 = 1 + γ ^ 2 := by
      rw [planarSkewAdvectionBilin_apply]
      simp [v, e0]
      ring
    have hbound := (planarSkewAdvectionBilin γ).le_opNorm₂ v e0
    rw [hval, Real.norm_of_nonneg (by positivity), hv_norm, he0, mul_one] at hbound
    have hsq : Real.sqrt (1 + γ ^ 2) * Real.sqrt (1 + γ ^ 2) = 1 + γ ^ 2 :=
      Real.mul_self_sqrt (by positivity)
    exact le_of_mul_le_mul_right (by linarith) hv_pos

/-- Explicit Galerkin projection of `u = (0, 1)` onto `W = ℝ ∙ (1, 0)` under
`planarSkewAdvectionBilin γ`: `P_W (0, 1) = (γ, 0)`. -/
theorem galerkinProjector_planarSkewAdvectionBilin_single_one (γ : ℝ) :
    (isCoercive_planarSkewAdvectionBilin γ).galerkinProjector
      (ℝ ∙ EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) =
      γ • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
  symm
  refine (isCoercive_planarSkewAdvectionBilin γ).eq_galerkinProjector
    (ℝ ∙ EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    (Submodule.mem_span_singleton.mpr ⟨γ, rfl⟩) fun w hw ↦ ?_
  rw [Submodule.mem_span_singleton] at hw
  rcases hw with ⟨c, rfl⟩
  rw [planarSkewAdvectionBilin_apply, planarSkewAdvectionBilin_apply]
  simp

/-- The Galerkin approximation error of `u = (0, 1)` on `W = ℝ ∙ (1, 0)` under
`planarSkewAdvectionBilin γ` equals `√(1 + γ ^ 2) = ‖planarSkewAdvectionBilin γ‖`. -/
theorem norm_sub_galerkinProjector_planarSkewAdvectionBilin_single_one (γ : ℝ) :
    ‖EuclideanSpace.single (1 : Fin 2) (1 : ℝ) -
      (isCoercive_planarSkewAdvectionBilin γ).galerkinProjector
        (ℝ ∙ EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))‖ = Real.sqrt (1 + γ ^ 2) := by
  rw [galerkinProjector_planarSkewAdvectionBilin_single_one]
  set d : EuclideanSpace ℝ (Fin 2) :=
    EuclideanSpace.single (1 : Fin 2) (1 : ℝ) - γ • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have hd_sq : ‖d‖ ^ 2 = 1 + γ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [d]
    ring
  rw [← Real.sqrt_sq (norm_nonneg d), hd_sq]

/-- Best-approximation distance `Metric.infDist (0, 1) (ℝ ∙ (1, 0)) = 1` in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem infDist_single_one_span_single_zero :
    Metric.infDist (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
      ((ℝ ∙ EuclideanSpace.single (0 : Fin 2) (1 : ℝ) :
        Submodule ℝ (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) = 1 := by
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
    ℝ ∙ EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  refine le_antisymm ?_ ?_
  · refine (Metric.infDist_le_dist_of_mem W.zero_mem).trans ?_
    rw [dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp
  · rw [Metric.le_infDist ⟨0, W.zero_mem⟩]
    intro w hw
    rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hw
    rcases hw with ⟨c, rfl⟩
    rw [dist_eq_norm]
    set d : EuclideanSpace ℝ (Fin 2) :=
      EuclideanSpace.single (1 : Fin 2) (1 : ℝ) - c • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    have hsq : 1 ≤ ‖d‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [d, sq_nonneg c]
    nlinarith [norm_nonneg d]

/-- **Sharpness of the asymmetric Céa constant `M / α` versus the symmetric factor `√(M / α)`**:
for every `γ > 0`, `planarSkewAdvectionBilin γ` has coercivity constant `α = 1`, operator norm
`M = √(1 + γ ^ 2)`, best-approximation distance `1`, and Galerkin error `M / α = √(1 + γ ^ 2)`,
which strictly exceeds `√(M / α) * Metric.infDist u W`. -/
theorem sqrt_norm_lt_norm_sub_galerkinProjector_planarSkewAdvectionBilin {γ : ℝ} (hγ : 0 < γ) :
    Real.sqrt ‖planarSkewAdvectionBilin γ‖ *
        Metric.infDist (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
          ((ℝ ∙ EuclideanSpace.single (0 : Fin 2) (1 : ℝ) :
            Submodule ℝ (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) <
      ‖EuclideanSpace.single (1 : Fin 2) (1 : ℝ) -
        (isCoercive_planarSkewAdvectionBilin γ).galerkinProjector
          (ℝ ∙ EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
          (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))‖ := by
  rw [norm_planarSkewAdvectionBilin, infDist_single_one_span_single_zero, mul_one,
    norm_sub_galerkinProjector_planarSkewAdvectionBilin_single_one]
  have hgt1 : 1 < Real.sqrt (1 + γ ^ 2) :=
    Real.lt_sqrt_of_sq_lt (by nlinarith)
  have hpos : 0 < Real.sqrt (1 + γ ^ 2) := zero_lt_one.trans hgt1
  rw [← sq_lt_sq₀ (Real.sqrt_nonneg _) hpos.le, Real.sq_sqrt hpos.le]
  nlinarith

/-- Positive witness on `EuclideanSpace ℝ (Fin 2)` (`[Nontrivial]`) for `IsCoercive`. -/
theorem exists_isCoercive_planar :
    ∃ B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ, IsCoercive B :=
  ⟨planarSkewAdvectionBilin 1, isCoercive_planarSkewAdvectionBilin 1⟩

/-- Negative witness on `EuclideanSpace ℝ (Fin 2)` (`[Nontrivial]`) for `IsCoercive`: a nonzero
purely skew-symmetric continuous bilinear form is not coercive. -/
theorem exists_not_isCoercive_planar :
    ∃ B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ,
      B ≠ 0 ∧ ¬ IsCoercive B := by
  let B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) 1).smulRight (EuclideanSpace.proj (𝕜 := ℝ) 0) -
      (EuclideanSpace.proj (𝕜 := ℝ) 0).smulRight (EuclideanSpace.proj (𝕜 := ℝ) 1)
  refine ⟨B, ?_, ?_⟩
  · intro hzero
    have hval : B (EuclideanSpace.single (1 : Fin 2) 1) (EuclideanSpace.single (0 : Fin 2) 1) = 0 :=
      by simp [hzero]
    have hone : B (EuclideanSpace.single (1 : Fin 2) 1) (EuclideanSpace.single (0 : Fin 2) 1) = 1 :=
      by simp [B]
    linarith
  · intro hB
    have hpos : 0 < B (EuclideanSpace.single (0 : Fin 2) 1) (EuclideanSpace.single (0 : Fin 2) 1) :=
      hB.apply_self_pos (by
        intro h
        have h1 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 = 0 := by simp [h]
        simp at h1)
    have hzero :
        B (EuclideanSpace.single (0 : Fin 2) 1) (EuclideanSpace.single (0 : Fin 2) 1) = 0 := by
      simp [B]
    linarith

end PlanarSkewAdvection

end ContinuousLinearMap

/-! ### Strang's First and Second Variational Crime Lemmas -/

namespace LinearMap

section StrangFirst

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Strang's first lemma** (unit-ball witness form) for quadrature and consistency perturbations
on a conforming subspace `W` of a normed space `V`: for every `w : W`, there exists `z : W` with
`‖(z : V)‖ ≤ 1` bounding `‖u - (u_h : V)‖` by best approximation plus the discrete bilinear and
functional consistency residuals at `z`. -/
theorem exists_norm_le_one_strang_first {W : Submodule ℝ V}
    (a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (ℓ : V →ₗ[ℝ] ℝ)
    (a_h : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (ℓ_h : W →ₗ[ℝ] ℝ)
    {M α_h : ℝ} (hM : 0 ≤ M)
    (hbdd : ∀ (v : V) (z : W), |a v z| ≤ M * ‖v‖ * ‖(z : V)‖)
    (hα : 0 < α_h)
    (hcoer : ∀ z : W, α_h * ‖(z : V)‖ ^ 2 ≤ a_h z z)
    {u : V} (hu : ∀ z : W, a u z = ℓ z)
    {u_h : W} (hu_h : ∀ z : W, a_h u_h z = ℓ_h z)
    (w : W) :
    ∃ z : W, ‖(z : V)‖ ≤ 1 ∧
      ‖u - (u_h : V)‖ ≤
        (1 + M / α_h) * ‖u - (w : V)‖ +
          |a w z - a_h w z| / α_h +
          |ℓ z - ℓ_h z| / α_h := by
  set e_h : W := w - u_h
  by_cases he : e_h = 0
  · refine ⟨0, by simp, ?_⟩
    have hw_eq : (u_h : V) = (w : V) := by
      have hsub : (w : V) - (u_h : V) = 0 := congrArg Subtype.val he
      exact (sub_eq_zero.mp hsub).symm
    rw [hw_eq]
    have hnonneg : 0 ≤ (M / α_h) * ‖u - (w : V)‖ :=
      mul_nonneg (div_nonneg hM hα.le) (norm_nonneg _)
    simp only [Submodule.coe_zero, map_zero, sub_self, abs_zero, zero_div, add_zero]
    linarith
  · have hnorm_pos : 0 < ‖(e_h : V)‖ :=
      norm_pos_iff.mpr (Submodule.coe_eq_zero.not.mpr he)
    let z : W := ‖(e_h : V)‖⁻¹ • e_h
    have hz_norm : ‖(z : V)‖ = 1 := by
      simp only [z, Submodule.coe_smul, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hnorm_pos)]
      exact inv_mul_cancel₀ hnorm_pos.ne'
    refine ⟨z, hz_norm.le, ?_⟩
    have hcoer_e : α_h * ‖(e_h : V)‖ ≤ a_h e_h z := by
      have h1 : α_h * ‖(e_h : V)‖ ^ 2 ≤ a_h e_h e_h := hcoer e_h
      have h2 : a_h e_h z = ‖(e_h : V)‖⁻¹ * a_h e_h e_h := by
        simp only [z, map_smul, smul_eq_mul]
      rw [h2, ← div_eq_inv_mul, le_div_iff₀ hnorm_pos]
      linarith [show α_h * ‖(e_h : V)‖ * ‖(e_h : V)‖ = α_h * ‖(e_h : V)‖ ^ 2 by ring]
    have hid : a_h e_h z = -a (u - w) z + (a_h w z - a w z) + (ℓ z - ℓ_h z) := by
      have h_uh : a_h u_h z = ℓ_h z := hu_h z
      have h_u : a u z = ℓ z := hu z
      have h_eh : a_h e_h z = a_h w z - a_h u_h z := by
        simp only [e_h, map_sub, LinearMap.sub_apply]
      have h_uw : a (u - w) z = a u z - a w z := by
        simp only [map_sub, LinearMap.sub_apply]
      linarith
    have ha_bound : -a (u - w) z ≤ M * ‖u - (w : V)‖ := by
      calc
        -a (u - w) z ≤ |a (u - w) z| := neg_le_abs _
        _ ≤ M * ‖u - (w : V)‖ * ‖(z : V)‖ := hbdd (u - w) z
        _ = M * ‖u - (w : V)‖ := by rw [hz_norm, mul_one]
    have hdiff_a : a_h w z - a w z ≤ |a w z - a_h w z| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    have hdiff_l : ℓ z - ℓ_h z ≤ |ℓ z - ℓ_h z| := le_abs_self _
    have he_bound : α_h * ‖(e_h : V)‖ ≤
        M * ‖u - (w : V)‖ + |a w z - a_h w z| + |ℓ z - ℓ_h z| := by
      linarith
    have he_div : ‖(e_h : V)‖ ≤
        (M / α_h) * ‖u - (w : V)‖ + |a w z - a_h w z| / α_h + |ℓ z - ℓ_h z| / α_h := by
      have hsum :
          (M / α_h) * ‖u - (w : V)‖ + |a w z - a_h w z| / α_h + |ℓ z - ℓ_h z| / α_h =
            (M * ‖u - (w : V)‖ + |a w z - a_h w z| + |ℓ z - ℓ_h z|) / α_h := by ring
      rw [hsum, le_div_iff₀ hα, mul_comm]
      exact he_bound
    have htri : ‖u - (u_h : V)‖ ≤ ‖u - (w : V)‖ + ‖(e_h : V)‖ := by
      have hsplit : u - (u_h : V) = (u - (w : V)) + (e_h : V) := by
        simp [e_h]
      rw [hsplit]
      exact norm_add_le _ _
    linarith

/-- **Strang's first lemma** (consistency-bound form): if `|a w z - a_h w z| ≤ δ_a * ‖z‖` and
`|ℓ z - ℓ_h z| ≤ δ_ℓ * ‖z‖` on `W` with `δ_a, δ_ℓ ≥ 0`, then
`‖u - u_h‖ ≤ (1 + M / α_h) * ‖u - w‖ + (δ_a + δ_ℓ) / α_h`. -/
theorem norm_sub_le_strang_first {W : Submodule ℝ V}
    (a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (ℓ : V →ₗ[ℝ] ℝ)
    (a_h : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (ℓ_h : W →ₗ[ℝ] ℝ)
    {M α_h δ_a δ_ℓ : ℝ} (hM : 0 ≤ M)
    (hbdd : ∀ (v : V) (z : W), |a v z| ≤ M * ‖v‖ * ‖(z : V)‖)
    (hα : 0 < α_h)
    (hcoer : ∀ z : W, α_h * ‖(z : V)‖ ^ 2 ≤ a_h z z)
    {u : V} (hu : ∀ z : W, a u z = ℓ z)
    {u_h : W} (hu_h : ∀ z : W, a_h u_h z = ℓ_h z)
    (w : W) (hδa_nonneg : 0 ≤ δ_a)
    (hδa : ∀ z : W, |a w z - a_h w z| ≤ δ_a * ‖(z : V)‖)
    (hδl_nonneg : 0 ≤ δ_ℓ)
    (hδl : ∀ z : W, |ℓ z - ℓ_h z| ≤ δ_ℓ * ‖(z : V)‖) :
    ‖u - (u_h : V)‖ ≤ (1 + M / α_h) * ‖u - (w : V)‖ + (δ_a + δ_ℓ) / α_h := by
  obtain ⟨z, hz1, hbound⟩ :=
    exists_norm_le_one_strang_first a ℓ a_h ℓ_h hM hbdd hα hcoer hu hu_h w
  have ha : |a w z - a_h w z| ≤ δ_a :=
    (hδa z).trans (by simpa using mul_le_mul_of_nonneg_left hz1 hδa_nonneg)
  have hl : |ℓ z - ℓ_h z| ≤ δ_ℓ :=
    (hδl z).trans (by simpa using mul_le_mul_of_nonneg_left hz1 hδl_nonneg)
  have hdiv : |a w z - a_h w z| / α_h + |ℓ z - ℓ_h z| / α_h ≤ (δ_a + δ_ℓ) / α_h := by
    rw [add_div]
    exact add_le_add (div_le_div_of_nonneg_right ha hα.le) (div_le_div_of_nonneg_right hl hα.le)
  linarith

end StrangFirst

section StrangSecond

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Berger–Scott–Strang second lemma** (unit-ball witness form) for nonconforming finite element
discretizations on a seminormed broken energy space `X`: for every `w : W_h`, there exists `z : W_h`
with `‖(z : X)‖ ≤ 1` bounding `‖u - (u_h : X)‖` by best approximation plus the nonconforming
consistency defect `|a_h u z - ℓ_h z| / α_h`. -/
theorem exists_norm_le_one_strang_second {W_h : Submodule ℝ X}
    (a_h : X →ₗ[ℝ] X →ₗ[ℝ] ℝ) (ℓ_h : W_h →ₗ[ℝ] ℝ)
    {M α_h : ℝ} (hα : 0 < α_h)
    (hcoer : ∀ z : W_h, α_h * ‖(z : X)‖ ^ 2 ≤ a_h z z)
    {u : X} (hM : 0 ≤ M)
    (hbdd : ∀ w z : W_h, |a_h (u - w) z| ≤ M * ‖u - (w : X)‖ * ‖(z : X)‖)
    {u_h : W_h} (hu_h : ∀ z : W_h, a_h u_h z = ℓ_h z)
    (w : W_h) :
    ∃ z : W_h, ‖(z : X)‖ ≤ 1 ∧
      ‖u - (u_h : X)‖ ≤
        (1 + M / α_h) * ‖u - (w : X)‖ +
          |a_h u z - ℓ_h z| / α_h := by
  set e_h : W_h := w - u_h
  rcases eq_or_lt_of_le (norm_nonneg (e_h : X)) with he | hnorm_pos
  · refine ⟨0, by simp, ?_⟩
    have htri : ‖u - (u_h : X)‖ ≤ ‖u - (w : X)‖ + ‖(e_h : X)‖ := by
      have hsplit : u - (u_h : X) = (u - (w : X)) + (e_h : X) := by
        simp [e_h]
      rw [hsplit]
      exact norm_add_le _ _
    have hnonneg : 0 ≤ (M / α_h) * ‖u - (w : X)‖ :=
      mul_nonneg (div_nonneg hM hα.le) (norm_nonneg _)
    simp only [Submodule.coe_zero, map_zero, sub_self, abs_zero, zero_div, add_zero]
    linarith
  · let z : W_h := ‖(e_h : X)‖⁻¹ • e_h
    have hz_norm : ‖(z : X)‖ = 1 := by
      simp only [z, Submodule.coe_smul, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hnorm_pos)]
      exact inv_mul_cancel₀ hnorm_pos.ne'
    refine ⟨z, hz_norm.le, ?_⟩
    have hcoer_e : α_h * ‖(e_h : X)‖ ≤ a_h e_h z := by
      have h1 : α_h * ‖(e_h : X)‖ ^ 2 ≤ a_h e_h e_h := hcoer e_h
      have h2 : a_h e_h z = ‖(e_h : X)‖⁻¹ * a_h e_h e_h := by
        simp only [z, Submodule.coe_smul, map_smul, smul_eq_mul]
      rw [h2, ← div_eq_inv_mul, le_div_iff₀ hnorm_pos]
      linarith [show α_h * ‖(e_h : X)‖ * ‖(e_h : X)‖ = α_h * ‖(e_h : X)‖ ^ 2 by ring]
    have hid : a_h e_h z = -a_h (u - w) z + (a_h u z - ℓ_h z) := by
      have h_uh : a_h u_h z = ℓ_h z := hu_h z
      have h_eh : a_h e_h z = a_h w z - a_h u_h z := by
        simp only [e_h, Submodule.coe_sub, map_sub, LinearMap.sub_apply]
      have h_uw : a_h (u - w) z = a_h u z - a_h w z := by
        simp only [map_sub, LinearMap.sub_apply]
      linarith
    have ha_bound : -a_h (u - w) z ≤ M * ‖u - (w : X)‖ := by
      calc
        -a_h (u - w) z ≤ |a_h (u - w) z| := neg_le_abs _
        _ ≤ M * ‖u - (w : X)‖ * ‖(z : X)‖ := hbdd w z
        _ = M * ‖u - (w : X)‖ := by rw [hz_norm, mul_one]
    have hnc : a_h u z - ℓ_h z ≤ |a_h u z - ℓ_h z| := le_abs_self _
    have he_bound : α_h * ‖(e_h : X)‖ ≤ M * ‖u - (w : X)‖ + |a_h u z - ℓ_h z| := by
      linarith
    have he_div : ‖(e_h : X)‖ ≤ (M / α_h) * ‖u - (w : X)‖ + |a_h u z - ℓ_h z| / α_h := by
      have hsum :
          (M / α_h) * ‖u - (w : X)‖ + |a_h u z - ℓ_h z| / α_h =
            (M * ‖u - (w : X)‖ + |a_h u z - ℓ_h z|) / α_h := by ring
      rw [hsum, le_div_iff₀ hα, mul_comm]
      exact he_bound
    have htri : ‖u - (u_h : X)‖ ≤ ‖u - (w : X)‖ + ‖(e_h : X)‖ := by
      have hsplit : u - (u_h : X) = (u - (w : X)) + (e_h : X) := by
        simp [e_h]
      rw [hsplit]
      exact norm_add_le _ _
    linarith

/-- **Berger–Scott–Strang second lemma** (consistency-bound form): if the nonconforming consistency
defect satisfies `|a_h u z - ℓ_h z| ≤ δ_nc * ‖z‖` on `W_h` with `δ_nc ≥ 0`, then
`‖u - u_h‖ ≤ (1 + M / α_h) * ‖u - w‖ + δ_nc / α_h` for all `w : W_h`. -/
theorem norm_sub_le_strang_second {W_h : Submodule ℝ X}
    (a_h : X →ₗ[ℝ] X →ₗ[ℝ] ℝ) (ℓ_h : W_h →ₗ[ℝ] ℝ)
    {M α_h δ_nc : ℝ} (hα : 0 < α_h)
    (hcoer : ∀ z : W_h, α_h * ‖(z : X)‖ ^ 2 ≤ a_h z z)
    {u : X} (hM : 0 ≤ M)
    (hbdd : ∀ w z : W_h, |a_h (u - w) z| ≤ M * ‖u - (w : X)‖ * ‖(z : X)‖)
    {u_h : W_h} (hu_h : ∀ z : W_h, a_h u_h z = ℓ_h z)
    (hδ_nonneg : 0 ≤ δ_nc)
    (hδ : ∀ z : W_h, |a_h u z - ℓ_h z| ≤ δ_nc * ‖(z : X)‖)
    (w : W_h) :
    ‖u - (u_h : X)‖ ≤ (1 + M / α_h) * ‖u - (w : X)‖ + δ_nc / α_h := by
  obtain ⟨z, hz1, hbound⟩ :=
    exists_norm_le_one_strang_second a_h ℓ_h hα hcoer hM hbdd hu_h w
  have hnc : |a_h u z - ℓ_h z| ≤ δ_nc :=
    (hδ z).trans (by simpa using mul_le_mul_of_nonneg_left hz1 hδ_nonneg)
  have hdiv : |a_h u z - ℓ_h z| / α_h ≤ δ_nc / α_h :=
    div_le_div_of_nonneg_right hnc hα.le
  linarith

end StrangSecond

end LinearMap

end
