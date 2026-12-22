module

public import PaperLib.Geometry.HamiltonianCircle.CartanCohomology
public import PaperLib.Geometry.Manifold.CartanCalculus
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.BoundarylessStokes

import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Topology.Algebra.Module.Alternating.TopDegree

/-!
# Top-Degree Interior-Wedge Identities, Volume-Form Divergence, and Cartan–Stokes Integration

This module develops top-degree Cartan calculus, volume-form divergence, and Cartan–Stokes
integration by parts on smooth real manifolds:

1. **Top-degree interior-wedge identities**: On a manifold of dimension `m + 1`, vanishing of
   `α ∧ ν` in degree `m + 2` gives `(evalVectorField α X) • ν = α ∧ (ι_X ν)` up to degree
   reindexing, together with its specialization to `d f` and `d(ι_X (f • ν)) = L_X (f • ν)`.
2. **Volume-form divergence**: For a nowhere-vanishing top-degree form `ν`, `SmoothForm.div`
   constructs the unique smooth function `div_ν X : C^∞(M, ℝ)` satisfying `L_X ν = (div_ν X) • ν`,
   together with its linearity, Leibniz, scaling, and locality laws.
3. **Cartan–Stokes integration by parts**: `∫ L_X η = 0`, `∫ (div_ν X) ν = 0`, integration by
   parts `∫ (X f * g) ν = -∫ f * (X g + g * div_ν X) ν`, and Cartan's coadjoint identity
   `∫ ⟨α, -[X, Y]⟩ ν = ∫ ⟨L_X α + (div_ν X) • α, Y⟩ ν`.

## References

* Begüm Ateşli, Oğul Esen, Manuel de León, Cristina Sardón, *On Non-autonomous Hamiltonian
  Dynamics, Dual Spaces, and Kinetic Lifts*, arXiv:2308.10336 (2023) (source licensed under CC0
  1.0).
-/

public section

noncomputable section

open Bundle Filter Manifold Set TauCeti VectorField
open scoped ContDiff Manifold Topology

namespace TauCeti.SmoothForm

/-! ### Top-degree interior-wedge identities -/

section TopDegreeWedge

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- Evaluating `d f` on a smooth vector field `X` agrees with the derivation `X f`. -/
@[simp, grind =]
theorem evalVectorField_mextDeriv_ofFunction [IsManifold I ∞ M] (f : C^∞⟮I, M; ℝ⟯)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    evalVectorField (mextDerivₗ I 0 (ofFunction f)) X = vectorFieldDerivation X f :=
  ContMDiffMap.ext fun _ ↦ by
    rw [evalVectorField_apply, degreeOneEquiv_mextDeriv_ofFunction,
      ContMDiffSection.vectorFieldDerivation_apply_apply]

/-- **Top-degree interior-wedge identity.** On a real manifold of dimension `m + 1`,
`(evalVectorField α X) • ν = α ∧ (ι_X ν)` up to degree reindexing. -/
theorem smul_evalVectorField_eq_wedge_interior [IsManifold I 1 M] [FiniteDimensional ℝ E]
    (α : SmoothForm I M ℝ 1) {m : ℕ} (hm : Module.finrank ℝ E = m + 1)
    (ν : SmoothForm I M ℝ (m + 1)) (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    evalVectorField α X • ν = castDegree (Nat.add_comm 1 m) (α.wedge (ν.interior X)) := by
  have hzero : α.wedge ν = 0 :=
    eq_zero_of_finrank_lt (by omega : Module.finrank ℝ E < 1 + (m + 1)) (α.wedge ν)
  have hint := interior_wedge_castDegree (Nat.add_comm 1 (m + 1)) X α ν
  rw [hzero, map_zero, interior_zero] at hint
  simp only [interiorWedgeLeft_succ, interiorWedgeRight_succ] at hint
  have hleft : castDegree (by omega : 0 + (m + 1) = m + 1) ((α.interior X).wedge ν) =
      evalVectorField α X • ν := by
    apply Subtype.ext; funext x; ext v
    have hα_eq : (α.interior X).val = RoughForm.ofFunction I (fun y ↦ (α.interior X).val y 0) :=
      RoughForm.eq_ofFunction (α.interior X).val
    rw [castDegree_apply_eval, coe_wedge, hα_eq, RoughForm.ofFunction_wedge_apply,
      smul_contMDiffMap_apply, smul_eq_mul, evalVectorField_apply, degreeOneEquiv_apply_apply_vec,
      interior_apply]
    have hvec : Matrix.vecCons (X x) (0 : Fin 0 → TangentSpace I x) = ![X x] := by
      ext i; fin_cases i; rfl
    rw [hvec]; congr 2
  have hright : castDegree (by omega : 1 + m = m + 1) (α.wedge (ν.interior X)) =
      castDegree (Nat.add_comm 1 m) (α.wedge (ν.interior X)) := rfl
  have hneg1 : (-1 : ℝ) • castDegree (Nat.add_comm 1 m) (α.wedge (ν.interior X)) =
      -castDegree (Nat.add_comm 1 m) (α.wedge (ν.interior X)) :=
    Subtype.ext <| funext fun x ↦ by ext v; simp
  rw [hleft, hright, pow_one, hneg1] at hint
  exact add_neg_eq_zero.mp hint.symm

/-- Specialization of `smul_evalVectorField_eq_wedge_interior` to exact `1`-forms `d f`. -/
theorem smul_vectorFieldDerivation_eq_wedge_interior [IsManifold I ∞ M] [FiniteDimensional ℝ E]
    {m : ℕ} (ν : SmoothForm I M ℝ (m + 1)) (hm : Module.finrank ℝ E = m + 1)
    (f : C^∞⟮I, M; ℝ⟯) (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    (vectorFieldDerivation X f) • ν =
      castDegree (Nat.add_comm 1 m) ((mextDerivₗ I 0 (ofFunction f)).wedge (ν.interior X)) := by
  rw [← evalVectorField_mextDeriv_ofFunction, smul_evalVectorField_eq_wedge_interior _ hm]

/-- On a manifold of dimension at most `m + 1`, `d (ι_X η) = L_X η`. -/
theorem mextDerivₗ_interior_eq_lieDeriv [IsManifold I ∞ M] [FiniteDimensional ℝ E]
    {m : ℕ} (η : SmoothForm I M ℝ (m + 1)) (hm : Module.finrank ℝ E ≤ m + 1)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    mextDerivₗ I m (η.interior X) = lieDeriv X η :=
  (lieDeriv_eq_mextDeriv_interior_of_isClosed X (isClosed_of_finrank_le hm η)).symm

/-- On a manifold of dimension `m + 1`, `d (ι_X (f • ν)) = L_X (f • ν)`. -/
theorem mextDerivₗ_smul_interior_eq_lieDeriv [IsManifold I ∞ M] [FiniteDimensional ℝ E]
    {m : ℕ} (ν : SmoothForm I M ℝ (m + 1)) (hm : Module.finrank ℝ E = m + 1)
    (f : C^∞⟮I, M; ℝ⟯) (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    mextDerivₗ I m ((f • ν).interior X) = lieDeriv X (f • ν) :=
  mextDerivₗ_interior_eq_lieDeriv (f • ν) hm.le X

end TopDegreeWedge

/-! ### Volume-form divergence -/

section VolumeDivergence

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Nowhere-vanishing smooth forms distinguish smooth scalar multipliers. -/
theorem eq_of_smul_contMDiffMap_eq {k : ℕ} {ν : SmoothForm I M ℝ k} (hν : ∀ x, ν.val x ≠ 0)
    {f g : C^∞⟮I, M; ℝ⟯} (h : f • ν = g • ν) : f = g := by
  refine ContMDiffMap.ext fun x ↦ ?_
  obtain ⟨v, hv⟩ : ∃ v : Fin k → TangentSpace I x, ν.val x v ≠ 0 := by
    by_contra h0; push Not at h0; exact hν x (ContinuousAlternatingMap.ext h0)
  have hx := congrArg (fun η : SmoothForm I M ℝ k ↦ η.val x v) h
  simp only [smul_contMDiffMap_apply, smul_eq_mul] at hx
  exact mul_right_cancel₀ hv hx

/-- Multiplying a nowhere-vanishing form by a nonzero constant remains nowhere-vanishing. -/
theorem smul_ne_zero_of_ne_zero {k : ℕ} {ν : SmoothForm I M ℝ k} (hν : ∀ x, ν.val x ≠ 0)
    {c : ℝ} (hc : c ≠ 0) (x : M) : (c • ν).val x ≠ 0 := by
  rw [smul_toRoughForm, Pi.smul_apply]; exact smul_ne_zero hc (hν x)

/-- Multiplying a nowhere-vanishing form by a nowhere-vanishing function remains nonzero. -/
theorem smul_contMDiffMap_ne_zero_of_ne_zero {k : ℕ} {ν : SmoothForm I M ℝ k}
    (hν : ∀ x, ν.val x ≠ 0) {u : C^∞⟮I, M; ℝ⟯} (hu : ∀ x, u x ≠ 0) (x : M) :
    (u • ν).val x ≠ 0 := by
  intro h0; apply hν x; ext v
  have hv : (u • ν).val x v = 0 := by rw [h0]; rfl
  rw [smul_contMDiffMap_apply, smul_eq_mul] at hv
  exact (mul_eq_zero.mp hv).resolve_left (hu x)

variable [FiniteDimensional ℝ E]

private theorem lieDeriv_eq_pointwise_div_smul {m : ℕ} (ν : SmoothForm I M ℝ m)
    (hm : Module.finrank ℝ E = m) (hν : ∀ x, ν.val x ≠ 0)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    (lieDeriv X ν).val x =
      ((lieDeriv X ν).val x (Module.finBasisOfFinrankEq ℝ (TangentSpace I x) hm) /
        ν.val x (Module.finBasisOfFinrankEq ℝ (TangentSpace I x) hm)) • ν.val x := by
  let b := Module.finBasisOfFinrankEq ℝ (TangentSpace I x) hm
  let Lx : TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ := (lieDeriv X ν).val x
  let νx : TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ := ν.val x
  have hnb : νx b ≠ 0 := (νx.map_basis_ne_zero_iff b).mpr (hν x)
  ext v
  rw [smul_apply, smul_eq_mul,
    ContinuousAlternatingMap.apply_eq_det_mul Lx b v,
    ContinuousAlternatingMap.apply_eq_det_mul νx b v]
  dsimp only [Lx, νx, b] at hnb ⊢; field_simp [hnb]

private theorem contMDiff_divFun {m : ℕ} (ν : SmoothForm I M ℝ m) (hm : Module.finrank ℝ E = m)
    (hν : ∀ x, ν.val x ≠ 0) (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x ↦
      let b := Module.finBasisOfFinrankEq ℝ (TangentSpace I x) hm
      (lieDeriv X ν).val x b / ν.val x b) := by
  intro x₀
  let e := trivializationAt E (TangentSpace I) x₀
  let B := Module.finBasisOfFinrankEq ℝ E hm
  have hnum :=
    isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply.mp (lieDeriv X ν).isSmoothForm x₀ B
  have hden := isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply.mp ν.isSmoothForm x₀ B
  have hx₀ : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  have hb : ∀ {y} (hy : y ∈ e.baseSet),
      (e.basisAt B hy : Fin m → TangentSpace I y) = e.symmL ℝ y ∘ B := fun hy ↦
    funext fun i ↦ TauCeti.Manifold.basisAt_apply B hy i
  have hden_ne : ∀ {y} (hy : y ∈ e.baseSet), ν.val y (e.symmL ℝ y ∘ B) ≠ 0 := fun {y} hy ↦ by
    rw [← hb hy]; exact ((ν.val y).map_basis_ne_zero_iff (e.basisAt B hy)).mpr (hν y)
  have heq : (fun x ↦ let b := Module.finBasisOfFinrankEq ℝ (TangentSpace I x) hm
      (lieDeriv X ν).val x b / ν.val x b) =ᶠ[𝓝 x₀]
      fun y ↦ (lieDeriv X ν).val y (e.symmL ℝ y ∘ B) / ν.val y (e.symmL ℝ y ∘ B) := by
    filter_upwards [e.open_baseSet.mem_nhds hx₀] with y hy
    have hpt := DFunLike.congr_fun
      (lieDeriv_eq_pointwise_div_smul ν hm hν X y) ⇑(e.basisAt B hy)
    rw [smul_apply, smul_eq_mul, hb hy] at hpt
    exact eq_div_of_mul_eq (hden_ne hy) hpt.symm
  exact (hnum.div₀ hden (hden_ne hx₀)).congr_of_eventuallyEq heq

/-- **Volume-form divergence.** Unique smooth function `ν.div hm hν X` with
`L_X ν = (ν.div hm hν X) • ν`. -/
noncomputable def div {m : ℕ} (ν : SmoothForm I M ℝ m) (hm : Module.finrank ℝ E = m)
    (hν : ∀ x, ν.val x ≠ 0) (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) : C^∞⟮I, M; ℝ⟯ :=
  ⟨fun x ↦
    let b := Module.finBasisOfFinrankEq ℝ (TangentSpace I x) hm
    (lieDeriv X ν).val x b / ν.val x b,
   contMDiff_divFun ν hm hν X⟩

/-- Definitional formula for `SmoothForm.div` in terms of a chosen tangent basis. -/
theorem div_def {m : ℕ} (ν : SmoothForm I M ℝ m) (hm : Module.finrank ℝ E = m)
    (hν : ∀ x, ν.val x ≠ 0) (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ⇑(ν.div hm hν X) = fun x ↦
      let b := Module.finBasisOfFinrankEq ℝ (TangentSpace I x) hm
      (lieDeriv X ν).val x b / ν.val x b := by rw [div]; rfl

/-- Pointwise evaluation formula for `SmoothForm.div`. -/
theorem div_apply {m : ℕ} (ν : SmoothForm I M ℝ m) (hm : Module.finrank ℝ E = m)
    (hν : ∀ x, ν.val x ≠ 0) (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    ν.div hm hν X x =
      let b := Module.finBasisOfFinrankEq ℝ (TangentSpace I x) hm
      (lieDeriv X ν).val x b / ν.val x b := by rw [div]; rfl

/-- Characteristic equation of volume-form divergence: `L_X ν = (div_ν X) • ν`. -/
theorem lieDeriv_eq_div_smul {m : ℕ} (ν : SmoothForm I M ℝ m) (hm : Module.finrank ℝ E = m)
    (hν : ∀ x, ν.val x ≠ 0) (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    lieDeriv X ν = (ν.div hm hν X) • ν := by
  apply Subtype.ext; funext x; rw [coe_smul_contMDiffMap]
  exact lieDeriv_eq_pointwise_div_smul ν hm hν X x

/-- Uniqueness of volume-form divergence: if `L_X ν = g • ν`, then `div_ν X = g`. -/
theorem div_eq_of_lieDeriv_eq {m : ℕ} (ν : SmoothForm I M ℝ m) (hm : Module.finrank ℝ E = m)
    (hν : ∀ x, ν.val x ≠ 0) (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {g : C^∞⟮I, M; ℝ⟯} (hg : lieDeriv X ν = g • ν) : ν.div hm hν X = g :=
  eq_of_smul_contMDiffMap_eq hν ((lieDeriv_eq_div_smul ν hm hν X).symm.trans hg)

/-- Cartan's divergence identity `d(ι_X ν) = (div_ν X) • ν` in positive top degree `n + 1`. -/
theorem mextDerivₗ_interior_eq_div_smul {n : ℕ} (ν : SmoothForm I M ℝ (n + 1))
    (hm : Module.finrank ℝ E = n + 1) (hν : ∀ x, ν.val x ≠ 0)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    mextDerivₗ I n (ν.interior X) = (ν.div hm hν X) • ν := by
  rw [mextDerivₗ_interior_eq_lieDeriv ν hm.le X, lieDeriv_eq_div_smul]

/-- The divergence of the zero vector field vanishes. -/
@[simp, grind =]
theorem div_zero {m : ℕ} (ν : SmoothForm I M ℝ m) (hm : Module.finrank ℝ E = m)
    (hν : ∀ x, ν.val x ≠ 0) : ν.div hm hν 0 = 0 :=
  div_eq_of_lieDeriv_eq ν hm hν 0 (by rw [lieDeriv_zero_field, zero_smul])

/-- Volume-form divergence is additive in the vector field. -/
@[simp, grind =]
theorem div_add {m : ℕ} (ν : SmoothForm I M ℝ m) (hm : Module.finrank ℝ E = m)
    (hν : ∀ x, ν.val x ≠ 0) (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ν.div hm hν (X + Y) = ν.div hm hν X + ν.div hm hν Y :=
  div_eq_of_lieDeriv_eq ν hm hν (X + Y) <| by
    rw [lieDeriv_add_field, lieDeriv_eq_div_smul ν hm hν X, lieDeriv_eq_div_smul ν hm hν Y,
      add_smul]

/-- Volume-form divergence commutes with negation of the vector field. -/
@[simp, grind =]
theorem div_neg {m : ℕ} (ν : SmoothForm I M ℝ m) (hm : Module.finrank ℝ E = m)
    (hν : ∀ x, ν.val x ≠ 0) (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ν.div hm hν (-X) = -(ν.div hm hν X) :=
  eq_neg_of_add_eq_zero_left (by rw [← div_add, neg_add_cancel, div_zero])

/-- Volume-form divergence commutes with subtraction of vector fields. -/
@[simp, grind =]
theorem div_sub {m : ℕ} (ν : SmoothForm I M ℝ m) (hm : Module.finrank ℝ E = m)
    (hν : ∀ x, ν.val x ≠ 0) (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ν.div hm hν (X - Y) = ν.div hm hν X - ν.div hm hν Y := by
  rw [sub_eq_add_neg, div_add, div_neg, sub_eq_add_neg]

/-- Volume-form divergence is homogeneous under constant real scaling of the vector field. -/
@[simp, grind =]
theorem div_smul {m : ℕ} (ν : SmoothForm I M ℝ m) (hm : Module.finrank ℝ E = m)
    (hν : ∀ x, ν.val x ≠ 0) (c : ℝ) (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ν.div hm hν (c • X) = c • ν.div hm hν X :=
  div_eq_of_lieDeriv_eq ν hm hν (c • X) <| by
    rw [lieDeriv_smul_field, lieDeriv_eq_div_smul ν hm hν X, smul_assoc]

/-- Product rule for volume-form divergence: `div_ν (f • X) = f * div_ν X + X f`. -/
@[simp, grind =]
theorem div_smul_contMDiffMap {m : ℕ} (ν : SmoothForm I M ℝ m) (hm : Module.finrank ℝ E = m)
    (hν : ∀ x, ν.val x ≠ 0) (f : C^∞⟮I, M; ℝ⟯)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ν.div hm hν (f • X) = f * ν.div hm hν X + vectorFieldDerivation X f := by
  cases m with
  | zero =>
    have hsub : Subsingleton E := Module.finrank_zero_iff.mp hm
    have hX0 : X = 0 := ContMDiffSection.ext fun _ ↦ @Subsingleton.elim E hsub _ _
    subst hX0; simp
  | succ n =>
    refine div_eq_of_lieDeriv_eq ν hm hν (f • X) ?_
    rw [← mextDerivₗ_interior_eq_lieDeriv ν hm.le (f • X), interior_smul_contMDiffMap_field,
      ← interior_smul_contMDiffMap, mextDerivₗ_smul_interior_eq_lieDeriv ν hm f X,
      lieDeriv_smul_contMDiffMap, lieDeriv_eq_div_smul ν hm hν X, ← mul_smul, ← add_smul]

/-- Scaling a volume form by a nonzero real constant leaves its divergence unchanged. -/
theorem div_smul_const_form {m : ℕ} (ν : SmoothForm I M ℝ m) (hm : Module.finrank ℝ E = m)
    (hν : ∀ x, ν.val x ≠ 0) {c : ℝ} (hc : c ≠ 0)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    (c • ν).div hm (smul_ne_zero_of_ne_zero hν hc) X = ν.div hm hν X :=
  div_eq_of_lieDeriv_eq (c • ν) hm (smul_ne_zero_of_ne_zero hν hc) X <| by
    rw [LinearMap.map_smul, lieDeriv_eq_div_smul ν hm hν X, smul_comm]

/-- Rescaling a volume form by a nowhere-vanishing smooth function `u` obeys
`u * div_{u • ν} X = u * div_ν X + X u`. -/
theorem mul_div_fun_smul_form {m : ℕ} (ν : SmoothForm I M ℝ m) (hm : Module.finrank ℝ E = m)
    (hν : ∀ x, ν.val x ≠ 0) {u : C^∞⟮I, M; ℝ⟯} (hu : ∀ x, u x ≠ 0)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    u * (u • ν).div hm (smul_contMDiffMap_ne_zero_of_ne_zero hν hu) X =
      u * ν.div hm hν X + vectorFieldDerivation X u := by
  refine eq_of_smul_contMDiffMap_eq hν ?_
  calc
    (u * (u • ν).div hm (smul_contMDiffMap_ne_zero_of_ne_zero hν hu) X) • ν
        = ((u • ν).div hm (smul_contMDiffMap_ne_zero_of_ne_zero hν hu) X * u) • ν := by
          rw [mul_comm]
    _ = ((u • ν).div hm (smul_contMDiffMap_ne_zero_of_ne_zero hν hu) X) • (u • ν) :=
          mul_smul _ _ _
    _ = lieDeriv X (u • ν) := (lieDeriv_eq_div_smul (u • ν) hm _ X).symm
    _ = (u * ν.div hm hν X + vectorFieldDerivation X u) • ν := by
          rw [lieDeriv_smul_contMDiffMap, lieDeriv_eq_div_smul ν hm hν X, ← mul_smul, ← add_smul]

/-- Pointwise rescaling law `(u • ν).div hm _ X x = ν.div hm hν X x + X u x / u x`. -/
theorem div_fun_smul_form_apply {m : ℕ} (ν : SmoothForm I M ℝ m) (hm : Module.finrank ℝ E = m)
    (hν : ∀ x, ν.val x ≠ 0) {u : C^∞⟮I, M; ℝ⟯} (hu : ∀ x, u x ≠ 0)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    (u • ν).div hm (smul_contMDiffMap_ne_zero_of_ne_zero hν hu) X x =
      ν.div hm hν X x + vectorFieldDerivation X u x / u x := by
  have h := congrArg (fun f : C^∞⟮I, M; ℝ⟯ ↦ f x) (mul_div_fun_smul_form ν hm hν hu X)
  simp only [ContMDiffMap.coe_mul, ContMDiffMap.coe_add, Pi.mul_apply, Pi.add_apply] at h
  have hux : u x ≠ 0 := hu x
  have hx : u x * ((u • ν).div hm (smul_contMDiffMap_ne_zero_of_ne_zero hν hu) X x -
      (ν.div hm hν X x + vectorFieldDerivation X u x / u x)) = 0 := by
    field_simp [hux]; linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left hux)

/-- Locality of volume-form divergence: if `X` vanishes near `x₀`, then `div_ν X x₀ = 0`. -/
theorem div_eq_zero_of_eventuallyEq_zero {m : ℕ} (ν : SmoothForm I M ℝ m)
    (hm : Module.finrank ℝ E = m) (hν : ∀ x, ν.val x ≠ 0)
    {X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯} {x₀ : M}
    (hX : ∀ᶠ y in 𝓝 x₀, X y = 0) : ν.div hm hν X x₀ = 0 := by
  cases m with
  | zero =>
    have hsub : Subsingleton E := Module.finrank_zero_iff.mp hm
    have hX0 : X = 0 := ContMDiffSection.ext fun _ ↦ @Subsingleton.elim E hsub _ _
    subst hX0; simp
  | succ n =>
    have hcongr := mlieDerivForm_congr_of_eventuallyEq (k := n) (I := I) (F := ℝ)
      (V := X) (W := (0 : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯))
      (φ := ν.val) (η := ν.val) (x₀ := x₀) (X.contMDiff.mdifferentiableAt (by simp))
      ((0 : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯).contMDiff.mdifferentiableAt (by simp))
      (ν.mdifferentiableAt x₀) (ν.mdifferentiableAt x₀) hX (Filter.Eventually.of_forall fun _ ↦ rfl)
    have hL : (lieDeriv X ν).val x₀ = 0 := by
      rw [coe_lieDeriv, hcongr, ← coe_lieDeriv, lieDeriv_zero_field]; rfl
    rw [div_apply, hL]; simp

end VolumeDivergence

/-! ### Cartan–Stokes integration by parts -/

section CartanStokes

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem tsupport_smul_subset_of_closed {k : ℕ} (s : C^∞⟮I, M; ℝ⟯)
    (ν : SmoothForm I M ℝ k) {K : Set M} (hK : _root_.IsClosed K) (hs : ∀ x ∉ K, s x = 0) :
    _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) ((s • ν).val) ⊆ K := by
  refine closure_minimal (fun x hx ↦ by_contra fun hmem ↦ hx ?_) hK
  ext v; change (s • ν).val x v = 0
  rw [smul_contMDiffMap_apply, smul_eq_mul, hs x hmem, zero_mul]

private theorem eventually_interior_eq_zero_of_notMem_tsupport {n : ℕ}
    (η : SmoothForm I M ℝ (n + 1)) (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) {x : M}
    (hmem : x ∉ _root_.tsupport (α := E [⋀^Fin n]→L[ℝ] ℝ) (η.interior X).val) :
    ∀ᶠ y in 𝓝 x, (η.interior X).val y = 0 := by
  filter_upwards [(_root_.isClosed_tsupport _).isOpen_compl.mem_nhds hmem] with y hy
  exact _root_.image_eq_zero_of_notMem_tsupport (α := E [⋀^Fin n]→L[ℝ] ℝ) hy

private theorem vectorFieldDerivation_eq_zero_of_eventuallyEq_zero
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) {a : C^∞⟮I, M; ℝ⟯} {x : M}
    (ha : a =ᶠ[𝓝 x] 0) : vectorFieldDerivation X a x = 0 := by
  have hdf : mvfderiv I a x = 0 := by
    rw [Filter.EventuallyEq.mvfderiv_eq ha]
    change mvfderiv I (fun _ ↦ (0 : ℝ)) x = 0; rw [mvfderiv_const]
  simp [ContMDiffSection.vectorFieldDerivation_apply_apply, hdf]

variable [FiniteDimensional ℝ E]

private theorem vectorField_eq_zero_of_interior_eq_zero {n : ℕ}
    {ν : SmoothForm I M ℝ (n + 1)} (hm : Module.finrank ℝ E = n + 1) {x : M}
    (hνx : ν.val x ≠ 0) {v₀ : TangentSpace I x}
    (hcur : (ν.val x).toAlternatingMap.curryLeft v₀ = 0) : v₀ = 0 := by
  by_contra hv₀
  let b := Module.finBasisOfFinrankEq ℝ (TangentSpace I x) hm
  have hnb : ν.val x b ≠ 0 := ((ν.val x).map_basis_ne_zero_iff b).mpr hνx
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin (n + 1), b.repr v₀ j₀ ≠ 0 := by
    by_contra hall; push Not at hall; apply hv₀; rw [← b.sum_repr v₀]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [hall j, zero_smul]
  let u : Fin (n + 1) → TangentSpace I x := Function.update b j₀ v₀
  have hsum : ν.val x u = b.repr v₀ j₀ * ν.val x b := by
    change (ν.val x).toAlternatingMap (Function.update b j₀ v₀) = _
    conv_lhs => rw [← b.sum_repr v₀, AlternatingMap.map_update_sum]
    rw [Finset.sum_eq_single j₀]
    · simp [Function.update_eq_self]
    · intro j _ hj; rw [AlternatingMap.map_update_smul, smul_eq_zero]; right
      exact (ν.val x).toAlternatingMap.map_eq_zero_of_eq _
        (by rw [Function.update_self, Function.update_of_ne hj]) hj
    · intro hmem; exact False.elim (hmem (Finset.mem_univ j₀))
  have hperm : ν.val x (u ∘ Equiv.swap 0 j₀) = 0 := by
    let w : Fin n → TangentSpace I x := fun i ↦ (u ∘ Equiv.swap 0 j₀) i.succ
    have hcons : u ∘ Equiv.swap 0 j₀ = Matrix.vecCons v₀ w := by
      ext i; cases i using Fin.cases with | zero => simp [u, w] | succ k => rfl
    rw [hcons]; exact congrArg (fun f : TangentSpace I x [⋀^Fin n]→ₗ[ℝ] ℝ ↦ f w) hcur
  have hperm' := (ν.val x).toAlternatingMap.map_perm u (Equiv.swap 0 j₀)
  simp only [ContinuousAlternatingMap.coe_toAlternatingMap] at hperm'
  rw [hperm, hsum] at hperm'
  have hprod : b.repr v₀ j₀ * ν.val x b = 0 := by
    by_cases hj : (0 : Fin (n + 1)) = j₀
    · simpa [hj] using hperm'.symm
    · exact neg_eq_zero.mp (by simpa [hj] using hperm'.symm)
  rcases mul_eq_zero.mp hprod with hc | hnb'; exacts [hj₀ hc, hnb hnb']

private theorem interior_eq_zero_imp {n : ℕ} {ν : SmoothForm I M ℝ (n + 1)}
    (hm : Module.finrank ℝ E = n + 1) {x : M} (hνx : ν.val x ≠ 0)
    {X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯} (h0 : (ν.interior X).val x = 0) :
    X x = 0 :=
  vectorField_eq_zero_of_interior_eq_zero hm hνx <| by
    ext w; change (ν.val x) (Matrix.vecCons (X x) w) = 0; rw [← interior_apply, h0]; rfl

private theorem eventuallyEq_zero_of_interior_mul_eq_zero {n : ℕ}
    {ν : SmoothForm I M ℝ (n + 1)} (hm : Module.finrank ℝ E = n + 1) (hν : ∀ x, ν.val x ≠ 0)
    {X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯} {a b : C^∞⟮I, M; ℝ⟯} {x : M}
    (hU : ∀ᶠ y in 𝓝 x, (((a * b) • ν).interior X).val y = 0) (hb : b x ≠ 0) (hX : X x ≠ 0) :
    a =ᶠ[𝓝 x] 0 := by
  have hne_int : (ν.interior X).val x ≠ 0 := fun h0 ↦ hX (interior_eq_zero_imp hm (hν x) h0)
  have hopen_int : IsOpen {y : M | (ν.interior X).val y ≠ 0} :=
    (ν.interior X).isSmoothForm.isClosed_zeroSet.isOpen_compl
  filter_upwards [hU, hopen_int.mem_nhds hne_int,
    b.contMDiff.continuous.continuousAt.eventually_ne hb] with y hyU hyint hyb
  have hy_ab : (a y * b y) • (ν.interior X).val y = 0 := by
    simpa [interior_smul_contMDiffMap, smul_contMDiffMap_apply] using hyU
  rcases smul_eq_zero.mp hy_ab with hab | hint
  · exact (mul_eq_zero.mp hab).resolve_right hyb
  · exact False.elim (hyint hint)

private theorem tsupport_mul_left_subset_of_tsupport_interior {n : ℕ}
    (ν : SmoothForm I M ℝ (n + 1)) (hm : Module.finrank ℝ E = n + 1) (hν : ∀ x, ν.val x ≠ 0)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (f g : C^∞⟮I, M; ℝ⟯) :
    _root_.tsupport (α := E [⋀^Fin (n + 1)]→L[ℝ] ℝ)
        (((vectorFieldDerivation X f * g) • ν).val) ⊆
      _root_.tsupport (α := E [⋀^Fin n]→L[ℝ] ℝ) (((f * g) • ν).interior X).val := by
  refine tsupport_smul_subset_of_closed _ ν (_root_.isClosed_tsupport _) fun x hmem ↦ ?_
  rw [ContMDiffMap.coe_mul, Pi.mul_apply]
  by_cases hg0 : g x = 0
  · rw [hg0, mul_zero]
  · by_cases hX0 : X x = 0
    · rw [ContMDiffSection.vectorFieldDerivation_apply_apply, hX0, map_zero, zero_mul]
    · have hf_ev := eventuallyEq_zero_of_interior_mul_eq_zero hm hν
        (eventually_interior_eq_zero_of_notMem_tsupport ((f * g) • ν) X hmem) hg0 hX0
      rw [vectorFieldDerivation_eq_zero_of_eventuallyEq_zero X hf_ev, zero_mul]

private theorem tsupport_mul_right_subset_of_tsupport_interior {n : ℕ}
    (ν : SmoothForm I M ℝ (n + 1)) (hm : Module.finrank ℝ E = n + 1) (hν : ∀ x, ν.val x ≠ 0)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (f g : C^∞⟮I, M; ℝ⟯) :
    _root_.tsupport (α := E [⋀^Fin (n + 1)]→L[ℝ] ℝ)
        (((f * (vectorFieldDerivation X g + g * ν.div hm hν X)) • ν).val) ⊆
      _root_.tsupport (α := E [⋀^Fin n]→L[ℝ] ℝ) (((f * g) • ν).interior X).val := by
  refine tsupport_smul_subset_of_closed _ ν (_root_.isClosed_tsupport _) fun x hmem ↦ ?_
  have hU := eventually_interior_eq_zero_of_notMem_tsupport ((f * g) • ν) X hmem
  rw [ContMDiffMap.coe_mul, ContMDiffMap.coe_add, ContMDiffMap.coe_mul, Pi.mul_apply,
    Pi.add_apply, Pi.mul_apply]
  by_cases hf0 : f x = 0
  · rw [hf0, zero_mul]
  · by_cases hg0 : g x = 0
    · by_cases hX0 : X x = 0
      · rw [ContMDiffSection.vectorFieldDerivation_apply_apply, hX0, map_zero, hg0, zero_mul,
          add_zero, mul_zero]
      · have hU' : ∀ᶠ y in 𝓝 x, (((g * f) • ν).interior X).val y = 0 := by
          simpa [mul_comm g f] using hU
        have hg_ev := eventuallyEq_zero_of_interior_mul_eq_zero hm hν hU' hf0 hX0
        rw [vectorFieldDerivation_eq_zero_of_eventuallyEq_zero X hg_ev, hg0, zero_mul, add_zero,
          mul_zero]
    · have hX_ev : ∀ᶠ y in 𝓝 x, X y = 0 := by
        filter_upwards [hU, f.contMDiff.continuous.continuousAt.eventually_ne hf0,
          g.contMDiff.continuous.continuousAt.eventually_ne hg0] with y hyU hyf hyg
        have hy_fg : (f y * g y) • (ν.interior X).val y = 0 := by
          simpa [interior_smul_contMDiffMap, smul_contMDiffMap_apply] using hyU
        exact interior_eq_zero_imp hm (hν y)
          ((smul_eq_zero.mp hy_fg).resolve_left (mul_ne_zero hyf hyg))
      rw [ContMDiffSection.vectorFieldDerivation_apply_apply, hX_ev.self_of_nhds, map_zero,
        div_eq_zero_of_eventuallyEq_zero ν hm hν hX_ev, mul_zero, add_zero, mul_zero]

/-- **Cartan–Stokes vanishing for Lie derivatives.** `∫ L_X η = 0` when `ι_X η` has compact
support. -/
theorem integralTopForm_lieDeriv_eq_zero [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] {n : ℕ} (η : SmoothForm I M ℝ (n + 1))
    (hm : Module.finrank ℝ E = n + 1) (o : Manifold.Orientation I M (Fin (n + 1)))
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hc : IsCompact (_root_.tsupport (α := E [⋀^Fin n]→L[ℝ] ℝ) (η.interior X).val)) :
    integralTopForm o (lieDeriv X η).val = 0 := by
  have heq : (lieDeriv X η).val = TauCeti.mextDeriv (η.interior X).val := by
    rw [← mextDerivₗ_interior_eq_lieDeriv η hm.le X, mextDerivₗ_apply]
  rw [heq]
  exact integralTopForm_mextDeriv_eq_zero o ((η.interior X).isSmoothForm.of_le (by simp)) hc

/-- Closed-manifold convenience version of `integralTopForm_lieDeriv_eq_zero`. -/
theorem integralTopForm_lieDeriv_eq_zero_of_compactSpace [BoundarylessManifold I M]
    [T2Space M] [CompactSpace M] {n : ℕ} (η : SmoothForm I M ℝ (n + 1))
    (hm : Module.finrank ℝ E = n + 1) (o : Manifold.Orientation I M (Fin (n + 1)))
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    integralTopForm o (lieDeriv X η).val = 0 :=
  integralTopForm_lieDeriv_eq_zero η hm o X (isClosed_tsupport _).isCompact

/-- **Divergence theorem for volume forms.** `∫ (div_ν X) ν = 0` when `ι_X ν` has compact
support. -/
theorem integralTopForm_div_eq_zero [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] {n : ℕ} (ν : SmoothForm I M ℝ (n + 1))
    (hm : Module.finrank ℝ E = n + 1) (hν : ∀ x, ν.val x ≠ 0)
    (o : Manifold.Orientation I M (Fin (n + 1)))
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hc : IsCompact (_root_.tsupport (α := E [⋀^Fin n]→L[ℝ] ℝ) (ν.interior X).val)) :
    integralTopForm o ((ν.div hm hν X • ν).val) = 0 := by
  rw [← lieDeriv_eq_div_smul ν hm hν X]; exact integralTopForm_lieDeriv_eq_zero ν hm o X hc

/-- Closed-manifold convenience version of `integralTopForm_div_eq_zero`. -/
theorem integralTopForm_div_eq_zero_of_compactSpace [BoundarylessManifold I M] [T2Space M]
    [CompactSpace M] {n : ℕ} (ν : SmoothForm I M ℝ (n + 1))
    (hm : Module.finrank ℝ E = n + 1) (hν : ∀ x, ν.val x ≠ 0)
    (o : Manifold.Orientation I M (Fin (n + 1)))
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    integralTopForm o ((ν.div hm hν X • ν).val) = 0 :=
  integralTopForm_div_eq_zero ν hm hν o X (isClosed_tsupport _).isCompact

/-- Product expansion `L_X ((f * g) • ν) = (X f * g) • ν + (f * (X g + g * div_ν X)) • ν`. -/
theorem lieDeriv_smul_mul_eq {n : ℕ} (ν : SmoothForm I M ℝ (n + 1))
    (hm : Module.finrank ℝ E = n + 1) (hν : ∀ x, ν.val x ≠ 0)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (f g : C^∞⟮I, M; ℝ⟯) :
    lieDeriv X ((f * g) • ν) =
      (vectorFieldDerivation X f * g) • ν +
        (f * (vectorFieldDerivation X g + g * ν.div hm hν X)) • ν := by
  rw [lieDeriv_smul_contMDiffMap, lieDeriv_eq_div_smul ν hm hν X, Derivation.leibniz,
    smul_eq_mul, smul_eq_mul, ← mul_smul, ← add_smul, ← add_smul]
  congr 1; ring

/-- **Cartan–Stokes integration by parts (sum form).**
`∫ (X f * g) ν + ∫ f * (X g + g * div_ν X) ν = 0` when `ι_X ((f * g) • ν)` has compact
support. -/
theorem integralTopForm_vectorFieldDerivation_mul_add_div_eq_zero [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] {n : ℕ} (ν : SmoothForm I M ℝ (n + 1))
    (hm : Module.finrank ℝ E = n + 1) (hν : ∀ x, ν.val x ≠ 0)
    (o : Manifold.Orientation I M (Fin (n + 1)))
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (f g : C^∞⟮I, M; ℝ⟯)
    (hc : IsCompact (_root_.tsupport (α := E [⋀^Fin n]→L[ℝ] ℝ)
      (((f * g) • ν).interior X).val)) :
    integralTopForm o (((vectorFieldDerivation X f * g) • ν).val) +
      integralTopForm o (((f * (vectorFieldDerivation X g + g * ν.div hm hν X)) • ν).val) = 0 := by
  have hc₁ := hc.of_isClosed_subset (_root_.isClosed_tsupport _)
    (tsupport_mul_left_subset_of_tsupport_interior ν hm hν X f g)
  have hc₂ := hc.of_isClosed_subset (_root_.isClosed_tsupport _)
    (tsupport_mul_right_subset_of_tsupport_interior ν hm hν X f g)
  have hadd := integralTopForm_add o
    (((vectorFieldDerivation X f * g) • ν).isSmoothForm.of_le (by simp))
    (((f * (vectorFieldDerivation X g + g * ν.div hm hν X)) • ν).isSmoothForm.of_le (by simp))
    hc₁ hc₂
  rw [← add_toRoughForm, ← lieDeriv_smul_mul_eq ν hm hν X f g] at hadd
  rw [← hadd]; exact integralTopForm_lieDeriv_eq_zero ((f * g) • ν) hm o X hc

/-- **Cartan–Stokes integration by parts (negated form).**
`∫ (X f * g) ν = - ∫ f * (X g + g * div_ν X) ν`. -/
theorem integralTopForm_vectorFieldDerivation_mul_eq_neg [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] {n : ℕ} (ν : SmoothForm I M ℝ (n + 1))
    (hm : Module.finrank ℝ E = n + 1) (hν : ∀ x, ν.val x ≠ 0)
    (o : Manifold.Orientation I M (Fin (n + 1)))
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (f g : C^∞⟮I, M; ℝ⟯)
    (hc : IsCompact (_root_.tsupport (α := E [⋀^Fin n]→L[ℝ] ℝ)
      (((f * g) • ν).interior X).val)) :
    integralTopForm o (((vectorFieldDerivation X f * g) • ν).val) =
      -integralTopForm o (((f * (vectorFieldDerivation X g + g * ν.div hm hν X)) • ν).val) :=
  eq_neg_of_add_eq_zero_left
    (integralTopForm_vectorFieldDerivation_mul_add_div_eq_zero ν hm hν o X f g hc)

/-- Closed-manifold convenience version of
`integralTopForm_vectorFieldDerivation_mul_add_div_eq_zero`. -/
theorem integralTopForm_vectorFieldDerivation_mul_add_div_eq_zero_of_compactSpace
    [BoundarylessManifold I M] [T2Space M] [CompactSpace M] {n : ℕ}
    (ν : SmoothForm I M ℝ (n + 1)) (hm : Module.finrank ℝ E = n + 1) (hν : ∀ x, ν.val x ≠ 0)
    (o : Manifold.Orientation I M (Fin (n + 1)))
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (f g : C^∞⟮I, M; ℝ⟯) :
    integralTopForm o (((vectorFieldDerivation X f * g) • ν).val) +
      integralTopForm o (((f * (vectorFieldDerivation X g + g * ν.div hm hν X)) • ν).val) = 0 :=
  integralTopForm_vectorFieldDerivation_mul_add_div_eq_zero ν hm hν o X f g
    (isClosed_tsupport _).isCompact

/-- Closed-manifold convenience version of
`integralTopForm_vectorFieldDerivation_mul_eq_neg`. -/
theorem integralTopForm_vectorFieldDerivation_mul_eq_neg_of_compactSpace
    [BoundarylessManifold I M] [T2Space M] [CompactSpace M] {n : ℕ}
    (ν : SmoothForm I M ℝ (n + 1)) (hm : Module.finrank ℝ E = n + 1) (hν : ∀ x, ν.val x ≠ 0)
    (o : Manifold.Orientation I M (Fin (n + 1)))
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (f g : C^∞⟮I, M; ℝ⟯) :
    integralTopForm o (((vectorFieldDerivation X f * g) • ν).val) =
      -integralTopForm o (((f * (vectorFieldDerivation X g + g * ν.div hm hν X)) • ν).val) :=
  integralTopForm_vectorFieldDerivation_mul_eq_neg ν hm hν o X f g
    (isClosed_tsupport _).isCompact

/-- Directional derivative of a pairing `α(Y)`: `X(α(Y)) = (L_X α)(Y) + α([X, Y])`. -/
theorem vectorFieldDerivation_evalVectorField (α : SmoothForm I M ℝ 1)
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    vectorFieldDerivation X (evalVectorField α Y) =
      evalVectorField (lieDeriv X α) Y +
        evalVectorField α ((LieAlgebroid.tangent I M).bracket X Y) := by
  refine ContMDiffMap.ext fun x ↦ ?_
  have h1 := lieDeriv_apply_one X Y α x
  rw [ContMDiffSection.vectorFieldDerivation_apply_apply, ContMDiffMap.coe_add, Pi.add_apply,
    evalVectorField_apply, evalVectorField_apply, degreeOneEquiv_apply_apply_vec,
    degreeOneEquiv_apply_apply_vec, LieAlgebroid.tangent_bracket_apply, h1]
  have hfn : (fun y ↦ α.val y ![Y y]) = ⇑(evalVectorField α Y) :=
    funext fun y ↦ (by rw [evalVectorField_apply, degreeOneEquiv_apply_apply_vec])
  rw [hfn]; ring

/-- Lie derivative of `α(Y) • ν`:
`L_X (α(Y) • ν) = ⟨L_X α + (div_ν X) • α, Y⟩ • ν + ⟨α, [X, Y]⟩ • ν`. -/
theorem lieDeriv_smul_evalVectorField {n : ℕ} (ν : SmoothForm I M ℝ (n + 1))
    (hm : Module.finrank ℝ E = n + 1) (hν : ∀ x, ν.val x ≠ 0)
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (α : SmoothForm I M ℝ 1) :
    lieDeriv X (evalVectorField α Y • ν) =
      evalVectorField (lieDeriv X α + ν.div hm hν X • α) Y • ν +
        evalVectorField α ((LieAlgebroid.tangent I M).bracket X Y) • ν := by
  rw [lieDeriv_smul_contMDiffMap, lieDeriv_eq_div_smul ν hm hν X,
    vectorFieldDerivation_evalVectorField, ← mul_smul, evalVectorField_add_left,
    evalVectorField_smul_contMDiffMap_left, ← add_smul, ← add_smul]
  congr 1; ring

/-- **Cartan's coadjoint-action integral identity (sum form).**
`∫ ⟨L_X α + (div_ν X) • α, Y⟩ ν + ∫ ⟨α, [X, Y]⟩ ν = 0`. -/
theorem integralTopForm_lieDeriv_evalVectorField_add_eq_zero [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] {n : ℕ} (ν : SmoothForm I M ℝ (n + 1))
    (hm : Module.finrank ℝ E = n + 1) (hν : ∀ x, ν.val x ≠ 0)
    (o : Manifold.Orientation I M (Fin (n + 1)))
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (α : SmoothForm I M ℝ 1)
    (hc : IsCompact (_root_.tsupport (α := E [⋀^Fin n]→L[ℝ] ℝ)
      ((evalVectorField α Y • ν).interior X).val))
    (hc₁ : IsCompact (_root_.tsupport (α := E [⋀^Fin (n + 1)]→L[ℝ] ℝ)
      ((evalVectorField (lieDeriv X α + ν.div hm hν X • α) Y • ν).val))) :
    integralTopForm o ((evalVectorField (lieDeriv X α + ν.div hm hν X • α) Y • ν).val) +
      integralTopForm o ((evalVectorField α ((LieAlgebroid.tangent I M).bracket X Y) • ν).val) =
        0 := by
  have heq_br : (evalVectorField α ((LieAlgebroid.tangent I M).bracket X Y) • ν).val =
      (lieDeriv X (evalVectorField α Y • ν)).val +
        (-(evalVectorField (lieDeriv X α + ν.div hm hν X • α) Y • ν)).val :=
    Subtype.ext_iff.mp (eq_sub_of_add_eq' (lieDeriv_smul_evalVectorField ν hm hν X Y α).symm)
  have hcL : IsCompact (_root_.tsupport (α := E [⋀^Fin (n + 1)]→L[ℝ] ℝ)
      (lieDeriv X (evalVectorField α Y • ν)).val) := by
    rw [← mextDerivₗ_interior_eq_lieDeriv (evalVectorField α Y • ν) hm.le X, mextDerivₗ_apply]
    exact RoughForm.isCompact_tsupport_mextDeriv hc
  have hc₁neg : IsCompact (_root_.tsupport (α := E [⋀^Fin (n + 1)]→L[ℝ] ℝ)
      (-(evalVectorField (lieDeriv X α + ν.div hm hν X • α) Y • ν)).val) := by
    rw [neg_toRoughForm, ← neg_one_smul ℝ]
    exact hc₁.of_isClosed_subset (_root_.isClosed_tsupport _) (RoughForm.tsupport_smul_subset _ _)
  have hc₂ : IsCompact (_root_.tsupport (α := E [⋀^Fin (n + 1)]→L[ℝ] ℝ)
      ((evalVectorField α ((LieAlgebroid.tangent I M).bracket X Y) • ν).val)) := by
    rw [heq_br]; exact RoughForm.isCompact_tsupport_add hcL hc₁neg
  have hadd := integralTopForm_add o
    ((evalVectorField (lieDeriv X α + ν.div hm hν X • α) Y • ν).isSmoothForm.of_le (by simp))
    ((evalVectorField α ((LieAlgebroid.tangent I M).bracket X Y) • ν).isSmoothForm.of_le
      (by simp)) hc₁ hc₂
  rw [← add_toRoughForm, ← lieDeriv_smul_evalVectorField ν hm hν X Y α] at hadd
  rw [← hadd]; exact integralTopForm_lieDeriv_eq_zero (evalVectorField α Y • ν) hm o X hc

/-- **Cartan's coadjoint-action integral identity.**
`∫ ⟨α, -[X, Y]⟩ ν = ∫ ⟨L_X α + (div_ν X) • α, Y⟩ ν`. -/
theorem integralTopForm_evalVectorField_neg_bracket_eq_lieDeriv_add_div
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] {n : ℕ}
    (ν : SmoothForm I M ℝ (n + 1)) (hm : Module.finrank ℝ E = n + 1) (hν : ∀ x, ν.val x ≠ 0)
    (o : Manifold.Orientation I M (Fin (n + 1)))
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (α : SmoothForm I M ℝ 1)
    (hc : IsCompact (_root_.tsupport (α := E [⋀^Fin n]→L[ℝ] ℝ)
      ((evalVectorField α Y • ν).interior X).val))
    (hc₁ : IsCompact (_root_.tsupport (α := E [⋀^Fin (n + 1)]→L[ℝ] ℝ)
      ((evalVectorField (lieDeriv X α + ν.div hm hν X • α) Y • ν).val))) :
    integralTopForm o
        ((evalVectorField α (-((LieAlgebroid.tangent I M).bracket X Y)) • ν).val) =
      integralTopForm o ((evalVectorField (lieDeriv X α + ν.div hm hν X • α) Y • ν).val) := by
  have hneg : (evalVectorField α (-((LieAlgebroid.tangent I M).bracket X Y)) • ν).val =
      (-1 : ℝ) • (evalVectorField α ((LieAlgebroid.tangent I M).bracket X Y) • ν).val := by
    rw [evalVectorField_neg_right, neg_smul _ ν, neg_toRoughForm, ← neg_one_smul ℝ]
  rw [hneg, integralTopForm_smul, neg_one_mul]
  exact (eq_neg_of_add_eq_zero_left
    (integralTopForm_lieDeriv_evalVectorField_add_eq_zero ν hm hν o X Y α hc hc₁)).symm

/-- Closed-manifold convenience version of
`integralTopForm_lieDeriv_evalVectorField_add_eq_zero`. -/
theorem integralTopForm_lieDeriv_evalVectorField_add_eq_zero_of_compactSpace
    [BoundarylessManifold I M] [T2Space M] [CompactSpace M] {n : ℕ}
    (ν : SmoothForm I M ℝ (n + 1)) (hm : Module.finrank ℝ E = n + 1) (hν : ∀ x, ν.val x ≠ 0)
    (o : Manifold.Orientation I M (Fin (n + 1)))
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (α : SmoothForm I M ℝ 1) :
    integralTopForm o ((evalVectorField (lieDeriv X α + ν.div hm hν X • α) Y • ν).val) +
      integralTopForm o ((evalVectorField α ((LieAlgebroid.tangent I M).bracket X Y) • ν).val) =
        0 :=
  integralTopForm_lieDeriv_evalVectorField_add_eq_zero ν hm hν o X Y α
    (isClosed_tsupport _).isCompact (isClosed_tsupport _).isCompact

/-- Closed-manifold convenience version of
`integralTopForm_evalVectorField_neg_bracket_eq_lieDeriv_add_div`. -/
theorem integralTopForm_evalVectorField_neg_bracket_eq_lieDeriv_add_div_of_compactSpace
    [BoundarylessManifold I M] [T2Space M] [CompactSpace M] {n : ℕ}
    (ν : SmoothForm I M ℝ (n + 1)) (hm : Module.finrank ℝ E = n + 1) (hν : ∀ x, ν.val x ≠ 0)
    (o : Manifold.Orientation I M (Fin (n + 1)))
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (α : SmoothForm I M ℝ 1) :
    integralTopForm o
        ((evalVectorField α (-((LieAlgebroid.tangent I M).bracket X Y)) • ν).val) =
      integralTopForm o ((evalVectorField (lieDeriv X α + ν.div hm hν X • α) Y • ν).val) :=
  integralTopForm_evalVectorField_neg_bracket_eq_lieDeriv_add_div ν hm hν o X Y α
    (isClosed_tsupport _).isCompact (isClosed_tsupport _).isCompact

/-- Compactly supported one-form convenience version of
`integralTopForm_evalVectorField_neg_bracket_eq_lieDeriv_add_div`. -/
theorem integralTopForm_evalVectorField_neg_bracket_eq_lieDeriv_add_div_of_tsupport_oneForm
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] {n : ℕ}
    (ν : SmoothForm I M ℝ (n + 1)) (hm : Module.finrank ℝ E = n + 1) (hν : ∀ x, ν.val x ≠ 0)
    (o : Manifold.Orientation I M (Fin (n + 1)))
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (α : SmoothForm I M ℝ 1)
    (hcα : IsCompact (_root_.tsupport (α := E [⋀^Fin 1]→L[ℝ] ℝ) α.val)) :
    integralTopForm o
        ((evalVectorField α (-((LieAlgebroid.tangent I M).bracket X Y)) • ν).val) =
      integralTopForm o ((evalVectorField (lieDeriv X α + ν.div hm hν X • α) Y • ν).val) := by
  have hsub₀ : _root_.tsupport (α := E [⋀^Fin n]→L[ℝ] ℝ)
      ((evalVectorField α Y • ν).interior X).val ⊆
      _root_.tsupport (α := E [⋀^Fin 1]→L[ℝ] ℝ) α.val := by
    refine closure_minimal (fun x hx ↦ by_contra fun hmem ↦ hx ?_) (_root_.isClosed_tsupport _)
    have hα0 := _root_.image_eq_zero_of_notMem_tsupport (α := E [⋀^Fin 1]→L[ℝ] ℝ) hmem
    ext w
    rw [interior_smul_contMDiffMap, smul_contMDiffMap_apply, evalVectorField_apply,
      degreeOneEquiv_apply_apply_vec, hα0]
    change (0 : ℝ) * _ = 0; rw [zero_mul]
  have hsub₁ : _root_.tsupport (α := E [⋀^Fin (n + 1)]→L[ℝ] ℝ)
      ((evalVectorField (lieDeriv X α + ν.div hm hν X • α) Y • ν).val) ⊆
      _root_.tsupport (α := E [⋀^Fin 1]→L[ℝ] ℝ) α.val := by
    refine tsupport_smul_subset_of_closed _ ν (_root_.isClosed_tsupport _) fun x hmem ↦ ?_
    have hα_ev : ∀ᶠ y in 𝓝 x, α.val y = 0 := by
      filter_upwards [(_root_.isClosed_tsupport _).isOpen_compl.mem_nhds hmem] with y hy
      exact _root_.image_eq_zero_of_notMem_tsupport (α := E [⋀^Fin 1]→L[ℝ] ℝ) hy
    have hL0 : (lieDeriv X α).val x = 0 := by
      have hcongr := mlieDerivForm_congr_of_eventuallyEq (k := 0) (I := I) (F := ℝ)
        (V := X) (W := X) (φ := α.val) (η := (0 : SmoothForm I M ℝ 1).val) (x₀ := x)
        (X.contMDiff.mdifferentiableAt (by simp)) (X.contMDiff.mdifferentiableAt (by simp))
        (α.mdifferentiableAt x) ((0 : SmoothForm I M ℝ 1).mdifferentiableAt x)
        (Filter.Eventually.of_forall fun _ ↦ rfl) hα_ev
      rw [coe_lieDeriv, hcongr, ← coe_lieDeriv, map_zero]; rfl
    rw [evalVectorField_add_left, evalVectorField_smul_contMDiffMap_left, ContMDiffMap.coe_add,
      ContMDiffMap.coe_mul, Pi.add_apply, Pi.mul_apply, evalVectorField_apply,
      evalVectorField_apply, degreeOneEquiv_apply_apply_vec, degreeOneEquiv_apply_apply_vec,
      hL0, hα_ev.self_of_nhds]
    simp
  exact integralTopForm_evalVectorField_neg_bracket_eq_lieDeriv_add_div ν hm hν o X Y α
    (hcα.of_isClosed_subset (_root_.isClosed_tsupport _) hsub₀)
    (hcα.of_isClosed_subset (_root_.isClosed_tsupport _) hsub₁)

end CartanStokes

end TauCeti.SmoothForm
