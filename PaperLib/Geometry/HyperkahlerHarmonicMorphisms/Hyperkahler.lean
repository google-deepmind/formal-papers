/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.HyperkahlerHarmonicMorphisms.Hypercomplex
public import PaperLib.Geometry.HyperkahlerHarmonicMorphisms.Kahler
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Manifold Hyperkähler Structures, Hitchin's Integrability Theorem, and Twistor Kähler Spheres

Smooth hypercomplex, hyperhermitian, and hyperkähler structures on smooth Riemannian manifolds:
Hitchin's exterior-derivative Nijenhuis formula and hyperkähler integrability theorem, the twistor
two-sphere of Kähler structures, flat quaternionic models on `PiLp 2 (fun _ : ι ↦ ℍ)`, and a
conformally rescaled non-hyperkähler integrable hyperhermitian four-manifold on `ℍ`.

## Main declarations

* `TauCeti.SmoothHypercomplexStructure`: bundled smooth triple `(I, J, K)` of almost complex
  structures satisfying `I_x (J_x v) = K_x v`, with integrability predicate `IsIntegrable`
  (`N_I = N_J = N_K = 0`), metric predicate `IsHyperhermitian`, and Levi-Civita parallelism
  predicate `IsHyperkahler`.
* `TauCeti.SmoothHypercomplexStructure.IsHyperhermitian.mextDeriv_nijenhuis_identity` and
  `TauCeti.SmoothHypercomplexStructure.IsHyperhermitian.isHyperkahler_iff_isClosed`: Hitchin's
  exterior-derivative Nijenhuis formula and hyperkähler integrability theorem (`∇ I = ∇ J = ∇ K = 0`
  iff `dω_I = dω_J = dω_K = 0`, forcing `N_I = N_J = N_K = 0`).
* `TauCeti.SmoothHypercomplexStructure.twistorStructure` and
  `TauCeti.SmoothHypercomplexStructure.IsHyperkahler.isKahlerStructure_twistorStructure`: the
  twistor two-sphere `J_a` (`a ∈ S²`) of Kähler structures and symplectic forms
  `ω_{J_a} = a_0 • ω_I + a_1 • ω_J + a_2 • ω_K`.
* `TauCeti.flatLeftQuatHypercomplex`, `TauCeti.flatRightQuatHypercomplex`, and
  `TauCeti.conformalQuatHypercomplex`: flat hyperkähler models on `PiLp 2 (fun _ : ι ↦ ℍ)` and an
  integrable hyperhermitian witness on `WithMetric conformalQuatMetric` that is not hyperkähler.
-/

public section
noncomputable section

open Bundle FiberBundle VectorField CovariantDerivative
open scoped ContDiff Manifold RealInnerProductSpace Topology Quaternion

namespace TauCeti

/-! ### Smooth hypercomplex, hyperhermitian, and hyperkähler structures -/

/-- A bundled triple `(I, J, K)` of smooth almost complex structures on `M` satisfying Hamilton's
pointwise composition law `I_x (J_x v) = K_x v`. -/
@[ext] structure SmoothHypercomplexStructure {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] where
  /-- The first smooth almost complex structure `I`. -/
  structI : SmoothAlmostComplexStructure I M
  /-- The second smooth almost complex structure `J`. -/
  structJ : SmoothAlmostComplexStructure I M
  /-- The third smooth almost complex structure `K`. -/
  structK : SmoothAlmostComplexStructure I M
  /-- Pointwise Hamilton relation `I_x (J_x v) = K_x v`. -/
  comp_structI_structJ : ∀ (x : M) (v : TangentSpace I x), structI x (structJ x v) = structK x v

namespace SmoothHypercomplexStructure

section Basic
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Two `SmoothHypercomplexStructure`s with equal `structI` and `structJ` are equal. -/
theorem ext_of_structI_structJ {H₁ H₂ : SmoothHypercomplexStructure I M}
    (hI : H₁.structI = H₂.structI) (hJ : H₁.structJ = H₂.structJ) : H₁ = H₂ :=
  SmoothHypercomplexStructure.ext hI hJ (SmoothAlmostComplexStructure.ext fun x v ↦ by
    rw [← H₁.comp_structI_structJ, ← H₂.comp_structI_structJ, hI, hJ])

/-- The induced linear hypercomplex structure `(I_x, J_x, K_x)` on `TangentSpace I x`. -/
@[expose] def atPoint (H : SmoothHypercomplexStructure I M) (x : M) :
    LinearHypercomplexStructure (TangentSpace I x) where
  structI := H.structI.almostComplexStructureAt x
  structJ := H.structJ.almostComplexStructureAt x
  structK := H.structK.almostComplexStructureAt x
  comp_structI_structJ := LinearMap.ext fun v ↦ by
    simp only [LinearMap.coe_comp, Function.comp_apply,
      SmoothAlmostComplexStructure.almostComplexStructureAt_apply]
    exact H.comp_structI_structJ x v

@[simp] theorem atPoint_structI (H : SmoothHypercomplexStructure I M) (x : M) :
    (H.atPoint x).structI = H.structI.almostComplexStructureAt x := rfl

@[simp] theorem atPoint_structJ (H : SmoothHypercomplexStructure I M) (x : M) :
    (H.atPoint x).structJ = H.structJ.almostComplexStructureAt x := rfl

@[simp] theorem atPoint_structK (H : SmoothHypercomplexStructure I M) (x : M) :
    (H.atPoint x).structK = H.structK.almostComplexStructureAt x := rfl

@[simp, grind =] theorem structI_apply_structJ (H : SmoothHypercomplexStructure I M) (x : M)
    (v : TangentSpace I x) : H.structI x (H.structJ x v) = H.structK x v :=
  H.comp_structI_structJ x v

@[simp, grind =] theorem structJ_apply_structI (H : SmoothHypercomplexStructure I M) (x : M)
    (v : TangentSpace I x) : H.structJ x (H.structI x v) = -H.structK x v := by
  simpa only [atPoint_structI, atPoint_structJ, atPoint_structK,
    SmoothAlmostComplexStructure.almostComplexStructureAt_apply] using
    (H.atPoint x).structJ_apply_structI v

@[simp, grind =] theorem structJ_apply_structK (H : SmoothHypercomplexStructure I M) (x : M)
    (v : TangentSpace I x) : H.structJ x (H.structK x v) = H.structI x v := by
  simpa only [atPoint_structI, atPoint_structJ, atPoint_structK,
    SmoothAlmostComplexStructure.almostComplexStructureAt_apply] using
    (H.atPoint x).structJ_apply_structK v

@[simp, grind =] theorem structK_apply_structJ (H : SmoothHypercomplexStructure I M) (x : M)
    (v : TangentSpace I x) : H.structK x (H.structJ x v) = -H.structI x v := by
  simpa only [atPoint_structI, atPoint_structJ, atPoint_structK,
    SmoothAlmostComplexStructure.almostComplexStructureAt_apply] using
    (H.atPoint x).structK_apply_structJ v

@[simp, grind =] theorem structK_apply_structI (H : SmoothHypercomplexStructure I M) (x : M)
    (v : TangentSpace I x) : H.structK x (H.structI x v) = H.structJ x v := by
  simpa only [atPoint_structI, atPoint_structJ, atPoint_structK,
    SmoothAlmostComplexStructure.almostComplexStructureAt_apply] using
    (H.atPoint x).structK_apply_structI v

@[simp, grind =] theorem structI_apply_structK (H : SmoothHypercomplexStructure I M) (x : M)
    (v : TangentSpace I x) : H.structI x (H.structK x v) = -H.structJ x v := by
  simpa only [atPoint_structI, atPoint_structJ, atPoint_structK,
    SmoothAlmostComplexStructure.almostComplexStructureAt_apply] using
    (H.atPoint x).structI_apply_structK v

/-- Cyclic permutation `(J, K, I)` of a `SmoothHypercomplexStructure`. -/
@[expose] def cycle (H : SmoothHypercomplexStructure I M) : SmoothHypercomplexStructure I M where
  structI := H.structJ
  structJ := H.structK
  structK := H.structI
  comp_structI_structJ x v := H.structJ_apply_structK x v

@[simp] theorem cycle_structI (H : SmoothHypercomplexStructure I M) :
    H.cycle.structI = H.structJ := rfl

@[simp] theorem cycle_structJ (H : SmoothHypercomplexStructure I M) :
    H.cycle.structJ = H.structK := rfl

@[simp] theorem cycle_structK (H : SmoothHypercomplexStructure I M) :
    H.cycle.structK = H.structI := rfl

@[simp] theorem cycle_cycle_cycle (H : SmoothHypercomplexStructure I M) :
    H.cycle.cycle.cycle = H := rfl

/-- Directional twistor smooth section `J_a = a_0 • I + a_1 • J + a_2 • K` of `End(TM)`. -/
@[expose] def twistorSection (H : SmoothHypercomplexStructure I M)
    (a : EuclideanSpace ℝ (Fin 3)) :
    ContMDiffSection I (E →L[ℝ] E) ∞ (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) :=
  a 0 • H.structI.toEndomorphism + a 1 • H.structJ.toEndomorphism + a 2 • H.structK.toEndomorphism

theorem twistorSection_def (H : SmoothHypercomplexStructure I M) (a : EuclideanSpace ℝ (Fin 3)) :
    H.twistorSection a = a 0 • H.structI.toEndomorphism + a 1 • H.structJ.toEndomorphism +
      a 2 • H.structK.toEndomorphism := rfl

@[simp, grind =] theorem twistorSection_apply (H : SmoothHypercomplexStructure I M)
    (a : EuclideanSpace ℝ (Fin 3)) (x : M) (v : TangentSpace I x) :
    H.twistorSection a x v = a 0 • H.structI x v + a 1 • H.structJ x v + a 2 • H.structK x v := rfl

/-- At each point `x`, `H.twistorSection a x` agrees with the fiberwise twistor endomorphism
`(H.atPoint x).twistorEndo a`. -/
theorem twistorSection_eq_twistorEndo (H : SmoothHypercomplexStructure I M)
    (a : EuclideanSpace ℝ (Fin 3)) (x : M) (v : TangentSpace I x) :
    H.twistorSection a x v = (H.atPoint x).twistorEndo a v := by simp

/-- For every unit vector `a ∈ Metric.sphere 0 1`, `J_a = a_0 • I + a_1 • J + a_2 • K` is a smooth
almost complex structure on `M`. -/
@[expose] def twistorStructure (H : SmoothHypercomplexStructure I M)
    (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : SmoothAlmostComplexStructure I M where
  toEndomorphism := H.twistorSection a.val
  square_neg x := ContinuousLinearMap.ext fun v ↦ by
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, neg_apply,
      ContinuousLinearMap.id_apply, H.twistorSection_eq_twistorEndo]
    exact ((H.atPoint x).twistorAlmostComplex a).apply_apply v

@[simp] theorem twistorStructure_toEndomorphism (H : SmoothHypercomplexStructure I M)
    (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (H.twistorStructure a).toEndomorphism = H.twistorSection a.val := rfl

theorem twistorStructure_apply (H : SmoothHypercomplexStructure I M)
    (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (x : M) (v : TangentSpace I x) :
    H.twistorStructure a x v =
      a.val 0 • H.structI x v + a.val 1 • H.structJ x v + a.val 2 • H.structK x v := rfl

@[simp] theorem twistorStructure_almostComplexStructureAt (H : SmoothHypercomplexStructure I M)
    (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (x : M) :
    (H.twistorStructure a).almostComplexStructureAt x = (H.atPoint x).twistorAlmostComplex a := by
  ext v
  rw [SmoothAlmostComplexStructure.almostComplexStructureAt_apply,
    LinearHypercomplexStructure.twistorAlmostComplex_apply]
  exact H.twistorSection_eq_twistorEndo a.val x v
end Basic

section FiniteDimensional
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- Pullback of a `SmoothHypercomplexStructure` along a smooth diffeomorphism `h`. -/
@[expose] def pullback {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
    (h : M ≃ₘ⟮I, I'⟯ N) (H : SmoothHypercomplexStructure I' N) :
    SmoothHypercomplexStructure I M where
  structI := H.structI.pullback h
  structJ := H.structJ.pullback h
  structK := H.structK.pullback h
  comp_structI_structJ x v := by
    apply (h.isInvertible_mfderiv (n := ∞) (x := x) (by simp)).injective
    rw [SmoothAlmostComplexStructure.mfderiv_pullback_apply,
      SmoothAlmostComplexStructure.mfderiv_pullback_apply,
      SmoothAlmostComplexStructure.mfderiv_pullback_apply, H.comp_structI_structJ]

/-- A `SmoothHypercomplexStructure` is **integrable** if `N_I = N_J = N_K = 0`. -/
@[expose] def IsIntegrable (H : SmoothHypercomplexStructure I M) : Prop :=
  H.structI.nijenhuis = 0 ∧ H.structJ.nijenhuis = 0 ∧ H.structK.nijenhuis = 0

@[grind =] theorem isIntegrable_iff {H : SmoothHypercomplexStructure I M} :
    H.IsIntegrable ↔ H.structI.nijenhuis = 0 ∧ H.structJ.nijenhuis = 0 ∧ H.structK.nijenhuis = 0 :=
  Iff.rfl

/-- Cyclic permutation `(I, J, K) ↦ (J, K, I)` preserves integrability. -/
theorem IsIntegrable.cycle {H : SmoothHypercomplexStructure I M} (hH : H.IsIntegrable) :
    H.cycle.IsIntegrable := ⟨hH.2.1, hH.2.2, hH.1⟩

/-- Pulling back an integrable `SmoothHypercomplexStructure` along a smooth diffeomorphism preserves
integrability. -/
theorem IsIntegrable.pullback {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
    (h : M ≃ₘ⟮I, I'⟯ N) {H : SmoothHypercomplexStructure I' N} (hH : H.IsIntegrable) :
    (H.pullback h).IsIntegrable :=
  ⟨SmoothAlmostComplexStructure.nijenhuis_pullback_eq_zero h hH.1,
    SmoothAlmostComplexStructure.nijenhuis_pullback_eq_zero h hH.2.1,
    SmoothAlmostComplexStructure.nijenhuis_pullback_eq_zero h hH.2.2⟩
end FiniteDimensional

section HyperhermitianAndHyperkahler
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- A `SmoothHypercomplexStructure` on `(M, g)` is **hyperhermitian** if `I`, `J`, `K` are
Riemannian-Hermitian. -/
@[expose] def IsHyperhermitian (H : SmoothHypercomplexStructure I M) : Prop :=
  H.structI.IsRiemannianHermitian ∧
    H.structJ.IsRiemannianHermitian ∧ H.structK.IsRiemannianHermitian

@[grind =] theorem isHyperhermitian_iff {H : SmoothHypercomplexStructure I M} :
    H.IsHyperhermitian ↔ H.structI.IsRiemannianHermitian ∧
      H.structJ.IsRiemannianHermitian ∧ H.structK.IsRiemannianHermitian := Iff.rfl

/-- Manifold hyperhermiticity is equivalent to fiberwise `IsHyperhermitian` at every point `x : M`.
-/
theorem isHyperhermitian_iff_forall_atPoint (H : SmoothHypercomplexStructure I M) :
    H.IsHyperhermitian ↔ ∀ x : M, (H.atPoint x).IsHyperhermitian := by
  simp [isHyperhermitian_iff, SmoothAlmostComplexStructure.isRiemannianHermitian_iff,
    LinearHypercomplexStructure.isHyperhermitian_iff, forall_and]

/-- Orthogonality of `structI` and `structJ` forces orthogonality of `structK = structI ∘ structJ`.
-/
theorem isHyperhermitian_of_structI_structJ {H : SmoothHypercomplexStructure I M}
    (hI : H.structI.IsRiemannianHermitian) (hJ : H.structJ.IsRiemannianHermitian) :
    H.IsHyperhermitian :=
  (H.isHyperhermitian_iff_forall_atPoint).mpr fun x ↦
    LinearHypercomplexStructure.isHyperhermitian_of_structI_structJ
      (fun u v ↦ by
        simpa only [atPoint_structI, SmoothAlmostComplexStructure.almostComplexStructureAt_apply]
          using hI x u v)
      (fun u v ↦ by
        simpa only [atPoint_structJ, SmoothAlmostComplexStructure.almostComplexStructureAt_apply]
          using hJ x u v)

/-- Cyclic permutation `(I, J, K) ↦ (J, K, I)` preserves hyperhermiticity. -/
theorem IsHyperhermitian.cycle {H : SmoothHypercomplexStructure I M} (hH : H.IsHyperhermitian) :
    H.cycle.IsHyperhermitian := ⟨hH.2.1, hH.2.2, hH.1⟩

/-- Every unit twistor structure `H.twistorStructure a` on a hyperhermitian manifold is
Riemannian-Hermitian. -/
theorem IsHyperhermitian.isRiemannianHermitian_twistorStructure
    {H : SmoothHypercomplexStructure I M} (hH : H.IsHyperhermitian)
    (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (H.twistorStructure a).IsRiemannianHermitian := fun x u v ↦ by
  have h := ((H.isHyperhermitian_iff_forall_atPoint).mp hH x).inner_twistorAlmostComplex a u v
  rwa [← H.twistorStructure_almostComplexStructureAt a x,
    SmoothAlmostComplexStructure.almostComplexStructureAt_apply,
    SmoothAlmostComplexStructure.almostComplexStructureAt_apply] at h

variable [FiniteDimensional ℝ E]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- A `SmoothHypercomplexStructure` on `(M, g)` is **hyperkähler** if `I`, `J`, `K` are all Kähler
structures (`IsHyperhermitian` and `∇ I = ∇ J = ∇ K = 0`). -/
@[expose] def IsHyperkahler (H : SmoothHypercomplexStructure I M) : Prop :=
  H.structI.IsKahlerStructure ∧ H.structJ.IsKahlerStructure ∧ H.structK.IsKahlerStructure

@[grind =] theorem isHyperkahler_iff {H : SmoothHypercomplexStructure I M} :
    H.IsHyperkahler ↔
      H.structI.IsKahlerStructure ∧ H.structJ.IsKahlerStructure ∧ H.structK.IsKahlerStructure :=
  Iff.rfl

/-- Every hyperkähler structure is hyperhermitian. -/
theorem IsHyperkahler.isHyperhermitian {H : SmoothHypercomplexStructure I M}
    (hHK : H.IsHyperkahler) : H.IsHyperhermitian := ⟨hHK.1.1, hHK.2.1.1, hHK.2.2.1⟩

/-- Cyclic permutation `(I, J, K) ↦ (J, K, I)` preserves hyperkählerity. -/
theorem IsHyperkahler.cycle {H : SmoothHypercomplexStructure I M} (hHK : H.IsHyperkahler) :
    H.cycle.IsHyperkahler := ⟨hHK.2.1, hHK.2.2, hHK.1⟩

/-- On a hyperhermitian manifold, `ω_{J_a} = a_0 • ω_I + a_1 • ω_J + a_2 • ω_K`. -/
theorem IsHyperhermitian.fundamentalTwoForm_twistorStructure
    {H : SmoothHypercomplexStructure I M} (hH : H.IsHyperhermitian)
    (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (H.twistorStructure a).fundamentalTwoForm = a.val 0 • H.structI.fundamentalTwoForm +
      a.val 1 • H.structJ.fundamentalTwoForm + a.val 2 • H.structK.fundamentalTwoForm :=
  SmoothBundleForm.ext_eval₂ fun x u v ↦ by
    rw [(hH.isRiemannianHermitian_twistorStructure a).fundamentalTwoForm_eval₂_eq,
      twistorStructure_apply, inner_add_left, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left, SmoothBundleForm.eval₂_add,
      SmoothBundleForm.eval₂_add, SmoothForm.eval₂_smul, SmoothForm.eval₂_smul,
      SmoothForm.eval₂_smul, hH.1.fundamentalTwoForm_eval₂_eq, hH.2.1.fundamentalTwoForm_eval₂_eq,
      hH.2.2.fundamentalTwoForm_eval₂_eq, smul_eq_mul, smul_eq_mul, smul_eq_mul]

/-! ### Hitchin's hyperkähler integrability theorem and twistor Kähler spheres -/

/-- **Hitchin's exterior-derivative Nijenhuis formula** (vector-field form): for `V, W, U`
differentiable at `x` on a hyperhermitian manifold,
`dω_J(V, W, U)_x - dω_J(I V, I W, U)_x - dω_K(I V, W, U)_x - dω_K(V, I W, U)_x =
⟪J_x (N_I(V_x, W_x)), U_x⟫`. -/
theorem IsHyperhermitian.mextDeriv_nijenhuis_vectorField
    {H : SmoothHypercomplexStructure I M} (hH : H.IsHyperhermitian)
    {V W U : Π y : M, TangentSpace I y} {x : M}
    (hV : MDiffAt (T% V) x) (hW : MDiffAt (T% W) x) (hU : MDiffAt (T% U) x) :
    mextDeriv H.structJ.fundamentalTwoForm.val x ![V x, W x, U x] -
        mextDeriv H.structJ.fundamentalTwoForm.val x ![H.structI x (V x), H.structI x (W x), U x] -
        mextDeriv H.structK.fundamentalTwoForm.val x ![H.structI x (V x), W x, U x] -
        mextDeriv H.structK.fundamentalTwoForm.val x ![V x, H.structI x (W x), U x] =
      ⟪H.structJ x (H.structI.nijenhuis x (V x) (W x)), U x⟫ := by
  let IV : Π y : M, TangentSpace I y := fun y ↦ H.structI y (V y)
  let IW : Π y : M, TangentSpace I y := fun y ↦ H.structI y (W y)
  have hIV : MDiffAt (T% IV) x := H.structI.mdifferentiableAt_apply hV
  have hIW : MDiffAt (T% IW) x := H.structI.mdifferentiableAt_apply hW
  have hd1 := mextDeriv_apply_two (H.structJ.fundamentalTwoForm.mdifferentiableAt x) hV hW hU
  have hd2 := mextDeriv_apply_two (H.structJ.fundamentalTwoForm.mdifferentiableAt x) hIV hIW hU
  have hd3 := mextDeriv_apply_two (H.structK.fundamentalTwoForm.mdifferentiableAt x) hIV hW hU
  have hd4 := mextDeriv_apply_two (H.structK.fundamentalTwoForm.mdifferentiableAt x) hV hIW hU
  have heJ (A B : Π y : M, TangentSpace I y) :
      (fun y ↦ H.structJ.fundamentalTwoForm.val y ![A y, B y]) = fun y ↦ ⟪H.structJ y (A y), B y⟫ :=
    funext fun y ↦ (SmoothBundleForm.eval₂_apply _ y (A y) (B y)).symm.trans
      (hH.2.1.fundamentalTwoForm_eval₂_eq y (A y) (B y))
  have heK (A B : Π y : M, TangentSpace I y) :
      (fun y ↦ H.structK.fundamentalTwoForm.val y ![A y, B y]) = fun y ↦ ⟪H.structK y (A y), B y⟫ :=
    funext fun y ↦ (SmoothBundleForm.eval₂_apply _ y (A y) (B y)).symm.trans
      (hH.2.2.fundamentalTwoForm_eval₂_eq y (A y) (B y))
  rw [heJ, heJ, heJ, ← SmoothBundleForm.eval₂_apply, ← SmoothBundleForm.eval₂_apply,
    ← SmoothBundleForm.eval₂_apply, hH.2.1.fundamentalTwoForm_eval₂_eq,
    hH.2.1.fundamentalTwoForm_eval₂_eq, hH.2.1.fundamentalTwoForm_eval₂_eq] at hd1 hd2
  rw [heK, heK, heK, ← SmoothBundleForm.eval₂_apply, ← SmoothBundleForm.eval₂_apply,
    ← SmoothBundleForm.eval₂_apply, hH.2.2.fundamentalTwoForm_eval₂_eq,
    hH.2.2.fundamentalTwoForm_eval₂_eq, hH.2.2.fundamentalTwoForm_eval₂_eq] at hd3 hd4
  have hf1 : (fun y ↦ ⟪H.structK y (IW y), U y⟫) = fun y ↦ ⟪H.structJ y (W y), U y⟫ :=
    funext fun y ↦ by rw [show IW y = H.structI y (W y) from rfl, H.structK_apply_structI]
  have hf2 : (fun y ↦ ⟪H.structK y (IV y), U y⟫) = fun y ↦ ⟪H.structJ y (V y), U y⟫ :=
    funext fun y ↦ by rw [show IV y = H.structI y (V y) from rfl, H.structK_apply_structI]
  have hf3 : (fun y ↦ ⟪H.structJ y (IW y), U y⟫) = -fun y ↦ ⟪H.structK y (W y), U y⟫ :=
    funext fun y ↦ by
      rw [show IW y = H.structI y (W y) from rfl, H.structJ_apply_structI, inner_neg_left]; rfl
  have hf4 : (fun y ↦ ⟪H.structJ y (IV y), U y⟫) = -fun y ↦ ⟪H.structK y (V y), U y⟫ :=
    funext fun y ↦ by
      rw [show IV y = H.structI y (V y) from rfl, H.structJ_apply_structI, inner_neg_left]; rfl
  have hf5 : (fun y ↦ ⟪H.structJ y (IV y), IW y⟫) = -fun y ↦ ⟪H.structJ y (V y), W y⟫ :=
    funext fun y ↦ by
      rw [show IV y = H.structI y (V y) from rfl, show IW y = H.structI y (W y) from rfl,
        H.structJ_apply_structI, inner_neg_left, hH.1.inner_apply_right, H.structI_apply_structK,
        inner_neg_left, _root_.neg_neg]; rfl
  have hf6 : (fun y ↦ ⟪H.structK y (IV y), W y⟫) = fun y ↦ ⟪H.structJ y (V y), W y⟫ :=
    funext fun y ↦ by rw [show IV y = H.structI y (V y) from rfl, H.structK_apply_structI]
  have hf7 : (fun y ↦ ⟪H.structK y (V y), IW y⟫) = fun y ↦ ⟪H.structJ y (V y), W y⟫ :=
    funext fun y ↦ by
      rw [show IW y = H.structI y (W y) from rfl, hH.1.inner_apply_right, H.structI_apply_structK,
        inner_neg_left, _root_.neg_neg]
  rw [hf3, hf4, hf5, mvfderiv_neg, mvfderiv_neg, mvfderiv_neg, FunLike.coe_neg, FunLike.coe_neg,
    FunLike.coe_neg, Pi.neg_apply, Pi.neg_apply, Pi.neg_apply] at hd2
  rw [hf2, hf6] at hd3; rw [hf1, hf7] at hd4
  have hb1 : ⟪H.structJ x (mlieBracket I IV U x), IW x⟫ =
      -⟪H.structK x (mlieBracket I IV U x), W x⟫ := by
    rw [show IW x = H.structI x (W x) from rfl, hH.1.inner_apply_right, H.structI_apply_structJ]
  have hb2 : ⟪H.structJ x (mlieBracket I IW U x), IV x⟫ =
      -⟪H.structK x (mlieBracket I IW U x), V x⟫ := by
    rw [show IV x = H.structI x (V x) from rfl, hH.1.inner_apply_right, H.structI_apply_structJ]
  have hb3 : ⟪H.structK x (mlieBracket I W U x), IV x⟫ =
      ⟪H.structJ x (mlieBracket I W U x), V x⟫ := by
    rw [show IV x = H.structI x (V x) from rfl, hH.1.inner_apply_right, H.structI_apply_structK,
      inner_neg_left, _root_.neg_neg]
  have hb4 : ⟪H.structK x (mlieBracket I V U x), IW x⟫ =
      ⟪H.structJ x (mlieBracket I V U x), W x⟫ := by
    rw [show IW x = H.structI x (W x) from rfl, hH.1.inner_apply_right, H.structI_apply_structK,
      inner_neg_left, _root_.neg_neg]
  rw [hb1, hb2] at hd2; rw [hb3] at hd3; rw [hb4] at hd4
  have hN := H.structI.nijenhuis_apply hV hW
  change H.structI.nijenhuis x (V x) (W x) = mlieBracket I IV IW x - mlieBracket I V W x -
    H.structI x (mlieBracket I IV W x) - H.structI x (mlieBracket I V IW x) at hN
  have hJN : ⟪H.structJ x (H.structI.nijenhuis x (V x) (W x)), U x⟫ =
      ⟪H.structJ x (mlieBracket I IV IW x), U x⟫ - ⟪H.structJ x (mlieBracket I V W x), U x⟫ +
      ⟪H.structK x (mlieBracket I IV W x), U x⟫ + ⟪H.structK x (mlieBracket I V IW x), U x⟫ := by
    rw [hN]
    have hmap (a b : TangentSpace I x) : H.structJ x (a - b) = H.structJ x a - H.structJ x b :=
      (H.structJ.toEndomorphism x).map_sub a b
    rw [hmap, hmap, hmap, H.structJ_apply_structI, H.structJ_apply_structI, inner_sub_left,
      inner_sub_left, inner_sub_left, inner_neg_left, inner_neg_left]; ring
  change mextDeriv H.structJ.fundamentalTwoForm.val x ![V x, W x, U x] -
    mextDeriv H.structJ.fundamentalTwoForm.val x ![IV x, IW x, U x] -
    mextDeriv H.structK.fundamentalTwoForm.val x ![IV x, W x, U x] -
    mextDeriv H.structK.fundamentalTwoForm.val x ![V x, IW x, U x] = _
  linarith

/-- **Hitchin's exterior-derivative Nijenhuis formula** (pointwise tangent-vector form):
`dω_J(v, w, u) - dω_J(I_x v, I_x w, u) - dω_K(I_x v, w, u) - dω_K(v, I_x w, u) =
⟪J_x (N_I(v, w)), u⟫`. -/
theorem IsHyperhermitian.mextDeriv_nijenhuis_identity
    {H : SmoothHypercomplexStructure I M} (hH : H.IsHyperhermitian)
    (x : M) (v w u : TangentSpace I x) :
    mextDeriv H.structJ.fundamentalTwoForm.val x ![v, w, u] -
        mextDeriv H.structJ.fundamentalTwoForm.val x ![H.structI x v, H.structI x w, u] -
        mextDeriv H.structK.fundamentalTwoForm.val x ![H.structI x v, w, u] -
        mextDeriv H.structK.fundamentalTwoForm.val x ![v, H.structI x w, u] =
      ⟪H.structJ x (H.structI.nijenhuis x v w), u⟫ := by
  simpa only [extend_apply_self] using hH.mextDeriv_nijenhuis_vectorField
    (mdifferentiableAt_extend I E v) (mdifferentiableAt_extend I E w)
    (mdifferentiableAt_extend I E u)

/-- Closedness of `ω_J` and `ω_K` on a hyperhermitian manifold forces `H.structI.nijenhuis = 0`. -/
theorem IsHyperhermitian.nijenhuis_structI_eq_zero_of_isClosed
    {H : SmoothHypercomplexStructure I M} (hH : H.IsHyperhermitian)
    (hJ : H.structJ.fundamentalTwoForm.IsClosed) (hK : H.structK.fundamentalTwoForm.IsClosed) :
    H.structI.nijenhuis = 0 := by
  ext x v w
  have hid := hH.mextDeriv_nijenhuis_identity x v w (H.structJ x (H.structI.nijenhuis x v w))
  rw [(SmoothForm.isClosed_def _).mp hJ, (SmoothForm.isClosed_def _).mp hK] at hid
  simp only [Pi.zero_apply, FunLike.coe_zero, sub_zero,
    real_inner_self_eq_norm_sq] at hid
  have h0 : H.structJ x (H.structI.nijenhuis x v w) = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp hid.symm)
  exact H.structJ.injective x (h0.trans (H.structJ.toEndomorphism x).map_zero.symm)

/-- **Hitchin's integrability lemma**: if `ω_I`, `ω_J`, `ω_K` are closed on a hyperhermitian
manifold, then `N_I = N_J = N_K = 0` (`H.IsIntegrable`). -/
theorem IsHyperhermitian.isIntegrable_of_isClosed
    {H : SmoothHypercomplexStructure I M} (hH : H.IsHyperhermitian)
    (hI : H.structI.fundamentalTwoForm.IsClosed) (hJ : H.structJ.fundamentalTwoForm.IsClosed)
    (hK : H.structK.fundamentalTwoForm.IsClosed) : H.IsIntegrable :=
  ⟨hH.nijenhuis_structI_eq_zero_of_isClosed hJ hK,
    hH.cycle.nijenhuis_structI_eq_zero_of_isClosed hK hI,
    hH.cycle.cycle.nijenhuis_structI_eq_zero_of_isClosed hI hJ⟩

/-- **Hitchin's hyperkähler integrability theorem**: a hyperhermitian structure `H` on `(M, g)` is
hyperkähler (`∇ I = ∇ J = ∇ K = 0`) iff `ω_I`, `ω_J`, `ω_K` are exterior closed. -/
theorem IsHyperhermitian.isHyperkahler_iff_isClosed
    {H : SmoothHypercomplexStructure I M} (hH : H.IsHyperhermitian) :
    H.IsHyperkahler ↔ H.structI.fundamentalTwoForm.IsClosed ∧
      H.structJ.fundamentalTwoForm.IsClosed ∧ H.structK.fundamentalTwoForm.IsClosed := by
  refine ⟨fun ⟨hKI, hKJ, hKK⟩ ↦ ⟨hKI.isClosed_fundamentalTwoForm, hKJ.isClosed_fundamentalTwoForm,
    hKK.isClosed_fundamentalTwoForm⟩, fun ⟨hcI, hcJ, hcK⟩ ↦ ?_⟩
  obtain ⟨hNI, hNJ, hNK⟩ := hH.isIntegrable_of_isClosed hcI hcJ hcK
  exact ⟨(hH.1.isKahlerStructure_iff_isClosed_and_nijenhuis_eq_zero).mpr ⟨hcI, hNI⟩,
    (hH.2.1.isKahlerStructure_iff_isClosed_and_nijenhuis_eq_zero).mpr ⟨hcJ, hNJ⟩,
    (hH.2.2.isKahlerStructure_iff_isClosed_and_nijenhuis_eq_zero).mpr ⟨hcK, hNK⟩⟩

/-- Every hyperkähler structure is automatically integrable (`N_I = N_J = N_K = 0`). -/
theorem IsHyperkahler.isIntegrable {H : SmoothHypercomplexStructure I M} (hHK : H.IsHyperkahler) :
    H.IsIntegrable :=
  ⟨hHK.1.nijenhuis_eq_zero, hHK.2.1.nijenhuis_eq_zero, hHK.2.2.nijenhuis_eq_zero⟩

/-- **Twistor two-sphere of Kähler structures**: on a hyperkähler manifold `(M, g, H)`, every unit
twistor structure `J_a = H.twistorStructure a` (`a ∈ S²`) is a Kähler structure (`∇ J_a = 0`). -/
theorem IsHyperkahler.isKahlerStructure_twistorStructure
    {H : SmoothHypercomplexStructure I M} (hHK : H.IsHyperkahler)
    (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (H.twistorStructure a).IsKahlerStructure := by
  let cov := leviCivitaConnection I M
  refine ⟨hHK.isHyperhermitian.isRiemannianHermitian_twistorStructure a, fun x u v ↦ ?_⟩
  have hIm := H.structI.toEndomorphism.contMDiff.mdifferentiableAt (x := x) (by simp)
  have hJm := H.structJ.toEndomorphism.contMDiff.mdifferentiableAt (x := x) (by simp)
  have hKm := H.structK.toEndomorphism.contMDiff.mdifferentiableAt (x := x) (by simp)
  have hc (c : ℝ) : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun _ : M ↦ c) x :=
    (contMDiffAt_const (c := c)).mdifferentiableAt (n := ∞) (by simp)
  have hsmul (c : ℝ) {A : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z)}
      (hAm : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (A y)) x)
      (hA0 : cov.hom cov A x u v = 0) : cov.hom cov ((fun _ : M ↦ c) • A) x u v = 0 := by
    have hl := (cov.hom cov).isCovariantDerivativeOnUniv.leibniz hAm (hc c)
    have hd0 : mvfderiv I (fun _ : M ↦ c) x u = 0 := by simp [mvfderiv_const]
    have happ := congrArg (fun L :
      TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x ↦ L u v) hl
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, hd0, zero_smul,
      add_zero, hA0, smul_zero] at happ
    exact happ
  have h01m := (a.val 0 • H.structI.toEndomorphism +
    a.val 1 • H.structJ.toEndomorphism).contMDiff.mdifferentiableAt (x := x) (by simp)
  have hsec : (⇑(H.twistorStructure a).toEndomorphism :
      Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y) =
      ⇑(a.val 0 • H.structI.toEndomorphism + a.val 1 • H.structJ.toEndomorphism) +
        (fun _ : M ↦ a.val 2) • ⇑H.structK.toEndomorphism := by ext y w; rfl
  have hsec01 : (⇑(a.val 0 • H.structI.toEndomorphism + a.val 1 • H.structJ.toEndomorphism) :
      Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y) =
      (fun _ : M ↦ a.val 0) • ⇑H.structI.toEndomorphism +
        (fun _ : M ↦ a.val 1) • ⇑H.structJ.toEndomorphism := by ext y w; rfl
  have happ1 := congrArg (fun L :
      TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x ↦ L u v)
    ((cov.hom cov).isCovariantDerivativeOnUniv.add h01m ((hc (a.val 2)).smul_section hKm))
  have happ2 := congrArg (fun L :
      TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x ↦ L u v)
    ((cov.hom cov).isCovariantDerivativeOnUniv.add
      ((hc (a.val 0)).smul_section hIm) ((hc (a.val 1)).smul_section hJm))
  simp only [add_apply] at happ1 happ2
  change ((cov.hom cov) ⇑(H.twistorStructure a).toEndomorphism x u) v = 0
  rw [hsec, happ1, hsec01, happ2, hsmul (a.val 0) hIm (hHK.1.2 x u v),
    hsmul (a.val 1) hJm (hHK.2.1.2 x u v), hsmul (a.val 2) hKm
        (hHK.2.2.2 x u v), add_zero, add_zero]

/-- Every twistor almost complex structure on a hyperkähler manifold has vanishing Nijenhuis
tensor. -/
theorem IsHyperkahler.nijenhuis_twistorStructure_eq_zero
    {H : SmoothHypercomplexStructure I M} (hHK : H.IsHyperkahler)
    (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (H.twistorStructure a).nijenhuis = 0 :=
  (hHK.isKahlerStructure_twistorStructure a).nijenhuis_eq_zero

/-- The fundamental two-form of every twistor structure on a hyperkähler manifold is closed. -/
theorem IsHyperkahler.isClosed_fundamentalTwoForm_twistorStructure
    {H : SmoothHypercomplexStructure I M} (hHK : H.IsHyperkahler)
    (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (H.twistorStructure a).fundamentalTwoForm.IsClosed :=
  (hHK.isKahlerStructure_twistorStructure a).isClosed_fundamentalTwoForm

/-- The fundamental two-form of every twistor structure on a hyperkähler manifold is symplectic. -/
theorem IsHyperkahler.isSymplectic_fundamentalTwoForm_twistorStructure
    {H : SmoothHypercomplexStructure I M} (hHK : H.IsHyperkahler)
    (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (H.twistorStructure a).fundamentalTwoForm.IsSymplectic :=
  (hHK.isKahlerStructure_twistorStructure a).isSymplectic_fundamentalTwoForm
end HyperhermitianAndHyperkahler
end SmoothHypercomplexStructure

/-! ### Constant hypercomplex structures on normed spaces and flat/conformal quaternionic models -/
section ConstantAndModels

/-- Every constant smooth almost complex structure `Jc.constSmooth` on a finite-dimensional real
normed space `V` has vanishing Nijenhuis tensor. -/
@[simp] theorem AlmostComplexStructure.nijenhuis_constSmooth_hyperkahler {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (Jc : AlmostComplexStructure V) (x : V) :
    Jc.constSmooth.nijenhuis x = 0 :=
  congrFun Jc.nijenhuis_constSmooth x

/-- A linear hypercomplex structure on a finite-dimensional real normed space `V` induces a
constant `SmoothHypercomplexStructure` on `V`. -/
@[expose] def LinearHypercomplexStructure.constSmooth {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (H : LinearHypercomplexStructure V) :
    SmoothHypercomplexStructure 𝓘(ℝ, V) V where
  structI := H.structI.constSmooth
  structJ := H.structJ.constSmooth
  structK := H.structK.constSmooth
  comp_structI_structJ x v := by
    apply (NormedSpace.fromTangentSpace x).injective
    rw [AlmostComplexStructure.fromTangentSpace_constSmooth_apply,
      AlmostComplexStructure.fromTangentSpace_constSmooth_apply,
      AlmostComplexStructure.fromTangentSpace_constSmooth_apply, H.structI_apply_structJ]

@[simp] theorem LinearHypercomplexStructure.constSmooth_atPoint {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (H : LinearHypercomplexStructure V) (x : V) :
    H.constSmooth.atPoint x = H :=
  LinearHypercomplexStructure.ext (H.structI.constSmooth_almostComplexStructureAt x)
    (H.structJ.constSmooth_almostComplexStructureAt x)
    (H.structK.constSmooth_almostComplexStructureAt x)

/-- Every constant `SmoothHypercomplexStructure` on `V` is integrable (`N_I = N_J = N_K = 0`). -/
theorem LinearHypercomplexStructure.isIntegrable_constSmooth {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (H : LinearHypercomplexStructure V) :
    H.constSmooth.IsIntegrable :=
  ⟨H.structI.nijenhuis_constSmooth, H.structJ.nijenhuis_constSmooth,
    H.structK.nijenhuis_constSmooth⟩

/-- On a finite-dimensional real inner product space `V` with its standard metric, a hyperhermitian
constant `LinearHypercomplexStructure` is hyperkähler (`IsHyperkahler`). -/
theorem LinearHypercomplexStructure.IsHyperhermitian.isHyperkahler_constSmooth {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {H : LinearHypercomplexStructure V} (hH : H.IsHyperhermitian) :
    H.constSmooth.IsHyperkahler := by
  have hHerm : H.constSmooth.IsHyperhermitian := by
    refine SmoothHypercomplexStructure.isHyperhermitian_of_structI_structJ
      (fun x u v ↦ ?_) (fun x u v ↦ ?_)
    · change ⟪NormedSpace.fromTangentSpace x (H.structI.constSmooth x u),
        NormedSpace.fromTangentSpace x (H.structI.constSmooth x v)⟫ = _
      rw [AlmostComplexStructure.fromTangentSpace_constSmooth_apply,
        AlmostComplexStructure.fromTangentSpace_constSmooth_apply, hH.inner_structI]; rfl
    · change ⟪NormedSpace.fromTangentSpace x (H.structJ.constSmooth x u),
        NormedSpace.fromTangentSpace x (H.structJ.constSmooth x v)⟫ = _
      rw [AlmostComplexStructure.fromTangentSpace_constSmooth_apply,
        AlmostComplexStructure.fromTangentSpace_constSmooth_apply, hH.inner_structJ]; rfl
  have hFormEq (Jc : AlmostComplexStructure V) (hJc : Jc.constSmooth.IsRiemannianHermitian)
      (hOrth : ∀ a b : V, ⟪Jc a, Jc b⟫ = ⟪a, b⟫) :
      Jc.constSmooth.fundamentalTwoForm = SmoothTwoForm.const
        ((innerSL ℝ (E := V)).comp (LinearMap.toContinuousLinearMap Jc.toLinearMap)) := by
    have hAlt (w : V) : ⟪Jc w, w⟫ = 0 := by
      have h := hOrth w (Jc w); rw [Jc.apply_apply, inner_neg_right] at h
      linarith [real_inner_comm w (Jc w)]
    refine SmoothBundleForm.ext_eval₂ fun x u v ↦ ?_
    rw [hJc.fundamentalTwoForm_eval₂_eq,
      SmoothTwoForm.const_apply _ (fun w ↦ by simpa using hAlt w) x u v]
    have hinner : ⟪Jc.constSmooth x u, v⟫ =
        ⟪NormedSpace.fromTangentSpace x (Jc.constSmooth x u),
          NormedSpace.fromTangentSpace x v⟫ := rfl
    rw [hinner, Jc.fromTangentSpace_constSmooth_apply]; simp
  rw [hHerm.isHyperkahler_iff_isClosed]
  exact ⟨(hFormEq H.structI hHerm.1 hH.inner_structI).symm ▸ SmoothTwoForm.isClosed_const _,
    (hFormEq H.structJ hHerm.2.1 hH.inner_structJ).symm ▸ SmoothTwoForm.isClosed_const _,
    (hFormEq H.structK hHerm.2.2 hH.inner_structK).symm ▸ SmoothTwoForm.isClosed_const _⟩

/-- Canonical left-multiplication constant smooth hypercomplex structure on
`PiLp 2 (fun _ : ι ↦ ℍ)`. -/
@[expose] def flatLeftQuatHypercomplex (ι : Type*) [Fintype ι] :
    SmoothHypercomplexStructure 𝓘(ℝ, PiLp 2 fun _ : ι ↦ ℍ) (PiLp 2 fun _ : ι ↦ ℍ) :=
  (leftQuatHypercomplex ι).constSmooth

/-- Canonical opposite right-multiplication constant smooth hypercomplex structure on
`PiLp 2 (fun _ : ι ↦ ℍ)`. -/
@[expose] def flatRightQuatHypercomplex (ι : Type*) [Fintype ι] :
    SmoothHypercomplexStructure 𝓘(ℝ, PiLp 2 fun _ : ι ↦ ℍ) (PiLp 2 fun _ : ι ↦ ℍ) :=
  (rightQuatHypercomplex ι).constSmooth

/-- Left multiplication by `(i, j, k)` on flat `PiLp 2 (fun _ : ι ↦ ℍ)` is hyperkähler. -/
theorem isHyperkahler_flatLeftQuatHypercomplex (ι : Type*) [Fintype ι] :
    (flatLeftQuatHypercomplex ι).IsHyperkahler :=
  (leftQuatHypercomplex_isHyperhermitian ι).isHyperkahler_constSmooth

/-- Opposite right multiplication by `(-i, -j, -k)` on flat `PiLp 2 (fun _ : ι ↦ ℍ)` is
hyperkähler. -/
theorem isHyperkahler_flatRightQuatHypercomplex (ι : Type*) [Fintype ι] :
    (flatRightQuatHypercomplex ι).IsHyperkahler :=
  (rightQuatHypercomplex_isHyperhermitian ι).isHyperkahler_constSmooth

/-- Conformally rescaled smooth Riemannian metric `(1 + ‖q‖ ^ 2) • g_ℍ` on `ℍ`. -/
def conformalQuatMetric :
    ContMDiffRiemannianMetric 𝓘(ℝ, ℍ) ∞ ℍ (fun x : ℍ ↦ TangentSpace 𝓘(ℝ, ℍ) x) :=
  (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
    (IB := 𝓘(ℝ, ℍ)) (n := ∞) (F := ℍ) (V := fun x : ℍ ↦ TangentSpace 𝓘(ℝ, ℍ) x)).rescale
    (fun q ↦ 1 + ‖q‖ ^ 2) (contMDiff_const.add (contDiff_norm_sq ℝ (E := ℍ)).contMDiff)
    (fun q ↦ by positivity)

@[simp] theorem conformalQuatMetric_inner (q : ℍ) (u v : TangentSpace 𝓘(ℝ, ℍ) q) :
    conformalQuatMetric.inner q u v = (1 + ‖q‖ ^ 2) * ⟪u, v⟫ := by
  rw [conformalQuatMetric, ContMDiffRiemannianMetric.rescale_inner,
    ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner]
  rfl

/-- Left-multiplication smooth hypercomplex structure transported to
`WithMetric conformalQuatMetric`. -/
@[expose] def conformalQuatHypercomplex :
    SmoothHypercomplexStructure 𝓘(ℝ, ℍ) (WithMetric conformalQuatMetric) :=
  quatHypercomplex.constSmooth.pullback (WithMetric.diffeomorph conformalQuatMetric ∞)

/-- `conformalQuatHypercomplex` is integrable (`N_I = N_J = N_K = 0`). -/
theorem isIntegrable_conformalQuatHypercomplex : conformalQuatHypercomplex.IsIntegrable :=
  quatHypercomplex.isIntegrable_constSmooth.pullback (WithMetric.diffeomorph conformalQuatMetric ∞)

private lemma fromTangentSpace_mfderiv_ofWithMetric_pullback (Jc : AlmostComplexStructure ℍ)
    (x : WithMetric conformalQuatMetric) (u : TangentSpace 𝓘(ℝ, ℍ) x) :
    NormedSpace.fromTangentSpace x.ofWithMetric
      (mfderiv 𝓘(ℝ, ℍ) 𝓘(ℝ, ℍ) WithMetric.ofWithMetric x
        ((Jc.constSmooth.pullback (WithMetric.diffeomorph conformalQuatMetric ∞)) x u)) =
      Jc (NormedSpace.fromTangentSpace x.ofWithMetric
        (mfderiv 𝓘(ℝ, ℍ) 𝓘(ℝ, ℍ) WithMetric.ofWithMetric x u)) := by
  have h1 := SmoothAlmostComplexStructure.mfderiv_pullback_apply
    (WithMetric.diffeomorph conformalQuatMetric ∞) Jc.constSmooth x u
  have hcoe : ⇑(WithMetric.diffeomorph conformalQuatMetric ∞) = WithMetric.ofWithMetric :=
    WithMetric.coe_diffeomorph ∞
  rw [← Jc.fromTangentSpace_constSmooth_apply x.ofWithMetric]
  exact (congrArg (fun f : WithMetric conformalQuatMetric → ℍ ↦
    NormedSpace.fromTangentSpace (f x) (mfderiv 𝓘(ℝ, ℍ) 𝓘(ℝ, ℍ) f x _)) hcoe.symm).trans
    ((congrArg (NormedSpace.fromTangentSpace _) h1).trans
      (congrArg (fun f : WithMetric conformalQuatMetric → ℍ ↦
        NormedSpace.fromTangentSpace (f x)
          (Jc.constSmooth (f x) (mfderiv 𝓘(ℝ, ℍ) 𝓘(ℝ, ℍ) f x u))) hcoe))

/-- `conformalQuatHypercomplex` is hyperhermitian with respect to `(1 + ‖q‖ ^ 2) • g_ℍ`. -/
theorem isHyperhermitian_conformalQuatHypercomplex :
    conformalQuatHypercomplex.IsHyperhermitian := by
  have hQ := quatHypercomplex_isHyperhermitian
  have hOrth (Jc : AlmostComplexStructure ℍ) (hJc : ∀ a b : ℍ, ⟪Jc a, Jc b⟫ = ⟪a, b⟫) :
      SmoothAlmostComplexStructure.IsRiemannianHermitian
        (Jc.constSmooth.pullback (WithMetric.diffeomorph conformalQuatMetric ∞)) := fun x u v ↦ by
    rw [WithMetric.inner_def, WithMetric.inner_def, conformalQuatMetric_inner,
      conformalQuatMetric_inner]
    refine congrArg ((1 + ‖x.ofWithMetric‖ ^ 2) * ·) ?_
    change ⟪NormedSpace.fromTangentSpace x.ofWithMetric
        (mfderiv 𝓘(ℝ, ℍ) 𝓘(ℝ, ℍ) WithMetric.ofWithMetric x _),
      NormedSpace.fromTangentSpace x.ofWithMetric
        (mfderiv 𝓘(ℝ, ℍ) 𝓘(ℝ, ℍ) WithMetric.ofWithMetric x _)⟫ = _
    rw [fromTangentSpace_mfderiv_ofWithMetric_pullback Jc x u,
      fromTangentSpace_mfderiv_ofWithMetric_pullback Jc x v]
    exact hJc _ _
  exact SmoothHypercomplexStructure.isHyperhermitian_of_structI_structJ
    (hOrth quatHypercomplex.structI hQ.inner_structI)
    (hOrth quatHypercomplex.structJ hQ.inner_structJ)

/-- `conformalQuatHypercomplex` on `(ℍ, (1 + ‖q‖ ^ 2) g_ℍ)` is **not** hyperkähler. -/
theorem not_isHyperkahler_conformalQuatHypercomplex :
    ¬ conformalQuatHypercomplex.IsHyperkahler := by
  intro hHK
  let φ := conformalQuatHypercomplex.structI.fundamentalTwoForm
  have hφ (x : WithMetric conformalQuatMetric) (u v : TangentSpace 𝓘(ℝ, ℍ) x) :
      φ.eval₂ x u v = (1 + ‖x.ofWithMetric‖ ^ 2) *
        quatHypercomplex.fundamentalForm (WithLp.toLp 2 ![1, 0, 0])
          (NormedSpace.fromTangentSpace x.ofWithMetric
            (mfderiv 𝓘(ℝ, ℍ) 𝓘(ℝ, ℍ) WithMetric.ofWithMetric x u))
          (NormedSpace.fromTangentSpace x.ofWithMetric
            (mfderiv 𝓘(ℝ, ℍ) 𝓘(ℝ, ℍ) WithMetric.ofWithMetric x v)) := by
    rw [isHyperhermitian_conformalQuatHypercomplex.1.fundamentalTwoForm_eval₂_eq,
      WithMetric.inner_def, conformalQuatMetric_inner]
    congr 1
    change ⟪NormedSpace.fromTangentSpace x.ofWithMetric
        (mfderiv 𝓘(ℝ, ℍ) 𝓘(ℝ, ℍ) WithMetric.ofWithMetric x
          ((quatHypercomplex.structI.constSmooth.pullback
            (WithMetric.diffeomorph conformalQuatMetric ∞)) x u)),
      NormedSpace.fromTangentSpace x.ofWithMetric
        (mfderiv 𝓘(ℝ, ℍ) 𝓘(ℝ, ℍ) WithMetric.ofWithMetric x v)⟫ = _
    rw [fromTangentSpace_mfderiv_ofWithMetric_pullback quatHypercomplex.structI x u]
    simp
  have hf_deriv : fderiv ℝ (fun q : ℍ ↦ 1 + ‖q‖ ^ 2) 1 1 = 2 := by
    have hfn : (fun q : ℍ ↦ 1 + ‖q‖ ^ 2) = ((fun _ : ℍ ↦ (1 : ℝ)) + fun t : ℍ ↦ ⟪id t, id t⟫) :=
      funext fun q ↦ congrArg (1 + ·) (real_inner_self_eq_norm_sq q).symm
    have hd := (hasFDerivAt_const (1 : ℝ) (1 : ℍ)).add
      ((hasFDerivAt_id (1 : ℍ)).inner ℝ (hasFDerivAt_id (1 : ℍ)))
    rw [hfn]; refine (congrArg (fun L : ℍ →L[ℝ] ℝ ↦ L 1) hd.fderiv).trans ?_
    simp only [zero_add, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, fderivInnerCLM_apply, id_eq, Quaternion.inner_self]
    norm_num [Quaternion.normSq_def']
  let ψ := SmoothForm.mpullback (WithMetric.toWithMetric conformalQuatMetric)
    WithMetric.contMDiff_toWithMetric φ
  have hpull_closed : ψ.IsClosed :=
    hHK.1.isClosed_fundamentalTwoForm.mpullback _ WithMetric.contMDiff_toWithMetric
  have hψ (q : ℍ) (u v : TangentSpace 𝓘(ℝ, ℍ) q) : ψ.eval₂ q u v =
      (1 + ‖q‖ ^ 2) * quatHypercomplex.fundamentalForm (WithLp.toLp 2 ![1, 0, 0])
        (NormedSpace.fromTangentSpace q u) (NormedSpace.fromTangentSpace q v) := by
    change SmoothBundleForm.eval₂ (SmoothForm.mpullback
      (WithMetric.toWithMetric conformalQuatMetric) WithMetric.contMDiff_toWithMetric φ) q u v = _
    rw [SmoothForm.eval₂_mpullback, hφ, WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric,
      WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric]
  let C (a : ℍ) : Π q : ℍ, TangentSpace 𝓘(ℝ, ℍ) q := fun q ↦ (NormedSpace.fromTangentSpace q).symm a
  have hC (a : ℍ) : MDifferentiableAt 𝓘(ℝ, ℍ) (𝓘(ℝ, ℍ).tangent)
      (fun y : ℍ ↦ (C a y : TangentBundle 𝓘(ℝ, ℍ) ℍ)) (1 : ℍ) :=
    ((contMDiffAt_vectorSpace_iff_contDiffAt (𝕜 := ℝ) (V := C a) (x := (1 : ℍ)) (n := 1)).mpr
      contDiffAt_const).mdifferentiableAt one_ne_zero
  have hd := mextDeriv_apply_two (ψ.mdifferentiableAt (1 : ℍ))
    (hC 1) (hC ⟨0, 0, 1, 0⟩) (hC ⟨0, 0, 0, 1⟩)
  have hbr (a b : ℍ) : mlieBracket 𝓘(ℝ, ℍ) (C a) (C b) 1 = 0 := mlieBracket_const_model_space a b 1
  have hz (u : TangentSpace 𝓘(ℝ, ℍ) (1 : ℍ)) : ψ.val 1 ![0, u] = 0 :=
    (SmoothBundleForm.eval₂_apply ψ 1 0 u).symm.trans (SmoothBundleForm.eval₂_zero_left ψ 1 u)
  rw [(SmoothForm.isClosed_def ψ).mp hpull_closed, Pi.zero_apply, FunLike.coe_zero,
    Pi.zero_apply, hbr, hbr, hbr, hz, hz, hz] at hd
  have hω (a b : ℍ) : quatHypercomplex.fundamentalForm (WithLp.toLp 2 ![1, 0, 0]) a b =
      ⟪(⟨0, 1, 0, 0⟩ : ℍ) * a, b⟫ := by simp
  have hij : ⟪(⟨0, 1, 0, 0⟩ : ℍ) * (⟨0, 0, 1, 0⟩ : ℍ), (⟨0, 0, 0, 1⟩ : ℍ)⟫ = 1 := by
    have hmul : (⟨0, 1, 0, 0⟩ : ℍ) * ⟨0, 0, 1, 0⟩ = ⟨0, 0, 0, 1⟩ := by ext <;> simp
    rw [hmul, Quaternion.inner_self]; norm_num [Quaternion.normSq_def']
  have hik : ⟪(⟨0, 1, 0, 0⟩ : ℍ) * (1 : ℍ), (⟨0, 0, 0, 1⟩ : ℍ)⟫ = 0 := by
    rw [mul_one, Quaternion.inner_def]; norm_num
  have hij0 : ⟪(⟨0, 1, 0, 0⟩ : ℍ) * (1 : ℍ), (⟨0, 0, 1, 0⟩ : ℍ)⟫ = 0 := by
    rw [mul_one, Quaternion.inner_def]; norm_num
  have he1 : (fun y : ℍ ↦ ψ.val y ![C ⟨0, 0, 1, 0⟩ y, C ⟨0, 0, 0, 1⟩ y]) =
      fun q : ℍ ↦ 1 + ‖q‖ ^ 2 := funext fun q ↦ by
    rw [← SmoothBundleForm.eval₂_apply, hψ, ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.apply_symm_apply, hω, hij, mul_one]
  have he2 : (fun y : ℍ ↦ ψ.val y ![C 1 y, C ⟨0, 0, 0, 1⟩ y]) = fun _ ↦ 0 := funext fun q ↦ by
    rw [← SmoothBundleForm.eval₂_apply, hψ, ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.apply_symm_apply, hω, hik, mul_zero]
  have he3 : (fun y : ℍ ↦ ψ.val y ![C 1 y, C ⟨0, 0, 1, 0⟩ y]) = fun _ ↦ 0 := funext fun q ↦ by
    rw [← SmoothBundleForm.eval₂_apply, hψ, ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.apply_symm_apply, hω, hij0, mul_zero]
  rw [he1, he2, he3] at hd
  have hd0 (u : TangentSpace 𝓘(ℝ, ℍ) (1 : ℍ)) :
      mvfderiv 𝓘(ℝ, ℍ) (fun _ : ℍ ↦ (0 : ℝ)) 1 u = 0 := by
    rw [mvfderiv_eq_fderiv, fderiv_const_apply]; simp
  rw [hd0, hd0] at hd
  have hd1 : mvfderiv 𝓘(ℝ, ℍ) (fun q : ℍ ↦ 1 + ‖q‖ ^ 2) 1 (C 1 1) = 2 := by
    rw [mvfderiv_eq_fderiv]; exact hf_deriv
  linarith

/-- Non-vacuity witness: on `4`-dimensional Riemannian manifolds modelled on `ℍ`, there exist both
a hyperkähler structure and an integrable hyperhermitian structure that is **not** hyperkähler. -/
theorem exists_isHyperkahler_and_integrable_not_isHyperkahler :
    (∃ H : SmoothHypercomplexStructure 𝓘(ℝ, PiLp 2 fun _ : Unit ↦ ℍ) (PiLp 2 fun _ : Unit ↦ ℍ),
      H.IsHyperkahler) ∧
    (∃ H : SmoothHypercomplexStructure 𝓘(ℝ, ℍ) (WithMetric conformalQuatMetric),
      H.IsIntegrable ∧ H.IsHyperhermitian ∧ ¬ H.IsHyperkahler) :=
  ⟨⟨flatLeftQuatHypercomplex Unit, isHyperkahler_flatLeftQuatHypercomplex Unit⟩,
    ⟨conformalQuatHypercomplex, isIntegrable_conformalQuatHypercomplex,
      isHyperhermitian_conformalQuatHypercomplex, not_isHyperkahler_conformalQuatHypercomplex⟩⟩
end ConstantAndModels
end TauCeti
end
