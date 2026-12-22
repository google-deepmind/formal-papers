/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Attractor.DifferentialReconstruction
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Geometry.Manifold.VectorField.Pullback
public import Mathlib.LinearAlgebra.Dimension.Finrank
import PaperLib.Dynamics.Attractor.LocalPerturbation
import PaperLib.Dynamics.Attractor.ParametricAvoidance
import PaperLib.Dynamics.Attractor.ReconstructionContinuity
import PaperLib.Geometry.Manifold.ImmersionOpenness
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Evaluation
import TauCeti.Geometry.Manifold.Flow.Straightening
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Observable Density for Differential Takens Embeddings

This module establishes the fixed-vector-field observable density theorem for the differential
reconstruction map on a compact boundaryless smooth manifold `M`, entirely under standard Lean
axioms.

Given a smooth vector field `X` on `M` with finitely many equilibria `Z = {p | X p = 0}` such that
the linearized vector field at each equilibrium admits a cyclic covector, the smooth scalar
observables `h : C^∞⟮I, M; ℝ⟯` whose `(2 * dim M + 1)`-dimensional differential reconstruction map
`x ↦ (h(x), L_X h(x), …, L_X^{2d} h(x))` is a smooth embedding form a dense subset in the weak
Whitney `C^∞` topology.

## Main results

* `Dynamics.fderiv_iteratedSmoothLieDeriv_comp_extChartAt_symm_of_eq_zero`: at an equilibrium
  `X p = 0`, the chart differential of `L_X^k h` equals `(mvfderiv I h p) ∘ A_p^k`, where `A_p` is
  the Fréchet derivative of the chart pullback of `X` at `extChartAt I p p`.
* `Dynamics.injective_mfderiv_differentialReconstruction_of_cyclic_at_eq`: if `mvfderiv I h p` is
  cyclic for the equilibrium linearization `A_p` and `dim M ≤ m`, then `differentialReconstruction
  X h m` has injective differential at `p`.
* `Dynamics.isOpen_setOf_forall_injective_mfderiv_on_compact`: on any compact subset `K ⊆ M`, the
  locus of smooth maps `M → N` having injective differential at every point of `K` is open in the
  weak Whitney `C^∞` topology.
* `Dynamics.dense_observable_differentialReconstruction_isSmoothEmbedding`: fixed-vector-field
  observable density for smooth differential embeddings into `ℝ^{2d + 1}`.

## References

* F. Takens, *Detecting strange attractors in turbulence*, in Dynamical Systems and Turbulence,
  Warwick 1980, Lecture Notes in Math. 898, Springer, 1981, pp. 366–381.
* M. W. Hirsch, *Differential Topology*, Graduate Texts in Mathematics 33, Springer, 1976.
-/

public section

open Bundle Filter Manifold Set Topology
open scoped ContDiff Manifold Matrix Polynomial Topology

namespace Dynamics

section EquilibriumDifferential

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
private lemma mfderiv_extChartAt_symm_self_apply (p : M) (v : E) :
    (mfderiv 𝓘(ℝ, E) I (extChartAt I p).symm (extChartAt I p p) v : E) = v := by
  have _ : IsManifold I 1 M := .of_le (WithTop.coe_le_coe.mpr le_top)
  set u₀ := extChartAt I p p
  have hsymm_mdiff : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I p).symm u₀ := by
    simpa only [I.range_eq_univ, mdifferentiableWithinAt_univ] using
      mdifferentiableWithinAt_extChartAt_symm (I := I) (mem_extChartAt_target p)
  have hcomp_ev : (extChartAt I p ∘ (extChartAt I p).symm) =ᶠ[𝓝 u₀] id :=
    Filter.eventually_of_mem ((isOpen_extChartAt_target p).mem_nhds (mem_extChartAt_target p))
      fun _ hu ↦ (extChartAt I p).right_inv hu
  have hchain := mfderiv_comp_apply_of_eq (I := 𝓘(ℝ, E)) (I' := I) (I'' := 𝓘(ℝ, E))
    u₀ (mdifferentiableAt_extChartAt (mem_chart_source H p)) hsymm_mdiff (extChartAt_to_inv p) v
  rw [mfderiv_eq_fderiv, hcomp_ev.fderiv_eq, fderiv_id, mfderiv_extChartAt_self] at hchain
  exact hchain.symm

omit [FiniteDimensional ℝ E] in
private lemma vectorFieldDerivation_comp_extChartAt_symm_eq_fderiv_mpullback
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (f : C^∞⟮I, M; ℝ⟯) (p : M) {u : E} (hu : u ∈ (extChartAt I p).target) :
    (TauCeti.vectorFieldDerivation X f ∘ (extChartAt I p).symm) u =
      fderiv ℝ ((f : M → ℝ) ∘ (extChartAt I p).symm) u
        (VectorField.mpullback 𝓘(ℝ, E) I (extChartAt I p).symm X u) := by
  have _ : IsManifold I 1 M := .of_le (WithTop.coe_le_coe.mpr le_top)
  set y : M := (extChartAt I p).symm u
  obtain ⟨e, he⟩ : (mfderiv 𝓘(ℝ, E) I (extChartAt I p).symm u).IsInvertible := by
    simpa only [I.range_eq_univ, mfderivWithin_univ] using
      isInvertible_mfderivWithin_extChartAt_symm (I := I) (x := p) hu
  have hpush : mfderiv 𝓘(ℝ, E) I (extChartAt I p).symm u
      (VectorField.mpullback 𝓘(ℝ, E) I (extChartAt I p).symm X u) = X y := by
    rw [VectorField.mpullback_apply, ← he, ContinuousLinearMap.inverse_equiv]
    exact e.apply_symm_apply (X y)
  have hsymm_mdiff : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I p).symm u := by
    simpa only [I.range_eq_univ, mdifferentiableWithinAt_univ] using
      mdifferentiableWithinAt_extChartAt_symm (I := I) hu
  rw [Function.comp_apply, ContMDiffSection.vectorFieldDerivation_apply_apply, ← hpush,
    ← mvfderiv_comp_apply (I := I) (I' := 𝓘(ℝ, E)) u
      ((f.contMDiff.mdifferentiable (by simp)) y) hsymm_mdiff,
    mvfderiv_eq_fderiv]; rfl

private lemma differentiableAt_mpullback_extChartAt_symm
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (p : M) :
    DifferentiableAt ℝ (VectorField.mpullback 𝓘(ℝ, E) I (extChartAt I p).symm X)
      (extChartAt I p p) := by
  have h1le : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) := WithTop.coe_le_coe.mpr le_top
  have _ : IsManifold I 1 M := .of_le h1le
  have hcd := VectorField.contMDiffWithinAt_mpullbackWithin_extChartAt_symm (I := I) (m := 1)
    (n := ∞) (s := Set.univ) (x := p) (V := X) (X.contMDiff.of_le h1le p).contMDiffWithinAt
    uniqueMDiffOn_univ (mem_univ p) (by simp)
  have hset : (extChartAt I p).target ∩ (extChartAt I p).symm ⁻¹' Set.univ =
      (extChartAt I p).target := by simp
  rw [hset, I.range_eq_univ, VectorField.mpullbackWithin_univ] at hcd
  have hcd_at : ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 1
      (fun u ↦ (⟨u, VectorField.mpullback 𝓘(ℝ, E) I (extChartAt I p).symm X u⟩ :
        TangentBundle 𝓘(ℝ, E) E)) (extChartAt I p p) :=
    hcd.contMDiffAt ((isOpen_extChartAt_target p).mem_nhds (mem_extChartAt_target p))
  have hsnd := (Bundle.contMDiffAt_totalSpace_iff.mp hcd_at).2
  have heq : (fun x : E ↦ (trivializationAt E (TangentSpace 𝓘(ℝ, E))
      (extChartAt I p p) ⟨x, VectorField.mpullback 𝓘(ℝ, E) I (extChartAt I p).symm X x⟩).2) =
      VectorField.mpullback 𝓘(ℝ, E) I (extChartAt I p).symm X := by funext x; simp; rfl
  rw [heq] at hsnd; exact hsnd.contDiffAt.differentiableAt one_ne_zero

/-- At an equilibrium `X p = 0`, the chart Fréchet derivative of the `k`-th iterated Lie derivative
`L_X^k h` at `extChartAt I p p` equals `(mvfderiv I h p) ∘ A_p^k`, where `A_p` is the Fréchet
derivative of the chart pullback of `X` at `extChartAt I p p`. -/
theorem fderiv_iteratedSmoothLieDeriv_comp_extChartAt_symm_of_eq_zero
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (h : C^∞⟮I, M; ℝ⟯) {p : M} (hp : X p = 0) (k : ℕ) :
    fderiv ℝ ((iteratedSmoothLieDeriv X h k : M → ℝ) ∘ (extChartAt I p).symm)
        (extChartAt I p p) =
      (mvfderiv I (h : M → ℝ) p).comp
        ((fderiv ℝ (VectorField.mpullback 𝓘(ℝ, E) I (extChartAt I p).symm X)
          (extChartAt I p p)) ^ k) := by
  have _ : IsManifold I 1 M := .of_le (WithTop.coe_le_coe.mpr le_top)
  set u₀ : E := extChartAt I p p
  set V : E → E := VectorField.mpullback 𝓘(ℝ, E) I (extChartAt I p).symm X
  set A : E →L[ℝ] E := fderiv ℝ V u₀
  have hu₀ : u₀ ∈ (extChartAt I p).target := mem_extChartAt_target p
  have hVu₀ : V u₀ = 0 := by
    change (mfderiv 𝓘(ℝ, E) I (extChartAt I p).symm u₀).inverse (X ((extChartAt I p).symm u₀)) = 0
    rw [extChartAt_to_inv p, hp, map_zero]
  have hV_diff : DifferentiableAt ℝ V u₀ := differentiableAt_mpullback_extChartAt_symm X p
  induction k with
  | zero =>
    ext v; rw [iteratedSmoothLieDeriv_zero, pow_zero]
    have hsymm_mdiff : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I p).symm u₀ := by
      simpa only [I.range_eq_univ, mdifferentiableWithinAt_univ] using
        mdifferentiableWithinAt_extChartAt_symm (I := I) hu₀
    let vT : TangentSpace 𝓘(ℝ, E) u₀ := v
    have h1 := mvfderiv_comp_apply_of_eq (I := I) (I' := 𝓘(ℝ, E)) u₀
      ((h.contMDiff.mdifferentiable (by simp)) p) hsymm_mdiff (extChartAt_to_inv p) vT
    rw [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      NormedSpace.fromTangentSpace_apply] at h1
    exact h1.trans (congrArg (mvfderiv I (h : M → ℝ) p) (mfderiv_extChartAt_symm_self_apply p v))
  | succ k ih =>
    set fk : C^∞⟮I, M; ℝ⟯ := iteratedSmoothLieDeriv X h k
    set gk : E → ℝ := (fk : M → ℝ) ∘ (extChartAt I p).symm
    have hgk_cd_at : ContDiffAt ℝ 2 gk u₀ :=
      (((fk.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm p)).contDiffOn).contDiffAt
        ((isOpen_extChartAt_target p).mem_nhds hu₀)).of_le (WithTop.coe_le_coe.mpr le_top)
    have hfgk_diff : DifferentiableAt ℝ (fderiv ℝ gk) u₀ :=
      (hgk_cd_at.fderiv_right (by norm_num)).differentiableAt one_ne_zero
    have hev : ((iteratedSmoothLieDeriv X h (k + 1) : M → ℝ) ∘ (extChartAt I p).symm) =ᶠ[𝓝 u₀]
        fun u ↦ fderiv ℝ gk u (V u) :=
      Filter.eventually_of_mem ((isOpen_extChartAt_target p).mem_nhds hu₀) fun u hu ↦ by
        rw [iteratedSmoothLieDeriv_succ]
        exact vectorFieldDerivation_comp_extChartAt_symm_eq_fderiv_mpullback X fk p hu
    have hfd : HasFDerivAt (fun u ↦ fderiv ℝ gk u (V u))
        ((fderiv ℝ gk u₀).comp A + (fderiv ℝ (fderiv ℝ gk) u₀).flip (V u₀)) u₀ :=
      hfgk_diff.hasFDerivAt.clm_apply hV_diff.hasFDerivAt
    rw [hVu₀, map_zero, add_zero] at hfd
    ext v; rw [hev.fderiv_eq, hfd.fderiv, ContinuousLinearMap.comp_apply,
      ih]; simp only [pow_succ]; rfl

/-- If `mvfderiv I h p` is cyclic for the equilibrium linearization of `X` at `p` (with `X p = 0`)
and `Module.finrank ℝ E ≤ m`, then `differentialReconstruction X h m` has injective manifold
derivative at `p`. -/
theorem injective_mfderiv_differentialReconstruction_of_cyclic_at_eq
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (h : C^∞⟮I, M; ℝ⟯) {p : M} (hp : X p = 0) {m : ℕ} (hm : Module.finrank ℝ E ≤ m)
    (hcyc : Function.Injective (fun v : E ↦ fun j : Fin (Module.finrank ℝ E) ↦
      mvfderiv I (h : M → ℝ) p
        (((fderiv ℝ (VectorField.mpullback 𝓘(ℝ, E) I (extChartAt I p).symm X)
          (extChartAt I p p)) ^ j.val) v))) :
    Function.Injective
      (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) (differentialReconstruction X h m) p) := by
  set f := differentialReconstructionMap X h m
  rw [← coe_differentialReconstructionMap X h m]
  refine (ContMDiffMap.injective_fderiv_extChartAt_iff (I := I)
    (J := 𝓘(ℝ, EuclideanSpace ℝ (Fin m))) f (by simp)
    (mem_extChartAt_source p) (mem_extChartAt_source (f p))).mp ?_
  set u₀ := extChartAt I p p
  have hu₀ : u₀ ∈ (extChartAt I p).target := mem_extChartAt_target p
  have hdiff_f : DifferentiableAt ℝ
      (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) (f p) ∘ f ∘ (extChartAt I p).symm) u₀ :=
    ((f.contDiffWithinAt_extChartAt hu₀ (by
      rw [extChartAt_to_inv]; exact mem_extChartAt_source _)).contDiffAt
      ((isOpen_extChartAt_target p).mem_nhds hu₀)).differentiableAt (by simp)
  have hcoord : ∀ j : Fin m, ∀ v : E,
      (fderiv ℝ (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) (f p) ∘ f ∘ (extChartAt I p).symm) u₀
        v).ofLp j =
        fderiv ℝ ((iteratedSmoothLieDeriv X h j.val : M → ℝ) ∘ (extChartAt I p).symm) u₀ v := by
    intro j v
    have hcomp : (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) ∘
        (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) (f p) ∘ f ∘ (extChartAt I p).symm) =
        ((iteratedSmoothLieDeriv X h j.val : M → ℝ) ∘ (extChartAt I p).symm) := by
      funext u; simp [f]
    have hfd := (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).hasFDerivAt.comp u₀
      hdiff_f.hasFDerivAt
    rw [hcomp] at hfd; exact (DFunLike.congr_fun hfd.fderiv v).symm
  intro v₁ v₂ hv
  apply hcyc; funext j
  let j' : Fin m := ⟨j.val, lt_of_lt_of_le j.isLt hm⟩
  have hj := congrArg (fun w : EuclideanSpace ℝ (Fin m) ↦ w.ofLp j') hv
  rw [hcoord j' v₁, hcoord j' v₂,
    fderiv_iteratedSmoothLieDeriv_comp_extChartAt_symm_of_eq_zero X h hp j'.val] at hj
  exact hj

end EquilibriumDifferential

section CompactImmersionOpenness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ E' G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private lemma curryFin1_iteratedFDerivWithin_eq_fderiv_aux (g : E → E') (x : M) {w : E}
    (hw : w ∈ (extChartAt I x).target) :
    continuousMultilinearCurryFin1 ℝ E E'
        (iteratedFDerivWithin ℝ 1 g (extChartAt I x).target w) =
      fderiv ℝ g w := by
  ext v; rw [continuousMultilinearCurryFin1_apply,
    iteratedFDerivWithin_one_apply (uniqueDiffOn_extChartAt_target x w hw),
    Fin.snoc_zero, fderivWithin_of_mem_nhds ((isOpen_extChartAt_target x).mem_nhds hw)]

open scoped TauCeti.ManifoldWeakWhitney in
private lemma exists_open_nhds_forall_injective_mfderiv
    (f₀ : C^∞⟮I, M; J, N⟯) {x : M} (hx : Function.Injective (mfderiv I J f₀ x)) :
    ∃ O : Set M, IsOpen O ∧ x ∈ O ∧
      ∀ᶠ f : C^∞⟮I, M; J, N⟯ in 𝓝 f₀, ∀ z ∈ O, Function.Injective (mfderiv I J f z) := by
  have _ : ProperSpace E := FiniteDimensional.proper_rclike ℝ E
  set φ := extChartAt I x; set ψ := extChartAt J (f₀ x); set w₀ := φ x
  have hw₀ : w₀ ∈ φ.target := mem_extChartAt_target x
  have hf₀x : f₀ (φ.symm w₀) ∈ ψ.source := by rw [extChartAt_to_inv]; exact mem_extChartAt_source _
  have h1 : ((1 : ℕ) : ℕ∞ω) ≤ (∞ : ℕ∞ω) := WithTop.coe_le_coe.mpr le_top
  let V : Set (E [×1]→L[ℝ] E') := (continuousMultilinearCurryFin1 ℝ E E') ⁻¹'
    {L : E →L[ℝ] E' | Function.Injective L}
  have hV_mem : V ∈ 𝓝 (iteratedFDerivWithin ℝ 1 (ψ ∘ f₀ ∘ φ.symm) φ.target w₀) := by
    refine (ContinuousLinearMap.isOpen_injective.preimage
      (continuousMultilinearCurryFin1 ℝ E E').continuous).mem_nhds ?_
    change Function.Injective (continuousMultilinearCurryFin1 ℝ E E'
      (iteratedFDerivWithin ℝ 1 (ψ ∘ f₀ ∘ φ.symm) φ.target w₀))
    rw [curryFin1_iteratedFDerivWithin_eq_fderiv_aux (ψ ∘ f₀ ∘ φ.symm) x hw₀]
    exact (ContMDiffMap.injective_fderiv_extChartAt_iff (I := I) (J := J) f₀ (by simp)
      (mem_extChartAt_source x) (mem_extChartAt_source (f₀ x))).mpr hx
  have ht : ∀ᶠ p : C^∞⟮I, M; J, N⟯ × E in 𝓝 f₀ ×ˢ 𝓝 w₀,
      p.1 (φ.symm p.2) ∈ ψ.source ∧
      iteratedFDerivWithin ℝ 1 (ψ ∘ p.1 ∘ φ.symm) φ.target p.2 ∈ V := by
    rw [← (isOpen_extChartAt_target x).nhdsWithin_eq hw₀]
    exact (ContMDiffMap.eventually_mem_extChartAt_source hw₀ hf₀x).and
      ((ContMDiffMap.tendsto_iteratedFDerivWithin_extChartAt hw₀ hf₀x h1).eventually hV_mem)
  rw [← nhds_prod_eq] at ht
  obtain ⟨U, hU, W, hW, hUW⟩ := mem_nhds_prod_iff.mp ht
  obtain ⟨W', hW'sub, hW'open, hw₀W'⟩ := _root_.mem_nhds_iff.mp hW
  let O : Set M := φ.source ∩ φ ⁻¹' (φ.target ∩ W')
  refine ⟨O, (continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source x)
    ((isOpen_extChartAt_target x).inter hW'open), ⟨mem_extChartAt_source x, hw₀, hw₀W'⟩,
    Filter.eventually_of_mem hU fun f hfU z hzO ↦ ?_⟩
  have hp := hUW (mk_mem_prod hfU (hW'sub hzO.2.2))
  have hfz_src : f z ∈ ψ.source := by simpa only [φ.left_inv hzO.1] using hp.1
  refine (ContMDiffMap.injective_fderiv_extChartAt_iff (I := I) (J := J) f (by simp)
    hzO.1 hfz_src).mp ?_
  rw [← curryFin1_iteratedFDerivWithin_eq_fderiv_aux (ψ ∘ f ∘ φ.symm) x hzO.2.1]; exact hp.2

/-- On any compact subset `K ⊆ M`, the set of smooth maps `f : C^∞⟮I, M; J, N⟯` whose manifold
derivative `mfderiv I J f z` is injective at every `z ∈ K` is open in the weak Whitney `C^∞`
topology. -/
theorem isOpen_setOf_forall_injective_mfderiv_on_compact {K : Set M} (hK : IsCompact K) :
    let _ := ContMDiffMap.manifoldWeakWhitneyTopology
      (I := I) (M := M) (J := J) (N := N) (n := ∞)
    IsOpen {f : C^∞⟮I, M; J, N⟯ | ∀ z ∈ K, Function.Injective (mfderiv I J f z)} := by
  open scoped TauCeti.ManifoldWeakWhitney in
  rw [isOpen_iff_eventually]
  intro f₀ hf₀
  choose O hO_open hO_mem hO_ev using
    fun x : K ↦ exists_open_nhds_forall_injective_mfderiv f₀ (hf₀ x.val x.property)
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover O hO_open fun x hx ↦
    mem_iUnion.mpr ⟨⟨x, hx⟩, hO_mem ⟨x, hx⟩⟩
  filter_upwards [(Filter.eventually_all_finset t).mpr fun x _ ↦ hO_ev x] with f hf z hzK
  obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.mp (ht hzK); exact hf x hx z hzx

end CompactImmersionOpenness

section LinearAlgebraAndMonomials

private lemma exists_mem_open_forall_finset {α ι : Type*} [TopologicalSpace α]
    {P : ι → α → Prop} {U : Set α} (hU : IsOpen U) {a₀ : α} (ha₀ : a₀ ∈ U)
    (hopen : ∀ i, IsOpen {a | P i a})
    (hclean : ∀ i, ∀ a, ∀ V : Set α, IsOpen V → a ∈ V → ∃ a' ∈ V, P i a')
    (s : Finset ι) : ∃ a ∈ U, ∀ i ∈ s, P i a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨a₀, ha₀, by simp⟩
  | @insert i t _ ih =>
    obtain ⟨a, haU, hat⟩ := ih
    let V : Set α := U ∩ ⋂ j ∈ t, {b | P j b}
    have hV : IsOpen V := hU.inter (isOpen_biInter_finset fun j _ ↦ hopen j)
    obtain ⟨a', ha'V, ha'i⟩ := hclean i a V hV ⟨haU, mem_iInter₂.mpr hat⟩
    refine ⟨a', ha'V.1, fun j hj ↦ ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hjt
    · exact ha'i
    · exact mem_iInter₂.mp ha'V.2 j hjt

private noncomputable def matrixCLM {ι κ : Type*} [Fintype ι]
    (c : κ → ι → ℝ) : (ι → ℝ) →L[ℝ] (κ → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a j ↦ ∑ p : ι, a p * c j p
      map_add' := fun a b ↦ funext fun j ↦ by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r a ↦ funext fun j ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum] }

private lemma matrixCLM_apply {ι κ : Type*} [Fintype ι]
    (c : κ → ι → ℝ) (a : ι → ℝ) (j : κ) :
    matrixCLM c a j = ∑ p : ι, a p * c j p := rfl

private lemma differentiableOn_matrixCLM {Z ι κ : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [Fintype ι] [Finite κ]
    {U : Set Z} {c : Z → κ → ι → ℝ} (hc : ∀ j p, DifferentiableOn ℝ (fun q ↦ c q j p) U) :
    DifferentiableOn ℝ (fun q ↦ matrixCLM (c q)) U := by
  classical
  have : Fintype κ := Fintype.ofFinite κ
  let E_clm : κ → ι → ((ι → ℝ) →L[ℝ] (κ → ℝ)) := fun j p ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) p).smulRight
      (Pi.single (M := fun _ : κ ↦ ℝ) j (1 : ℝ))
  have heq : (fun q ↦ matrixCLM (c q)) = fun q ↦ ∑ j : κ, ∑ p : ι, c q j p • E_clm j p := by
    funext q; ext a j
    simp only [matrixCLM_apply, E_clm, sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · exact Finset.sum_congr rfl fun p _ ↦ by simp [mul_comm]
    · intro j' _ hj'
      exact Finset.sum_eq_zero fun p _ ↦ by simp [Pi.single_eq_of_ne (Ne.symm hj')]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  rw [heq]
  exact DifferentiableOn.fun_sum fun j _ ↦ DifferentiableOn.fun_sum fun p _ ↦
    (hc j p).smul (differentiableOn_const _)

private lemma exists_pairwiseDisjoint_open_nhds {M : Type*} [TopologicalSpace M] [T2Space M]
    (s : Finset M) :
    ∃ U : M → Set M, (∀ p ∈ s, IsOpen (U p) ∧ p ∈ U p) ∧
      ∀ p ∈ s, ∀ q ∈ s, p ≠ q → Disjoint (U p) (U q) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ Set.univ, by simp, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨U, hUo, hUd⟩ := ih
    choose A B hAo hBo haA hqB hAB using
      fun q : s ↦ t2_separation (show a ≠ q.val from fun h ↦ ha (h ▸ q.property))
    let U' : M → Set M := fun p ↦
      if p = a then ⋂ q : s, A q else if h : p ∈ s then U p ∩ B ⟨p, h⟩ else Set.univ
    refine ⟨U', fun p hp ↦ ?_, fun p hp q hq hpq ↦ ?_⟩
    · rcases Finset.mem_insert.mp hp with hpa | hps
      · simp only [U', hpa, ite_true]; exact ⟨isOpen_iInter_of_finite hAo, mem_iInter.mpr haA⟩
      · simp only [U', show p ≠ a from fun h ↦ ha (h ▸ hps), ite_false, hps, dite_true]
        exact ⟨(hUo p hps).1.inter (hBo ⟨p, hps⟩), (hUo p hps).2, hqB ⟨p, hps⟩⟩
    · rcases Finset.mem_insert.mp hp with hpa | hps <;>
        rcases Finset.mem_insert.mp hq with hqa | hqs
      · exact (hpq (hpa.trans hqa.symm)).elim
      · simp only [U', hpa, ite_true, show q ≠ a from fun h ↦ ha (h ▸ hqs), ite_false, hqs,
          dite_true]
        exact (hAB ⟨q, hqs⟩).mono (iInter_subset A ⟨q, hqs⟩) inter_subset_right
      · simp only [U', show p ≠ a from fun h ↦ ha (h ▸ hps), ite_false, hps, dite_true, hqa,
          ite_true]
        exact (hAB ⟨p, hps⟩).symm.mono inter_subset_right (iInter_subset A ⟨p, hps⟩)
      · simp only [U', show p ≠ a from fun h ↦ ha (h ▸ hps), show q ≠ a from fun h ↦ ha (h ▸ hqs),
          ite_false, hps, hqs, dite_true]
        exact (hUd p hps q hqs hpq).mono inter_subset_left inter_subset_left

private lemma exists_small_cyclic_add_smul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (A : E →L[ℝ] E) (β₀ α : E →L[ℝ] ℝ)
    (hcyc : Function.Injective (fun v : E ↦ fun j : Fin (Module.finrank ℝ E) ↦ α ((A ^ j.val) v)))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ t ∈ Set.Ioo 0 δ,
      Function.Injective (fun v : E ↦ fun j : Fin (Module.finrank ℝ E) ↦
        (β₀ + t • α) ((A ^ j.val) v)) := by
  set d := Module.finrank ℝ E
  let b : Module.Basis (Fin d) ℝ E := Module.finBasis ℝ E
  let mat : (E →L[ℝ] ℝ) → Matrix (Fin d) (Fin d) ℝ :=
    fun β ↦ Matrix.of fun j i ↦ β ((A ^ j.val) (b i))
  have hmul_eq : ∀ (β : E →L[ℝ] ℝ) (v : E) (j : Fin d),
      (mat β *ᵥ b.equivFun v) j = β ((A ^ j.val) v) := fun β v j ↦ by
    rw [Matrix.mulVec, dotProduct]; conv_rhs => rw [← b.sum_equivFun v]
    rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [mat, Matrix.of_apply, map_smul, smul_eq_mul, mul_comm]
  have hmat_inj : ∀ β : E →L[ℝ] ℝ, (mat β).det ≠ 0 →
      Function.Injective (fun v : E ↦ fun j : Fin d ↦ β ((A ^ j.val) v)) := fun β hdet v₁ v₂ hv ↦ by
    have hmv : mat β *ᵥ b.equivFun (v₁ - v₂) = 0 := by
      ext j; rw [hmul_eq, map_sub, map_sub, Pi.zero_apply]; exact sub_eq_zero.mpr (congr_fun hv j)
    have hr0 : b.equivFun (v₁ - v₂) = 0 := by
      calc b.equivFun (v₁ - v₂) = ((mat β)⁻¹ * mat β) *ᵥ b.equivFun (v₁ - v₂) := by
            rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
        _ = (mat β)⁻¹ *ᵥ (mat β *ᵥ b.equivFun (v₁ - v₂)) := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hmv, Matrix.mulVec_zero]
    exact sub_eq_zero.mp (b.equivFun.injective (by simpa using hr0))
  have hdet_α : (mat α).det ≠ 0 := by
    have hinj : Function.Injective (Matrix.toLin' (mat α)) := fun x y hxy ↦ by
      refine b.equivFun.symm.injective (hcyc (funext fun j ↦ ?_))
      have h1 := hmul_eq α (b.equivFun.symm x) j; have h2 := hmul_eq α (b.equivFun.symm y) j
      simp only [LinearEquiv.apply_symm_apply] at h1 h2
      change α ((A ^ j.val) (b.equivFun.symm x)) = α ((A ^ j.val) (b.equivFun.symm y))
      rw [← h1, ← h2]; exact congr_fun hxy j
    let heq := LinearEquiv.ofBijective (Matrix.toLin' (mat α))
      ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    have h1 : (mat α).mulVecLin = heq.toLinearMap := LinearMap.ext fun _ ↦ rfl
    have hunit : IsUnit (mat α) := ⟨⟨mat α, LinearMap.toMatrix' heq.symm.toLinearMap,
      by rw [← Matrix.toMatrix'_mulVecLin (mat α), ← LinearMap.toMatrix'_comp, h1,
        LinearEquiv.comp_coe, LinearEquiv.symm_trans_self, LinearEquiv.refl_toLinearMap,
        LinearMap.toMatrix'_id],
      by rw [← Matrix.toMatrix'_mulVecLin (mat α), ← LinearMap.toMatrix'_comp, h1,
        LinearEquiv.comp_coe, LinearEquiv.self_trans_symm, LinearEquiv.refl_toLinearMap,
        LinearMap.toMatrix'_id]⟩, rfl⟩
    exact ((Matrix.isUnit_iff_isUnit_det (mat α)).mp hunit).ne_zero
  let Q : ℝ[X] :=
    ((Polynomial.X : ℝ[X]) • (mat β₀).map Polynomial.C + (mat α).map Polynomial.C).det
  have hQ0 : Q.eval 0 = (mat α).det := by
    change (Polynomial.evalRingHom (0 : ℝ)) Q = (mat α).det
    simp only [Q, RingHom.map_det]; congr 1; ext j i; simp
  have hQ_ne : Q ≠ 0 := fun h0 ↦ hdet_α (by rw [← hQ0, h0, Polynomial.eval_zero])
  have hroots_fin : ({r : ℝ | Q.eval r = 0}).Finite := Q.roots.toFinset.finite_toSet.subset
    fun r hr ↦ Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ_ne).mpr hr)
  obtain ⟨R, hR_gt, hR_ne⟩ := ((Set.Ioi_infinite δ⁻¹).sdiff hroots_fin).nonempty
  have hR_pos : 0 < R := lt_trans (inv_pos.mpr hδ) hR_gt
  refine ⟨R⁻¹, ⟨inv_pos.mpr hR_pos, (inv_lt_comm₀ hR_pos hδ).mpr hR_gt⟩,
    hmat_inj (β₀ + R⁻¹ • α) ?_⟩
  have hscale : mat (β₀ + R⁻¹ • α) = R⁻¹ • (R • mat β₀ + mat α) := by
    ext j i
    simp only [mat, Matrix.of_apply, Matrix.smul_apply, Matrix.add_apply, add_apply, smul_apply,
      smul_eq_mul]
    rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hR_pos.ne', one_mul]
  rw [hscale, Matrix.det_smul, Fintype.card_fin]
  have hevalR : (R • mat β₀ + mat α).det = Q.eval R := by
    symm; change (Polynomial.evalRingHom R) Q = _
    simp only [Q, RingHom.map_det]; congr 1; ext j i; simp; ring
  rw [hevalR]; exact mul_ne_zero (pow_ne_zero d (inv_pos.mpr hR_pos).ne') hR_ne

private lemma surjective_of_upperTriangular {m : ℕ} (M : Fin m → Fin m → ℝ)
    (hzero : ∀ j k : Fin m, k.val < j.val → M j k = 0) (hdiag : ∀ j : Fin m, M j j ≠ 0) :
    Function.Surjective (fun a : Fin m → ℝ ↦ fun j : Fin m ↦ ∑ k : Fin m, a k * M j k) := by
  intro y
  have hind : ∀ r : ℕ, r ≤ m →
      ∃ a : Fin m → ℝ, ∀ j : Fin m, m - r ≤ j.val → ∑ k : Fin m, a k * M j k = y j := by
    intro r
    induction r with
    | zero => intro _; exact ⟨0, fun j hj ↦ by omega⟩
    | succ r ih =>
      intro hr
      obtain ⟨a₀, ha₀⟩ := ih (by omega)
      let j₀ : Fin m := ⟨m - (r + 1), by omega⟩
      have hj₀_val : j₀.val = m - (r + 1) := rfl
      let val : ℝ := (y j₀ - ∑ k ∈ Finset.univ.erase j₀, a₀ k * M j₀ k) / M j₀ j₀
      refine ⟨Function.update a₀ j₀ val, fun j hj ↦ ?_⟩
      by_cases hjj₀ : j = j₀
      · rw [hjj₀, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀), Function.update_self]
        have hsum_er : ∑ k ∈ Finset.univ.erase j₀, Function.update a₀ j₀ val k * M j₀ k =
            ∑ k ∈ Finset.univ.erase j₀, a₀ k * M j₀ k :=
          Finset.sum_congr rfl fun k hk ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
        rw [hsum_er, div_mul_cancel₀ _ (hdiag j₀), sub_add_cancel]
      · have hne : j.val ≠ m - (r + 1) := fun h ↦ hjj₀ (Fin.ext h)
        have hsum_eq : ∑ k : Fin m, Function.update a₀ j₀ val k * M j k =
            ∑ k : Fin m, a₀ k * M j k := Finset.sum_congr rfl fun k _ ↦ by
          by_cases hkj₀ : k = j₀
          · rw [hkj₀, hzero j j₀ (by omega), mul_zero, mul_zero]
          · rw [Function.update_of_ne hkj₀]
        rw [hsum_eq, ha₀ j (by omega)]
  obtain ⟨a, ha⟩ := hind m le_rfl
  exact ⟨a, funext fun j ↦ ha j (by omega)⟩

private lemma exists_cle_send_ne_zero_to_single_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {d' : ℕ} (hd : Module.finrank ℝ E = d' + 1) {u : E} (hu : u ≠ 0) :
    ∃ L : E ≃L[ℝ] (Fin (d' + 1) → ℝ),
      L u = Pi.single (M := fun _ ↦ ℝ) (0 : Fin (d' + 1)) (1 : ℝ) := by
  let L₁ : E ≃L[ℝ] (Fin (d' + 1) → ℝ) :=
    ((Module.finBasis ℝ E).reindex (finCongr hd)).equivFun.toContinuousLinearEquiv
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin (d' + 1), L₁ u i ≠ 0 := by
    by_contra hall; push Not at hall
    exact hu (L₁.injective (by rw [map_zero]; exact funext hall))
  let L₂ : (Fin (d' + 1) → ℝ) ≃L[ℝ] (Fin (d' + 1) → ℝ) :=
    (LinearEquiv.funCongrLeft ℝ ℝ (Equiv.swap (0 : Fin (d' + 1)) i₀)).toContinuousLinearEquiv
  let w' : Fin (d' + 1) → ℝ := L₂ (L₁ u)
  have hw'0 : w' 0 ≠ 0 := by simpa [w', L₂] using hi₀
  let S_fun : (Fin (d' + 1) → ℝ) →ₗ[ℝ] (Fin (d' + 1) → ℝ) :=
    { toFun := fun z i ↦ if i = 0 then (w' 0)⁻¹ * z 0 else z i - (w' i / w' 0) * z 0
      map_add' := fun x y ↦ by funext i; by_cases hi : i = 0 <;> simp [hi] <;> ring
      map_smul' := fun c x ↦ by funext i; by_cases hi : i = 0 <;> simp [hi] <;> ring }
  let S_inv : (Fin (d' + 1) → ℝ) →ₗ[ℝ] (Fin (d' + 1) → ℝ) :=
    { toFun := fun z i ↦ if i = 0 then w' 0 * z 0 else z i + w' i * z 0
      map_add' := fun x y ↦ by funext i; by_cases hi : i = 0 <;> simp [hi] <;> ring
      map_smul' := fun c x ↦ by funext i; by_cases hi : i = 0 <;> simp [hi] <;> ring }
  let L₃ : (Fin (d' + 1) → ℝ) ≃L[ℝ] (Fin (d' + 1) → ℝ) :=
    (LinearEquiv.ofLinearMap S_fun S_inv
      (LinearMap.ext fun z ↦ funext fun i ↦ by
        by_cases hi : i = 0
        · subst hi; simp [S_fun, S_inv, inv_mul_cancel_left₀ hw'0]
        · simp [S_fun, S_inv, hi]; field_simp [hw'0]; ring)
      (LinearMap.ext fun z ↦ funext fun i ↦ by
        by_cases hi : i = 0
        · subst hi; simp [S_fun, S_inv, mul_inv_cancel_left₀ hw'0]
        · simp [S_fun, S_inv, hi]; field_simp [hw'0]; ring)).toContinuousLinearEquiv
  refine ⟨L₁.trans (L₂.trans L₃), funext fun i ↦ ?_⟩
  change S_fun w' i = Pi.single (M := fun _ ↦ ℝ) (0 : Fin (d' + 1)) (1 : ℝ) i
  by_cases hi : i = 0
  · subst hi; simp [S_fun, inv_mul_cancel₀ hw'0]
  · simp [S_fun, hi, div_mul_cancel₀ _ hw'0]

private noncomputable def projCLM {d' : ℕ} (s : Fin (d' + 1)) : (Fin (d' + 1) → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d' + 1) ↦ ℝ) s

private noncomputable def dirDeriv0 {d' : ℕ} :
    ℕ → ((Fin (d' + 1) → ℝ) → ℝ) → (Fin (d' + 1) → ℝ) → ℝ
  | 0, g => g
  | k + 1, g => fun z ↦ fderiv ℝ (dirDeriv0 k g) z (Pi.single (0 : Fin (d' + 1)) (1 : ℝ))

private lemma contDiff_dirDeriv0 {d' : ℕ} {g : (Fin (d' + 1) → ℝ) → ℝ}
    (hg : ContDiff ℝ ∞ g) (k : ℕ) : ContDiff ℝ ∞ (dirDeriv0 k g) := by
  induction k with
  | zero => exact hg
  | succ k ih =>
    exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single (0 : Fin (d' + 1)) (1 : ℝ))).contDiff.comp
      (ih.fderiv_right (m := ∞) (by simp))

private lemma dirDeriv0_zero_fun {d' : ℕ} (k : ℕ) :
    dirDeriv0 (d' := d') k (fun _ ↦ (0 : ℝ)) = fun _ ↦ 0 := by
  induction k with | zero => rfl | succ k ih => funext z; simp [dirDeriv0, ih]

private lemma dirDeriv0_succ_eq_iter {d' : ℕ} (k : ℕ) (g : (Fin (d' + 1) → ℝ) → ℝ) :
    dirDeriv0 (k + 1) g = dirDeriv0 k (dirDeriv0 1 g) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext z; change fderiv ℝ (dirDeriv0 (k + 1) g) z _ = fderiv ℝ (dirDeriv0 k (dirDeriv0 1 g)) z _
    rw [ih]

private noncomputable def monA {d' : ℕ} (k : ℕ) (z : Fin (d' + 1) → ℝ) : ℝ :=
  (z 0) ^ k / (k.factorial : ℝ)

private noncomputable def monB {d' : ℕ} (k : ℕ) (s : Fin (d' + 1)) (z : Fin (d' + 1) → ℝ) : ℝ :=
  monA k z * z s

private lemma contDiff_monA {d' : ℕ} (k : ℕ) : ContDiff ℝ ∞ (monA (d' := d') k) :=
  ((projCLM (d' := d') 0).contDiff.pow k).div_const _

private lemma hasFDerivAt_monA_succ {d' : ℕ} (k : ℕ) (z : Fin (d' + 1) → ℝ) :
    HasFDerivAt (monA (d' := d') (k + 1)) (monA k z • projCLM (d' := d') 0) z := by
  have hpow : HasFDerivAt (fun x : Fin (d' + 1) → ℝ ↦ (projCLM (d' := d') 0 x) ^ (k + 1))
      (((k + 1 : ℕ) • (projCLM (d' := d') 0 z) ^ (k + 1 - 1)) • projCLM (d' := d') 0) z :=
    ((projCLM (d' := d') 0).hasFDerivAt (x := z)).pow (k + 1)
  have hmul := hpow.mul_const (((k + 1).factorial : ℝ)⁻¹)
  have hfun : (fun x : Fin (d' + 1) → ℝ ↦ (projCLM 0 x) ^ (k + 1) * ((k + 1).factorial : ℝ)⁻¹) =
      monA (k + 1) := by funext x; simp [monA, projCLM, div_eq_mul_inv]
  rw [hfun] at hmul; convert hmul using 1; ext v
  simp only [smul_apply, projCLM, ContinuousLinearMap.proj_apply, monA,
    Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel, smul_eq_mul, nsmul_eq_mul]
  have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  field_simp [hk1]

private lemma dirDeriv0_monA {d' : ℕ} (j k : ℕ) :
    dirDeriv0 j (monA (d' := d') k) = if j ≤ k then monA (k - j) else fun _ ↦ 0 := by
  induction j generalizing k with
  | zero => simp [dirDeriv0]
  | succ j ih =>
    rw [dirDeriv0_succ_eq_iter]
    cases k with
    | zero =>
      have h1 : dirDeriv0 1 (monA (d' := d') 0) = fun _ ↦ 0 := funext fun z ↦ by
        have hconst : monA (d' := d') 0 = fun _ ↦ (1 : ℝ) := by funext x; simp [monA]
        simp [dirDeriv0, hconst]
      rw [h1, dirDeriv0_zero_fun]; simp
    | succ k =>
      have h1 : dirDeriv0 1 (monA (d' := d') (k + 1)) = monA k :=
        funext fun z ↦ by simp [dirDeriv0, (hasFDerivAt_monA_succ k z).fderiv, projCLM]
      rw [h1, ih k]; simp [Nat.succ_sub_succ]

private lemma dirDeriv0_monB {d' : ℕ} (j k : ℕ) {s : Fin (d' + 1)} (hs : s ≠ 0) :
    dirDeriv0 j (monB (d' := d') k s) = if j ≤ k then monB (k - j) s else fun _ ↦ 0 := by
  induction j generalizing k with
  | zero => simp [dirDeriv0]
  | succ j ih =>
    rw [dirDeriv0_succ_eq_iter]
    cases k with
    | zero =>
      have h1 : dirDeriv0 1 (monB (d' := d') 0 s) = fun _ ↦ 0 := funext fun z ↦ by
        have heq : monB (d' := d') 0 s = projCLM s := by funext x; simp [monB, monA, projCLM]
        change fderiv ℝ (monB (d' := d') 0 s) z (Pi.single 0 1) = 0
        rw [heq, (projCLM s).hasFDerivAt.fderiv]; simp [projCLM, Pi.single_eq_of_ne hs]
      rw [h1, dirDeriv0_zero_fun]; simp
    | succ k =>
      have h1 : dirDeriv0 1 (monB (d' := d') (k + 1) s) = monB k s := funext fun z ↦ by
        have hmul : HasFDerivAt (monB (k + 1) s) _ z :=
          (hasFDerivAt_monA_succ (d' := d') k z).mul (projCLM s).hasFDerivAt
        change fderiv ℝ (monB (d' := d') (k + 1) s) z (Pi.single 0 1) = monB k s z
        rw [hmul.fderiv]; simp [monB, projCLM, Pi.single_eq_of_ne hs, mul_comm]
      rw [h1, ih k]; simp [Nat.succ_sub_succ]

private noncomputable def flowMono {d' : ℕ} (m : ℕ) (p : Fin m × Fin (d' + 1)) :
    (Fin (d' + 1) → ℝ) → ℝ :=
  if p.2 = 0 then monA (p.1.val + 1) else monB p.1.val p.2

private lemma contDiff_flowMono {d' : ℕ} (m : ℕ) (p : Fin m × Fin (d' + 1)) :
    ContDiff ℝ ∞ (flowMono (d' := d') m p) := by
  unfold flowMono; split_ifs; exacts [contDiff_monA _, (contDiff_monA _).mul (projCLM _).contDiff]

private lemma fderiv_dirDeriv0_flowMono_gt {d' : ℕ} {m : ℕ} (j k : Fin m) (r : Fin (d' + 1))
    (hjk : k.val < j.val) (z v : Fin (d' + 1) → ℝ) :
    fderiv ℝ (dirDeriv0 j.val (flowMono (d' := d') m (k, r))) z v = 0 := by
  unfold flowMono; split_ifs with hr
  · rw [dirDeriv0_monA]; split_ifs with hle
    · have hsub : k.val + 1 - j.val = 0 := by omega
      have hconst : monA (d' := d') 0 = fun _ ↦ (1 : ℝ) := by funext x; simp [monA]
      simp [hsub, hconst]
    · simp
  · rw [dirDeriv0_monB j.val k.val hr]
    have hnle : ¬ j.val ≤ k.val := by omega
    simp [hnle]

private lemma fderiv_dirDeriv0_flowMono_diag {d' : ℕ} {m : ℕ} (k : Fin m) (r : Fin (d' + 1))
    (z v : Fin (d' + 1) → ℝ) :
    fderiv ℝ (dirDeriv0 k.val (flowMono (d' := d') m (k, r))) z v = v r := by
  unfold flowMono; split_ifs with hr
  · rw [dirDeriv0_monA]
    have hle : k.val ≤ k.val + 1 := Nat.le_succ _; have hsub : k.val + 1 - k.val = 1 := by omega
    have heq : monA (d' := d') 1 = projCLM 0 := by funext x; simp [monA, projCLM]
    simp only [hle, ite_true, hsub, heq, (projCLM (d' := d') 0).hasFDerivAt.fderiv]
    rw [show r = 0 from hr]; rfl
  · rw [dirDeriv0_monB k.val k.val hr]
    have heq : monB (d' := d') 0 r = projCLM r := by funext x; simp [monB, monA, projCLM]
    simp only [le_rfl, ite_true, Nat.sub_self, heq, (projCLM r).hasFDerivAt.fderiv]; rfl

end LinearAlgebraAndMonomials

section DensityProof

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M]

omit [CompactSpace M] [T2Space M] in
private lemma exists_flowBox_chart {d' : ℕ} (hd : Module.finrank ℝ E = d' + 1)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) {x₀ : M} (hx₀ : X x₀ ≠ 0) :
    ∃ φ : OpenPartialHomeomorph M (Fin (d' + 1) → ℝ),
      x₀ ∈ φ.source ∧ ContMDiffOn I 𝓘(ℝ, Fin (d' + 1) → ℝ) ∞ φ φ.source ∧
      ContMDiffOn 𝓘(ℝ, Fin (d' + 1) → ℝ) I ∞ φ.symm φ.target ∧
      ∀ y ∈ φ.source, mfderiv I 𝓘(ℝ, Fin (d' + 1) → ℝ) φ y (X y) =
        Pi.single (0 : Fin (d' + 1)) (1 : ℝ) := by
  have _ : IsManifold I 1 M := .of_le (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨e, u, he_atlas, hx₀e, hu_ne, he_deriv⟩ :=
    TauCeti.exists_chart_mfderiv_eq_const (I := I) (m := ⊤) (n := ∞)
      (by simp) (by simp) (BoundarylessManifold.isInteriorPoint (I := I) (x := x₀))
      X.contMDiff.contMDiffOn Filter.univ_mem hx₀
  obtain ⟨L, hLu⟩ := exists_cle_send_ne_zero_to_single_zero hd hu_ne
  let φ : OpenPartialHomeomorph M (Fin (d' + 1) → ℝ) :=
    (e.transHomeomorph I.toHomeomorph).transHomeomorph L.toHomeomorph
  have hφ_src : φ.source = e.source := by simp [φ, OpenPartialHomeomorph.transHomeomorph_source]
  have he_Ie_smooth : ContMDiffOn I 𝓘(ℝ, E) ∞ (I ∘ e) e.source :=
    (I.contMDiff (n := ∞)).comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas he_atlas)
  refine ⟨φ, hφ_src.symm ▸ hx₀e,
    by rw [hφ_src]; exact (L.contDiff (n := ∞)).contMDiff.comp_contMDiffOn he_Ie_smooth,
    (contMDiffOn_extend_symm (I := I) (n := ∞) he_atlas).comp
      (L.symm.contDiff (n := ∞)).contMDiff.contMDiffOn (fun z hz ↦
        ⟨I.symm (L.symm z), by simpa [φ, OpenPartialHomeomorph.transHomeomorph_target] using hz,
          I.right_inv (I.range_eq_univ ▸ mem_univ _)⟩),
    fun y hy ↦ ?_⟩
  have hye : y ∈ e.source := hφ_src ▸ hy
  have hIe_mdiff : MDifferentiableAt I 𝓘(ℝ, E) (I ∘ e) y :=
    (he_Ie_smooth.contMDiffAt (e.open_source.mem_nhds hye)).mdifferentiableAt (by simp)
  have hL_mdiff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Fin (d' + 1) → ℝ) L ((I ∘ e) y) :=
    (L.contDiff (n := ∞)).contMDiff.mdifferentiable (by simp) _
  change mfderiv I 𝓘(ℝ, Fin (d' + 1) → ℝ) (L ∘ (I ∘ e)) y (X y) = _
  rw [mfderiv_comp_apply y hL_mdiff hIe_mdiff (X y), he_deriv y hye, mfderiv_eq_fderiv,
    L.hasFDerivAt.fderiv]; exact hLu

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
private lemma iteratedSmoothLieDeriv_eq_dirDeriv0_in_flowBox
    {d' : ℕ} (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {φ : OpenPartialHomeomorph M (Fin (d' + 1) → ℝ)}
    (hφ : ContMDiffOn I 𝓘(ℝ, Fin (d' + 1) → ℝ) ∞ φ φ.source)
    (hφX : ∀ y ∈ φ.source, mfderiv I 𝓘(ℝ, Fin (d' + 1) → ℝ) φ y (X y) =
      Pi.single (0 : Fin (d' + 1)) (1 : ℝ))
    {V : Set M} (hV_open : IsOpen V) (hV_sub : V ⊆ φ.source)
    {ψ : C^∞⟮I, M; ℝ⟯} {g : (Fin (d' + 1) → ℝ) → ℝ} (hg : ContDiff ℝ ∞ g)
    (hψg : ∀ y ∈ V, ψ y = g (φ y)) (k : ℕ) :
    ∀ y ∈ V, iteratedSmoothLieDeriv X ψ k y = dirDeriv0 k g (φ y) := by
  induction k with
  | zero => intro y hy; simpa [dirDeriv0] using hψg y hy
  | succ k ih =>
    intro y hy; rw [iteratedSmoothLieDeriv_succ_apply]
    have hev : (iteratedSmoothLieDeriv X ψ k : M → ℝ) =ᶠ[𝓝 y] (dirDeriv0 k g ∘ φ) :=
      Filter.eventually_of_mem (hV_open.mem_nhds hy) ih
    rw [hev.mvfderiv_eq, mvfderiv_comp_apply y
      (((contDiff_dirDeriv0 hg k).differentiable (by simp) (φ y)).mdifferentiableAt)
      ((hφ.contMDiffAt (φ.open_source.mem_nhds (hV_sub hy))).mdifferentiableAt (by simp)) (X y),
      hφX y (hV_sub hy), mvfderiv_eq_fderiv]; rfl

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
private lemma iteratedSmoothLieDeriv_eq_zero_on_open
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {ψ : C^∞⟮I, M; ℝ⟯} {W : Set M} (hW_open : IsOpen W) (hψ0 : ∀ y ∈ W, ψ y = 0) (k : ℕ) :
    ∀ y ∈ W, iteratedSmoothLieDeriv X ψ k y = 0 := by
  induction k with
  | zero => intro y hy; rw [iteratedSmoothLieDeriv_zero]; exact hψ0 y hy
  | succ k ih =>
    intro y hy; rw [iteratedSmoothLieDeriv_succ_apply]
    have hev : (iteratedSmoothLieDeriv X ψ k : M → ℝ) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (hW_open.mem_nhds hy) ih
    rw [hev.mvfderiv_eq, mvfderiv_const]; simp

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
private lemma iteratedSmoothLieDeriv_finset_sum {ι : Type*} (s : Finset ι)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (f : ι → C^∞⟮I, M; ℝ⟯) (k : ℕ) :
    iteratedSmoothLieDeriv X (∑ i ∈ s, f i) k = ∑ i ∈ s, iteratedSmoothLieDeriv X (f i) k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, iteratedSmoothLieDeriv_add, ih, Finset.sum_insert hi]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
private lemma injective_mfderiv_of_injective_fderiv_comp_flowBox
    {d' m : ℕ} {φ : OpenPartialHomeomorph M (Fin (d' + 1) → ℝ)}
    (hφ : ContMDiffOn I 𝓘(ℝ, Fin (d' + 1) → ℝ) ∞ φ φ.source)
    (hφs : ContMDiffOn 𝓘(ℝ, Fin (d' + 1) → ℝ) I ∞ φ.symm φ.target)
    (f : C^∞⟮I, M; 𝓘(ℝ, EuclideanSpace ℝ (Fin m)), EuclideanSpace ℝ (Fin m)⟯)
    {y : M} (hy : y ∈ φ.source)
    (hinj : Function.Injective (fderiv ℝ ((f : M → EuclideanSpace ℝ (Fin m)) ∘ φ.symm) (φ y))) :
    Function.Injective (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) f y) := by
  have _ : IsManifold I 1 M := .of_le (WithTop.coe_le_coe.mpr le_top)
  have hφ_mdiff : MDifferentiableAt I 𝓘(ℝ, Fin (d' + 1) → ℝ) φ y :=
    (hφ.contMDiffAt (φ.open_source.mem_nhds hy)).mdifferentiableAt (by simp)
  have hφs_mdiff : MDifferentiableAt 𝓘(ℝ, Fin (d' + 1) → ℝ) I φ.symm (φ y) :=
    (hφs.contMDiffAt (φ.open_target.mem_nhds (φ.map_source hy))).mdifferentiableAt (by simp)
  have hf_comp_mdiff := ((f.contMDiff.mdifferentiable (by simp)) y).comp_of_eq (φ y) hφs_mdiff
    (φ.left_inv hy)
  have hchart_comp_mdiff := (mdifferentiableAt_extChartAt (mem_chart_source H y)).comp_of_eq (φ y)
    hφs_mdiff (φ.left_inv hy)
  have hφ_inj : Function.Injective (mfderiv I 𝓘(ℝ, Fin (d' + 1) → ℝ) φ y) := by
    have hev : ((extChartAt I y ∘ φ.symm) ∘ φ) =ᶠ[𝓝 y] extChartAt I y :=
      Filter.eventually_of_mem (φ.open_source.mem_nhds hy) fun _ hz ↦ by simp [φ.left_inv hz]
    intro v₁ v₂ hv
    have hact : ∀ v : TangentSpace I y,
        (fderiv ℝ (extChartAt I y ∘ φ.symm) (φ y) (mfderiv I 𝓘(ℝ, Fin (d' + 1) → ℝ) φ y v) : E) =
          v := fun v ↦ by
      have h1 := mvfderiv_comp_apply (I := 𝓘(ℝ, Fin (d' + 1) → ℝ)) (I' := I) y
        hchart_comp_mdiff hφ_mdiff v
      rw [hev.mvfderiv_eq, mvfderiv_eq_fderiv] at h1
      exact h1.symm.trans (DFunLike.congr_fun (mfderiv_extChartAt_self (I := I) (x := y)) v)
    rw [← hact v₁, ← hact v₂, hv]
  have hev_f : (((f : M → EuclideanSpace ℝ (Fin m)) ∘ φ.symm) ∘ φ) =ᶠ[𝓝 y] f :=
    Filter.eventually_of_mem (φ.open_source.mem_nhds hy) fun _ hz ↦ by simp [φ.left_inv hz]
  intro v₁ v₂ hv
  apply hφ_inj; apply hinj
  have hf_act : ∀ v : TangentSpace I y,
      fderiv ℝ ((f : M → EuclideanSpace ℝ (Fin m)) ∘ φ.symm) (φ y)
        (mfderiv I 𝓘(ℝ, Fin (d' + 1) → ℝ) φ y v) =
        mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) f y v := fun v ↦ by
    have h1 := mvfderiv_comp_apply (I := 𝓘(ℝ, Fin (d' + 1) → ℝ)) (I' := I) y
      hf_comp_mdiff hφ_mdiff v
    rw [hev_f.mvfderiv_eq, mvfderiv_eq_fderiv] at h1; exact h1.symm
  rw [hf_act v₁, hf_act v₂, hv]

omit [CompactSpace M] in
open scoped TauCeti.ManifoldWeakWhitney in
private lemma step1_perturb_equilibria
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (hfin : {p : M | X p = 0}.Finite)
    (hcyc : ∀ p : M, X p = 0 →
      ∃ α : E →L[ℝ] ℝ,
        Function.Injective (fun v : E ↦ fun m : Fin (Module.finrank ℝ E) ↦
          α (((fderiv ℝ (VectorField.mpullback 𝓘(ℝ, E) I (extChartAt I p).symm X)
            (extChartAt I p p)) ^ m.val) v)))
    {m : ℕ} (hm : Module.finrank ℝ E ≤ m)
    (h₀ : C^∞⟮I, M; ℝ⟯) {U_h : Set C^∞⟮I, M; ℝ⟯} (hUh_open : IsOpen U_h) (hh₀ : h₀ ∈ U_h) :
    ∃ (h₁ : C^∞⟮I, M; ℝ⟯) (U₁ : Set C^∞⟮I, M; ℝ⟯) (W : M → Set M),
      IsOpen U₁ ∧ h₁ ∈ U₁ ∧ U₁ ⊆ U_h ∧
      (∀ p ∈ hfin.toFinset, IsOpen (W p) ∧ p ∈ W p) ∧
      (∀ h ∈ U₁, ∀ p ∈ hfin.toFinset, ∀ y ∈ W p,
        Function.Injective
          (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) (differentialReconstruction X h m) y)) ∧
      (∀ h ∈ U₁, ∀ p ∈ hfin.toFinset, ∀ q ∈ hfin.toFinset, p ≠ q →
        ∀ x ∈ W p, ∀ y ∈ W q, h x ≠ h y) := by
  classical
  set d := Module.finrank ℝ E
  set Z := hfin.toFinset
  obtain ⟨U_nb, hU_nb_open, hU_nb_disj⟩ := exists_pairwiseDisjoint_open_nhds Z
  choose α hα_cyc using fun p : Z ↦ hcyc p.val (hfin.mem_toFinset.mp p.property)
  choose φ hφ_supp hφ_val hφ_deriv using fun p : Z ↦
    exists_contMDiffMap_tsupport_subset_eq_val_mvfderiv (I := I) p.val
      (hU_nb_open p.val p.property).1 (hU_nb_open p.val p.property).2 1 0
  choose ψ hψ_supp hψ_val hψ_deriv using fun p : Z ↦
    exists_contMDiffMap_tsupport_subset_eq_val_mvfderiv (I := I) p.val
      (hU_nb_open p.val p.property).1 (hU_nb_open p.val p.property).2 0 (α p)
  let pert : ((Z ⊕ Z) → ℝ) → C^∞⟮I, M; ℝ⟯ := fun a ↦ h₀ + ∑ i : Z ⊕ Z, a i • Sum.elim φ ψ i
  have hpert0 : pert 0 = h₀ := by simp [pert]
  have hnhds0 : pert ⁻¹' U_h ∈ 𝓝 (0 : (Z ⊕ Z) → ℝ) :=
    (continuous_finsetLinearComb_manifoldWeakWhitney h₀
      (Sum.elim φ ψ)).continuousAt.preimage_mem_nhds
      (by change U_h ∈ 𝓝 (pert 0); rw [hpert0]; exact hUh_open.mem_nhds hh₀)
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp hnhds0
  choose t ht_mem ht_cyc using fun p : Z ↦
    exists_small_cyclic_add_smul
      (fderiv ℝ (VectorField.mpullback 𝓘(ℝ, E) I (extChartAt I p.val).symm X)
        (extChartAt I p.val p.val))
      (mvfderiv I (h₀ : M → ℝ) p.val : E →L[ℝ] ℝ) (α p) (hα_cyc p) hδ_pos
  let eZ : Z ≃ Fin (Fintype.card Z) := Fintype.equivFin Z
  let badU : Set ℝ :=
    (fun q : Z × Z ↦ (h₀ q.2.val - h₀ q.1.val) / ((eZ q.1).val - (eZ q.2).val : ℝ)) '' Set.univ
  have hbound_pos : 0 < δ / ((Fintype.card Z : ℝ) + 1) := by positivity
  obtain ⟨u, hu_Ioo, hu_notBad⟩ :=
    ((Set.Ioo_infinite hbound_pos).sdiff (Set.finite_univ.image _ : badU.Finite)).nonempty
  let s : Z → ℝ := fun p ↦ u * ((eZ p).val : ℝ)
  let a : (Z ⊕ Z) → ℝ := Sum.elim s t
  have ha_ball : a ∈ Metric.ball (0 : (Z ⊕ Z) → ℝ) δ := by
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hδ_pos]
    rintro (p | p)
    · simp only [a, Sum.elim_inl, Real.norm_eq_abs, s]
      have hp_lt : ((eZ p).val : ℝ) < (Fintype.card Z : ℝ) + 1 :=
        lt_trans (Nat.cast_lt.mpr (eZ p).isLt) (lt_add_one _)
      rw [abs_of_nonneg (mul_nonneg hu_Ioo.1.le (Nat.cast_nonneg _))]
      calc u * ((eZ p).val : ℝ) ≤ u * ((Fintype.card Z : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left hp_lt.le hu_Ioo.1.le
        _ < (δ / ((Fintype.card Z : ℝ) + 1)) * ((Fintype.card Z : ℝ) + 1) :=
            mul_lt_mul_of_pos_right hu_Ioo.2 (by positivity)
        _ = δ := div_mul_cancel₀ δ (by positivity)
    · simp only [a, Sum.elim_inr, Real.norm_eq_abs, abs_of_pos (ht_mem p).1]; exact (ht_mem p).2
  let h₁ : C^∞⟮I, M; ℝ⟯ := pert a
  have hvanish : ∀ (p q : Z), q ≠ p →
      (φ q : M → ℝ) =ᶠ[𝓝 p.val] (fun _ ↦ (0 : ℝ)) ∧ (ψ q : M → ℝ) =ᶠ[𝓝 p.val] (fun _ ↦ (0 : ℝ)) :=
    fun p q hqp ↦ by
      have hp_not_q : p.val ∉ U_nb q.val := fun hmem ↦
        Set.disjoint_left.mp
          (hU_nb_disj q.val q.property p.val p.property (fun h ↦ hqp (Subtype.ext h)))
          hmem (hU_nb_open p.val p.property).2
      exact ⟨Filter.eventually_of_mem ((isClosed_tsupport (φ q : M → ℝ)).isOpen_compl.mem_nhds
          (fun h ↦ hp_not_q (hφ_supp q h))) fun _ hy ↦ image_eq_zero_of_notMem_tsupport hy,
        Filter.eventually_of_mem ((isClosed_tsupport (ψ q : M → ℝ)).isOpen_compl.mem_nhds
          (fun h ↦ hp_not_q (hψ_supp q h))) fun _ hy ↦ image_eq_zero_of_notMem_tsupport hy⟩
  have hh₁_ev : ∀ p : Z, (h₁ : M → ℝ) =ᶠ[𝓝 p.val] fun y ↦ h₀ y + (s p • φ p y + t p • ψ p y) :=
    fun p ↦ by
      have hfin_ev : ∀ᶠ y in 𝓝 p.val, ∀ q : Z, q ≠ p → φ q y = 0 ∧ ψ q y = 0 := by
        rw [Filter.eventually_all]; intro q
        by_cases hqp : q = p
        · exact Filter.Eventually.of_forall fun _ h ↦ (h hqp).elim
        · filter_upwards [(hvanish p q hqp).1, (hvanish p q hqp).2] with y hy1 hy2 _; exact ⟨hy1,
          hy2⟩
      filter_upwards [hfin_ev] with y hy
      have hrew : h₁ y = h₀ y + ∑ q : Z, (s q * φ q y + t q * ψ q y) := by
        simp only [h₁, pert, ContMDiffMap.coe_add, ContMDiffMap.coe_sum, Pi.add_apply,
          Finset.sum_apply, Fintype.sum_sum_type, a, Sum.elim_inl, Sum.elim_inr,
          ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib]
      rw [hrew, Finset.sum_eq_single p]
      · simp [smul_eq_mul]
      · intro q _ hqp; obtain ⟨h1, h2⟩ := hy q hqp; simp [h1, h2]
      · intro hp; exact (hp (Finset.mem_univ p)).elim
  have hh₁_deriv : ∀ p : Z, ∀ v : E,
      mvfderiv I (h₁ : M → ℝ) p.val v =
        mvfderiv I (h₀ : M → ℝ) p.val v + t p * α p v := fun p v ↦ by
    have h0m : MDifferentiableAt I 𝓘(ℝ, ℝ) (h₀ : M → ℝ) p.val :=
      (h₀.contMDiff.mdifferentiable (by simp)) p.val
    have hφm : MDifferentiableAt I 𝓘(ℝ, ℝ) (s p • (φ p : M → ℝ)) p.val :=
      ((s p • φ p).contMDiff.mdifferentiable (by simp)) p.val
    have hψm : MDifferentiableAt I 𝓘(ℝ, ℝ) (t p • (ψ p : M → ℝ)) p.val :=
      ((t p • ψ p).contMDiff.mdifferentiable (by simp)) p.val
    have hEq : mvfderiv I (h₁ : M → ℝ) p.val =
        mvfderiv I (h₀ : M → ℝ) p.val +
          (s p • mvfderiv I (φ p : M → ℝ) p.val + t p • mvfderiv I (ψ p : M → ℝ) p.val) := by
      rw [(hh₁_ev p).mvfderiv_eq]
      change mvfderiv I ((h₀ : M → ℝ) + (s p • (φ p : M → ℝ) + t p • (ψ p : M → ℝ))) p.val = _
      rw [mvfderiv_add h0m (hφm.add hψm), mvfderiv_add hφm hψm,
        TauCeti.mvfderiv_const_smul_field, TauCeti.mvfderiv_const_smul_field]
    rw [hEq, hφ_deriv p, hψ_deriv p, smul_zero, zero_add]; rfl
  have hh₁_sep : ∀ p q : Z, p ≠ q → h₁ p.val ≠ h₁ q.val := fun p q hpq heq ↦ by
    have hval : ∀ r : Z, h₁ r.val = h₀ r.val + s r := fun r ↦ by
      have h := (hh₁_ev r).eq_of_nhds
      simp only [hφ_val r, hψ_val r, smul_eq_mul, mul_one, mul_zero, add_zero] at h; exact h
    rw [hval p, hval q] at heq
    have hne_e : ((eZ p).val : ℝ) - ((eZ q).val : ℝ) ≠ 0 := fun h0 ↦
      hpq (eZ.injective (Fin.ext (Nat.cast_injective (sub_eq_zero.mp h0))))
    exact hu_notBad ⟨(p, q), mem_univ _,
      (eq_div_of_mul_eq hne_e (by simp only [s] at heq; linarith)).symm⟩
  have hrecon_cont : Continuous (fun h : C^∞⟮I, M; ℝ⟯ ↦ differentialReconstructionMap X h m) := by
    let _ := smoothVectorFieldTopology I M
    exact (continuous_differentialReconstructionMap (I := I) (M := M) m).comp
      (continuous_const.prodMk continuous_id)
  have hloc_imm : ∀ p : Z, ∃ (O : Set M) (V : Set C^∞⟮I, M; ℝ⟯),
      IsOpen O ∧ p.val ∈ O ∧ IsOpen V ∧ h₁ ∈ V ∧ ∀ h ∈ V, ∀ y ∈ O, Function.Injective
        (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) (differentialReconstruction X h m) y) :=
    fun p ↦ by
      have hinj : Function.Injective
          (mfderiv I 𝓘(ℝ,
            EuclideanSpace ℝ (Fin m)) (differentialReconstructionMap X h₁ m) p.val) := by
        rw [coe_differentialReconstructionMap]
        refine injective_mfderiv_differentialReconstruction_of_cyclic_at_eq X h₁
          (hfin.mem_toFinset.mp p.property) hm ?_
        let β₀ : E →L[ℝ] ℝ := mvfderiv I (h₀ : M → ℝ) p.val
        have hfn : (fun v : E ↦ fun j : Fin d ↦ mvfderiv I (h₁ : M → ℝ) p.val
            (((fderiv ℝ (VectorField.mpullback 𝓘(ℝ, E) I (extChartAt I p.val).symm X)
              (extChartAt I p.val p.val)) ^ j.val) v)) =
            fun v : E ↦ fun j : Fin d ↦ (β₀ + t p • α p)
              (((fderiv ℝ (VectorField.mpullback 𝓘(ℝ, E) I (extChartAt I p.val).symm X)
                (extChartAt I p.val p.val)) ^ j.val) v) :=
                funext fun v ↦ funext fun j ↦ hh₁_deriv p _
        rw [hfn]; exact ht_cyc p
      obtain ⟨O, hO_open, hpO, hev⟩ :=
        exists_open_nhds_forall_injective_mfderiv (differentialReconstructionMap X h₁ m) hinj
      obtain ⟨V, hV_sub, hV_open, hh₁V⟩ :=
        _root_.mem_nhds_iff.mp (hrecon_cont.continuousAt.preimage_mem_nhds hev)
      exact ⟨O, V, hO_open, hpO, hV_open, hh₁V, fun h hh y hy ↦ by
        have := hV_sub hh y hy; rwa [coe_differentialReconstructionMap] at this⟩
  choose O_imm V_imm hO_imm_open hO_imm_mem hV_imm_open hV_imm_mem hV_imm_inj using hloc_imm
  have heval : Continuous (fun z : C^∞⟮I, M; ℝ⟯ × M ↦ z.1 z.2) :=
    ContMDiffMap.continuous_eval_manifoldWeakWhitney
  have hopen_pair : IsOpen {w : C^∞⟮I, M; ℝ⟯ × (M × M) | w.1 w.2.1 ≠ w.1 w.2.2} := isOpen_ne_fun
    (heval.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
    (heval.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
  have hloc_sep : ∀ p q : Z, ∃ (A B : Set M) (V : Set C^∞⟮I, M; ℝ⟯),
      IsOpen A ∧ p.val ∈ A ∧ IsOpen B ∧ q.val ∈ B ∧ IsOpen V ∧ h₁ ∈ V ∧
      (p ≠ q → ∀ h ∈ V, ∀ x ∈ A, ∀ y ∈ B, h x ≠ h y) := fun p q ↦ by
    by_cases hpq : p = q
    · exact ⟨Set.univ, Set.univ, Set.univ, isOpen_univ, mem_univ _, isOpen_univ, mem_univ _,
        isOpen_univ, mem_univ _, fun h ↦ (h hpq).elim⟩
    · obtain ⟨V', hV', W', hW', hVW'⟩ := mem_nhds_prod_iff.mp
        (hopen_pair.mem_nhds (x := (h₁, (p.val, q.val))) (hh₁_sep p q hpq))
      obtain ⟨V, hV_sub, hV_open, hh₁V⟩ := _root_.mem_nhds_iff.mp hV'
      obtain ⟨A', hA', B', hB', hAB'⟩ := mem_nhds_prod_iff.mp hW'
      obtain ⟨A, hA_sub, hA_open, hpA⟩ := _root_.mem_nhds_iff.mp hA'
      obtain ⟨B, hB_sub, hB_open, hqB⟩ := _root_.mem_nhds_iff.mp hB'
      exact ⟨A, B, V, hA_open, hpA, hB_open, hqB, hV_open, hh₁V, fun _ h hh x hx y hy ↦
        hVW' (mk_mem_prod (hV_sub hh) (hAB' (mk_mem_prod (hA_sub hx) (hB_sub hy))))⟩
  choose A_sep B_sep V_sep hA_open hA_mem hB_open hB_mem hVs_open hVs_mem hVs_sep using hloc_sep
  let W : M → Set M := fun p ↦ if hp : p ∈ Z then
    O_imm ⟨p, hp⟩ ∩ (⋂ q : Z, A_sep ⟨p, hp⟩ q) ∩ (⋂ q : Z, B_sep q ⟨p, hp⟩) else Set.univ
  let U₁ : Set C^∞⟮I, M; ℝ⟯ := U_h ∩ (⋂ p : Z, V_imm p) ∩ (⋂ p : Z, ⋂ q : Z, V_sep p q)
  refine ⟨h₁, U₁, W, (hUh_open.inter (isOpen_iInter_of_finite hV_imm_open)).inter
      (isOpen_iInter_of_finite fun p ↦ isOpen_iInter_of_finite fun q ↦ hVs_open p q),
    ⟨⟨hδ_ball ha_ball, mem_iInter.mpr hV_imm_mem⟩,
      mem_iInter.mpr fun p ↦ mem_iInter.mpr fun q ↦ hVs_mem p q⟩,
    inter_subset_left.trans inter_subset_left, ?_, ?_, ?_⟩
  · intro p hp; simp only [W, hp, dite_true]
    exact ⟨((hO_imm_open ⟨p, hp⟩).inter (isOpen_iInter_of_finite fun q ↦ hA_open ⟨p, hp⟩ q)).inter
      (isOpen_iInter_of_finite fun q ↦ hB_open q ⟨p, hp⟩),
      ⟨⟨hO_imm_mem ⟨p, hp⟩, mem_iInter.mpr fun q ↦ hA_mem ⟨p, hp⟩ q⟩,
        mem_iInter.mpr fun q ↦ hB_mem q ⟨p, hp⟩⟩⟩
  · intro h hh p hp y hy; simp only [W, hp, dite_true] at hy
    exact hV_imm_inj ⟨p, hp⟩ h (mem_iInter.mp hh.1.2 ⟨p, hp⟩) y hy.1.1
  · intro h hh p hp q hq hpq x hx y hy; simp only [W, hp, hq, dite_true] at hx hy
    exact hVs_sep ⟨p, hp⟩ ⟨q, hq⟩ (fun h' ↦ hpq (congrArg Subtype.val h')) h
      (mem_iInter.mp (mem_iInter.mp hh.2 ⟨p, hp⟩) ⟨q, hq⟩)
      x (mem_iInter.mp hx.1.2 ⟨q, hq⟩) y (mem_iInter.mp hy.2 ⟨p, hp⟩)

private lemma exists_face_normalization {d' : ℕ} {v : Fin (d' + 1) → ℝ} (hv : v ≠ 0) :
    ∃ (r : Fin (d' + 1)) (c : ℝ) (w : Fin d' →
      ℝ), c ≠ 0 ∧ (∀ i : Fin d', w i ∈ Set.Icc (-1 : ℝ) 1) ∧
      v = c • Fin.insertNth (α := fun _ ↦ ℝ) r (1 : ℝ) w := by
  obtain ⟨r, -, hr_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (d' + 1)))
    (fun i ↦ |v i|) Finset.univ_nonempty
  have hvr_ne : v r ≠ 0 := fun h0 ↦ hv (funext fun i ↦ abs_nonpos_iff.mp (by
    simpa [h0] using hr_max i (Finset.mem_univ i)))
  refine ⟨r, v r, fun i ↦ v (r.succAbove i) / v r, hvr_ne, fun i ↦ abs_le.mp (by
    rw [abs_div, div_le_one (abs_pos.mpr hvr_ne)]; exact hr_max (r.succAbove i)
      (Finset.mem_univ _)),
    funext fun j ↦ ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul]
  exact Fin.succAboveCases (α := fun j ↦ v j = v r * Fin.insertNth (α := fun _ ↦ ℝ) r (1 : ℝ)
    (fun i ↦ v (r.succAbove i) / v r) j) r (by simp) (fun i ↦ by simp [mul_div_cancel₀ _ hvr_ne]) j

private lemma differentiable_insertNth_one {d' : ℕ} (r : Fin (d' + 1)) :
    Differentiable ℝ (fun w : Fin d' → ℝ ↦ Fin.insertNth (α := fun _ ↦ ℝ) r (1 : ℝ) w) :=
  differentiable_pi.mpr fun j ↦ Fin.succAboveCases
    (α := fun j ↦ Differentiable ℝ (fun w : Fin d' → ℝ ↦
      Fin.insertNth (α := fun _ ↦ ℝ) r (1 : ℝ) w j))
    r (by simp) (fun i ↦ by simpa using differentiable_apply i) j

open scoped TauCeti.ManifoldWeakWhitney in
private lemma step2_clean_compact_flowBox
    {d' : ℕ} (hd : Module.finrank ℝ E = d' + 1)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) {x₀ : M} (hx₀ : X x₀ ≠ 0) :
    ∃ (O K : Set M), IsOpen O ∧ x₀ ∈ O ∧ IsCompact K ∧ O ⊆ K ∧
      ∀ (h : C^∞⟮I, M; ℝ⟯) (U : Set C^∞⟮I, M; ℝ⟯), IsOpen U → h ∈ U →
        ∃ h' ∈ U, ∀ y ∈ K,
          Function.Injective
            (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * (d' + 1) + 1)))
              (differentialReconstruction X h' (2 * (d' + 1) + 1)) y) := by
  set m := 2 * (d' + 1) + 1
  obtain ⟨φ, hx₀φ, hφ, hφs, hφX⟩ := exists_flowBox_chart hd X hx₀
  choose ψ V_ψ hV_open hV_mem _ _ hψ_eq using fun p : Fin m × Fin (d' + 1) ↦
    exists_contMDiffMap_eqOn_of_openPartialHomeomorph φ hφ hx₀φ isOpen_univ (mem_univ x₀)
      (contDiff_flowMono m p)
  let V : Set M := φ.source ∩ ⋂ p : Fin m × Fin (d' + 1), V_ψ p
  have hV_isOpen : IsOpen V := φ.open_source.inter (isOpen_iInter_of_finite hV_open)
  have hV_sub_src : V ⊆ φ.source := inter_subset_left
  obtain ⟨K, hK_nhds, hK_closed, hK_sub_V⟩ :=
    exists_mem_nhds_isClosed_subset (hV_isOpen.mem_nhds ⟨hx₀φ, mem_iInter.mpr hV_mem⟩)
  obtain ⟨O, hO_sub, hO_open, hx₀O⟩ := _root_.mem_nhds_iff.mp hK_nhds
  refine ⟨O, K, hO_open, hx₀O, hK_closed.isCompact, hO_sub, fun h U hU_open hhU ↦ ?_⟩
  let U_z : Set (Fin (d' + 1) → ℝ) := φ.target ∩ φ.symm ⁻¹' V
  have hUz_open : IsOpen U_z := φ.continuousOn_symm.isOpen_inter_preimage φ.open_target hV_isOpen
  let K_z : Set (Fin (d' + 1) → ℝ) := φ '' K
  have hKz_sub : K_z ⊆ U_z := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨φ.map_source (hV_sub_src (hK_sub_V hy)),
      by simpa [φ.left_inv (hV_sub_src (hK_sub_V hy))] using hK_sub_V hy⟩
  let B : Set (Fin d' → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (-1 : ℝ) 1
  let Z := (Fin (d' + 1) → ℝ) × (Fin d' → ℝ)
  let P := (Fin m × Fin (d' + 1)) → ℝ
  have hdim_lt : Module.finrank ℝ Z < Module.finrank ℝ (Fin m → ℝ) := by
    simp only [Z, Module.finrank_prod, Module.finrank_fin_fun, m]; omega
  let g_face : Fin (d' + 1) → Z → (Fin m → ℝ) := fun r q j ↦
    fderiv ℝ ((iteratedSmoothLieDeriv X h j.val : M → ℝ) ∘ φ.symm) q.1
      (Fin.insertNth (α := fun _ ↦ ℝ) r (1 : ℝ) q.2)
  let c_face : Fin (d' + 1) → Z → Fin m → (Fin m × Fin (d' + 1)) → ℝ := fun r q j p ↦
    fderiv ℝ (dirDeriv0 j.val (flowMono m p)) q.1 (Fin.insertNth (α := fun _ ↦ ℝ) r (1 : ℝ) q.2)
  let L_face : Fin (d' + 1) → Z → (P →L[ℝ] (Fin m → ℝ)) := fun r q ↦ matrixCLM (c_face r q)
  have hg_diff : ∀ r ∈ (Finset.univ : Finset (Fin (d' + 1))),
      DifferentiableOn ℝ (g_face r) (U_z ×ˢ Set.univ) := fun r _ ↦
    differentiableOn_pi.mpr fun j q hq ↦ by
      have hcd2 : ContDiffAt ℝ 2 ((iteratedSmoothLieDeriv X h j.val : M → ℝ) ∘ φ.symm) q.1 :=
        ((((iteratedSmoothLieDeriv X h j.val).contMDiff.comp_contMDiffOn hφs).contDiffOn).contDiffAt
          (φ.open_target.mem_nhds hq.1.1)).of_le (WithTop.coe_le_coe.mpr le_top)
      have hf1 := ((hcd2.fderiv_right (by norm_num)).differentiableAt one_ne_zero).comp q
        differentiableAt_fst
      have hf2 := ((differentiable_insertNth_one r) q.2).comp q differentiableAt_snd
      exact (hf1.clm_apply hf2).differentiableWithinAt
  have hL_diff : ∀ r ∈ (Finset.univ : Finset (Fin (d' + 1))),
      DifferentiableOn ℝ (L_face r) (U_z ×ˢ Set.univ) := fun r _ ↦
    differentiableOn_matrixCLM fun j p q _ ↦ by
      have hf1 := (((contDiff_dirDeriv0 (contDiff_flowMono m p) j.val).fderiv_right (m := ∞)
        (by simp)).differentiable (by simp) q.1).comp q differentiableAt_fst
      have hf2 := ((differentiable_insertNth_one r) q.2).comp q differentiableAt_snd
      exact (hf1.clm_apply hf2).differentiableWithinAt
  have hL_surj : ∀ r ∈ (Finset.univ : Finset (Fin (d' + 1))),
      ∀ q ∈ K_z ×ˢ B, Function.Surjective (L_face r q) := by
    intro r _ q _ y
    let M : Fin m → Fin m → ℝ := fun j k ↦ c_face r q j (k, r)
    obtain ⟨c, hc⟩ := surjective_of_upperTriangular M
      (fun j k hjk ↦ fderiv_dirDeriv0_flowMono_gt j k r hjk _ _)
      (fun k ↦ by
        change fderiv ℝ (dirDeriv0 k.val (flowMono m (k, r))) q.1
          (Fin.insertNth (α := fun _ ↦ ℝ) r (1 : ℝ) q.2) ≠ 0
        rw [fderiv_dirDeriv0_flowMono_diag k r]; simp) y
    refine ⟨fun p ↦ if p.2 = r then c p.1 else 0, funext fun j ↦ ?_⟩
    have hsum : L_face r q (fun p ↦ if p.2 = r then c p.1 else 0) j = ∑ k : Fin m, c k * M j k := by
      change ∑ p : Fin m × Fin (d' + 1), (if p.2 = r then c p.1 else 0) * c_face r q j p = _
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_eq_single r]
      · simp [M]
      · intro r' _ hr'; simp [hr']
      · intro hr; exact (hr (Finset.mem_univ r)).elim
    rw [hsum]; exact congr_fun hc j
  have hdense := dense_goodParam_of_surjective_finset hdim_lt
    (Finset.univ : Finset (Fin (d' + 1))) (fun _ _ ↦ hUz_open.prod isOpen_univ)
    (fun _ _ ↦ (hK_closed.isCompact.image_of_continuousOn
      (φ.continuousOn.mono (hK_sub_V.trans hV_sub_src))).prod
      (isCompact_univ_pi fun _ ↦ isCompact_Icc))
    (fun _ _ ↦ prod_mono hKz_sub (subset_univ _)) hg_diff hL_diff hL_surj
  let pert : P → C^∞⟮I, M; ℝ⟯ := fun a ↦ h + ∑ p : Fin m × Fin (d' + 1), a p • ψ p
  have hpert0 : pert 0 = h := by
    change h + ∑ p : Fin m × Fin (d' + 1), (0 : ℝ) • ψ p = h; simp
  obtain ⟨a, ha_U, ha_good⟩ := (dense_iff_inter_open.mp hdense) (pert ⁻¹' U)
    (hU_open.preimage (continuous_finsetLinearComb_manifoldWeakWhitney h ψ))
    ⟨0, by rw [mem_preimage, hpert0]; exact hhU⟩
  refine ⟨pert a, ha_U, fun y hyK ↦ ?_⟩
  rw [← coe_differentialReconstructionMap X (pert a) m]
  refine injective_mfderiv_of_injective_fderiv_comp_flowBox hφ hφs
    (differentialReconstructionMap X (pert a) m) (hV_sub_src (hK_sub_V hyK)) ?_
  set z := φ y
  have hz_Uz : z ∈ U_z := hKz_sub ⟨y, hyK, rfl⟩
  have hcoord_eq : ∀ j : Fin m, ∀ v : Fin (d' + 1) → ℝ,
      (fderiv ℝ ((differentialReconstructionMap X (pert a) m : M → EuclideanSpace ℝ (Fin m)) ∘
        φ.symm) z v).ofLp j =
        fderiv ℝ ((iteratedSmoothLieDeriv X h j.val : M → ℝ) ∘ φ.symm) z v +
        ∑ p : Fin m × Fin (d' + 1), a p * fderiv ℝ (dirDeriv0 j.val (flowMono m p)) z v :=
    fun j v ↦ by
      have hdiff_recon : DifferentiableAt ℝ
          ((differentialReconstructionMap X (pert a) m : M →
            EuclideanSpace ℝ (Fin m)) ∘ φ.symm) z :=
        (((differentialReconstructionMap X (pert a) m).contMDiff.comp_contMDiffOn
          hφs).contDiffOn.contDiffAt (φ.open_target.mem_nhds hz_Uz.1)).differentiableAt (by simp)
      have hcomp_eval : (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) ∘
          ((differentialReconstructionMap X (pert a) m : M → EuclideanSpace ℝ (Fin m)) ∘ φ.symm) =
          ((iteratedSmoothLieDeriv X (pert a) j.val : M → ℝ) ∘ φ.symm) := by funext u; simp
      have hfd_eval := (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).hasFDerivAt.comp z
        hdiff_recon.hasFDerivAt
      rw [hcomp_eval] at hfd_eval
      change (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)
        (fderiv ℝ ((differentialReconstructionMap X (pert a) m : M →
          EuclideanSpace ℝ (Fin m)) ∘ φ.symm) z v) = _
      rw [← ContinuousLinearMap.comp_apply, (DFunLike.congr_fun hfd_eval.fderiv v).symm]
      have hlie_pert : iteratedSmoothLieDeriv X (pert a) j.val =
          iteratedSmoothLieDeriv X h j.val +
            ∑ p : Fin m × Fin (d' + 1), a p • iteratedSmoothLieDeriv X (ψ p) j.val := by
        simp only [pert, iteratedSmoothLieDeriv_add, iteratedSmoothLieDeriv_finset_sum]
        congr 1
        exact Finset.sum_congr rfl fun p _ ↦ iteratedSmoothLieDeriv_smul X (a p) (ψ p) j.val
      have hev_fn : ((iteratedSmoothLieDeriv X (pert a) j.val : M → ℝ) ∘ φ.symm) =ᶠ[𝓝 z]
          fun u ↦ ((iteratedSmoothLieDeriv X h j.val : M → ℝ) ∘ φ.symm) u +
            ∑ p : Fin m × Fin (d' + 1), a p * dirDeriv0 j.val (flowMono m p) u := by
        filter_upwards [hUz_open.mem_nhds hz_Uz] with u hu
        have hψ_flow : ∀ p : Fin m × Fin (d' + 1),
            iteratedSmoothLieDeriv X (ψ p) j.val (φ.symm u) = dirDeriv0 j.val (flowMono m p) u :=
          fun p ↦ by
            have h' := iteratedSmoothLieDeriv_eq_dirDeriv0_in_flowBox X hφ hφX hV_isOpen hV_sub_src
              (contDiff_flowMono m p)
                (fun w hw ↦ hψ_eq p w (mem_iInter.mp hw.2 p)) j.val (φ.symm u) hu.2
            simpa [φ.right_inv hu.1] using h'
        simp only [Function.comp_apply, hlie_pert, ContMDiffMap.coe_add, ContMDiffMap.coe_sum,
          ContMDiffMap.coe_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          hψ_flow]
      rw [hev_fn.fderiv_eq]
      have hdiff_h : DifferentiableAt ℝ ((iteratedSmoothLieDeriv X h j.val : M → ℝ) ∘ φ.symm) z :=
        (((iteratedSmoothLieDeriv X h j.val).contMDiff.comp_contMDiffOn hφs).contDiffOn.contDiffAt
          (φ.open_target.mem_nhds hz_Uz.1)).differentiableAt (by simp)
      have hdiff_term : ∀ p : Fin m × Fin (d' + 1),
          DifferentiableAt ℝ (fun u ↦ a p * dirDeriv0 j.val (flowMono m p) u) z := fun p ↦
        ((contDiff_dirDeriv0 (contDiff_flowMono m p) j.val).differentiable
          (by simp) z).const_mul (a p)
      rw [fderiv_fun_add hdiff_h (DifferentiableAt.fun_sum fun p _ ↦ hdiff_term p),
        add_apply, fderiv_fun_sum fun p _ ↦ hdiff_term p, sum_apply]
      congr 1
      exact Finset.sum_congr rfl fun p _ ↦ by
        rw [fderiv_const_mul ((contDiff_dirDeriv0 (contDiff_flowMono m p) j.val).differentiable
          (by simp) z), smul_apply, smul_eq_mul]
  intro v₁ v₂ hv; by_contra hne
  have hker : fderiv ℝ ((differentialReconstructionMap X (pert a) m : M →
      EuclideanSpace ℝ (Fin m)) ∘ φ.symm) z (v₁ - v₂) = 0 := by rw [map_sub, hv, sub_self]
  obtain ⟨r, c, w, hc_ne, hwB, hv_eq⟩ := exists_face_normalization (sub_ne_zero.mpr hne)
  rw [hv_eq, map_smul, smul_eq_zero] at hker
  apply ha_good r (Finset.mem_univ r) (z, w) ⟨⟨y, hyK, rfl⟩, fun i _ ↦ hwB i⟩
  funext j
  have hj := congrArg (fun x : EuclideanSpace ℝ (Fin m) ↦ x.ofLp j) (hker.resolve_left hc_ne)
  rwa [hcoord_eq j (Fin.insertNth (α := fun _ ↦ ℝ) r (1 : ℝ) w), WithLp.ofLp_zero, Pi.zero_apply]
    at hj

open scoped TauCeti.ManifoldWeakWhitney in
private lemma step3_clean_pair_left
    {d' : ℕ} (hd : Module.finrank ℝ E = d' + 1)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) {x₀ y₀ : M} (hne : x₀ ≠ y₀) (hx₀ : X x₀ ≠ 0) :
    ∃ (Ox Oy Kx Ky : Set M),
      IsOpen Ox ∧ x₀ ∈ Ox ∧ IsOpen Oy ∧ y₀ ∈ Oy ∧ IsCompact Kx ∧ Ox ⊆ Kx ∧ IsCompact Ky ∧ Oy ⊆ Ky ∧
      ∀ (h : C^∞⟮I, M; ℝ⟯) (U : Set C^∞⟮I, M; ℝ⟯), IsOpen U → h ∈ U →
        ∃ h' ∈ U, ∀ q ∈ Kx ×ˢ Ky,
          differentialReconstruction X h' (2 * (d' + 1) + 1) q.1 ≠
            differentialReconstruction X h' (2 * (d' + 1) + 1) q.2 := by
  set m := 2 * (d' + 1) + 1
  obtain ⟨Ux, Uy, hUx_open, hUy_open, hx₀Ux, hy₀Uy, hdisj⟩ := t2_separation hne
  obtain ⟨φ, hx₀φ, hφ, hφs, hφX⟩ := exists_flowBox_chart hd X hx₀
  choose ψ V_ψ hV_open hV_mem _ hψ_supp hψ_eq using fun k : Fin m ↦
    exists_contMDiffMap_eqOn_of_openPartialHomeomorph φ hφ hx₀φ hUx_open hx₀Ux (contDiff_monA k.val)
  let Vx : Set M := Ux ∩ φ.source ∩ ⋂ k : Fin m, V_ψ k
  have hVx_open : IsOpen Vx :=
    (hUx_open.inter φ.open_source).inter (isOpen_iInter_of_finite hV_open)
  have hVx_sub_src : Vx ⊆ φ.source := inter_subset_left.trans inter_subset_right
  let Vy : Set M := Uy ∩ (extChartAt I y₀).source
  have hVy_open : IsOpen Vy := hUy_open.inter (isOpen_extChartAt_source y₀)
  obtain ⟨Kx, hKx_nhds, hKx_closed, hKx_sub⟩ :=
    exists_mem_nhds_isClosed_subset (hVx_open.mem_nhds ⟨⟨hx₀Ux, hx₀φ⟩, mem_iInter.mpr hV_mem⟩)
  obtain ⟨Ox, hOx_sub, hOx_open, hx₀Ox⟩ := _root_.mem_nhds_iff.mp hKx_nhds
  obtain ⟨Ky, hKy_nhds, hKy_closed, hKy_sub⟩ :=
    exists_mem_nhds_isClosed_subset (hVy_open.mem_nhds ⟨hy₀Uy, mem_extChartAt_source y₀⟩)
  obtain ⟨Oy, hOy_sub, hOy_open, hy₀Oy⟩ := _root_.mem_nhds_iff.mp hKy_nhds
  refine ⟨Ox, Oy, Kx, Ky, hOx_open, hx₀Ox, hOy_open, hy₀Oy,
    hKx_closed.isCompact, hOx_sub, hKy_closed.isCompact, hOy_sub, fun h U hU_open hhU ↦ ?_⟩
  let Uz : Set (Fin (d' + 1) → ℝ) := φ.target ∩ φ.symm ⁻¹' Vx
  let Kz : Set (Fin (d' + 1) → ℝ) := φ '' Kx
  have hKz_sub : Kz ⊆ Uz := fun _ ⟨x, hx, he⟩ ↦ he ▸
    ⟨φ.map_source (hVx_sub_src (hKx_sub hx)),
      by simpa [φ.left_inv (hVx_sub_src (hKx_sub hx))] using hKx_sub hx⟩
  let Uw : Set E := (extChartAt I y₀).target ∩ (extChartAt I y₀).symm ⁻¹' Vy
  let Kw : Set E := (extChartAt I y₀) '' Ky
  have hKw_sub : Kw ⊆ Uw := fun _ ⟨y, hy, he⟩ ↦ he ▸
    ⟨(extChartAt I y₀).map_source (hKy_sub hy).2, by
      change (extChartAt I y₀).symm (extChartAt I y₀ y) ∈ Vy
      rw [(extChartAt I y₀).left_inv (hKy_sub hy).2]; exact hKy_sub hy⟩
  let Z := (Fin (d' + 1) → ℝ) × E
  have hdim_lt : Module.finrank ℝ Z < Module.finrank ℝ (Fin m → ℝ) := by
    simp only [Z, Module.finrank_prod, Module.finrank_fin_fun, hd, m]; omega
  let g : Z → (Fin m → ℝ) := fun q j ↦
    iteratedSmoothLieDeriv X h j.val (φ.symm q.1) -
      iteratedSmoothLieDeriv X h j.val ((extChartAt I y₀).symm q.2)
  let c_mat : Z → Fin m → Fin m → ℝ := fun q j k ↦ dirDeriv0 j.val (monA k.val) q.1
  let L : Z → ((Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) := fun q ↦ matrixCLM (c_mat q)
  have hg_diff : DifferentiableOn ℝ g (Uz ×ˢ Uw) := differentiableOn_pi.mpr fun j q hq ↦ by
    have h1 : DifferentiableAt ℝ ((iteratedSmoothLieDeriv X h j.val : M → ℝ) ∘ φ.symm) q.1 :=
      (((iteratedSmoothLieDeriv X h j.val).contMDiff.comp_contMDiffOn hφs).contDiffOn.contDiffAt
        (φ.open_target.mem_nhds hq.1.1)).differentiableAt (by simp)
    have h2 : DifferentiableAt ℝ
        ((iteratedSmoothLieDeriv X h j.val : M → ℝ) ∘ (extChartAt I y₀).symm) q.2 :=
      (((iteratedSmoothLieDeriv X h j.val).contMDiff.comp_contMDiffOn
        (contMDiffOn_extChartAt_symm y₀)).contDiffOn.contDiffAt
        ((isOpen_extChartAt_target y₀).mem_nhds hq.2.1)).differentiableAt (by simp)
    exact ((h1.comp q differentiableAt_fst).sub
      (h2.comp q differentiableAt_snd)).differentiableWithinAt
  have hL_diff : DifferentiableOn ℝ L (Uz ×ˢ Uw) := differentiableOn_matrixCLM fun j k ↦
    (((contDiff_dirDeriv0 (contDiff_monA k.val) j.val).differentiable (by simp)).comp
      differentiable_fst).differentiableOn
  have hL_surj : ∀ q ∈ Kz ×ˢ Kw, Function.Surjective (L q) := fun q _ ↦
    surjective_of_upperTriangular (c_mat q)
      (fun j k hjk ↦ by
        simp only [c_mat, dirDeriv0_monA]
        have hn : ¬ j.val ≤ k.val := by omega
        simp only [hn, ite_false])
      (fun j ↦ by simp only [c_mat, dirDeriv0_monA, le_rfl, ite_true, Nat.sub_self, monA]; simp)
  have hdense := dense_goodParam_of_surjective hdim_lt
    ((φ.continuousOn_symm.isOpen_inter_preimage φ.open_target hVx_open).prod
      ((continuousOn_extChartAt_symm y₀).isOpen_inter_preimage
        (isOpen_extChartAt_target y₀) hVy_open))
    ((hKx_closed.isCompact.image_of_continuousOn
      (φ.continuousOn.mono (hKx_sub.trans hVx_sub_src))).prod
      (hKy_closed.isCompact.image_of_continuousOn
        ((continuousOn_extChartAt y₀).mono (hKy_sub.trans inter_subset_right))))
    (prod_mono hKz_sub hKw_sub) hg_diff hL_diff hL_surj
  let pert : (Fin m → ℝ) → C^∞⟮I, M; ℝ⟯ := fun a ↦ h + ∑ k : Fin m, a k • ψ k
  have hpert0 : pert 0 = h := by simp [pert]
  obtain ⟨a, ha_U, ha_good⟩ := (dense_iff_inter_open.mp hdense) (pert ⁻¹' U)
    (hU_open.preimage (continuous_finsetLinearComb_manifoldWeakWhitney h ψ))
    ⟨0, by rw [mem_preimage, hpert0]; exact hhU⟩
  refine ⟨pert a, ha_U, ?_⟩
  rintro ⟨x, y⟩ ⟨hxK, hyK⟩ heq
  have hxVx : x ∈ Vx := hKx_sub hxK; have hyVy : y ∈ Vy := hKy_sub hyK
  have hψ_vanish_y : ∀ (k j : Fin m), iteratedSmoothLieDeriv X (ψ k) j.val y = 0 := fun k j ↦
    iteratedSmoothLieDeriv_eq_zero_on_open X hUy_open (fun w hw ↦
      image_eq_zero_of_notMem_tsupport fun hs ↦ Set.disjoint_left.mp hdisj (hψ_supp k hs).1 hw)
      j.val y hyVy.1
  have hψ_val_x : ∀ (k j : Fin m),
      iteratedSmoothLieDeriv X (ψ k) j.val x = dirDeriv0 j.val (monA k.val) (φ x) := fun k j ↦
    iteratedSmoothLieDeriv_eq_dirDeriv0_in_flowBox X hφ hφX hVx_open hVx_sub_src
      (contDiff_monA k.val) (fun w hw ↦ hψ_eq k w (mem_iInter.mp hw.2 k)) j.val x hxVx
  apply ha_good (φ x, extChartAt I y₀ y) ⟨⟨x, hxK, rfl⟩, ⟨y, hyK, rfl⟩⟩
  funext j
  have hj := congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v.ofLp j) heq
  simp only [differentialReconstruction_ofLp, pert, iteratedSmoothLieDeriv_add,
    iteratedSmoothLieDeriv_finset_sum, ContMDiffMap.coe_add, ContMDiffMap.coe_sum,
    Pi.add_apply, Finset.sum_apply] at hj
  have hjx : ∀ k : Fin m, iteratedSmoothLieDeriv X (a k • ψ k) j.val x =
      a k * dirDeriv0 j.val (monA k.val) (φ x) := fun k ↦ by
    rw [iteratedSmoothLieDeriv_smul]; simp [hψ_val_x k j]
  have hjy : ∀ k : Fin m, iteratedSmoothLieDeriv X (a k • ψ k) j.val y = 0 := fun k ↦ by
    rw [iteratedSmoothLieDeriv_smul]; simp [hψ_vanish_y k j]
  simp only [hjx, hjy, Finset.sum_const_zero, add_zero] at hj
  change g (φ x, extChartAt I y₀ y) j + L (φ x, extChartAt I y₀ y) a j = 0
  simp only [g, L, matrixCLM_apply, c_mat]
  rw [φ.left_inv (hVx_sub_src hxVx), (extChartAt I y₀).left_inv hyVy.2]; linarith

/-- **Fixed-vector-field observable density for differential Takens embeddings.**
On a compact Hausdorff boundaryless smooth manifold `M`, let `X` be a smooth vector field with
finitely many equilibria `Z = {p | X p = 0}` such that the linearized vector field at every
equilibrium admits a cyclic covector. Then the smooth scalar observables `h : C^∞⟮I, M; ℝ⟯` whose
`(2 * finrank ℝ E + 1)`-dimensional differential reconstruction map is a smooth embedding form a
dense subset in the weak Whitney `C^∞` topology. -/
theorem dense_observable_differentialReconstruction_isSmoothEmbedding
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hfin : {p : M | X p = 0}.Finite)
    (hcyc : ∀ p : M, X p = 0 →
      ∃ α : E →L[ℝ] ℝ,
        Function.Injective (fun v : E ↦ fun m : Fin (Module.finrank ℝ E) ↦
          α (((fderiv ℝ (VectorField.mpullback 𝓘(ℝ, E) I (extChartAt I p).symm X)
            (extChartAt I p p)) ^ m.val) v))) :
    let _ := ContMDiffMap.manifoldWeakWhitneyTopology
      (I := I) (M := M) (J := 𝓘(ℝ, ℝ)) (N := ℝ) (n := ∞)
    Dense {h : C^∞⟮I, M; ℝ⟯ |
      Manifold.IsSmoothEmbedding I
        𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Module.finrank ℝ E + 1))) ∞
        (differentialReconstruction X h (2 * Module.finrank ℝ E + 1))} := by
  classical
  open scoped TauCeti.ManifoldWeakWhitney in
  by_cases hd0 : Module.finrank ℝ E = 0
  · let _ := smoothVectorFieldTopology I M
    have hE : Subsingleton E := Module.finrank_zero_iff.mp hd0
    have hdense0 := (takens_differential_embedding_zeroDim (I := I) (M := M) hd0).2
    rw [dense_iff_inter_open] at hdense0 ⊢
    intro U hU ⟨h₀, hh₀⟩
    obtain ⟨⟨X', h⟩, ⟨_, hhU⟩, hemb⟩ :=
      hdense0 (Set.univ ×ˢ U) (isOpen_univ.prod hU) ⟨(X, h₀), mem_univ X, hh₀⟩
    have hXeq : X' = X := by
      ext x; have _ : Subsingleton (TangentSpace I x) := hE; exact Subsingleton.elim _ _
    rw [hXeq] at hemb; exact ⟨h, hhU, hemb⟩
  · obtain ⟨d', hd⟩ := Nat.exists_eq_succ_of_ne_zero hd0
    rw [hd]; set m := 2 * (d' + 1) + 1
    have hrecon_cont : Continuous (fun h : C^∞⟮I, M; ℝ⟯ ↦ differentialReconstructionMap X h m) := by
      let _ := smoothVectorFieldTopology I M
      exact (continuous_differentialReconstructionMap (I := I) (M := M) m).comp
        (continuous_const.prodMk continuous_id)
    rw [dense_iff_inter_open]; intro U_h hUh_open ⟨h₀, hh₀⟩
    obtain ⟨h₁, U₁, W, hU₁_open, hh₁U₁, hU₁_sub, hW_open, hU₁_imm, hU₁_sep⟩ :=
      step1_perturb_equilibria X hfin hcyc (m := m) (by omega) h₀ hUh_open hh₀
    set Z := hfin.toFinset
    let K_out : Set M := (⋃ p ∈ Z, W p)ᶜ
    have hK_out_compact : IsCompact K_out :=
      (isOpen_biUnion fun p hp ↦ (hW_open p hp).1).isClosed_compl.isCompact
    choose O_f K_f hOf_open hOf_mem hKf_compact hOf_sub hKf_clean using fun x : K_out ↦
      step2_clean_compact_flowBox hd X (fun hx0 ↦
        x.property (mem_biUnion (hfin.mem_toFinset.mpr hx0)
          (hW_open x.val (hfin.mem_toFinset.mpr hx0)).2))
    obtain ⟨s_f, hs_f⟩ := hK_out_compact.elim_finite_subcover O_f hOf_open fun x hx ↦
      mem_iUnion.mpr ⟨⟨x, hx⟩, hOf_mem ⟨x, hx⟩⟩
    obtain ⟨h₂, hh₂U₁, hh₂_out⟩ := exists_mem_open_forall_finset
      (P := fun i h ↦ ∀ y ∈ K_f i, Function.Injective
        (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) (differentialReconstruction X h m) y))
      hU₁_open hh₁U₁
      (fun i ↦ by
        have ho := (isOpen_setOf_forall_injective_mfderiv_on_compact (hKf_compact i)).preimage
          hrecon_cont
        have hset : (fun h : C^∞⟮I, M; ℝ⟯ ↦ differentialReconstructionMap X h m) ⁻¹'
            {f | ∀ z ∈ K_f i, Function.Injective (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) f z)} =
            {h | ∀ y ∈ K_f i, Function.Injective
              (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) (differentialReconstruction X h m) y)} := by
          ext h; simp only [mem_preimage, mem_ofPred_eq]; rw [coe_differentialReconstructionMap]
        rwa [hset] at ho)
      hKf_clean s_f
    have hh₂_imm : Manifold.IsImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞
        (differentialReconstructionMap X h₂ m) := by
      refine (differentialReconstructionMap X h₂ m).contMDiff.isImmersion_of_injective_mfderiv
        (by simp) fun y ↦ ?_
      rw [coe_differentialReconstructionMap]
      by_cases hyW : y ∈ ⋃ p ∈ Z, W p
      · obtain ⟨p, hpZ, hyp⟩ := mem_iUnion₂.mp hyW; exact hU₁_imm h₂ hh₂U₁ p hpZ y hyp
      · obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.mp (hs_f hyW); exact hh₂_out i hi y (hOf_sub i hyi)
    have hopen_imm : IsOpen {h : C^∞⟮I, M; ℝ⟯ |
        Manifold.IsImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞
          (differentialReconstructionMap X h m)} :=
      (ContMDiffMap.isOpen_setOf_isImmersion (I := I)
        (J := 𝓘(ℝ, EuclideanSpace ℝ (Fin m))) (M := M)
        (N := EuclideanSpace ℝ (Fin m)) (by simp)).preimage hrecon_cont
    obtain ⟨C, hC_open, hC_cov, U_loc, hU_loc_nhds, hU_loc_inj⟩ :=
      ContMDiffMap.exists_finite_cover_uniform_injOn_of_isImmersion
        (differentialReconstructionMap X h₂ m) hh₂_imm (by simp)
    obtain ⟨U_loc', hU_loc'_sub, hU_loc'_open, hh₂U_loc'⟩ :=
      _root_.mem_nhds_iff.mp (hrecon_cont.continuousAt.preimage_mem_nhds hU_loc_nhds)
    let U₂ : Set C^∞⟮I, M; ℝ⟯ :=
      U₁ ∩ {h : C^∞⟮I, M; ℝ⟯ |
        Manifold.IsImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞
          (differentialReconstructionMap X h m)} ∩ U_loc'
    let W_diag : Set (M × M) :=
      (⋃ V ∈ C, V ×ˢ V) ∪ (⋃ p ∈ Z, ⋃ q ∈ Z.erase p, W p ×ˢ W q)
    have hW_diag_open : IsOpen W_diag :=
      (isOpen_biUnion fun V hV ↦ (hC_open V hV).prod (hC_open V hV)).union
        (isOpen_biUnion fun p hp ↦ isOpen_biUnion fun q hq ↦
          (hW_open p hp).1.prod (hW_open q (Finset.mem_of_mem_erase hq)).1)
    let Δ_rem : Set (M × M) := W_diagᶜ
    have hpair : ∀ q : Δ_rem, ∃ (Ox Oy Kx Ky : Set M),
        IsOpen Ox ∧ q.val.1 ∈ Ox ∧ IsOpen Oy ∧ q.val.2 ∈ Oy ∧ IsCompact Kx ∧ Ox ⊆ Kx ∧
        IsCompact Ky ∧ Oy ⊆ Ky ∧ ∀ (h : C^∞⟮I, M; ℝ⟯) (U : Set C^∞⟮I, M; ℝ⟯),
          IsOpen U → h ∈ U → ∃ h' ∈ U, ∀ z ∈ Kx ×ˢ Ky,
            differentialReconstruction X h' m z.1 ≠ differentialReconstruction X h' m z.2 := by
      intro q
      have hne : q.val.1 ≠ q.val.2 := fun heq ↦ by
        obtain ⟨V, hVC, hxV⟩ := mem_iUnion₂.mp (hC_cov.symm.subset (mem_univ q.val.1))
        exact q.property (Or.inl (mem_biUnion hVC ⟨hxV, heq ▸ hxV⟩))
      have hnon : X q.val.1 ≠ 0 ∨ X q.val.2 ≠ 0 := by
        by_contra hall; push Not at hall
        have hxZ : q.val.1 ∈ Z := hfin.mem_toFinset.mpr hall.1
        have hyZ : q.val.2 ∈ Z := hfin.mem_toFinset.mpr hall.2
        exact q.property (Or.inr (mem_biUnion hxZ
          (mem_biUnion (Finset.mem_erase.mpr ⟨hne.symm, hyZ⟩)
          ⟨(hW_open q.val.1 hxZ).2, (hW_open q.val.2 hyZ).2⟩)))
      rcases hnon with hx₀ | hy₀
      · exact step3_clean_pair_left hd X hne hx₀
      · obtain ⟨Oy, Ox, Ky, Kx, hOy, hy₀Oy, hOx, hx₀Ox, hKy, hOyKy, hKx, hOxKx, hclean⟩ :=
          step3_clean_pair_left hd X hne.symm hy₀
        exact ⟨Ox, Oy, Kx, Ky, hOx, hx₀Ox, hOy, hy₀Oy, hKx, hOxKx, hKy, hOyKy,
          fun h U hU hhU ↦ by
            obtain ⟨h', hh'U, hsep⟩ := hclean h U hU hhU
            exact ⟨h', hh'U, fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ (hsep (y, x) ⟨hy, hx⟩).symm⟩⟩
    choose Ox Oy Kx Ky hOx_open hOx_mem hOy_open hOy_mem hKx_comp hOx_sub hKy_comp hOy_sub
      hK_clean using hpair
    obtain ⟨s_p, hs_p⟩ := hW_diag_open.isClosed_compl.isCompact.elim_finite_subcover
      (fun q : Δ_rem ↦ Ox q ×ˢ Oy q) (fun q ↦ (hOx_open q).prod (hOy_open q))
      (fun z hz ↦ mem_iUnion.mpr ⟨⟨z, hz⟩, hOx_mem ⟨z, hz⟩, hOy_mem ⟨z, hz⟩⟩)
    obtain ⟨h₃, hh₃U₂, hh₃_sep⟩ := exists_mem_open_forall_finset
      (P := fun i h ↦ ∀ z ∈ Kx i ×ˢ Ky i,
        differentialReconstruction X h m z.1 ≠ differentialReconstruction X h m z.2)
      ((hU₁_open.inter hopen_imm).inter hU_loc'_open) ⟨⟨hh₂U₁, hh₂_imm⟩, hh₂U_loc'⟩
      (fun i ↦ by
        have ho := isOpen_setOf_forall_ne_on_compact hrecon_cont ((hKx_comp i).prod (hKy_comp i))
        have hset : {p : C^∞⟮I, M; ℝ⟯ | ∀ q ∈ Kx i ×ˢ Ky i,
            differentialReconstructionMap X p m q.1 ≠ differentialReconstructionMap X p m q.2} =
            {h : C^∞⟮I, M; ℝ⟯ | ∀ z ∈ Kx i ×ˢ Ky i,
              differentialReconstruction X h m z.1 ≠ differentialReconstruction X h m z.2} := by
          ext h; simp only [mem_ofPred_eq, coe_differentialReconstructionMap]
        rwa [hset] at ho)
      hK_clean s_p
    have hh₃_inj : Function.Injective (differentialReconstruction X h₃ m) := by
      intro x y hxy; by_contra hne
      by_cases hdiag : (x, y) ∈ W_diag
      · rcases hdiag with hCmem | hWmem
        · obtain ⟨V, hVC, hxV, hyV⟩ := mem_iUnion₂.mp hCmem
          have hinjV := hU_loc_inj (differentialReconstructionMap X h₃ m)
            (hU_loc'_sub hh₃U₂.2) V hVC
          rw [coe_differentialReconstructionMap] at hinjV; exact hne (hinjV hxV hyV hxy)
        · obtain ⟨p, hpZ, hqmem⟩ := mem_iUnion₂.mp hWmem
          obtain ⟨q, hqer, hxWp, hyWq⟩ := mem_iUnion₂.mp hqmem
          obtain ⟨hqp, hqZ⟩ := Finset.mem_erase.mp hqer
          have hval_ne := hU₁_sep h₃ hh₃U₂.1.1 p hpZ q hqZ hqp.symm x hxWp y hyWq
          have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v.ofLp ⟨0, by omega⟩) hxy
          exact hval_ne (by simpa [differentialReconstruction_ofLp] using h0)
      · obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp (hs_p hdiag)
        exact hh₃_sep i hi (x, y) ⟨hOx_sub i hzi.1, hOy_sub i hzi.2⟩ hxy
    have hh₃_imm : Manifold.IsImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞
        (differentialReconstruction X h₃ m) := by
      have h := hh₃U₂.1.2; rwa [mem_ofPred_eq, coe_differentialReconstructionMap] at h
    exact ⟨h₃, hU₁_sub hh₃U₂.1.1, ⟨hh₃_imm,
      ((contMDiff_differentialReconstruction X h₃ m).continuous.isClosedEmbedding
        hh₃_inj).isEmbedding⟩⟩

end DensityProof

end Dynamics
