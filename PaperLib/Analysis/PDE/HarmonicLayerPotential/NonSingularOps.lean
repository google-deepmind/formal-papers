module

public import PaperLib.Analysis.PDE.HarmonicLayerPotential.Defs

import PaperLib.Analysis.Holder.C1HolderPullback
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.InnerProductSpace.Harmonic.Deriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Topology.EMetricSpace.Lipschitz
import TauCeti.Topology.MetricSpace.Holder

/-!
# Off-Boundary Layer Potential Operators and Compactness in `C^{1,α}`

This module supplies paper-independent constructions and compactness results for integral operators
with smooth, non-singular kernels on bounded `C^{1,α}` domains under standard Lean axioms:

* `HolderPotential.BoundaryC1Holder.ofOpenNhdCLM` and
  `HolderPotential.ClosureC1Holder.normalDerivOfOpenNhdCLM`: boundary trace and normal derivative
  operators from `ClosureC1Holder α U ℝ` on any bounded open neighborhood `U` of `frontier Ω`.
* `HolderPotential.laplaceFundamentalSolutionClosureC1Holder`,
  `HolderPotential.laplaceFundamentalSolutionBoundaryC1Holder`, and
  `HolderPotential.laplaceFundamentalSolutionNormalDerivHolder`: `C^{1,α}` and `C^{0,α}`
  regularity of the Laplace fundamental solution `S_n` and its normal derivative away from `0`.
* `HolderPotential.surfaceKernelIntegralOp`, `HolderPotential.opNorm_surfaceKernelIntegralOp_le`,
  `HolderPotential.isCompactOperator_surfaceKernelIntegralOp`, and
  `HolderPotential.surfaceKernelIntegralHarmonicOp`: boundedness, explicit `M₀, M₁, M₂` norm
  estimates, compactness into `ClosureC1Holder β V ℝ` for `β < 1`, and harmonicity for surface
  integral operators with `C²` kernels over `frontier Ω_src`.

## Source correspondence

* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer-Verlag, Berlin, 1983, Chapters 2 and 4.
* M. Lanza de Cristoforis and P. Musolino, *A real analyticity result for a nonlinear integral
  operator*, J. Integral Equations Appl. 25 (2013), no. 1, 21–46.

## References

* Riccardo Molinarolo, *Existence of solutions for a singularly perturbed nonlinear
  non-autonomous transmission problem*, arXiv:2211.12533 (2022) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

namespace HolderPotential

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

section OpenNhdBoundaryTrace

private lemma coe_le_one_of_ck {n : ℕ} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) : (α : ℝ) ≤ 1 := by
  obtain ⟨_, _, _, _, _, hck⟩ := TauCeti.PDE.isBoundedCkHolderDomain_iff.mp hΩ
  exact (MeasureTheory.hasCkHolderBoundary_iff.mp hck).2.2.2.1

private lemma lipschitzWith_subset_inclusion {E : Type*} [PseudoMetricSpace E] {A B : Set E}
    (hAB : A ⊆ B) : LipschitzWith 1 (Set.inclusion hAB) :=
  LipschitzWith.of_dist_le_mul fun a b ↦ by
    change dist a.val b.val ≤ 1 * dist a.val b.val
    rw [one_mul]

private def restrictFrontierToClosureCLM {n : ℕ} {α : ℝ≥0} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Ω U : Set (EuclideanSpace ℝ (Fin n))} (hFU : frontier Ω ⊆ closure U) :
    TauCeti.HolderSpace α (closure U) Y →L[ℝ] TauCeti.HolderSpace α (frontier Ω) Y :=
  TauCeti.HolderSpace.compLipschitzL (Set.inclusion hFU) (lipschitzWith_subset_inclusion hFU)

private lemma restrictFrontierToClosureCLM_apply {n : ℕ} {α : ℝ≥0} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Ω U : Set (EuclideanSpace ℝ (Fin n))} (hFU : frontier Ω ⊆ closure U)
    (f : TauCeti.HolderSpace α (closure U) Y) (z : frontier Ω) :
    restrictFrontierToClosureCLM hFU f z = f ⟨z.val, hFU z.property⟩ :=
  TauCeti.HolderSpace.compLipschitzL_apply (lipschitzWith_subset_inclusion hFU) f z

private def tangGradFromOpenNhdCLM {n : ℕ} {α : ℝ≥0}
    {Ω U : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) (hFU : frontier Ω ⊆ closure U) :
    ClosureC1Holder α U ℝ →L[ℝ]
      TauCeti.HolderSpace α (frontier Ω) (EuclideanSpace ℝ (Fin n)) :=
  let hα : (α : ℝ) ≤ 1 := coe_le_one_of_ck hΩ
  let νH : TauCeti.HolderSpace α (frontier Ω) (EuclideanSpace ℝ (Fin n)) :=
    c1OutwardNormalHolder hα hΩ
  let dualCLM :
      TauCeti.HolderSpace α (closure U) (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ]
        TauCeti.HolderSpace α (frontier Ω) (EuclideanSpace ℝ (Fin n)) :=
    (TauCeti.HolderSpace.compLeftL (InnerProductSpace.toDualSymmL :
      StrongDual ℝ (EuclideanSpace ℝ (Fin n)) →L[ℝ] EuclideanSpace ℝ (Fin n))).comp
      (restrictFrontierToClosureCLM hFU)
  let G0 : ClosureC1Holder α U ℝ →L[ℝ]
      TauCeti.HolderSpace α (frontier Ω) (EuclideanSpace ℝ (Fin n)) :=
    dualCLM.comp ClosureC1Holder.gradHolderCLM
  let innerCLM : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := innerSL ℝ
  let norPart : ClosureC1Holder α U ℝ →L[ℝ]
      TauCeti.HolderSpace α (frontier Ω) (EuclideanSpace ℝ (Fin n)) :=
    ((ContinuousLinearMap.lsmul ℝ ℝ (E := EuclideanSpace ℝ (Fin n))).compHolder₂.flip νH).comp
      ((innerCLM.compHolder₂.flip νH).comp G0)
  G0 - norPart

private lemma tangGradFromOpenNhdCLM_apply {n : ℕ} {α : ℝ≥0}
    {Ω U : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) (hFU : frontier Ω ⊆ closure U)
    (u : ClosureC1Holder α U ℝ) (z : frontier Ω) :
    tangGradFromOpenNhdCLM hΩ hFU u z =
      InnerProductSpace.toDualSymmL (u.gradHolder ⟨z.val, hFU z.property⟩) -
        ⟪InnerProductSpace.toDualSymmL (u.gradHolder ⟨z.val, hFU z.property⟩),
          TauCeti.PDE.c1OutwardNormal
            (lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim) Ω z.val⟫_ℝ •
          TauCeti.PDE.c1OutwardNormal
            (lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim) Ω z.val := by
  let hα : (α : ℝ) ≤ 1 := coe_le_one_of_ck hΩ
  dsimp only [tangGradFromOpenNhdCLM]
  simp only [sub_apply, TauCeti.HolderSpace.sub_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compHolder₂_apply, ContinuousLinearMap.lsmul_apply,
    TauCeti.HolderSpace.compLeftL_apply, restrictFrontierToClosureCLM_apply,
    ClosureC1Holder.gradHolderCLM_apply, c1OutwardNormalHolder_apply hα hΩ z]
  rfl

namespace BoundaryC1Holder

private def ofOpenNhdFun {n : ℕ} {α : ℝ≥0} {Ω U : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) (hU : IsOpen U)
    (hFU : frontier Ω ⊆ U) (u : ClosureC1Holder α U ℝ) : BoundaryC1Holder α Ω :=
  let hn : 0 < n := lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim
  let hC1 := isC1Domain_of_isBoundedCkHolderDomain hΩ
  let hFC : frontier Ω ⊆ closure U := hFU.trans subset_closure
  let valH : TauCeti.HolderSpace α (frontier Ω) ℝ :=
    (restrictFrontierToClosureCLM hFC) (ClosureC1Holder.valHolderCLM u)
  let gradH : TauCeti.HolderSpace α (frontier Ω) (EuclideanSpace ℝ (Fin n)) :=
    tangGradFromOpenNhdCLM hΩ hFC u
  BoundaryC1Holder.mkOfDomain hΩ valH gradH
    (fun x ↦ by
      rw [tangGradFromOpenNhdCLM_apply hΩ hFC u x]
      have hnorm := TauCeti.PDE.norm_c1OutwardNormal hC1 x.property
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hnorm, one_pow,
        mul_one, sub_self])
    (g := u.extZero)
    (fun x ↦ by
      dsimp only [valH]
      rw [ClosureC1Holder.valHolderCLM_apply, restrictFrontierToClosureCLM_apply,
        ClosureC1Holder.valHolder_apply, u.extZero_of_mem (hFC x.property)])
    (fun x ↦ by
      have hgrad : innerSL ℝ (gradH x) =
          u.gradHolder ⟨x.val, hFC x.property⟩ -
            ⟪InnerProductSpace.toDualSymmL (u.gradHolder ⟨x.val, hFC x.property⟩),
              TauCeti.PDE.c1OutwardNormal hn Ω x.val⟫_ℝ •
              innerSL ℝ (TauCeti.PDE.c1OutwardNormal hn Ω x.val) := by
        dsimp only [gradH]
        rw [tangGradFromOpenNhdCLM_apply hΩ hFC u x, map_sub, map_smul,
          InnerProductSpace.toDualSymmL_apply, InnerProductSpace.innerSL_toDual_symm]
      have hx_int : x.val ∈ interior U := by rw [hU.interior_eq]; exact hFU x.property
      have h1 : HasFDerivWithinAt u.extZero (u.gradHolder ⟨x.val, hFC x.property⟩)
          (frontier Ω) x.val :=
        (u.hasFDerivAt_extZero hx_int).hasFDerivWithinAt
      let sc : ℝ :=
        ⟪InnerProductSpace.toDualSymmL (u.gradHolder ⟨x.val, hFC x.property⟩),
          TauCeti.PDE.c1OutwardNormal hn Ω x.val⟫_ℝ
      have h0 : HasFDerivWithinAt (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ))
          (sc • innerSL ℝ (TauCeti.PDE.c1OutwardNormal hn Ω x.val)) (frontier Ω) x.val :=
        ((hasFDerivWithinAt_const_inner_c1OutwardNormal hΩ x.property).const_smul
          sc).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by simp) (by simp)
      rw [hgrad]
      exact (h1.sub h0).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ (sub_zero _).symm)
        (sub_zero _).symm)

private lemma valHolder_ofOpenNhdFun {n : ℕ} {α : ℝ≥0}
    {Ω U : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) (hU : IsOpen U)
    (hFU : frontier Ω ⊆ U) (u : ClosureC1Holder α U ℝ) :
    (ofOpenNhdFun hΩ hU hFU u).valHolder =
      (restrictFrontierToClosureCLM (hFU.trans subset_closure))
        (ClosureC1Holder.valHolderCLM u) := by
  dsimp only [ofOpenNhdFun]
  exact BoundaryC1Holder.valHolder_mkOfDomain hΩ _ _ _ _ _

private lemma tangGradHolder_ofOpenNhdFun {n : ℕ} {α : ℝ≥0}
    {Ω U : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) (hU : IsOpen U)
    (hFU : frontier Ω ⊆ U) (u : ClosureC1Holder α U ℝ) :
    (ofOpenNhdFun hΩ hU hFU u).tangGradHolder =
      tangGradFromOpenNhdCLM hΩ (hFU.trans subset_closure) u := by
  dsimp only [ofOpenNhdFun]
  exact BoundaryC1Holder.tangGradHolder_mkOfDomain hΩ _ _ _ _ _

/-- Continuous linear boundary trace `ClosureC1Holder α U ℝ →L[ℝ] BoundaryC1Holder α Ω` for any
open neighborhood `U` containing `frontier Ω`. -/
def ofOpenNhdCLM {n : ℕ} {α : ℝ≥0} {Ω U : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) (hU : IsOpen U)
    (hFU : frontier Ω ⊆ U) :
    ClosureC1Holder α U ℝ →L[ℝ] BoundaryC1Holder α Ω :=
  let hFC : frontier Ω ⊆ closure U := hFU.trans subset_closure
  let valCLM : ClosureC1Holder α U ℝ →L[ℝ] TauCeti.HolderSpace α (frontier Ω) ℝ :=
    (restrictFrontierToClosureCLM hFC).comp ClosureC1Holder.valHolderCLM
  let gradCLM := tangGradFromOpenNhdCLM hΩ hFC
  let C : ℝ := ‖valCLM‖ + ‖gradCLM‖
  LinearMap.mkContinuous
    { toFun := ofOpenNhdFun hΩ hU hFU
      map_add' := fun u v ↦ by
        apply BoundaryC1Holder.ext; intro z
        rw [BoundaryC1Holder.add_apply, ← BoundaryC1Holder.valHolder_apply,
          ← BoundaryC1Holder.valHolder_apply, ← BoundaryC1Holder.valHolder_apply,
          valHolder_ofOpenNhdFun, valHolder_ofOpenNhdFun, valHolder_ofOpenNhdFun,
          map_add, map_add, TauCeti.HolderSpace.add_apply]
      map_smul' := fun c u ↦ by
        apply BoundaryC1Holder.ext; intro z
        rw [RingHom.id_apply, BoundaryC1Holder.smul_apply, ← BoundaryC1Holder.valHolder_apply,
          ← BoundaryC1Holder.valHolder_apply, valHolder_ofOpenNhdFun, valHolder_ofOpenNhdFun,
          map_smul, map_smul, TauCeti.HolderSpace.smul_apply] }
    C fun u ↦ by
      rw [BoundaryC1Holder.norm_def]
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [valHolder_ofOpenNhdFun, tangGradHolder_ofOpenNhdFun]
      exact max_le
        ((valCLM.le_opNorm u).trans (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right (norm_nonneg gradCLM)) (norm_nonneg u)))
        ((gradCLM.le_opNorm u).trans (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_left (norm_nonneg valCLM)) (norm_nonneg u)))

@[simp]
theorem ofOpenNhdCLM_apply {n : ℕ} {α : ℝ≥0} {Ω U : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) (hU : IsOpen U)
    (hFU : frontier Ω ⊆ U) (u : ClosureC1Holder α U ℝ) (z : frontier Ω) :
    ofOpenNhdCLM hΩ hU hFU u z = u ⟨z.val, subset_closure (hFU z.property)⟩ := by
  change (ofOpenNhdFun hΩ hU hFU u) z = _
  rw [← BoundaryC1Holder.valHolder_apply, valHolder_ofOpenNhdFun,
    ClosureC1Holder.valHolderCLM_apply, restrictFrontierToClosureCLM_apply,
    ClosureC1Holder.valHolder_apply]

@[simp]
theorem tangGradHolder_ofOpenNhdCLM_apply {n : ℕ} {α : ℝ≥0}
    {Ω U : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) (hU : IsOpen U)
    (hFU : frontier Ω ⊆ U) (u : ClosureC1Holder α U ℝ) (z : frontier Ω) :
    (ofOpenNhdCLM hΩ hU hFU u).tangGradHolder z =
      InnerProductSpace.toDualSymmL (u.gradHolder ⟨z.val, subset_closure (hFU z.property)⟩) -
        ⟪InnerProductSpace.toDualSymmL (u.gradHolder ⟨z.val, subset_closure (hFU z.property)⟩),
          TauCeti.PDE.c1OutwardNormal
            (lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim) Ω z.val⟫_ℝ •
          TauCeti.PDE.c1OutwardNormal
            (lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim) Ω z.val := by
  change (ofOpenNhdFun hΩ hU hFU u).tangGradHolder z = _
  rw [tangGradHolder_ofOpenNhdFun]
  exact tangGradFromOpenNhdCLM_apply hΩ (hFU.trans subset_closure) u z

end BoundaryC1Holder

namespace ClosureC1Holder

/-- Continuous linear outward normal derivative `ν_Ω · ∇u : ClosureC1Holder α U ℝ →L[ℝ]
TauCeti.HolderSpace α (frontier Ω) ℝ` whenever `frontier Ω ⊆ closure U`. -/
def normalDerivOfOpenNhdCLM {n : ℕ} {α : ℝ≥0} {Ω U : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) (hFU : frontier Ω ⊆ closure U) :
    ClosureC1Holder α U ℝ →L[ℝ] TauCeti.HolderSpace α (frontier Ω) ℝ :=
  let hα : (α : ℝ) ≤ 1 := coe_le_one_of_ck hΩ
  let νH : TauCeti.HolderSpace α (frontier Ω) (EuclideanSpace ℝ (Fin n)) :=
    c1OutwardNormalHolder hα hΩ
  ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)).compHolder₂.flip νH).comp
    ((restrictFrontierToClosureCLM hFU).comp gradHolderCLM)

@[simp]
theorem normalDerivOfOpenNhdCLM_apply {n : ℕ} {α : ℝ≥0}
    {Ω U : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) (hFU : frontier Ω ⊆ closure U)
    (u : ClosureC1Holder α U ℝ) (z : frontier Ω) :
    normalDerivOfOpenNhdCLM hΩ hFU u z =
      u.gradHolder ⟨z.val, hFU z.property⟩
        (TauCeti.PDE.c1OutwardNormal
          (lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim) Ω z.val) := by
  let hα : (α : ℝ) ≤ 1 := coe_le_one_of_ck hΩ
  dsimp only [normalDerivOfOpenNhdCLM]
  simp [ContinuousLinearMap.compHolder₂_apply, restrictFrontierToClosureCLM_apply,
    c1OutwardNormalHolder_apply hα hΩ z]

theorem normalDerivOfOpenNhdCLM_apply_inner {n : ℕ} {α : ℝ≥0}
    {Ω U : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) (hFU : frontier Ω ⊆ closure U)
    (u : ClosureC1Holder α U ℝ) (z : frontier Ω) :
    normalDerivOfOpenNhdCLM hΩ hFU u z =
      ⟪InnerProductSpace.toDualSymmL (u.gradHolder ⟨z.val, hFU z.property⟩),
        TauCeti.PDE.c1OutwardNormal
          (lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim) Ω z.val⟫_ℝ := by
  rw [normalDerivOfOpenNhdCLM_apply, InnerProductSpace.toDualSymmL_apply,
    ← InnerProductSpace.toDual_symm_apply]

end ClosureC1Holder

end OpenNhdBoundaryTrace

section FundamentalSolutionRegularity

private lemma subset_compl_zero_of_notMem {n : ℕ} {V : Set (EuclideanSpace ℝ (Fin n))}
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∉ closure V) :
    closure V ⊆ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) :=
  fun _ hx hmem ↦ h0 (by rw [mem_singleton_iff.mp hmem] at hx; exact hx)

private lemma harmonicOnNhd_ofContDiff_laplace {n : ℕ} {α : ℝ≥0}
    {V : Set (EuclideanSpace ℝ (Fin n))} (hV : IsOpen V) (hV_bdd : Bornology.IsBounded V)
    (hα : (α : ℝ) ≤ 1) (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∉ closure V) :
    HarmonicOnNhd
      (ClosureC1Holder.ofContDiffOnTwo hV_bdd hα isOpen_compl_singleton
        (subset_compl_zero_of_notMem h0)
        ((analyticOnNhd_laplaceFundamentalSolution n).contDiffOn_of_completeSpace)).extZero
      (interior V) := by
  intro x hx
  have hx_ne : x ≠ 0 := fun hmem ↦ h0 (by
    rw [← hmem]
    exact subset_closure (interior_subset hx))
  let u := ClosureC1Holder.ofContDiffOnTwo hV_bdd hα isOpen_compl_singleton
    (subset_compl_zero_of_notMem h0)
    ((analyticOnNhd_laplaceFundamentalSolution n).contDiffOn_of_completeSpace)
  have hev : u.extZero =ᶠ[𝓝 x] laplaceFundamentalSolution n := by
    filter_upwards [hV.mem_nhds (hV.interior_eq.symm ▸ hx)] with y hy
    rw [u.extZero_of_mem (subset_closure hy)]
    exact ClosureC1Holder.ofContDiffOnTwo_apply hV hV_bdd hα isOpen_compl_singleton _ _ _
  exact (harmonicAt_congr_nhds hev).mpr (harmonicAt_laplaceFundamentalSolution n hx_ne)

/-- Restriction of the Laplace fundamental solution `S_n` to `closure V` as an element of
`HarmonicClosureC1Holder α V` whenever `V` is bounded open and `0 ∉ closure V`. -/
def laplaceFundamentalSolutionClosureC1Holder {n : ℕ} {α : ℝ≥0}
    {V : Set (EuclideanSpace ℝ (Fin n))} (hV : IsOpen V) (hV_bdd : Bornology.IsBounded V)
    (hα : (α : ℝ) ≤ 1) (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∉ closure V) :
    HarmonicClosureC1Holder α V :=
  let u : ClosureC1Holder α V ℝ :=
    ClosureC1Holder.ofContDiffOnTwo hV_bdd hα isOpen_compl_singleton
      (subset_compl_zero_of_notMem h0)
      ((analyticOnNhd_laplaceFundamentalSolution n).contDiffOn_of_completeSpace)
  HarmonicClosureC1Holder.mkOfHarmonic u (harmonicOnNhd_ofContDiff_laplace hV hV_bdd hα h0)

@[simp]
theorem laplaceFundamentalSolutionClosureC1Holder_apply {n : ℕ} {α : ℝ≥0}
    {V : Set (EuclideanSpace ℝ (Fin n))} (hV : IsOpen V) (hV_bdd : Bornology.IsBounded V)
    (hα : (α : ℝ) ≤ 1) (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∉ closure V) (z : closure V) :
    laplaceFundamentalSolutionClosureC1Holder hV hV_bdd hα h0 z =
      laplaceFundamentalSolution n z.val := by
  dsimp only [laplaceFundamentalSolutionClosureC1Holder]
  rw [HarmonicClosureC1Holder.mkOfHarmonic_apply,
    ClosureC1Holder.ofContDiffOnTwo_apply hV]

theorem gradHolder_laplaceFundamentalSolutionClosureC1Holder_apply {n : ℕ} {α : ℝ≥0}
    {V : Set (EuclideanSpace ℝ (Fin n))} (hV : IsOpen V) (hV_bdd : Bornology.IsBounded V)
    (hα : (α : ℝ) ≤ 1) (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∉ closure V) (z : closure V) :
    (laplaceFundamentalSolutionClosureC1Holder hV hV_bdd hα h0).gradHolder z =
      fderiv ℝ (laplaceFundamentalSolution n) z.val := by
  dsimp only [laplaceFundamentalSolutionClosureC1Holder]
  rw [HarmonicClosureC1Holder.gradHolder_mkOfHarmonic,
    ClosureC1Holder.gradHolder_ofContDiffOnTwo_apply hV]

private lemma exists_bounded_open_nhd_frontier_avoiding_zero {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_bdd : Bornology.IsBounded Ω)
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∉ frontier Ω) :
    ∃ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U ∧ Bornology.IsBounded U ∧
      frontier Ω ⊆ U ∧ (0 : EuclideanSpace ℝ (Fin n)) ∉ closure U := by
  have hcomp : IsCompact (frontier Ω) :=
    hΩ_bdd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  by_cases hne : (frontier Ω).Nonempty
  · obtain ⟨r, hr_pos, hr_sub⟩ :=
      hcomp.exists_thickening_subset_open isOpen_compl_singleton
        fun x hx hmem ↦ h0 (by rw [mem_singleton_iff.mp hmem] at hx; exact hx)
    let δ : ℝ := min (r / 2) 1
    have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) one_pos
    let U : Set (EuclideanSpace ℝ (Fin n)) := Metric.thickening δ (frontier Ω)
    refine ⟨U, isOpen_thickening, hcomp.isBounded.thickening,
      self_subset_thickening hδ_pos _, fun h0cl ↦ ?_⟩
    rw [Metric.mem_closure_iff] at h0cl
    obtain ⟨y, hyU, hy0⟩ := h0cl (r / 4) (by positivity)
    rw [Metric.mem_thickening_iff] at hyU
    obtain ⟨w, hw, hyw⟩ := hyU
    have h0w : dist 0 w < r := by
      calc
        dist 0 w ≤ dist 0 y + dist y w := dist_triangle 0 y w
        _ < r / 4 + δ := add_lt_add hy0 hyw
        _ ≤ r / 4 + r / 2 := add_le_add le_rfl (min_le_left _ _)
        _ < r := by linarith
    exact hr_sub (Metric.mem_thickening_iff.mpr ⟨w, hw, h0w⟩) rfl
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨∅, isOpen_empty, Bornology.isBounded_empty, by simp [hne], by simp⟩

/-- Boundary `C^{1,α}` element `S_n|_{∂Ω}` whenever `Ω` is bounded `C^{1,α}` and `0 ∉ ∂Ω`. -/
def laplaceFundamentalSolutionBoundaryC1Holder {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∉ frontier Ω) : BoundaryC1Holder α Ω :=
  let hU := exists_bounded_open_nhd_frontier_avoiding_zero hΩ.isBounded h0
  let hspec := hU.choose_spec
  BoundaryC1Holder.ofOpenNhdCLM hΩ hspec.1 hspec.2.2.1
    (laplaceFundamentalSolutionClosureC1Holder hspec.1 hspec.2.1 (coe_le_one_of_ck hΩ)
      hspec.2.2.2).toClosureC1Holder

@[simp]
theorem laplaceFundamentalSolutionBoundaryC1Holder_apply {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∉ frontier Ω) (z : frontier Ω) :
    laplaceFundamentalSolutionBoundaryC1Holder hΩ h0 z = laplaceFundamentalSolution n z.val := by
  dsimp only [laplaceFundamentalSolutionBoundaryC1Holder]
  rw [BoundaryC1Holder.ofOpenNhdCLM_apply, HarmonicClosureC1Holder.toClosureC1Holder_apply,
    laplaceFundamentalSolutionClosureC1Holder_apply]

/-- Boundary `C^{0,α}` normal derivative `ν_Ω · ∇S_n|_{∂Ω}` whenever `Ω` is bounded `C^{1,α}` and
`0 ∉ ∂Ω`. -/
def laplaceFundamentalSolutionNormalDerivHolder {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∉ frontier Ω) : TauCeti.HolderSpace α (frontier Ω) ℝ :=
  let hU := exists_bounded_open_nhd_frontier_avoiding_zero hΩ.isBounded h0
  let hspec := hU.choose_spec
  ClosureC1Holder.normalDerivOfOpenNhdCLM hΩ (hspec.2.2.1.trans subset_closure)
    (laplaceFundamentalSolutionClosureC1Holder hspec.1 hspec.2.1 (coe_le_one_of_ck hΩ)
      hspec.2.2.2).toClosureC1Holder

@[simp]
theorem laplaceFundamentalSolutionNormalDerivHolder_apply {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∉ frontier Ω) (z : frontier Ω) :
    laplaceFundamentalSolutionNormalDerivHolder hΩ h0 z =
      fderiv ℝ (laplaceFundamentalSolution n) z.val
        (TauCeti.PDE.c1OutwardNormal
          (lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim) Ω z.val) := by
  dsimp only [laplaceFundamentalSolutionNormalDerivHolder]
  rw [ClosureC1Holder.normalDerivOfOpenNhdCLM_apply, ← HarmonicClosureC1Holder.gradHolder_eq,
    gradHolder_laplaceFundamentalSolutionClosureC1Holder_apply]

end FundamentalSolutionRegularity

section SurfaceKernelIntegralOp

private lemma isFiniteMeasure_surface {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hfin : TauCeti.PDE.euclideanSurfaceMeasure Ω (frontier Ω) < ⊤) :
    IsFiniteMeasure (TauCeti.PDE.euclideanSurfaceMeasure Ω) := by
  refine ⟨?_⟩
  rw [TauCeti.PDE.euclideanSurfaceMeasure_univ]
  have h := hfin
  rwa [TauCeti.PDE.euclideanSurfaceMeasure_apply Ω isClosed_frontier.measurableSet, inter_self] at h

private lemma continuousOn_extFrontierFun {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (μ : TauCeti.HolderSpace α (frontier Ω) ℝ) :
    ContinuousOn (extFrontierFun Ω (fun z ↦ μ z)) (frontier Ω) := by
  refine continuousOn_iff_continuous_domRestrict.mpr ?_
  refine μ.continuous.congr fun z ↦ ?_
  exact (extFrontierFun_of_mem _ z.property).symm

/-- Raw surface integral `x ↦ ∫_{∂Ω_src} k(x, y) μ(y) dσ_y` for a kernel `k` and boundary
density `μ ∈ C^{0,α}(∂Ω_src)`. -/
def surfaceKernelIntegralFun {n : ℕ} {α : ℝ≥0}
    (Ω_src : Set (EuclideanSpace ℝ (Fin n)))
    (k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (μ : TauCeti.HolderSpace α (frontier Ω_src) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ y, k x y * extFrontierFun Ω_src (fun z ↦ μ z) y
    ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω_src)

theorem surfaceKernelIntegralFun_def {n : ℕ} {α : ℝ≥0}
    (Ω_src : Set (EuclideanSpace ℝ (Fin n)))
    (k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (μ : TauCeti.HolderSpace α (frontier Ω_src) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    surfaceKernelIntegralFun Ω_src k μ x =
      ∫ y, k x y * extFrontierFun Ω_src (fun z ↦ μ z) y
        ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω_src) := by
  rw [surfaceKernelIntegralFun]

private lemma integrable_kernel_mul {n : ℕ} {α : ℝ≥0}
    {Ω_src : Set (EuclideanSpace ℝ (Fin n))} (hΩ_bdd : Bornology.IsBounded Ω_src)
    (hfin : TauCeti.PDE.euclideanSurfaceMeasure Ω_src (frontier Ω_src) < ⊤)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_cont : ContinuousOn g (frontier Ω_src))
    (μ : TauCeti.HolderSpace α (frontier Ω_src) ℝ) :
    Integrable (fun y ↦ g y * extFrontierFun Ω_src (fun z ↦ μ z) y)
      (TauCeti.PDE.euclideanSurfaceMeasure Ω_src) := by
  have : IsFiniteMeasure (TauCeti.PDE.euclideanSurfaceMeasure Ω_src) :=
    isFiniteMeasure_surface hfin
  have hcomp : IsCompact (frontier Ω_src) :=
    hΩ_bdd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  by_cases hne : (frontier Ω_src).Nonempty
  · obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hg_cont
    have hprod_cont :
        ContinuousOn (fun y ↦ g y * extFrontierFun Ω_src (fun z ↦ μ z) y) (frontier Ω_src) :=
      hg_cont.mul (continuousOn_extFrontierFun μ)
    have hmeas :
        AEStronglyMeasurable (fun y ↦ g y * extFrontierFun Ω_src (fun z ↦ μ z) y)
          (TauCeti.PDE.euclideanSurfaceMeasure Ω_src) := by
      rw [TauCeti.PDE.euclideanSurfaceMeasure_def]
      exact hprod_cont.aestronglyMeasurable isClosed_frontier.measurableSet
    refine Integrable.of_bound hmeas (max M 0 * ‖μ‖) ?_
    rw [TauCeti.PDE.euclideanSurfaceMeasure_def, ae_restrict_iff' isClosed_frontier.measurableSet]
    refine Filter.Eventually.of_forall fun y hy ↦ ?_
    rw [norm_mul, extFrontierFun_of_mem _ hy]
    exact mul_le_mul ((hM y hy).trans (le_max_left _ _)) (μ.norm_apply_le ⟨y, hy⟩)
      (norm_nonneg _) (le_max_right _ _)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have hmeas0 : TauCeti.PDE.euclideanSurfaceMeasure Ω_src = 0 := by
      rw [TauCeti.PDE.euclideanSurfaceMeasure_def, hne, Measure.restrict_empty]
    rw [hmeas0]
    exact integrable_zero_measure

private lemma integrable_smul_kernel {n : ℕ} {α : ℝ≥0} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω_src : Set (EuclideanSpace ℝ (Fin n))} (hΩ_bdd : Bornology.IsBounded Ω_src)
    (hfin : TauCeti.PDE.euclideanSurfaceMeasure Ω_src (frontier Ω_src) < ⊤)
    {g : EuclideanSpace ℝ (Fin n) → F} (hg_cont : ContinuousOn g (frontier Ω_src))
    (μ : TauCeti.HolderSpace α (frontier Ω_src) ℝ) :
    Integrable (fun y ↦ extFrontierFun Ω_src (fun z ↦ μ z) y • g y)
      (TauCeti.PDE.euclideanSurfaceMeasure Ω_src) := by
  have : IsFiniteMeasure (TauCeti.PDE.euclideanSurfaceMeasure Ω_src) :=
    isFiniteMeasure_surface hfin
  have hcomp : IsCompact (frontier Ω_src) :=
    hΩ_bdd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  by_cases hne : (frontier Ω_src).Nonempty
  · obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hg_cont
    have hprod_cont :
        ContinuousOn (fun y ↦ extFrontierFun Ω_src (fun z ↦ μ z) y • g y) (frontier Ω_src) :=
      (continuousOn_extFrontierFun μ).smul hg_cont
    have hmeas :
        AEStronglyMeasurable (fun y ↦ extFrontierFun Ω_src (fun z ↦ μ z) y • g y)
          (TauCeti.PDE.euclideanSurfaceMeasure Ω_src) := by
      rw [TauCeti.PDE.euclideanSurfaceMeasure_def]
      exact hprod_cont.aestronglyMeasurable isClosed_frontier.measurableSet
    refine Integrable.of_bound hmeas (‖μ‖ * max M 0) ?_
    rw [TauCeti.PDE.euclideanSurfaceMeasure_def, ae_restrict_iff' isClosed_frontier.measurableSet]
    refine Filter.Eventually.of_forall fun y hy ↦ ?_
    rw [norm_smul, extFrontierFun_of_mem _ hy]
    exact mul_le_mul (μ.norm_apply_le ⟨y, hy⟩) ((hM y hy).trans (le_max_left _ _))
      (norm_nonneg _) (norm_nonneg μ)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have hmeas0 : TauCeti.PDE.euclideanSurfaceMeasure Ω_src = 0 := by
      rw [TauCeti.PDE.euclideanSurfaceMeasure_def, hne, Measure.restrict_empty]
    rw [hmeas0]
    exact integrable_zero_measure

private lemma clm2_continuousOn_toNorm {n : ℕ} {X : Type*} [TopologicalSpace X]
    {f : X → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)}
    {s : Set X}
    (hf : @ContinuousOn X _ _ ContinuousLinearMap.topologicalSpace f s) :
    @ContinuousOn X _ _ PseudoMetricSpace.toUniformSpace.toTopologicalSpace f s := by
  exact hf

private lemma hasFDerivAt_surfaceKernelIntegralFun {n : ℕ} {α : ℝ≥0}
    {W₀ Ω_src : Set (EuclideanSpace ℝ (Fin n))} (hW₀ : IsOpen W₀)
    (hΩ_bdd : Bornology.IsBounded Ω_src)
    (hfin : TauCeti.PDE.euclideanSurfaceMeasure Ω_src (frontier Ω_src) < ⊤)
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hk_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ k p.1 p.2)
      (W₀ ×ˢ frontier Ω_src))
    (hk_cd : ∀ y ∈ frontier Ω_src, ContDiffOn ℝ 2 (fun x ↦ k x y) W₀)
    (hk1_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        fderiv ℝ (fun x ↦ k x p.2) p.1)
      (W₀ ×ˢ frontier Ω_src))
    (hk2_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        fderiv ℝ (fun z ↦ fderiv ℝ (fun x ↦ k x p.2) z) p.1)
      (W₀ ×ˢ frontier Ω_src))
    (μ : TauCeti.HolderSpace α (frontier Ω_src) ℝ) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ W₀) :
    HasFDerivAt (surfaceKernelIntegralFun Ω_src k μ)
      (∫ y, extFrontierFun Ω_src (fun z ↦ μ z) y • fderiv ℝ (fun t ↦ k t y) x₀
        ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω_src)) x₀ ∧
    HasFDerivAt
      (fun x ↦ ∫ y, extFrontierFun Ω_src (fun z ↦ μ z) y • fderiv ℝ (fun t ↦ k t y) x
        ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω_src))
      (∫ y, extFrontierFun Ω_src (fun z ↦ μ z) y •
        fderiv ℝ (fun z ↦ fderiv ℝ (fun t ↦ k t y) z) x₀
        ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω_src)) x₀ := by
  have hcomp : IsCompact (frontier Ω_src) :=
    hΩ_bdd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hs_ne_top : μHE[n - 1] (frontier Ω_src) ≠ ⊤ := by
    rw [← inter_self (frontier Ω_src),
      ← TauCeti.PDE.euclideanSurfaceMeasure_apply Ω_src isClosed_frontier.measurableSet]
    exact hfin.ne
  let F₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x y ↦ k x y * extFrontierFun Ω_src (fun z ↦ μ z) y
  let F₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
    fun x y ↦ extFrontierFun Ω_src (fun z ↦ μ z) y • fderiv ℝ (fun t ↦ k t y) x
  have hsnd : ContinuousOn (Prod.snd : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n)) (W₀ ×ˢ frontier Ω_src) :=
    continuous_snd.continuousOn
  have hF₀_cont : ContinuousOn F₀.uncurry (W₀ ×ˢ frontier Ω_src) :=
    hk_cont.mul ((continuousOn_extFrontierFun μ).comp hsnd fun _ h ↦ h.2)
  have hF₁_cont : ContinuousOn F₁.uncurry (W₀ ×ˢ frontier Ω_src) :=
    ((continuousOn_extFrontierFun μ).comp hsnd fun _ h ↦ h.2).smul hk1_cont
  have hD₀ : HasFDerivAt (fun x ↦ ∫ y in frontier Ω_src, F₀ x y ∂μHE[n - 1])
      (∫ y in frontier Ω_src, fderiv ℝ (fun t ↦ F₀ t y) x₀ ∂μHE[n - 1]) x₀ :=
    hasFDerivAt_integral_of_continuousOn_fderiv (hW₀.mem_nhds hx₀) hcomp
      isClosed_frontier.measurableSet hs_ne_top subset_rfl hF₀_cont
      (fun y hy ↦ ((hk_cd y hy).differentiableOn (by norm_num)).mul_const _)
      (by
        refine hF₁_cont.congr fun p hp ↦ ?_
        have hd : HasFDerivAt (fun t ↦ k t p.2) (fderiv ℝ (fun t ↦ k t p.2) p.1) p.1 :=
          (((hk_cd p.2 hp.2).differentiableOn (by norm_num)).differentiableAt
            (hW₀.mem_nhds hp.1)).hasFDerivAt
        have hd' : HasFDerivAt (fun t ↦ F₀ t p.2) (F₁ p.1 p.2) p.1 := by
          have heq : (fun t ↦ F₀ t p.2) =
              fun t ↦ extFrontierFun Ω_src (fun z ↦ μ z) p.2 • k t p.2 := by
            ext t; simp [F₀, mul_comm, smul_eq_mul]
          rw [heq]
          exact hd.const_smul (extFrontierFun Ω_src (fun z ↦ μ z) p.2)
        exact hd'.fderiv)
  have hD₁ : HasFDerivAt (fun x ↦ ∫ y in frontier Ω_src, F₁ x y ∂μHE[n - 1])
      (∫ y in frontier Ω_src, fderiv ℝ (fun t ↦ F₁ t y) x₀ ∂μHE[n - 1]) x₀ :=
    hasFDerivAt_integral_of_continuousOn_fderiv (hW₀.mem_nhds hx₀) hcomp
      isClosed_frontier.measurableSet hs_ne_top subset_rfl hF₁_cont
      (fun y hy ↦ (((hk_cd y hy).fderiv_of_isOpen hW₀ (by norm_num)).differentiableOn
        one_ne_zero).const_smul (extFrontierFun Ω_src (fun z ↦ μ z) y))
      (by
        refine (((continuousOn_extFrontierFun μ).comp hsnd fun _ h ↦ h.2).smul
          hk2_cont).congr fun p hp ↦ ?_
        have hcd1 : ContDiffOn ℝ 1 (fderiv ℝ (fun t ↦ k t p.2)) W₀ :=
          (hk_cd p.2 hp.2).fderiv_of_isOpen hW₀ (by norm_num)
        have hd : HasFDerivAt (fun t ↦ fderiv ℝ (fun z ↦ k z p.2) t)
            (fderiv ℝ (fun z ↦ fderiv ℝ (fun t ↦ k t p.2) z) p.1) p.1 :=
          ((hcd1.differentiableOn one_ne_zero).differentiableAt
            (hW₀.mem_nhds hp.1)).hasFDerivAt
        exact (hd.const_smul (extFrontierFun Ω_src (fun z ↦ μ z) p.2)).fderiv)
  have heq₀ : (fun x ↦ ∫ y in frontier Ω_src, F₀ x y ∂μHE[n - 1]) =
      surfaceKernelIntegralFun Ω_src k μ := by
    ext x; simp [surfaceKernelIntegralFun, TauCeti.PDE.euclideanSurfaceMeasure_def, F₀]
  have hfd₀_eq : (∫ y in frontier Ω_src, fderiv ℝ (fun t ↦ F₀ t y) x₀ ∂μHE[n - 1]) =
      ∫ y, F₁ x₀ y ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω_src) := by
    rw [TauCeti.PDE.euclideanSurfaceMeasure_def]
    refine setIntegral_congr_fun isClosed_frontier.measurableSet fun y hy ↦ ?_
    have hd : HasFDerivAt (fun t ↦ k t y) (fderiv ℝ (fun t ↦ k t y) x₀) x₀ :=
      (((hk_cd y hy).differentiableOn (by norm_num)).differentiableAt
        (hW₀.mem_nhds hx₀)).hasFDerivAt
    have hd' : HasFDerivAt (fun t ↦ F₀ t y) (F₁ x₀ y) x₀ := by
      have heq : (fun t ↦ F₀ t y) =
          fun t ↦ extFrontierFun Ω_src (fun z ↦ μ z) y • k t y := by
        ext t; simp [F₀, mul_comm, smul_eq_mul]
      rw [heq]
      exact hd.const_smul (extFrontierFun Ω_src (fun z ↦ μ z) y)
    exact hd'.fderiv
  have heq₁ : (fun x ↦ ∫ y in frontier Ω_src, F₁ x y ∂μHE[n - 1]) =
      fun x ↦ ∫ y, F₁ x y ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω_src) := by
    ext x; simp [TauCeti.PDE.euclideanSurfaceMeasure_def]
  have hfd₁_eq : (∫ y in frontier Ω_src, fderiv ℝ (fun t ↦ F₁ t y) x₀ ∂μHE[n - 1]) =
      ∫ y, extFrontierFun Ω_src (fun z ↦ μ z) y •
          fderiv ℝ (fun z ↦ fderiv ℝ (fun t ↦ k t y) z) x₀
        ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω_src) := by
    rw [TauCeti.PDE.euclideanSurfaceMeasure_def]
    refine setIntegral_congr_fun isClosed_frontier.measurableSet fun y hy ↦ ?_
    have hcd1 : ContDiffOn ℝ 1 (fderiv ℝ (fun t ↦ k t y)) W₀ :=
      (hk_cd y hy).fderiv_of_isOpen hW₀ (by norm_num)
    have hd : HasFDerivAt (fun t ↦ fderiv ℝ (fun z ↦ k z y) t)
        (fderiv ℝ (fun z ↦ fderiv ℝ (fun t ↦ k t y) z) x₀) x₀ :=
      ((hcd1.differentiableOn one_ne_zero).differentiableAt (hW₀.mem_nhds hx₀)).hasFDerivAt
    exact (hd.const_smul (extFrontierFun Ω_src (fun z ↦ μ z) y)).fderiv
  rw [heq₀, hfd₀_eq] at hD₀
  rw [heq₁, hfd₁_eq] at hD₁
  exact ⟨hD₀, hD₁⟩

/-- Domain-only constant for `ClosureC1Holder` norm bounds of surface integral operators. -/
def surfaceKernelDomainConst {n : ℕ} (Ω_src : Set (EuclideanSpace ℝ (Fin n))) (δr : ℝ≥0) : ℝ :=
  let S : ℝ := (TauCeti.PDE.euclideanSurfaceMeasure Ω_src).real (frontier Ω_src)
  let K_lip : ℝ := max 1 (2 / (δr : ℝ))
  6 * (1 + K_lip) * S

theorem surfaceKernelDomainConst_nonneg {n : ℕ} (Ω_src : Set (EuclideanSpace ℝ (Fin n)))
    (δr : ℝ≥0) : 0 ≤ surfaceKernelDomainConst Ω_src δr := by
  dsimp only [surfaceKernelDomainConst]
  positivity

private lemma exists_surfaceKernel_closureC1Holder_of_bounds {n : ℕ} {α₁ α₂ : ℝ≥0}
    {V W₀ Ω_src : Set (EuclideanSpace ℝ (Fin n))} (hV : IsOpen V) (hα₂ : (α₂ : ℝ) ≤ 1)
    (hW₀ : IsOpen W₀) {δr : ℝ≥0} (hδr : 0 < δr)
    (hball : ∀ x ∈ closure V, ball x (δr : ℝ) ⊆ W₀)
    (hΩ_bdd : Bornology.IsBounded Ω_src)
    (hfin : TauCeti.PDE.euclideanSurfaceMeasure Ω_src (frontier Ω_src) < ⊤)
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hk_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ k p.1 p.2)
      (W₀ ×ˢ frontier Ω_src))
    (hk_cd : ∀ y ∈ frontier Ω_src, ContDiffOn ℝ 2 (fun x ↦ k x y) W₀)
    (hk1_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        fderiv ℝ (fun x ↦ k x p.2) p.1)
      (W₀ ×ˢ frontier Ω_src))
    (hk2_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        fderiv ℝ (fun z ↦ fderiv ℝ (fun x ↦ k x p.2) z) p.1)
      (W₀ ×ˢ frontier Ω_src))
    {M : ℝ≥0}
    (hM₀ : ∀ x ∈ W₀, ∀ y ∈ frontier Ω_src, ‖k x y‖ ≤ (M : ℝ))
    (hM₁ : ∀ x ∈ W₀, ∀ y ∈ frontier Ω_src, ‖fderiv ℝ (fun t ↦ k t y) x‖ ≤ (M : ℝ))
    (hM₂ : ∀ x ∈ W₀, ∀ y ∈ frontier Ω_src,
      ‖fderiv ℝ (fun z ↦ fderiv ℝ (fun t ↦ k t y) z) x‖ ≤ (M : ℝ))
    (μ : TauCeti.HolderSpace α₁ (frontier Ω_src) ℝ) :
    ∃ u : ClosureC1Holder α₂ V ℝ,
      (∀ z : closure V, u z = surfaceKernelIntegralFun Ω_src k μ z.val) ∧
      (∀ z : closure V, u.gradHolder z =
        ∫ y, extFrontierFun Ω_src (fun w ↦ μ w) y • fderiv ℝ (fun t ↦ k t y) z.val
          ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω_src)) ∧
      ‖u‖ ≤ surfaceKernelDomainConst Ω_src δr * (M : ℝ) * ‖μ‖ := by
  let σ := TauCeti.PDE.euclideanSurfaceMeasure Ω_src
  let S : ℝ := σ.real (frontier Ω_src)
  let S_nn : ℝ≥0 := ⟨S, by positivity⟩
  let K_lip : ℝ≥0 := max 1 (2 / δr)
  let M_nn : ℝ≥0 := S_nn * M * ‖μ‖₊
  let L_nn : ℝ≥0 := K_lip * M_nn
  let f : EuclideanSpace ℝ (Fin n) → ℝ := surfaceKernelIntegralFun Ω_src k μ
  let f' : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
    fun x ↦ ∫ y, extFrontierFun Ω_src (fun w ↦ μ w) y • fderiv ℝ (fun t ↦ k t y) x ∂σ
  have hS_coe : (S_nn : ℝ) = S := rfl
  have hs_ne_top : μHE[n - 1] (frontier Ω_src) ≠ ⊤ := by
    rw [← inter_self (frontier Ω_src),
      ← TauCeti.PDE.euclideanSurfaceMeasure_apply Ω_src isClosed_frontier.measurableSet]
    exact hfin.ne
  have hS_meas : (μHE[n - 1] (frontier Ω_src)).toReal = S := by
    dsimp only [S, σ]
    rw [Measure.real_def, TauCeti.PDE.euclideanSurfaceMeasure_apply Ω_src
      isClosed_frontier.measurableSet, inter_self]
  have hf_deriv : ∀ x ∈ W₀, HasFDerivAt f (f' x) x ∧
      HasFDerivAt f'
        (∫ y, extFrontierFun Ω_src (fun w ↦ μ w) y •
          fderiv ℝ (fun z ↦ fderiv ℝ (fun t ↦ k t y) z) x ∂σ) x := fun x hx ↦
    hasFDerivAt_surfaceKernelIntegralFun hW₀ hΩ_bdd hfin hk_cont hk_cd hk1_cont hk2_cont μ hx
  have hVW₀ : closure V ⊆ W₀ := fun x hx ↦ hball x hx (mem_ball_self hδr)
  have hf₀_bd : ∀ x ∈ W₀, ‖f x‖ ≤ (M_nn : ℝ) := fun x hx ↦ by
    have hg_c : ContinuousOn (fun y ↦ k x y) (frontier Ω_src) :=
      hk_cont.comp (continuousOn_const.prodMk continuousOn_id) fun y hy ↦ ⟨hx, hy⟩
    have hint := integrable_kernel_mul hΩ_bdd hfin hg_c μ
    have hint_on : IntegrableOn (fun y ↦ ‖k x y * extFrontierFun Ω_src (fun z ↦ μ z) y‖)
        (frontier Ω_src) μHE[n - 1] := by
      rw [IntegrableOn, ← TauCeti.PDE.euclideanSurfaceMeasure_def]
      exact hint.norm
    calc
      ‖f x‖ ≤ ∫ y, ‖k x y * extFrontierFun Ω_src (fun z ↦ μ z) y‖ ∂σ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _, ((M : ℝ) * ‖μ‖) ∂σ := by
          dsimp only [σ]
          rw [TauCeti.PDE.euclideanSurfaceMeasure_def]
          refine setIntegral_mono_on hint_on (integrableOn_const hs_ne_top)
            isClosed_frontier.measurableSet fun y hy ↦ ?_
          rw [norm_mul, extFrontierFun_of_mem _ hy]
          exact mul_le_mul (hM₀ x hx y hy) (μ.norm_apply_le ⟨y, hy⟩) (norm_nonneg _) M.coe_nonneg
      _ = S * ((M : ℝ) * ‖μ‖) := by
          dsimp only [σ]
          rw [TauCeti.PDE.euclideanSurfaceMeasure_def, setIntegral_const, smul_eq_mul,
            Measure.real_def, hS_meas]
      _ = (M_nn : ℝ) := by dsimp only [M_nn]; push_cast; rw [hS_coe]; ring
  have hf₁_bd : ∀ x ∈ W₀, ‖f' x‖ ≤ (M_nn : ℝ) := fun x hx ↦ by
    have hg_c : ContinuousOn (fun y ↦ fderiv ℝ (fun t ↦ k t y) x) (frontier Ω_src) :=
      hk1_cont.comp (continuousOn_const.prodMk continuousOn_id) fun y hy ↦ ⟨hx, hy⟩
    have hint := integrable_smul_kernel hΩ_bdd hfin hg_c μ
    have hint_on : IntegrableOn (fun y ↦
        ‖extFrontierFun Ω_src (fun w ↦ μ w) y • fderiv ℝ (fun t ↦ k t y) x‖)
        (frontier Ω_src) μHE[n - 1] := by
      rw [IntegrableOn, ← TauCeti.PDE.euclideanSurfaceMeasure_def]
      exact hint.norm
    calc
      ‖f' x‖ ≤ ∫ y, ‖extFrontierFun Ω_src (fun w ↦ μ w) y • fderiv ℝ (fun t ↦ k t y) x‖ ∂σ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _, (‖μ‖ * (M : ℝ)) ∂σ := by
          dsimp only [σ]
          rw [TauCeti.PDE.euclideanSurfaceMeasure_def]
          refine setIntegral_mono_on hint_on (integrableOn_const hs_ne_top)
            isClosed_frontier.measurableSet fun y hy ↦ ?_
          rw [norm_smul, extFrontierFun_of_mem _ hy]
          exact mul_le_mul (μ.norm_apply_le ⟨y, hy⟩) (hM₁ x hx y hy) (norm_nonneg _) (norm_nonneg μ)
      _ = S * (‖μ‖ * (M : ℝ)) := by
          dsimp only [σ]
          rw [TauCeti.PDE.euclideanSurfaceMeasure_def, setIntegral_const, smul_eq_mul,
            Measure.real_def, hS_meas]
      _ = (M_nn : ℝ) := by dsimp only [M_nn]; push_cast; rw [hS_coe]; ring
  have hf₂_bd : ∀ x ∈ W₀, ‖fderiv ℝ f' x‖ ≤ (M_nn : ℝ) := fun x hx ↦ by
    rw [(hf_deriv x hx).2.fderiv]
    have hg_c : @ContinuousOn _ _ _ PseudoMetricSpace.toUniformSpace.toTopologicalSpace
        (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ (fun t ↦ k t y) z) x) (frontier Ω_src) :=
      clm2_continuousOn_toNorm
        (hk2_cont.comp (continuousOn_const.prodMk continuousOn_id) fun y hy ↦ ⟨hx, hy⟩)
    have hint := integrable_smul_kernel hΩ_bdd hfin hg_c μ
    have hint_on : IntegrableOn (fun y ↦ ‖extFrontierFun Ω_src (fun w ↦ μ w) y •
        fderiv ℝ (fun z ↦ fderiv ℝ (fun t ↦ k t y) z) x‖)
        (frontier Ω_src) μHE[n - 1] := by
      rw [IntegrableOn, ← TauCeti.PDE.euclideanSurfaceMeasure_def]
      exact hint.norm
    calc
      ‖∫ y, extFrontierFun Ω_src (fun w ↦ μ w) y •
          fderiv ℝ (fun z ↦ fderiv ℝ (fun t ↦ k t y) z) x ∂σ‖
        ≤ ∫ y, ‖extFrontierFun Ω_src (fun w ↦ μ w) y •
            fderiv ℝ (fun z ↦ fderiv ℝ (fun t ↦ k t y) z) x‖ ∂σ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _, (‖μ‖ * (M : ℝ)) ∂σ := by
          dsimp only [σ]
          rw [TauCeti.PDE.euclideanSurfaceMeasure_def]
          refine setIntegral_mono_on hint_on (integrableOn_const hs_ne_top)
            isClosed_frontier.measurableSet fun y hy ↦ ?_
          rw [norm_smul, extFrontierFun_of_mem _ hy]
          exact mul_le_mul (μ.norm_apply_le ⟨y, hy⟩) (hM₂ x hx y hy) (norm_nonneg _) (norm_nonneg μ)
      _ = S * (‖μ‖ * (M : ℝ)) := by
          dsimp only [σ]
          rw [TauCeti.PDE.euclideanSurfaceMeasure_def, setIntegral_const, smul_eq_mul,
            Measure.real_def, hS_meas]
      _ = (M_nn : ℝ) := by dsimp only [M_nn]; push_cast; rw [hS_coe]; ring
  have hloc₀ : ∀ x ∈ closure V, ∀ y ∈ closure V, dist x y < (δr : ℝ) →
      dist (f x) (f y) ≤ (M_nn : ℝ) * dist x y := fun x hx y hy hxy ↦ by
    have hdiff_on : ∀ z ∈ ball x (δr : ℝ), DifferentiableAt ℝ f z := fun z hz ↦
      (hf_deriv z (hball x hx hz)).1.differentiableAt
    have hbn : ∀ z ∈ ball x (δr : ℝ), ‖fderiv ℝ f z‖₊ ≤ M_nn := fun z hz ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, (hf_deriv z (hball x hx hz)).1.fderiv]
      exact hf₁_bd z (hball x hx hz)
    have hlip := Convex.lipschitzOnWith_of_nnNorm_fderiv_le hdiff_on hbn (convex_ball x (δr : ℝ))
    exact hlip.dist_le_mul x (mem_ball_self hδr) y (by rw [mem_ball, dist_comm]; exact hxy)
  have hloc₁ : ∀ x ∈ closure V, ∀ y ∈ closure V, dist x y < (δr : ℝ) →
      dist (f' x) (f' y) ≤ (M_nn : ℝ) * dist x y := fun x hx y hy hxy ↦ by
    have hdiff_on : ∀ z ∈ ball x (δr : ℝ), DifferentiableAt ℝ f' z := fun z hz ↦
      (hf_deriv z (hball x hx hz)).2.differentiableAt
    have hbn : ∀ z ∈ ball x (δr : ℝ), ‖fderiv ℝ f' z‖₊ ≤ M_nn := fun z hz ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm]
      exact hf₂_bd z (hball x hx hz)
    have hlip := Convex.lipschitzOnWith_of_nnNorm_fderiv_le hdiff_on hbn (convex_ball x (δr : ℝ))
    exact hlip.dist_le_mul x (mem_ball_self hδr) y (by rw [mem_ball, dist_comm]; exact hxy)
  have hmax : max M_nn (2 * M_nn / δr) = L_nn := by
    rw [← NNReal.coe_inj]
    push_cast [L_nn, K_lip]
    rw [max_mul_of_nonneg _ _ M_nn.coe_nonneg, one_mul]
    congr 1
    ring
  have hLip₀ : LipschitzOnWith L_nn f (closure V) := by
    simpa [hmax] using ClosureC1Holder.lipschitzOnWith_of_dist_lt_of_bound hδr hloc₀
      (fun x hx ↦ hf₀_bd x (hVW₀ hx))
  have hLip₁ : LipschitzOnWith L_nn (fderiv ℝ f) (closure V) := by
    have hL' : LipschitzOnWith L_nn f' (closure V) := by
      simpa [hmax] using ClosureC1Holder.lipschitzOnWith_of_dist_lt_of_bound hδr hloc₁
        (fun x hx ↦ hf₁_bd x (hVW₀ hx))
    intro x hx y hy
    simpa only [(hf_deriv x (hVW₀ hx)).1.fderiv, (hf_deriv y (hVW₀ hy)).1.fderiv] using hL' hx hy
  have hf₁_fd : ∀ x ∈ closure V, ‖fderiv ℝ f x‖ ≤ (M_nn : ℝ) := fun x hx ↦ by
    rw [(hf_deriv x (hVW₀ hx)).1.fderiv]
    exact hf₁_bd x (hVW₀ hx)
  have hdiff : ∀ x ∈ interior V, HasFDerivAt f (fderiv ℝ f x) x := fun x hx ↦
    (hf_deriv x (hVW₀ (subset_closure (interior_subset hx)))).1.differentiableAt.hasFDerivAt
  refine ⟨ClosureC1Holder.ofLipschitzFDeriv hα₂ f (fun x hx ↦ hf₀_bd x (hVW₀ hx))
      hf₁_fd hLip₀ hLip₁ hdiff,
    fun z ↦ ClosureC1Holder.ofLipschitzFDeriv_apply hV hα₂ _ _ _ hLip₀ hLip₁ hdiff z,
    fun z ↦ ?_, ?_⟩
  · rw [ClosureC1Holder.gradHolder_ofLipschitzFDeriv_apply hV hα₂ _ _ _ hLip₀ hLip₁ hdiff z]
    exact (hf_deriv z.val (hVW₀ z.property)).1.fderiv
  · refine (ClosureC1Holder.norm_ofLipschitzFDeriv_le hα₂ _ _ _ hLip₀ hLip₁ hdiff).trans_eq ?_
    dsimp only [surfaceKernelDomainConst, L_nn, M_nn, K_lip]
    push_cast
    rw [hS_coe]
    ring

private lemma exists_surfaceKernel_closureC1Holder {n : ℕ} {α₁ α₂ : ℝ≥0}
    {V W Ω_src : Set (EuclideanSpace ℝ (Fin n))} (hV : IsOpen V) (hV_bdd : Bornology.IsBounded V)
    (hα₂ : (α₂ : ℝ) ≤ 1) (hW : IsOpen W) (hVW : closure V ⊆ W)
    (hΩ_bdd : Bornology.IsBounded Ω_src)
    (hfin : TauCeti.PDE.euclideanSurfaceMeasure Ω_src (frontier Ω_src) < ⊤)
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hk_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ k p.1 p.2)
      (W ×ˢ frontier Ω_src))
    (hk_cd : ∀ y ∈ frontier Ω_src, ContDiffOn ℝ 2 (fun x ↦ k x y) W)
    (hk1_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        fderiv ℝ (fun x ↦ k x p.2) p.1)
      (W ×ˢ frontier Ω_src))
    (hk2_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        fderiv ℝ (fun z ↦ fderiv ℝ (fun x ↦ k x p.2) z) p.1)
      (W ×ˢ frontier Ω_src)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ μ : TauCeti.HolderSpace α₁ (frontier Ω_src) ℝ,
        ∃ u : ClosureC1Holder α₂ V ℝ,
          (∀ z : closure V, u z = surfaceKernelIntegralFun Ω_src k μ z.val) ∧
          (∀ z : closure V, u.gradHolder z =
            ∫ y, extFrontierFun Ω_src (fun w ↦ μ w) y • fderiv ℝ (fun t ↦ k t y) z.val
              ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω_src)) ∧
          ‖u‖ ≤ C * ‖μ‖ := by
  have hFr_comp : IsCompact (frontier Ω_src) :=
    hΩ_bdd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  by_cases hVne : (closure V).Nonempty
  · obtain ⟨δ_th, hδ_th_pos, hthick⟩ :=
      hV_bdd.isCompact_closure.exists_thickening_subset_open hW hVW
    let δr : ℝ≥0 := ⟨δ_th / 3, by positivity⟩
    have hδr_pos : 0 < δr := by change 0 < δ_th / 3; positivity
    let W₀ : Set (EuclideanSpace ℝ (Fin n)) := thickening (δr : ℝ) (closure V)
    let K_V : Set (EuclideanSpace ℝ (Fin n)) := closure W₀
    have hKV_comp : IsCompact K_V := hV_bdd.closure.thickening.isCompact_closure
    have hW₀_open : IsOpen W₀ := isOpen_thickening
    have hKV_sub : K_V ⊆ W := by
      intro z hz
      rw [Metric.mem_closure_iff] at hz
      obtain ⟨w, hw, hzw⟩ := hz (δ_th / 3) (by positivity)
      obtain ⟨c, hc, hwc⟩ := Metric.mem_thickening_iff.mp hw
      have hzc : dist z c < δ_th := by
        calc
          dist z c ≤ dist z w + dist w c := dist_triangle z w c
          _ < δ_th / 3 + (δr : ℝ) := add_lt_add hzw hwc
          _ < δ_th := by change δ_th / 3 + δ_th / 3 < δ_th; linarith
      exact hthick (Metric.mem_thickening_iff.mpr ⟨c, hc, hzc⟩)
    have hW₀W : W₀ ⊆ W := subset_closure.trans hKV_sub
    have hball_W₀ : ∀ x ∈ closure V, ball x (δr : ℝ) ⊆ W₀ := fun x hx ↦
      ball_subset_thickening hx (δr : ℝ)
    by_cases hFne : (frontier Ω_src).Nonempty
    · have hprod_comp : IsCompact (K_V ×ˢ frontier Ω_src) := hKV_comp.prod hFr_comp
      obtain ⟨M₀r, hM₀r⟩ := hprod_comp.exists_bound_of_continuousOn
        (hk_cont.mono (prod_mono hKV_sub subset_rfl))
      obtain ⟨M₁r, hM₁r⟩ := hprod_comp.exists_bound_of_continuousOn
        (hk1_cont.mono (prod_mono hKV_sub subset_rfl))
      obtain ⟨M₂r, hM₂r⟩ := hprod_comp.exists_bound_of_continuousOn
        (clm2_continuousOn_toNorm (hk2_cont.mono (prod_mono hKV_sub subset_rfl)))
      let M : ℝ≥0 := ⟨max (max M₀r 0) (max M₁r M₂r), by positivity⟩
      refine ⟨surfaceKernelDomainConst Ω_src δr * (M : ℝ),
        mul_nonneg (surfaceKernelDomainConst_nonneg Ω_src δr) M.coe_nonneg, fun μ ↦ ?_⟩
      exact exists_surfaceKernel_closureC1Holder_of_bounds hV hα₂ hW₀_open hδr_pos hball_W₀
        hΩ_bdd hfin (hk_cont.mono (prod_mono hW₀W subset_rfl)) (fun y hy ↦ (hk_cd y hy).mono hW₀W)
        (hk1_cont.mono (prod_mono hW₀W subset_rfl)) (hk2_cont.mono (prod_mono hW₀W subset_rfl))
        (fun x hx y hy ↦ (hM₀r (x, y) ⟨subset_closure hx, hy⟩).trans
          ((le_max_left _ _).trans (le_max_left _ _)))
        (fun x hx y hy ↦ (hM₁r (x, y) ⟨subset_closure hx, hy⟩).trans
          ((le_max_left _ _).trans (le_max_right _ _)))
        (fun x hx y hy ↦ (hM₂r (x, y) ⟨subset_closure hx, hy⟩).trans
          ((le_max_right _ _).trans (le_max_right _ _)))
        μ
    · rw [Set.not_nonempty_iff_eq_empty] at hFne
      have hmeas0 : TauCeti.PDE.euclideanSurfaceMeasure Ω_src = 0 := by
        rw [TauCeti.PDE.euclideanSurfaceMeasure_def, hFne, Measure.restrict_empty]
      refine ⟨0, le_rfl, fun μ ↦ ⟨0, fun z ↦ by
        simp [surfaceKernelIntegralFun, hmeas0], fun z ↦ by simp [hmeas0], by simp⟩⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hVne
    refine ⟨0, le_rfl, fun μ ↦ ⟨0, fun z ↦ False.elim (by simpa [hVne] using z.property),
      fun z ↦ False.elim (by simpa [hVne] using z.property), by simp⟩⟩

/-- Continuous linear surface integral operator `TauCeti.HolderSpace α₁ (frontier Ω_src) ℝ →L[ℝ]
ClosureC1Holder α₂ V ℝ` associated with a `C²` off-boundary kernel `k`. -/
def surfaceKernelIntegralOp {n : ℕ} {α₁ α₂ : ℝ≥0}
    {V W Ω_src : Set (EuclideanSpace ℝ (Fin n))} (hV : IsOpen V) (hV_bdd : Bornology.IsBounded V)
    (hα₂ : (α₂ : ℝ) ≤ 1) (hW : IsOpen W) (hVW : closure V ⊆ W)
    (hΩ_bdd : Bornology.IsBounded Ω_src)
    (hfin : TauCeti.PDE.euclideanSurfaceMeasure Ω_src (frontier Ω_src) < ⊤)
    (k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (hk_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ k p.1 p.2)
      (W ×ˢ frontier Ω_src))
    (hk_cd : ∀ y ∈ frontier Ω_src, ContDiffOn ℝ 2 (fun x ↦ k x y) W)
    (hk1_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        fderiv ℝ (fun x ↦ k x p.2) p.1)
      (W ×ˢ frontier Ω_src))
    (hk2_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        fderiv ℝ (fun z ↦ fderiv ℝ (fun x ↦ k x p.2) z) p.1)
      (W ×ˢ frontier Ω_src)) :
    TauCeti.HolderSpace α₁ (frontier Ω_src) ℝ →L[ℝ] ClosureC1Holder α₂ V ℝ :=
  let hdata := exists_surfaceKernel_closureC1Holder (α₁ := α₁) (α₂ := α₂) hV hV_bdd hα₂ hW hVW
    hΩ_bdd hfin hk_cont hk_cd hk1_cont hk2_cont
  let C : ℝ := hdata.choose
  have hC : 0 ≤ C := hdata.choose_spec.1
  let hfn := hdata.choose_spec.2
  LinearMap.mkContinuous
    { toFun := fun μ ↦ (hfn μ).choose
      map_add' := fun μ₁ μ₂ ↦ by
        apply ClosureC1Holder.ext; intro z
        rw [ClosureC1Holder.add_apply, (hfn (μ₁ + μ₂)).choose_spec.1 z,
          (hfn μ₁).choose_spec.1 z, (hfn μ₂).choose_spec.1 z]
        simp only [surfaceKernelIntegralFun]
        have hg_c : ContinuousOn (fun y ↦ k z.val y) (frontier Ω_src) :=
          hk_cont.comp (continuousOn_const.prodMk continuousOn_id) fun y hy ↦ ⟨hVW z.property, hy⟩
        have hi₁ := integrable_kernel_mul hΩ_bdd hfin hg_c μ₁
        have hi₂ := integrable_kernel_mul hΩ_bdd hfin hg_c μ₂
        rw [← integral_add hi₁ hi₂]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
        change k z.val y * extFrontierFun Ω_src ((fun w ↦ μ₁ w) + (fun w ↦ μ₂ w)) y =
          k z.val y * extFrontierFun Ω_src (fun w ↦ μ₁ w) y +
          k z.val y * extFrontierFun Ω_src (fun w ↦ μ₂ w) y
        rw [extFrontierFun_add, Pi.add_apply, mul_add]
      map_smul' := fun c μ ↦ by
        apply ClosureC1Holder.ext; intro z
        rw [RingHom.id_apply, ClosureC1Holder.smul_apply, (hfn (c • μ)).choose_spec.1 z,
          (hfn μ).choose_spec.1 z]
        simp only [surfaceKernelIntegralFun]
        rw [← integral_smul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
        change k z.val y * extFrontierFun Ω_src (c • fun w ↦ μ w) y =
          c * (k z.val y * extFrontierFun Ω_src (fun w ↦ μ w) y)
        rw [extFrontierFun_smul, Pi.smul_apply, smul_eq_mul]
        ring }
    C fun μ ↦ (hfn μ).choose_spec.2.2

@[simp]
theorem surfaceKernelIntegralOp_apply {n : ℕ} {α₁ α₂ : ℝ≥0}
    {V W Ω_src : Set (EuclideanSpace ℝ (Fin n))} (hV : IsOpen V) (hV_bdd : Bornology.IsBounded V)
    (hα₂ : (α₂ : ℝ) ≤ 1) (hW : IsOpen W) (hVW : closure V ⊆ W)
    (hΩ_bdd : Bornology.IsBounded Ω_src)
    (hfin : TauCeti.PDE.euclideanSurfaceMeasure Ω_src (frontier Ω_src) < ⊤)
    (k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (hk_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ k p.1 p.2)
      (W ×ˢ frontier Ω_src))
    (hk_cd : ∀ y ∈ frontier Ω_src, ContDiffOn ℝ 2 (fun x ↦ k x y) W)
    (hk1_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        fderiv ℝ (fun x ↦ k x p.2) p.1)
      (W ×ˢ frontier Ω_src))
    (hk2_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        fderiv ℝ (fun z ↦ fderiv ℝ (fun x ↦ k x p.2) z) p.1)
      (W ×ˢ frontier Ω_src))
    (μ : TauCeti.HolderSpace α₁ (frontier Ω_src) ℝ) (z : closure V) :
    surfaceKernelIntegralOp hV hV_bdd hα₂ hW hVW hΩ_bdd hfin k hk_cont hk_cd hk1_cont hk2_cont
        μ z =
      surfaceKernelIntegralFun Ω_src k μ z.val := by
  dsimp only [surfaceKernelIntegralOp]
  exact ((exists_surfaceKernel_closureC1Holder (α₁ := α₁) (α₂ := α₂) hV hV_bdd hα₂ hW hVW hΩ_bdd
    hfin hk_cont hk_cd hk1_cont hk2_cont).choose_spec.2 μ).choose_spec.1 z

theorem gradHolder_surfaceKernelIntegralOp_apply {n : ℕ} {α₁ α₂ : ℝ≥0}
    {V W Ω_src : Set (EuclideanSpace ℝ (Fin n))} (hV : IsOpen V) (hV_bdd : Bornology.IsBounded V)
    (hα₂ : (α₂ : ℝ) ≤ 1) (hW : IsOpen W) (hVW : closure V ⊆ W)
    (hΩ_bdd : Bornology.IsBounded Ω_src)
    (hfin : TauCeti.PDE.euclideanSurfaceMeasure Ω_src (frontier Ω_src) < ⊤)
    (k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (hk_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ k p.1 p.2)
      (W ×ˢ frontier Ω_src))
    (hk_cd : ∀ y ∈ frontier Ω_src, ContDiffOn ℝ 2 (fun x ↦ k x y) W)
    (hk1_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        fderiv ℝ (fun x ↦ k x p.2) p.1)
      (W ×ˢ frontier Ω_src))
    (hk2_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        fderiv ℝ (fun z ↦ fderiv ℝ (fun x ↦ k x p.2) z) p.1)
      (W ×ˢ frontier Ω_src))
    (μ : TauCeti.HolderSpace α₁ (frontier Ω_src) ℝ) (z : closure V) :
    (surfaceKernelIntegralOp hV hV_bdd hα₂ hW hVW hΩ_bdd hfin k hk_cont hk_cd hk1_cont hk2_cont
        μ).gradHolder z =
      ∫ y, extFrontierFun Ω_src (fun w ↦ μ w) y • fderiv ℝ (fun t ↦ k t y) z.val
        ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω_src) := by
  dsimp only [surfaceKernelIntegralOp]
  exact ((exists_surfaceKernel_closureC1Holder (α₁ := α₁) (α₂ := α₂) hV hV_bdd hα₂ hW hVW hΩ_bdd
    hfin hk_cont hk_cd hk1_cont hk2_cont).choose_spec.2 μ).choose_spec.2.1 z

/-- Uniform operator-norm bound for `surfaceKernelIntegralOp` in terms of `C²` kernel bounds on an
open ball-thickened neighborhood `W₀ ⊆ W` of `closure V`. -/
theorem opNorm_surfaceKernelIntegralOp_le {n : ℕ} {α₁ α₂ : ℝ≥0}
    {V W W₀ Ω_src : Set (EuclideanSpace ℝ (Fin n))} (hV : IsOpen V)
    (hV_bdd : Bornology.IsBounded V) (hα₂ : (α₂ : ℝ) ≤ 1) (hW : IsOpen W)
    (hVW : closure V ⊆ W) (hW₀ : IsOpen W₀) (hW₀W : W₀ ⊆ W) {δr : ℝ≥0} (hδr : 0 < δr)
    (hball : ∀ x ∈ closure V, ball x (δr : ℝ) ⊆ W₀) (hΩ_bdd : Bornology.IsBounded Ω_src)
    (hfin : TauCeti.PDE.euclideanSurfaceMeasure Ω_src (frontier Ω_src) < ⊤)
    (k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (hk_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ k p.1 p.2)
      (W ×ˢ frontier Ω_src))
    (hk_cd : ∀ y ∈ frontier Ω_src, ContDiffOn ℝ 2 (fun x ↦ k x y) W)
    (hk1_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        fderiv ℝ (fun x ↦ k x p.2) p.1)
      (W ×ˢ frontier Ω_src))
    (hk2_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        fderiv ℝ (fun z ↦ fderiv ℝ (fun x ↦ k x p.2) z) p.1)
      (W ×ˢ frontier Ω_src))
    {M : ℝ≥0}
    (hM₀ : ∀ x ∈ W₀, ∀ y ∈ frontier Ω_src, ‖k x y‖ ≤ (M : ℝ))
    (hM₁ : ∀ x ∈ W₀, ∀ y ∈ frontier Ω_src, ‖fderiv ℝ (fun t ↦ k t y) x‖ ≤ (M : ℝ))
    (hM₂ : ∀ x ∈ W₀, ∀ y ∈ frontier Ω_src,
      ‖fderiv ℝ (fun z ↦ fderiv ℝ (fun t ↦ k t y) z) x‖ ≤ (M : ℝ)) :
    ‖surfaceKernelIntegralOp (α₁ := α₁) (α₂ := α₂) hV hV_bdd hα₂ hW hVW hΩ_bdd hfin k
        hk_cont hk_cd hk1_cont hk2_cont‖ ≤
      surfaceKernelDomainConst Ω_src δr * (M : ℝ) := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (surfaceKernelDomainConst_nonneg Ω_src δr) M.coe_nonneg) fun μ ↦ ?_
  obtain ⟨u, hu_eq, _, hu_bd⟩ := exists_surfaceKernel_closureC1Holder_of_bounds (α₁ := α₁)
    (α₂ := α₂) hV hα₂ hW₀ hδr hball hΩ_bdd hfin (hk_cont.mono (prod_mono hW₀W subset_rfl))
    (fun y hy ↦ (hk_cd y hy).mono hW₀W) (hk1_cont.mono (prod_mono hW₀W subset_rfl))
    (hk2_cont.mono (prod_mono hW₀W subset_rfl)) hM₀ hM₁ hM₂ μ
  have heq : surfaceKernelIntegralOp (α₁ := α₁) (α₂ := α₂) hV hV_bdd hα₂ hW hVW hΩ_bdd hfin k
      hk_cont hk_cd hk1_cont hk2_cont μ = u := by
    apply ClosureC1Holder.ext; intro z
    rw [surfaceKernelIntegralOp_apply, hu_eq z]
  rw [heq]
  exact hu_bd

/-- Compactness of `surfaceKernelIntegralOp` into `ClosureC1Holder α₂ V ℝ` whenever `(α₂ : ℝ) < 1`.
-/
theorem isCompactOperator_surfaceKernelIntegralOp {n : ℕ} {α₁ α₂ : ℝ≥0}
    {V W Ω_src : Set (EuclideanSpace ℝ (Fin n))} (hV : IsOpen V) (hV_bdd : Bornology.IsBounded V)
    (hα₂ : (α₂ : ℝ) < 1) (hW : IsOpen W) (hVW : closure V ⊆ W)
    (hΩ_bdd : Bornology.IsBounded Ω_src)
    (hfin : TauCeti.PDE.euclideanSurfaceMeasure Ω_src (frontier Ω_src) < ⊤)
    (k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (hk_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ k p.1 p.2)
      (W ×ˢ frontier Ω_src))
    (hk_cd : ∀ y ∈ frontier Ω_src, ContDiffOn ℝ 2 (fun x ↦ k x y) W)
    (hk1_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        fderiv ℝ (fun x ↦ k x p.2) p.1)
      (W ×ˢ frontier Ω_src))
    (hk2_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        fderiv ℝ (fun z ↦ fderiv ℝ (fun x ↦ k x p.2) z) p.1)
      (W ×ˢ frontier Ω_src)) :
    IsCompactOperator (surfaceKernelIntegralOp (α₁ := α₁) (α₂ := α₂) hV hV_bdd hα₂.le hW hVW
      hΩ_bdd hfin k hk_cont hk_cd hk1_cont hk2_cont) := by
  let T₁ := surfaceKernelIntegralOp (α₁ := α₁) (α₂ := 1) hV hV_bdd NNReal.coe_one.le
    hW hVW hΩ_bdd hfin k hk_cont hk_cd hk1_cont hk2_cont
  have hcomp_eq :
      ⇑(surfaceKernelIntegralOp (α₁ := α₁) (α₂ := α₂) hV hV_bdd hα₂.le hW hVW hΩ_bdd hfin k
          hk_cont hk_cd hk1_cont hk2_cont) =
        ⇑(ClosureC1Holder.inclusionCLM (E := EuclideanSpace ℝ (Fin n)) (F := ℝ) hV hV_bdd
          (NNReal.coe_le_coe.mp hα₂.le)) ∘ ⇑T₁ := by
    ext μ z
    dsimp only [T₁]
    rw [Function.comp_apply, ClosureC1Holder.inclusionCLM_apply,
      surfaceKernelIntegralOp_apply, surfaceKernelIntegralOp_apply]
  rw [hcomp_eq]
  have hα_lt : α₂ < (1 : ℝ≥0) := NNReal.coe_lt_coe.mp hα₂
  exact (isCompactOperator_closureInclusionCLM hV hV_bdd hα_lt).comp_clm T₁

theorem harmonicOnNhd_surfaceKernelIntegralFun {n : ℕ} {α : ℝ≥0}
    {V W Ω_src : Set (EuclideanSpace ℝ (Fin n))} (hV : IsOpen V) (hV_bdd : Bornology.IsBounded V)
    (_hW : IsOpen W) (hVW : closure V ⊆ W) (hΩ_bdd : Bornology.IsBounded Ω_src)
    (hfin : TauCeti.PDE.euclideanSurfaceMeasure Ω_src (frontier Ω_src) < ⊤)
    (k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (hk_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ k p.1 p.2)
      (W ×ˢ frontier Ω_src))
    (hk_cd : ∀ y ∈ frontier Ω_src, ContDiffOn ℝ 2 (fun x ↦ k x y) W)
    (hk1_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        fderiv ℝ (fun x ↦ k x p.2) p.1)
      (W ×ˢ frontier Ω_src))
    (hk2_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        fderiv ℝ (fun z ↦ fderiv ℝ (fun x ↦ k x p.2) z) p.1)
      (W ×ˢ frontier Ω_src))
    (hk_harm : ∀ y ∈ frontier Ω_src, HarmonicOnNhd (fun x ↦ k x y) V)
    (μ : TauCeti.HolderSpace α (frontier Ω_src) ℝ) :
    HarmonicOnNhd (surfaceKernelIntegralFun Ω_src k μ) V := by
  have : IsFiniteMeasure (TauCeti.PDE.euclideanSurfaceMeasure Ω_src) :=
    isFiniteMeasure_surface hfin
  let σ := TauCeti.PDE.euclideanSurfaceMeasure Ω_src
  have hFr_comp : IsCompact (frontier Ω_src) :=
    hΩ_bdd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hVW_V : V ⊆ W := subset_closure.trans hVW
  let f : EuclideanSpace ℝ (Fin n) → ℝ := surfaceKernelIntegralFun Ω_src k μ
  let f' : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
    fun x ↦ ∫ y, extFrontierFun Ω_src (fun w ↦ μ w) y • fderiv ℝ (fun t ↦ k t y) x ∂σ
  let f'' : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
    fun x ↦ ∫ y, extFrontierFun Ω_src (fun w ↦ μ w) y •
      fderiv ℝ (fun z ↦ fderiv ℝ (fun t ↦ k t y) z) x ∂σ
  have hf_deriv : ∀ x ∈ V, HasFDerivAt f (f' x) x ∧ HasFDerivAt f' (f'' x) x := fun x hx ↦
    hasFDerivAt_surfaceKernelIntegralFun hV hΩ_bdd hfin
      (hk_cont.mono (prod_mono hVW_V subset_rfl)) (fun y hy ↦ (hk_cd y hy).mono hVW_V)
      (hk1_cont.mono (prod_mono hVW_V subset_rfl)) (hk2_cont.mono (prod_mono hVW_V subset_rfl))
      μ hx
  have hf''_cont : ContinuousOn f'' V := by
    by_cases hVne : V.Nonempty
    · by_cases hFne : (frontier Ω_src).Nonempty
      · have hKV_comp : IsCompact (closure V ×ˢ frontier Ω_src) :=
          hV_bdd.isCompact_closure.prod hFr_comp
        obtain ⟨M₂, hM₂⟩ := hKV_comp.exists_bound_of_continuousOn
          (clm2_continuousOn_toNorm (hk2_cont.mono (prod_mono hVW subset_rfl)))
        have hF_meas : ∀ x ∈ V, AEStronglyMeasurable (fun y ↦ extFrontierFun Ω_src (fun w ↦ μ w) y •
            fderiv ℝ (fun z ↦ fderiv ℝ (fun t ↦ k t y) z) x) σ := fun x hx ↦ by
          dsimp only [σ]
          rw [TauCeti.PDE.euclideanSurfaceMeasure_def]
          have hg_c : @ContinuousOn _ _ _ PseudoMetricSpace.toUniformSpace.toTopologicalSpace
              (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ (fun t ↦ k t y) z) x) (frontier Ω_src) :=
            clm2_continuousOn_toNorm
              (hk2_cont.comp (continuousOn_const.prodMk continuousOn_id) fun y hy ↦ ⟨hVW_V hx, hy⟩)
          exact ((continuousOn_extFrontierFun μ).smul hg_c).aestronglyMeasurable
            isClosed_frontier.measurableSet
        have h_bound : ∀ x ∈ V, ∀ᵐ y ∂σ,
            ‖extFrontierFun Ω_src (fun w ↦ μ w) y •
              fderiv ℝ (fun z ↦ fderiv ℝ (fun t ↦ k t y) z) x‖ ≤ ‖μ‖ * max M₂ 0 := by
          intro x hx
          dsimp only [σ]
          rw [TauCeti.PDE.euclideanSurfaceMeasure_def,
            ae_restrict_iff' isClosed_frontier.measurableSet]
          refine Filter.Eventually.of_forall fun y hy ↦ ?_
          rw [norm_smul, extFrontierFun_of_mem _ hy]
          exact mul_le_mul (μ.norm_apply_le ⟨y, hy⟩)
            ((hM₂ (x, y) ⟨subset_closure hx, hy⟩).trans (le_max_left _ _))
            (norm_nonneg _) (norm_nonneg μ)
        have hF_cont : ∀ᵐ y ∂σ, @ContinuousOn _ _ _
            PseudoMetricSpace.toUniformSpace.toTopologicalSpace
            (fun x ↦ extFrontierFun Ω_src (fun w ↦ μ w) y •
              fderiv ℝ (fun z ↦ fderiv ℝ (fun t ↦ k t y) z) x) V := by
          dsimp only [σ]
          rw [TauCeti.PDE.euclideanSurfaceMeasure_def,
            ae_restrict_iff' isClosed_frontier.measurableSet]
          refine Filter.Eventually.of_forall fun y hy ↦ ?_
          exact ContinuousOn.smul
            (f := fun _ ↦ extFrontierFun Ω_src (fun w ↦ μ w) y)
            continuousOn_const
            (clm2_continuousOn_toNorm
              (hk2_cont.comp (continuousOn_id.prodMk continuousOn_const)
                fun x hx ↦ ⟨hVW_V hx, hy⟩))
        have hdom : @ContinuousOn _ _ _ PseudoMetricSpace.toUniformSpace.toTopologicalSpace
            f'' V :=
          continuousOn_of_dominated hF_meas h_bound (integrable_const _) hF_cont
        exact hdom
      · rw [Set.not_nonempty_iff_eq_empty] at hFne
        have hmeas0 : σ = 0 := by
          dsimp only [σ]
          rw [TauCeti.PDE.euclideanSurfaceMeasure_def, hFne, Measure.restrict_empty]
        simpa [f'', hmeas0] using continuousOn_const
    · rw [Set.not_nonempty_iff_eq_empty] at hVne
      simp [hVne]
  have hf_cd2 : ContDiffOn ℝ 2 f V := by
    rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 from rfl,
      contDiffOn_succ_iff_fderiv_of_isOpen hV]
    refine ⟨fun x hx ↦ (hf_deriv x hx).1.differentiableAt.differentiableWithinAt,
      fun h ↦ by simp at h, ?_⟩
    rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 from rfl,
      contDiffOn_succ_iff_fderiv_of_isOpen hV]
    refine ⟨?_, fun h ↦ by simp at h, ?_⟩
    · intro x hx
      have hev : fderiv ℝ f =ᶠ[𝓝 x] f' := by
        filter_upwards [hV.mem_nhds hx] with y hy
        exact (hf_deriv y hy).1.fderiv
      exact (hev.differentiableAt_iff.mpr (hf_deriv x hx).2.differentiableAt).differentiableWithinAt
    · rw [contDiffOn_zero]
      refine hf''_cont.congr fun x hx ↦ ?_
      have hev : fderiv ℝ f =ᶠ[𝓝 x] f' := by
        filter_upwards [hV.mem_nhds hx] with y hy
        exact (hf_deriv y hy).1.fderiv
      rw [hev.fderiv_eq, (hf_deriv x hx).2.fderiv]
  have hlap : ∀ x ∈ V, Δ f x = 0 := fun x hx ↦ by
    have hev : fderiv ℝ f =ᶠ[𝓝 x] f' := by
      filter_upwards [hV.mem_nhds hx] with y hy
      exact (hf_deriv y hy).1.fderiv
    rw [TauCeti.laplacian_eq_traceL, hev.fderiv_eq, (hf_deriv x hx).2.fderiv]
    have hg_c : @ContinuousOn _ _ _ PseudoMetricSpace.toUniformSpace.toTopologicalSpace
        (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ (fun t ↦ k t y) z) x) (frontier Ω_src) :=
      clm2_continuousOn_toNorm
        (hk2_cont.comp (continuousOn_const.prodMk continuousOn_id) fun y hy ↦ ⟨hVW_V hx, hy⟩)
    have hint := integrable_smul_kernel hΩ_bdd hfin hg_c μ
    rw [← TauCeti.traceL.integral_comp_comm hint]
    have h0 : (fun y ↦ TauCeti.traceL (extFrontierFun Ω_src (fun w ↦ μ w) y •
        fderiv ℝ (fun z ↦ fderiv ℝ (fun t ↦ k t y) z) x)) =ᵐ[σ] 0 := by
      dsimp only [σ]
      rw [EventuallyEq, TauCeti.PDE.euclideanSurfaceMeasure_def,
        ae_restrict_iff' isClosed_frontier.measurableSet]
      filter_upwards with y hy
      rw [Pi.zero_apply, map_smul, ← TauCeti.laplacian_eq_traceL,
        ((hk_harm y hy x hx).2).eq_of_nhds]
      simp only [Pi.zero_apply, smul_zero]
    rw [integral_congr_ae h0]
    simp
  intro x hx
  exact ⟨hf_cd2.contDiffAt (hV.mem_nhds hx), by
    filter_upwards [hV.mem_nhds hx] with y hy
    exact hlap y hy⟩

private lemma harmonicOnNhd_surfaceKernelOp {n : ℕ} {α₁ α₂ : ℝ≥0}
    {V W Ω_src : Set (EuclideanSpace ℝ (Fin n))} (hV : IsOpen V) (hV_bdd : Bornology.IsBounded V)
    (hα₂ : (α₂ : ℝ) ≤ 1) (hW : IsOpen W) (hVW : closure V ⊆ W)
    (hΩ_bdd : Bornology.IsBounded Ω_src)
    (hfin : TauCeti.PDE.euclideanSurfaceMeasure Ω_src (frontier Ω_src) < ⊤)
    (k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (hk_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ k p.1 p.2)
      (W ×ˢ frontier Ω_src))
    (hk_cd : ∀ y ∈ frontier Ω_src, ContDiffOn ℝ 2 (fun x ↦ k x y) W)
    (hk1_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        fderiv ℝ (fun x ↦ k x p.2) p.1)
      (W ×ˢ frontier Ω_src))
    (hk2_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        fderiv ℝ (fun z ↦ fderiv ℝ (fun x ↦ k x p.2) z) p.1)
      (W ×ˢ frontier Ω_src))
    (hk_harm : ∀ y ∈ frontier Ω_src, HarmonicOnNhd (fun x ↦ k x y) V)
    (μ : TauCeti.HolderSpace α₁ (frontier Ω_src) ℝ) :
    HarmonicOnNhd ((surfaceKernelIntegralOp (α₁ := α₁) (α₂ := α₂) hV hV_bdd hα₂ hW hVW
      hΩ_bdd hfin k hk_cont hk_cd hk1_cont hk2_cont μ).extZero) (interior V) := by
  intro x hx
  have hxV : x ∈ V := hV.interior_eq ▸ hx
  have hev : (surfaceKernelIntegralOp (α₁ := α₁) (α₂ := α₂) hV hV_bdd hα₂ hW hVW hΩ_bdd hfin k
      hk_cont hk_cd hk1_cont hk2_cont μ).extZero =ᶠ[𝓝 x]
      surfaceKernelIntegralFun Ω_src k μ := by
    filter_upwards [hV.mem_nhds hxV] with z hz
    rw [(surfaceKernelIntegralOp _ _ _ _ _ _ _ _ _ _ _ _ μ).extZero_of_mem (subset_closure hz)]
    exact surfaceKernelIntegralOp_apply hV hV_bdd hα₂ hW hVW hΩ_bdd hfin k hk_cont hk_cd hk1_cont
      hk2_cont μ ⟨z, subset_closure hz⟩
  exact (harmonicAt_congr_nhds hev).mpr
    (harmonicOnNhd_surfaceKernelIntegralFun hV hV_bdd hW hVW hΩ_bdd hfin k hk_cont hk_cd
      hk1_cont hk2_cont hk_harm μ x hxV)

/-- Harmonic continuous linear surface integral operator `TauCeti.HolderSpace α₁ (frontier Ω_src)
ℝ →L[ℝ] HarmonicClosureC1Holder α₂ V` when `k(·, y)` is harmonic on `V` for `y ∈ frontier Ω_src`.
-/
def surfaceKernelIntegralHarmonicOp {n : ℕ} {α₁ α₂ : ℝ≥0}
    {V W Ω_src : Set (EuclideanSpace ℝ (Fin n))} (hV : IsOpen V) (hV_bdd : Bornology.IsBounded V)
    (hα₂ : (α₂ : ℝ) ≤ 1) (hW : IsOpen W) (hVW : closure V ⊆ W)
    (hΩ_bdd : Bornology.IsBounded Ω_src)
    (hfin : TauCeti.PDE.euclideanSurfaceMeasure Ω_src (frontier Ω_src) < ⊤)
    (k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (hk_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ k p.1 p.2)
      (W ×ˢ frontier Ω_src))
    (hk_cd : ∀ y ∈ frontier Ω_src, ContDiffOn ℝ 2 (fun x ↦ k x y) W)
    (hk1_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        fderiv ℝ (fun x ↦ k x p.2) p.1)
      (W ×ˢ frontier Ω_src))
    (hk2_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        fderiv ℝ (fun z ↦ fderiv ℝ (fun x ↦ k x p.2) z) p.1)
      (W ×ˢ frontier Ω_src))
    (hk_harm : ∀ y ∈ frontier Ω_src, HarmonicOnNhd (fun x ↦ k x y) V) :
    TauCeti.HolderSpace α₁ (frontier Ω_src) ℝ →L[ℝ] HarmonicClosureC1Holder α₂ V :=
  let T := surfaceKernelIntegralOp (α₁ := α₁) (α₂ := α₂) hV hV_bdd hα₂ hW hVW hΩ_bdd hfin k
    hk_cont hk_cd hk1_cont hk2_cont
  let hharm := harmonicOnNhd_surfaceKernelOp (α₁ := α₁) hV hV_bdd hα₂ hW hVW hΩ_bdd hfin k
    hk_cont hk_cd hk1_cont hk2_cont hk_harm
  LinearMap.mkContinuous
    { toFun := fun μ ↦ HarmonicClosureC1Holder.mkOfHarmonic (T μ) (hharm μ)
      map_add' := fun μ₁ μ₂ ↦ by
        apply HarmonicClosureC1Holder.ext; intro z
        simp [HarmonicClosureC1Holder.add_apply, map_add]
      map_smul' := fun c μ ↦ by
        apply HarmonicClosureC1Holder.ext; intro z
        simp [HarmonicClosureC1Holder.smul_apply, map_smul] }
    ‖T‖ fun μ ↦ by
      change ‖(HarmonicClosureC1Holder.mkOfHarmonic (T μ) (hharm μ)).toClosureC1Holder‖ ≤
        ‖T‖ * ‖μ‖
      rw [HarmonicClosureC1Holder.toClosureC1Holder_mkOfHarmonic]
      exact T.le_opNorm μ

@[simp]
theorem surfaceKernelIntegralHarmonicOp_apply {n : ℕ} {α₁ α₂ : ℝ≥0}
    {V W Ω_src : Set (EuclideanSpace ℝ (Fin n))} (hV : IsOpen V) (hV_bdd : Bornology.IsBounded V)
    (hα₂ : (α₂ : ℝ) ≤ 1) (hW : IsOpen W) (hVW : closure V ⊆ W)
    (hΩ_bdd : Bornology.IsBounded Ω_src)
    (hfin : TauCeti.PDE.euclideanSurfaceMeasure Ω_src (frontier Ω_src) < ⊤)
    (k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (hk_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ k p.1 p.2)
      (W ×ˢ frontier Ω_src))
    (hk_cd : ∀ y ∈ frontier Ω_src, ContDiffOn ℝ 2 (fun x ↦ k x y) W)
    (hk1_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        fderiv ℝ (fun x ↦ k x p.2) p.1)
      (W ×ˢ frontier Ω_src))
    (hk2_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        fderiv ℝ (fun z ↦ fderiv ℝ (fun x ↦ k x p.2) z) p.1)
      (W ×ˢ frontier Ω_src))
    (hk_harm : ∀ y ∈ frontier Ω_src, HarmonicOnNhd (fun x ↦ k x y) V)
    (μ : TauCeti.HolderSpace α₁ (frontier Ω_src) ℝ) (z : closure V) :
    surfaceKernelIntegralHarmonicOp hV hV_bdd hα₂ hW hVW hΩ_bdd hfin k hk_cont hk_cd hk1_cont
        hk2_cont hk_harm μ z =
      surfaceKernelIntegralFun Ω_src k μ z.val := by
  dsimp only [surfaceKernelIntegralHarmonicOp]
  rw [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
    HarmonicClosureC1Holder.mkOfHarmonic_apply, surfaceKernelIntegralOp_apply]

theorem isCompactOperator_surfaceKernelIntegralHarmonicOp {n : ℕ} {α₁ α₂ : ℝ≥0}
    {V W Ω_src : Set (EuclideanSpace ℝ (Fin n))} (hV : IsOpen V) (hV_bdd : Bornology.IsBounded V)
    (hα₂ : (α₂ : ℝ) < 1) (hW : IsOpen W) (hVW : closure V ⊆ W)
    (hΩ_bdd : Bornology.IsBounded Ω_src)
    (hfin : TauCeti.PDE.euclideanSurfaceMeasure Ω_src (frontier Ω_src) < ⊤)
    (k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (hk_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ k p.1 p.2)
      (W ×ˢ frontier Ω_src))
    (hk_cd : ∀ y ∈ frontier Ω_src, ContDiffOn ℝ 2 (fun x ↦ k x y) W)
    (hk1_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        fderiv ℝ (fun x ↦ k x p.2) p.1)
      (W ×ˢ frontier Ω_src))
    (hk2_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        fderiv ℝ (fun z ↦ fderiv ℝ (fun x ↦ k x p.2) z) p.1)
      (W ×ˢ frontier Ω_src))
    (hk_harm : ∀ y ∈ frontier Ω_src, HarmonicOnNhd (fun x ↦ k x y) V) :
    IsCompactOperator (surfaceKernelIntegralHarmonicOp (α₁ := α₁) (α₂ := α₂) hV hV_bdd hα₂.le hW
      hVW hΩ_bdd hfin k hk_cont hk_cd hk1_cont hk2_cont hk_harm) := by
  let T := surfaceKernelIntegralOp (α₁ := α₁) (α₂ := α₂) hV hV_bdd hα₂.le hW hVW hΩ_bdd hfin k
    hk_cont hk_cd hk1_cont hk2_cont
  have hcomp_T : IsCompactOperator T :=
    isCompactOperator_surfaceKernelIntegralOp hV hV_bdd hα₂ hW hVW hΩ_bdd hfin k hk_cont hk_cd
      hk1_cont hk2_cont
  let H := surfaceKernelIntegralHarmonicOp (α₁ := α₁) (α₂ := α₂) hV hV_bdd hα₂.le hW hVW hΩ_bdd
    hfin k hk_cont hk_cd hk1_cont hk2_cont hk_harm
  refine (isCompactOperator_iff_isCompact_closure_image_closedBall
    (H : TauCeti.HolderSpace α₁ (frontier Ω_src) ℝ →ₗ[ℝ] HarmonicClosureC1Holder α₂ V)
    one_pos).mpr ?_
  have hcomp_cl : IsCompact (closure (T '' closedBall 0 1)) :=
    (isCompactOperator_iff_isCompact_closure_image_closedBall
      (T : TauCeti.HolderSpace α₁ (frontier Ω_src) ℝ →ₗ[ℝ] ClosureC1Holder α₂ V ℝ)
      one_pos).mp hcomp_T
  let ι : HarmonicClosureC1Holder α₂ V →L[ℝ] ClosureC1Holder α₂ V ℝ :=
    HarmonicClosureC1Holder.toClosureC1HolderCLM
  have hι_iso : Isometry ι := Isometry.of_dist_eq fun u v ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, HarmonicClosureC1Holder.toClosureC1HolderCLM_apply,
      HarmonicClosureC1Holder.norm_def]
  have himg_sub : (H '' closedBall 0 1) ⊆ ι ⁻¹' closure (T '' closedBall 0 1) := by
    rintro u ⟨μ, hμ, rfl⟩
    refine subset_closure ⟨μ, hμ, ?_⟩
    apply ClosureC1Holder.ext; intro z
    rw [HarmonicClosureC1Holder.toClosureC1HolderCLM_apply,
      HarmonicClosureC1Holder.toClosureC1Holder_apply,
      surfaceKernelIntegralHarmonicOp_apply, surfaceKernelIntegralOp_apply]
  have hcl_sub : closure (H '' closedBall 0 1) ⊆ ι ⁻¹' closure (T '' closedBall 0 1) :=
    closure_minimal himg_sub (isClosed_closure.preimage ι.continuous)
  exact (hι_iso.isClosedEmbedding.isCompact_preimage hcomp_cl).of_isClosed_subset
    isClosed_closure hcl_sub

end SurfaceKernelIntegralOp

end HolderPotential

end
