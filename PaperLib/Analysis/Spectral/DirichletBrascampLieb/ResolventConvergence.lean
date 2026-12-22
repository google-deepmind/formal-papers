/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.DirichletBrascampLieb.ConvexZeroTrace
public import PaperLib.Analysis.Spectral.DirichletBrascampLieb.KilledHeatSemigroup
public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus
public import TauCeti.Analysis.PDE.DirichletProblem
public import TauCeti.Analysis.PDE.Spectrum.Basic

import PaperLib.Analysis.Convex.AdjointRangeRepresenter
import PaperLib.Analysis.SobolevSymmetrization.HeatKernelDirichlet
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Analysis.PDE.HeatKernel.Generator
import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Strong Convergence of the Killed Heat Resolvent to the Shifted Dirichlet Resolvent

Defines the killed heat resolvent `R_τ = (1 + τ⁻¹ (1 - F_Ω(τ)))⁻¹` on `L²(Ω)` for a
measurable set `Ω` in a finite-dimensional real inner product space `E`, defines the shifted
Dirichlet resolvent `R₀ = (-Δ + 1)⁻¹` on `L²(Ω)` for a bounded open set
`Ω ⊆ EuclideanSpace ℝ ι`, and proves strong resolvent convergence `R_τ f → R₀ f` as
`τ → 0⁺` for every bounded convex nonempty open set `Ω` and `f ∈ L²(Ω)` under standard Lean
axioms.

## Main declarations

* `Spectral.killedHeatResolvent`, `Spectral.killedHeatResolvent_of_pos`,
  `Spectral.killedHeatResolvent_nonpos`: the killed heat resolvent `R_τ` via the continuous
  functional calculus of `killedHeatOp hΩ τ`.
* `Spectral.isSelfAdjoint_killedHeatResolvent`, `Spectral.killedHeatResolvent_nonneg`,
  `Spectral.killedHeatResolvent_le_one`, `Spectral.norm_killedHeatResolvent_le_one`,
  `Spectral.killedHeatResolvent_eq_identity`, `Spectral.heatRayleighForm_extendByZeroL2`,
  `Spectral.heatRayleighForm_extendByZeroL2_killedHeatResolvent_le`: self-adjointness,
  Loewner bounds `0 ≤ R_τ ≤ 1`, resolvent identity, and uniform Rayleigh energy bound.
* `Spectral.memLp_energyIntegrand_id_zero_one`, `Spectral.energyFormH1_id_zero_one_eq`,
  `Spectral.isCoercive_energyFormH1L0_id_zero_one`, `Spectral.shiftedDirichletResolvent`,
  `Spectral.isWeakSolutionDirichlet_shiftedDirichletResolvent`: the shifted Dirichlet
  resolvent `(-Δ + 1)⁻¹` on `L²(Ω)` and its operator properties.
* `Spectral.tendsto_killedHeatResolvent`: strong convergence `R_τ f → R₀ f` as `τ → 0⁺` on
  bounded convex nonempty open domains.

## References

* Trí Minh Lê, Khai-Hoan Nguyen-Dang, *Impossibility of a nontrivial Brunn--Minkowski inequality
  for higher Dirichlet eigenvalue*, arXiv:2607.04418 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace Spectral

open Bornology Filter InnerProductSpace Laplacian _root_.MeasureTheory Metric Set TauCeti
  TauCeti.PDE TauCeti.Semigroups TopologicalSpace Topology
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal

/-! ### Killed Heat Resolvent -/

section KilledHeatResolvent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Set E} (hΩ : MeasurableSet Ω)

private lemma spectrum_killedHeatOp_subset (τ : ℝ) :
    spectrum ℝ (killedHeatOp hΩ τ) ⊆ Set.Icc (0 : ℝ) 1 := by
  intro s hs
  refine ⟨spectrum_nonneg_of_nonneg (killedHeatOp_nonneg hΩ τ) hs, ?_⟩
  exact (CFC.le_one_iff (killedHeatOp hΩ τ) (isSelfAdjoint_killedHeatOp hΩ τ)).1
    (killedHeatOp_le_one hΩ τ) s hs

private lemma resolventDenom_ge_one {τ s : ℝ} (hτ : 0 < τ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    1 ≤ 1 + τ⁻¹ * (1 - s) := by
  have h1 : 0 ≤ τ⁻¹ := inv_nonneg.2 hτ.le
  have h2 : 0 ≤ 1 - s := sub_nonneg.2 hs.2
  linarith [mul_nonneg h1 h2]

private lemma continuousOn_resolventSymbol {τ : ℝ} (hτ : 0 < τ) :
    ContinuousOn (fun s : ℝ ↦ (1 + τ⁻¹ * (1 - s))⁻¹) (spectrum ℝ (killedHeatOp hΩ τ)) := by
  refine ContinuousOn.inv₀
    (continuousOn_const.add (continuousOn_const.mul (continuousOn_const.sub continuousOn_id)))
    fun s hs ↦ ?_
  have hge := resolventDenom_ge_one hτ (spectrum_killedHeatOp_subset hΩ τ hs)
  linarith

/-- The killed heat resolvent `R_τ = (1 + τ⁻¹ (1 - F_Ω(τ)))⁻¹` on `L²(Ω)` for `τ > 0`,
extended by `1` for `τ ≤ 0`. -/
def killedHeatResolvent (τ : ℝ) :
    Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Lp ℝ 2 (volume.restrict Ω) :=
  if 0 < τ then cfc (fun s : ℝ ↦ (1 + τ⁻¹ * (1 - s))⁻¹) (killedHeatOp hΩ τ) else 1

/-- Formula for `killedHeatResolvent` at positive times `τ > 0`. -/
theorem killedHeatResolvent_of_pos {τ : ℝ} (hτ : 0 < τ) :
    killedHeatResolvent hΩ τ =
      cfc (fun s : ℝ ↦ (1 + τ⁻¹ * (1 - s))⁻¹) (killedHeatOp hΩ τ) := by
  simp [killedHeatResolvent, hτ]

/-- For `τ ≤ 0`, `killedHeatResolvent` reduces to the identity operator `1`. -/
theorem killedHeatResolvent_nonpos {τ : ℝ} (hτ : τ ≤ 0) :
    killedHeatResolvent hΩ τ = 1 := by
  simp [killedHeatResolvent, hτ]

/-- The killed heat resolvent `R_τ` is self-adjoint on `L²(Ω)`. -/
theorem isSelfAdjoint_killedHeatResolvent (τ : ℝ) :
    IsSelfAdjoint (killedHeatResolvent hΩ τ) := by
  by_cases hτ : 0 < τ
  · rw [killedHeatResolvent_of_pos hΩ hτ]
    exact cfc_predicate _ _
  · rw [killedHeatResolvent_nonpos hΩ (not_lt.1 hτ)]
    exact IsSelfAdjoint.one _

/-- The killed heat resolvent satisfies `0 ≤ R_τ` in the Loewner order. -/
theorem killedHeatResolvent_nonneg (τ : ℝ) :
    0 ≤ killedHeatResolvent hΩ τ := by
  by_cases hτ : 0 < τ
  · rw [killedHeatResolvent_of_pos hΩ hτ]
    refine cfc_nonneg fun s hs ↦ ?_
    have hge := resolventDenom_ge_one hτ (spectrum_killedHeatOp_subset hΩ τ hs)
    positivity
  · rw [killedHeatResolvent_nonpos hΩ (not_lt.1 hτ)]
    exact zero_le_one

/-- The killed heat resolvent satisfies `R_τ ≤ 1` in the Loewner order. -/
theorem killedHeatResolvent_le_one (τ : ℝ) :
    killedHeatResolvent hΩ τ ≤ 1 := by
  by_cases hτ : 0 < τ
  · have hSA : IsSelfAdjoint (killedHeatOp hΩ τ) := isSelfAdjoint_killedHeatOp hΩ τ
    rw [killedHeatResolvent_of_pos hΩ hτ, ← cfc_const_one (R := ℝ) (killedHeatOp hΩ τ)]
    exact cfc_mono
      (fun s hs ↦ inv_le_one_of_one_le₀
        (resolventDenom_ge_one hτ (spectrum_killedHeatOp_subset hΩ τ hs)))
      (continuousOn_resolventSymbol hΩ hτ) continuousOn_const
  · rw [killedHeatResolvent_nonpos hΩ (not_lt.1 hτ)]

/-- The killed heat resolvent is a contraction: `‖R_τ‖ ≤ 1`. -/
theorem norm_killedHeatResolvent_le_one (τ : ℝ) :
    ‖killedHeatResolvent hΩ τ‖ ≤ 1 := by
  by_cases hτ : 0 < τ
  · rw [killedHeatResolvent_of_pos hΩ hτ]
    refine norm_cfc_le zero_le_one fun s hs ↦ ?_
    have hge := resolventDenom_ge_one hτ (spectrum_killedHeatOp_subset hΩ τ hs)
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ hge
  · rw [killedHeatResolvent_nonpos hΩ (not_lt.1 hτ)]
    exact ContinuousLinearMap.norm_id_le

/-- Resolvent identity: for `τ > 0` and `u = killedHeatResolvent hΩ τ f`,
`u + τ⁻¹ • (u - killedHeatOp hΩ τ u) = f`. -/
theorem killedHeatResolvent_eq_identity {τ : ℝ} (hτ : 0 < τ)
    (f : Lp ℝ 2 (volume.restrict Ω)) :
    killedHeatResolvent hΩ τ f +
      τ⁻¹ • (killedHeatResolvent hΩ τ f -
        killedHeatOp hΩ τ (killedHeatResolvent hΩ τ f)) = f := by
  let F := killedHeatOp hΩ τ
  have hSA : IsSelfAdjoint F := isSelfAdjoint_killedHeatOp hΩ τ
  let p : ℝ → ℝ := fun s ↦ 1 + τ⁻¹ * (1 - s)
  let g : ℝ → ℝ := fun s ↦ (1 + τ⁻¹ * (1 - s))⁻¹
  have hp_cont : ContinuousOn p (spectrum ℝ F) :=
    continuousOn_const.add (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
  have hmul : cfc p F * cfc g F = 1 := by
    rw [← cfc_mul p g F hp_cont (continuousOn_resolventSymbol hΩ hτ),
      ← cfc_const_one (R := ℝ) F]
    refine cfc_congr fun s hs ↦ ?_
    have hge := resolventDenom_ge_one hτ (spectrum_killedHeatOp_subset hΩ τ hs)
    exact mul_inv_cancel₀ (by linarith)
  have hp_op : cfc p F = 1 + τ⁻¹ • (1 - F) := by
    have hsub : cfc (fun s : ℝ ↦ 1 - s) F = 1 - F := by
      rw [cfc_sub (fun _ : ℝ ↦ (1 : ℝ)) (fun s : ℝ ↦ s) F continuousOn_const continuousOn_id,
        cfc_const_one (R := ℝ) F, cfc_id' (R := ℝ) F]
    have hmul_c : cfc (fun s : ℝ ↦ τ⁻¹ * (1 - s)) F = τ⁻¹ • (1 - F) := by
      rw [cfc_const_mul τ⁻¹ (fun s : ℝ ↦ 1 - s) F (continuousOn_const.sub continuousOn_id), hsub]
    rw [show p = (fun s : ℝ ↦ (1 : ℝ) + τ⁻¹ * (1 - s)) from rfl,
      cfc_add (a := F) (fun _ : ℝ ↦ (1 : ℝ)) (fun s : ℝ ↦ τ⁻¹ * (1 - s)) continuousOn_const
        (continuousOn_const.mul (continuousOn_const.sub continuousOn_id)),
      cfc_const_one (R := ℝ) F, hmul_c]
  have happly : (1 + τ⁻¹ • (1 - F)) (killedHeatResolvent hΩ τ f) = f := by
    rw [← hp_op, killedHeatResolvent_of_pos hΩ hτ]
    change (cfc p F * cfc g F) f = f
    rw [hmul, one_apply_eq_self]
  simpa [F] using happly

/-- The Rayleigh quotient `heatRayleighForm τ` evaluated on the zero-extension of
`u ∈ L²(Ω)` equals `τ⁻¹ * (‖u‖² - ⟪u, killedHeatOp hΩ τ u⟫)`. -/
theorem heatRayleighForm_extendByZeroL2 (τ : ℝ) (u : Lp ℝ 2 (volume.restrict Ω)) :
    heatRayleighForm τ (extendByZeroL2 hΩ u) =
      τ⁻¹ * (‖u‖ ^ 2 - ⟪u, killedHeatOp hΩ τ u⟫_ℝ) := by
  rw [heatRayleighForm_def, norm_extendByZeroL2, killedHeatOp_def,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    inner_extendByZeroL2_eq_inner_restrictL2]

/-- Uniform Dirichlet-form bound: for `τ > 0`,
`heatRayleighForm τ (extendByZeroL2 hΩ (killedHeatResolvent hΩ τ f)) ≤ ‖f‖ ^ 2`. -/
theorem heatRayleighForm_extendByZeroL2_killedHeatResolvent_le {τ : ℝ} (hτ : 0 < τ)
    (f : Lp ℝ 2 (volume.restrict Ω)) :
    heatRayleighForm τ (extendByZeroL2 hΩ (killedHeatResolvent hΩ τ f)) ≤ ‖f‖ ^ 2 := by
  let u := killedHeatResolvent hΩ τ f
  have hid := congrArg (fun x ↦ ⟪u, x⟫_ℝ) (killedHeatResolvent_eq_identity hΩ hτ f)
  simp only [inner_add_right, inner_smul_right, inner_sub_right] at hid
  change ⟪u, u⟫_ℝ + τ⁻¹ * (⟪u, u⟫_ℝ - ⟪u, killedHeatOp hΩ τ u⟫_ℝ) = ⟪u, f⟫_ℝ at hid
  rw [real_inner_self_eq_norm_sq, ← heatRayleighForm_extendByZeroL2 hΩ τ u] at hid
  have hu_norm : ‖u‖ ≤ ‖f‖ :=
    (ContinuousLinearMap.le_opNorm _ f).trans
      (mul_le_of_le_one_left (norm_nonneg f) (norm_killedHeatResolvent_le_one hΩ τ))
  have huf : ⟪u, f⟫_ℝ ≤ ‖f‖ ^ 2 := (real_inner_le_norm u f).trans <| by
    simpa [sq] using mul_le_mul_of_nonneg_right hu_norm (norm_nonneg f)
  linarith [sq_nonneg ‖u‖]

end KilledHeatResolvent

/-! ### Shifted Dirichlet Resolvent -/

section ShiftedDirichletResolvent

variable {ι : Type*} [Fintype ι]

/-- Energy-form identity for `-Δ + 1`:
`energyFormH1 (fun _ ↦ 1) 0 (fun _ ↦ 1) u v = ⟪∇u, ∇v⟫ + ⟪u, v⟫`. -/
theorem energyFormH1_id_zero_one_eq [DecidableEq ι] {Ω : Opens (EuclideanSpace ℝ ι)}
    (u v : W1p volume Ω 2) :
    energyFormH1 (fun _ ↦ (1 : Matrix ι ι ℝ)) 0 (fun _ ↦ (1 : ℝ)) u v =
      ⟪W1p.gradient u, W1p.gradient v⟫_ℝ + ⟪W1p.value u, W1p.value v⟫_ℝ := by
  have hcoeff0 : MemLp (fun _ : EuclideanSpace ℝ ι ↦
      energyIntegrand (1 : Matrix ι ι ℝ) 0 (0 : ℝ)) ⊤ (volume.restrict (Ω : Set _)) :=
    memLp_top_const (E := (ℝ × EuclideanSpace ℝ ι) →L[ℝ] (ℝ × EuclideanSpace ℝ ι) →L[ℝ] ℝ)
      (energyIntegrand (1 : Matrix ι ι ℝ) 0 (0 : ℝ))
  have hmass := energyFormH1_mass_sub_const hcoeff0 (-1 : ℝ) u v
  have hfun : (fun _ : EuclideanSpace ℝ ι ↦ (0 : ℝ) - (-1 : ℝ)) = fun _ ↦ (1 : ℝ) := by
    ext
    norm_num
  rw [hfun] at hmass
  change energyFormH1 (fun _ ↦ (1 : Matrix ι ι ℝ)) 0 (fun _ ↦ (1 : ℝ)) u v =
      energyFormH1 (fun _ ↦ (1 : Matrix ι ι ℝ)) 0 0 u v -
        (-1 : ℝ) * ⟪W1p.value u, W1p.value v⟫_ℝ at hmass
  rw [energyFormH1_one_zero_zero_eq_inner] at hmass
  linarith

/-- Module-scoped classical decidable equality on coordinate indices so `shiftedDirichletResolvent`
and `memLp_energyIntegrand_id_zero_one` do not force an extra `[DecidableEq ι]` binder. -/
noncomputable local instance instResolventConvergenceDecidableEq :
    DecidableEq ι := Classical.decEq ι

/-- Boundedness (`L^∞`) of the constant coefficient tuple `(1, 0, 1)` for `-Δ + 1` on `Ω`. -/
theorem memLp_energyIntegrand_id_zero_one (Ω : Opens (EuclideanSpace ℝ ι)) :
    MemLp (fun _ : EuclideanSpace ℝ ι ↦ energyIntegrand (1 : Matrix ι ι ℝ) 0 (1 : ℝ)) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ ι))) :=
  memLp_top_const (E := (ℝ × EuclideanSpace ℝ ι) →L[ℝ] (ℝ × EuclideanSpace ℝ ι) →L[ℝ] ℝ)
    (energyIntegrand (1 : Matrix ι ι ℝ) 0 (1 : ℝ))

section Coercivity

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace
attribute [local instance] instSeminormedAddCommGroupW1p instNormedSpaceW1p

/-- The bilinear energy form `a(u, v) = ∫_Ω ∇u · ∇v + u v` of `-Δ + 1` is coercive on
`W^{1,2}_0(Ω)` with coercivity constant `1`. -/
theorem isCoercive_energyFormH1L0_id_zero_one (Ω : Opens (EuclideanSpace ℝ ι)) :
    IsCoercive (energyFormH1L0 (memLp_energyIntegrand_id_zero_one Ω)) := by
  refine isCoercive_energyFormH1L0 (memLp_energyIntegrand_id_zero_one Ω) one_pos fun w ↦ ?_
  rw [show (fun _ : EuclideanSpace ℝ ι ↦ (0 : EuclideanSpace ℝ ι)) = 0 from rfl,
    energyFormH1_id_zero_one_eq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    one_mul, add_comm]
  change ‖(w : W1p volume Ω 2)‖ ^ 2 ≤ _
  exact (W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (w : W1p volume Ω 2)).le

end Coercivity

/-- The shifted Dirichlet resolvent `R₀ = (-Δ + 1)⁻¹ : L²(Ω) → L²(Ω)` sending `f` to the value
of the weak solution `u ∈ W^{1,2}_0(Ω)` of `(-Δ + 1) u = f`. -/
def shiftedDirichletResolvent (Ω : Opens (EuclideanSpace ℝ ι)) :
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ ι))) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ ι))) :=
  dirichletSolutionOperator (memLp_energyIntegrand_id_zero_one Ω)
    (isCoercive_energyFormH1L0_id_zero_one Ω)

/-- Defining formula for `shiftedDirichletResolvent`. -/
theorem shiftedDirichletResolvent_def (Ω : Opens (EuclideanSpace ℝ ι)) :
    shiftedDirichletResolvent Ω =
      dirichletSolutionOperator (memLp_energyIntegrand_id_zero_one Ω)
        (isCoercive_energyFormH1L0_id_zero_one Ω) := by
  rfl

/-- `shiftedDirichletResolvent Ω f` is the value component of the Lax–Milgram weak solution
for `(-Δ + 1) u = f` in `W^{1,2}_0(Ω)`. -/
theorem shiftedDirichletResolvent_apply (Ω : Opens (EuclideanSpace ℝ ι))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ ι)))) :
    shiftedDirichletResolvent Ω f =
      W1p.value (weakSolutionDirichlet (memLp_energyIntegrand_id_zero_one Ω)
        (isCoercive_energyFormH1L0_id_zero_one Ω) f : W1p volume Ω 2) :=
  dirichletSolutionOperator_apply _ _ f

/-- The shifted Dirichlet resolvent is self-adjoint on `L²(Ω)`. -/
theorem isSelfAdjoint_shiftedDirichletResolvent (Ω : Opens (EuclideanSpace ℝ ι)) :
    IsSelfAdjoint (shiftedDirichletResolvent Ω) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric, shiftedDirichletResolvent_def]
  refine isSymmetric_dirichletSolutionOperator _ _ fun u v ↦ ?_
  rw [show (fun _ : EuclideanSpace ℝ ι ↦ (0 : EuclideanSpace ℝ ι)) = 0 from rfl,
    energyFormH1_id_zero_one_eq, energyFormH1_id_zero_one_eq,
    real_inner_comm (W1p.gradient (u : W1p volume Ω 2)),
    real_inner_comm (W1p.value (u : W1p volume Ω 2))]

/-- The shifted Dirichlet resolvent satisfies `0 ≤ R₀` in the Loewner order. -/
theorem shiftedDirichletResolvent_nonneg (Ω : Opens (EuclideanSpace ℝ ι)) :
    0 ≤ shiftedDirichletResolvent Ω := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff']
  refine ⟨isSelfAdjoint_shiftedDirichletResolvent Ω, fun f ↦ ?_⟩
  rw [shiftedDirichletResolvent_def, real_inner_comm]
  exact inner_dirichletSolutionOperator_self_nonneg _ _ f

/-- The shifted Dirichlet resolvent is a contraction: `‖R₀‖ ≤ 1`. -/
theorem norm_shiftedDirichletResolvent_le_one (Ω : Opens (EuclideanSpace ℝ ι)) :
    ‖shiftedDirichletResolvent Ω‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
  rw [one_mul]
  let u₀ := weakSolutionDirichlet (memLp_energyIntegrand_id_zero_one Ω)
    (isCoercive_energyFormH1L0_id_zero_one Ω) f
  have hsol := (isWeakSolutionDirichlet_weakSolutionDirichlet
    (memLp_energyIntegrand_id_zero_one Ω)
    (isCoercive_energyFormH1L0_id_zero_one Ω) f).energyFormH1_eq_dirichletForcing u₀
  have hsol' := (energyFormH1_id_zero_one_eq (u₀ : W1p volume Ω 2)
    (u₀ : W1p volume Ω 2)).symm.trans hsol
  rw [dirichletForcing_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    ← shiftedDirichletResolvent_apply Ω f] at hsol'
  have h1 : ‖shiftedDirichletResolvent Ω f‖ ^ 2 ≤ ⟪f, shiftedDirichletResolvent Ω f⟫_ℝ := by
    rw [← hsol']
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hle : ‖shiftedDirichletResolvent Ω f‖ ^ 2 ≤ ‖f‖ * ‖shiftedDirichletResolvent Ω f‖ :=
    h1.trans (real_inner_le_norm f _)
  rcases eq_or_lt_of_le (norm_nonneg (shiftedDirichletResolvent Ω f)) with h0 | hpos
  · rw [← h0]; exact norm_nonneg f
  · nlinarith

/-- The shifted Dirichlet resolvent satisfies `R₀ ≤ 1` in the Loewner order. -/
theorem shiftedDirichletResolvent_le_one (Ω : Opens (EuclideanSpace ℝ ι)) :
    shiftedDirichletResolvent Ω ≤ 1 := by
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_iff']
  refine ⟨(IsSelfAdjoint.one _).sub (isSelfAdjoint_shiftedDirichletResolvent Ω), fun f ↦ ?_⟩
  simp only [sub_apply, one_apply_eq_self, inner_sub_left, real_inner_self_eq_norm_sq, sub_nonneg]
  have hnorm : ‖shiftedDirichletResolvent Ω f‖ ≤ ‖f‖ :=
    (ContinuousLinearMap.le_opNorm _ f).trans
      (mul_le_of_le_one_left (norm_nonneg f) (norm_shiftedDirichletResolvent_le_one Ω))
  exact (real_inner_le_norm _ f).trans <| by
    simpa [sq] using mul_le_mul_of_nonneg_right hnorm (norm_nonneg f)

end ShiftedDirichletResolvent

section ShiftedDirichletResolventAPI

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Weak PDE characterization of `shiftedDirichletResolvent`: for any `[DecidableEq ι]`,
`u₀ = weakSolutionDirichlet ... f` solves `IsWeakSolutionDirichlet (fun _ ↦ 1) 0 (fun _ ↦ 1) f u₀`
and `W1p.value u₀ = shiftedDirichletResolvent Ω f`. -/
theorem isWeakSolutionDirichlet_shiftedDirichletResolvent
    (Ω : Opens (EuclideanSpace ℝ ι))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ ι)))) :
    IsWeakSolutionDirichlet (fun _ ↦ (1 : Matrix ι ι ℝ)) 0 (fun _ ↦ (1 : ℝ)) f
      (weakSolutionDirichlet (memLp_energyIntegrand_id_zero_one Ω)
        (isCoercive_energyFormH1L0_id_zero_one Ω) f) := by
  have hsol := isWeakSolutionDirichlet_weakSolutionDirichlet
    (memLp_energyIntegrand_id_zero_one Ω) (isCoercive_energyFormH1L0_id_zero_one Ω) f
  convert hsol using 1
  funext _
  exact Matrix.ext fun i j ↦ by simp [Matrix.one_apply]

end ShiftedDirichletResolventAPI

/-! ### Strong Convergence of the Killed Heat Resolvent -/

section ResolventConvergence

variable {ι : Type*} [Fintype ι]

attribute [local instance] instResolventConvergenceDecidableEq
attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace
attribute [local instance] instSeminormedAddCommGroupW1p instNormedSpaceW1p

private lemma tendsto_inner_of_weak_of_tendsto {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {α : Type*} {l : Filter α} {a : α → H} {a₀ : H}
    {b : α → H} {b₀ : H} {M : ℝ} (hbound : ∀ᶠ t in l, ‖a t‖ ≤ M)
    (hweak : Tendsto (fun t ↦ toWeakSpace ℝ H (a t)) l (𝓝 (toWeakSpace ℝ H a₀)))
    (hstrong : Tendsto b l (𝓝 b₀)) :
    Tendsto (fun t ↦ ⟪a t, b t⟫_ℝ) l (𝓝 ⟪a₀, b₀⟫_ℝ) := by
  have h1 : Tendsto (fun t ↦ ⟪a t, b t - b₀⟫_ℝ) l (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
    have hnorm0 : Tendsto (fun t ↦ M * ‖b t - b₀‖) l (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (tendsto_zero_iff_norm_tendsto_zero.1 (by
        simpa [sub_self] using hstrong.sub_const b₀))
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hnorm0
    filter_upwards [hbound] with t ht
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm (a t) (b t - b₀)).trans
      (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
  have h2 : Tendsto (fun t ↦ ⟪a t, b₀⟫_ℝ) l (𝓝 ⟪a₀, b₀⟫_ℝ) := by
    have hinner := (tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hweak) (innerSL ℝ b₀)
    simpa [innerSL_apply_apply, real_inner_comm] using hinner
  have hsum : Tendsto (fun t ↦ ⟪a t, b t - b₀⟫_ℝ + ⟪a t, b₀⟫_ℝ) l (𝓝 (0 + ⟪a₀, b₀⟫_ℝ)) :=
    h1.add h2
  simpa [inner_sub_right, sub_add_cancel] using hsum

private def testFunTop {Ω : Opens (EuclideanSpace ℝ ι)} (φ : 𝓓(Ω, ℝ)) :
    𝓓((⊤ : Opens (EuclideanSpace ℝ ι)), ℝ) :=
  TestFunction.monoCLM ℝ φ

private def testFunLp {Ω : Opens (EuclideanSpace ℝ ι)} (φ : 𝓓(Ω, ℝ)) :
    Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ ι)) :=
  ((testFunTop φ).continuous.memLp_of_hasCompactSupport (p := 2)
    (testFunTop φ).hasCompactSupport).toLp _

private def testFunLaplacianLp {Ω : Opens (EuclideanSpace ℝ ι)} (φ : 𝓓(Ω, ℝ)) :
    Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ ι)) :=
  (((testFunTop φ).contDiff.of_le (by simp)).continuous_laplacian.memLp_of_hasCompactSupport
    (p := 2) (testFunTop φ).hasCompactSupport.laplacian).toLp _

private lemma extendByZeroL2_value_ofTestFunctionₗ {Ω : Opens (EuclideanSpace ℝ ι)}
    (φ : 𝓓(Ω, ℝ)) :
    extendByZeroL2 Ω.isOpen.measurableSet
        (W1p.value (W1p.ofTestFunctionₗ volume Ω 2 φ)) =
      testFunLp φ := by
  refine Lp.ext ?_
  have htop : ((testFunTop φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ ι)), ℝ)) :
      EuclideanSpace ℝ ι → ℝ) = (φ : EuclideanSpace ℝ ι → ℝ) := by
    simp [testFunTop, TestFunction.monoCLM_apply]
  have hval : (extendByZeroL2 Ω.isOpen.measurableSet
      (W1p.value (W1p.ofTestFunctionₗ volume Ω 2 φ)) : EuclideanSpace ℝ ι → ℝ) =ᵐ[volume]
      (φ : EuclideanSpace ℝ ι → ℝ) := by
    have h1 : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ ι)),
        (extendByZeroL2 Ω.isOpen.measurableSet
          (W1p.value (W1p.ofTestFunctionₗ volume Ω 2 φ)) : EuclideanSpace ℝ ι → ℝ) x = φ x := by
      have hcoe := (coeFn_extendByZeroL2 Ω.isOpen.measurableSet
        (W1p.value (W1p.ofTestFunctionₗ volume Ω 2 φ))).filter_mono
          (ae_restrict_le (s := (Ω : Set (EuclideanSpace ℝ ι))))
      filter_upwards [hcoe, ae_restrict_mem Ω.isOpen.measurableSet,
        W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ] with x hx1 hxΩ hxval
      rw [hx1, Set.indicator_of_mem hxΩ, hxval]
    have h2 : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ ι))ᶜ,
        (extendByZeroL2 Ω.isOpen.measurableSet
          (W1p.value (W1p.ofTestFunctionₗ volume Ω 2 φ)) : EuclideanSpace ℝ ι → ℝ) x = φ x := by
      have hcoe := (coeFn_extendByZeroL2 Ω.isOpen.measurableSet
        (W1p.value (W1p.ofTestFunctionₗ volume Ω 2 φ))).filter_mono
          (ae_restrict_le (s := (Ω : Set (EuclideanSpace ℝ ι))ᶜ))
      filter_upwards [hcoe, ae_restrict_mem Ω.isOpen.measurableSet.compl] with x hx1 hxnot
      have hφ0 : φ x = 0 := by
        by_contra hne
        exact hxnot (φ.tsupport_subset (subset_closure (Function.mem_support.2 hne)))
      rw [hx1, Set.indicator_of_notMem hxnot, hφ0]
    have hboth : ∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ ι)) +
        volume.restrict (Ω : Set (EuclideanSpace ℝ ι))ᶜ),
        (extendByZeroL2 Ω.isOpen.measurableSet
          (W1p.value (W1p.ofTestFunctionₗ volume Ω 2 φ)) : EuclideanSpace ℝ ι → ℝ) x = φ x :=
      ae_add_measure_iff.2 ⟨h1, h2⟩
    rwa [Measure.restrict_add_restrict_compl Ω.isOpen.measurableSet] at hboth
  refine hval.trans ?_
  rw [← htop]
  exact ((testFunTop φ).continuous.memLp_of_hasCompactSupport (p := 2)
    (testFunTop φ).hasCompactSupport).coeFn_toLp.symm

private lemma tendsto_inv_smul_killedHeatOp_sub_ofTestFunction
    {Ω : Opens (EuclideanSpace ℝ ι)} (φ : 𝓓(Ω, ℝ)) :
    Tendsto (fun τ : ℝ ↦
        τ⁻¹ • (killedHeatOp Ω.isOpen.measurableSet τ
          (W1p.value (W1p.ofTestFunctionₗ volume Ω 2 φ)) -
            W1p.value (W1p.ofTestFunctionₗ volume Ω 2 φ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (restrictL2 (Ω : Set (EuclideanSpace ℝ ι)) (testFunLaplacianLp φ))) := by
  have htop : (testFunLp φ : EuclideanSpace ℝ ι → ℝ) =ᵐ[volume] (testFunTop φ : _ → ℝ) :=
    MemLp.coeFn_toLp _
  have hΔ : (testFunLaplacianLp φ : EuclideanSpace ℝ ι → ℝ) =ᵐ[volume]
      Δ (testFunTop φ : _ → ℝ) :=
    MemLp.coeFn_toLp _
  have hgen := TauCeti.tendsto_heatSemigroup_sub (E := EuclideanSpace ℝ ι) (F := ℝ) (p := 2)
    (by norm_num) ((testFunTop φ).contDiff.of_le (by simp))
    (testFunTop φ).hasCompactSupport htop hΔ
  have hrest := ((restrictL2 (Ω : Set (EuclideanSpace ℝ ι))).continuous.tendsto _).comp hgen
  refine hrest.congr fun τ ↦ ?_
  dsimp only [Function.comp_apply]
  rw [map_smul, map_sub, one_div]
  congr 2
  · rw [killedHeatOp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      extendByZeroL2_value_ofTestFunctionₗ]
  · rw [← extendByZeroL2_value_ofTestFunctionₗ φ,
      restrictL2_extendByZeroL2 Ω.isOpen.measurableSet]

private lemma inner_value_restrictL2_laplacian_eq_neg_inner_gradient
    {Ω : Opens (EuclideanSpace ℝ ι)} (u : W1p0 volume Ω 2) (φ : 𝓓(Ω, ℝ)) :
    ⟪W1p.value (u : W1p volume Ω 2),
        restrictL2 (Ω : Set (EuclideanSpace ℝ ι)) (testFunLaplacianLp φ)⟫_ℝ =
      -⟪W1p.gradient (u : W1p volume Ω 2),
        W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 φ)⟫_ℝ := by
  have hw := W1p0.hasWeakFDerivOn_indicator (le_top : Ω ≤ ⊤) u
  have hibp := HasWeakFDerivOn.integral_laplacian_smul_eq_neg_integral_inner hw (testFunTop φ)
  have htop : ((testFunTop φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ ι)), ℝ)) :
      EuclideanSpace ℝ ι → ℝ) = (φ : EuclideanSpace ℝ ι → ℝ) := by
    simp [testFunTop, TestFunction.monoCLM_apply]
  have hΔ : (testFunLaplacianLp φ : EuclideanSpace ℝ ι → ℝ) =ᵐ[volume]
      Δ (testFunTop φ : _ → ℝ) :=
    MemLp.coeFn_toLp _
  have hlhs : ⟪W1p.value (u : W1p volume Ω 2),
      restrictL2 (Ω : Set (EuclideanSpace ℝ ι)) (testFunLaplacianLp φ)⟫_ℝ =
      ∫ x, Δ (testFunTop φ : _ → ℝ) x •
        (Ω : Set _).indicator (W1p.value (u : W1p volume Ω 2) : _ → ℝ) x := by
    rw [← inner_extendByZeroL2_eq_inner_restrictL2 Ω.isOpen.measurableSet, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_extendByZeroL2 Ω.isOpen.measurableSet (W1p.value (u : W1p volume Ω 2)),
      hΔ] with x h1 h2
    rw [h1, h2, RCLike.inner_apply, conj_trivial, smul_eq_mul]
  have hrhs : ∫ x, ⟪∇ (testFunTop φ : _ → ℝ) x,
      (Ω : Set _).indicator (W1p.gradient (u : W1p volume Ω 2) : _ → _) x⟫_ℝ =
      ⟪W1p.gradient (u : W1p volume Ω 2),
        W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 φ)⟫_ℝ := by
    have hgrad_ind : (fun x ↦ ⟪∇ (testFunTop φ : _ → ℝ) x,
        (Ω : Set _).indicator (W1p.gradient (u : W1p volume Ω 2) : _ → _) x⟫_ℝ) =
        (Ω : Set _).indicator (fun x ↦ ⟪∇ (φ : _ → ℝ) x,
          W1p.gradient (u : W1p volume Ω 2) x⟫_ℝ) := by
      ext x
      by_cases hx : x ∈ (Ω : Set _)
      · simp [hx, htop]
      · simp [hx]
    rw [hgrad_ind, integral_indicator Ω.isOpen.measurableSet, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2 φ]
      with x hφg
    simp only [W1p.gradient_ofTestFunctionₗ, hφg, real_inner_comm]
  rw [hlhs, hibp, hrhs]

private lemma norm_sub_sq_le_inner_of_resolvent_eq {Ω : Opens (EuclideanSpace ℝ ι)}
    {τ : ℝ} (hτ : 0 < τ) {u v f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ ι)))}
    (hid : u + τ⁻¹ • (u - killedHeatOp Ω.isOpen.measurableSet τ u) = f) :
    ‖u - v‖ ^ 2 ≤
      ⟪u - v, f - v + τ⁻¹ • (killedHeatOp Ω.isOpen.measurableSet τ v - v)⟫_ℝ := by
  let hΩ : MeasurableSet (Ω : Set (EuclideanSpace ℝ ι)) := Ω.isOpen.measurableSet
  have hsplit : (u - v) + τ⁻¹ • ((u - v) - killedHeatOp hΩ τ (u - v)) =
      f - v + τ⁻¹ • (killedHeatOp hΩ τ v - v) := by
    rw [map_sub, ← hid]
    simp only [sub_eq_add_neg]
    module
  have hinner := congrArg (fun x ↦ ⟪u - v, x⟫_ℝ) hsplit
  rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq] at hinner
  have hnonneg : 0 ≤ ⟪u - v, (u - v) - killedHeatOp hΩ τ (u - v)⟫_ℝ := by
    have hle := ((ContinuousLinearMap.isPositive_iff' _).1
      (ContinuousLinearMap.le_def.1 (killedHeatOp_le_one hΩ τ))).2 (u - v)
    simpa [sub_apply, one_apply_eq_self, real_inner_comm] using hle
  have hpos_term : 0 ≤ τ⁻¹ * ⟪u - v, (u - v) - killedHeatOp hΩ τ (u - v)⟫_ℝ :=
    mul_nonneg (inv_nonneg.2 hτ.le) hnonneg
  linarith

private lemma isWeakSolutionDirichlet_of_weak_limit_killedHeatResolvent
    {Ω : Opens (EuclideanSpace ℝ ι)} (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ ι))))
    {τ : ℕ → ℝ} (hτ_pos : ∀ k, 0 < τ k) (hτ_lim : Tendsto τ atTop (𝓝 0))
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) {u : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ ι)))}
    (hweak : Tendsto (fun k ↦ toWeakSpace ℝ _
        (killedHeatResolvent Ω.isOpen.measurableSet (τ (ψ k)) f))
      atTop (𝓝 (toWeakSpace ℝ _ u)))
    (u₀ : W1p0 volume Ω 2) (hu₀_val : W1p.value (u₀ : W1p volume Ω 2) = u) :
    IsWeakSolutionDirichlet (fun _ ↦ (1 : Matrix ι ι ℝ)) 0 (fun _ ↦ (1 : ℝ)) f u₀ := by
  let hΩ : MeasurableSet (Ω : Set (EuclideanSpace ℝ ι)) := Ω.isOpen.measurableSet
  let useq : ℕ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ ι))) :=
    fun k ↦ killedHeatResolvent hΩ (τ k) f
  have hcoeff : MemLp (fun _ : EuclideanSpace ℝ ι ↦
      energyIntegrand (1 : Matrix ι ι ℝ) 0 (1 : ℝ)) ⊤ (volume.restrict (Ω : Set _)) :=
    memLp_energyIntegrand_id_zero_one Ω
  refine (isWeakSolutionDirichlet_iff_forall_testFunction hcoeff f u₀).2 fun φ ↦ ?_
  let v := W1p.value (W1p.ofTestFunctionₗ volume Ω 2 φ)
  have heq (k : ℕ) : ⟪useq (ψ k), v⟫_ℝ -
      ⟪useq (ψ k), (τ (ψ k))⁻¹ • (killedHeatOp hΩ (τ (ψ k)) v - v)⟫_ℝ = ⟪f, v⟫_ℝ := by
    have hid := congrArg (fun x ↦ ⟪x, v⟫_ℝ) (killedHeatResolvent_eq_identity hΩ (hτ_pos (ψ k)) f)
    have hsym : ⟪killedHeatOp hΩ (τ (ψ k)) (useq (ψ k)), v⟫_ℝ =
        ⟪useq (ψ k), killedHeatOp hΩ (τ (ψ k)) v⟫_ℝ :=
      (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1
        (isSelfAdjoint_killedHeatOp hΩ (τ (ψ k)))) (useq (ψ k)) v
    change ⟪useq (ψ k) + (τ (ψ k))⁻¹ • (useq (ψ k) - killedHeatOp hΩ (τ (ψ k)) (useq (ψ k))),
      v⟫_ℝ = ⟪f, v⟫_ℝ at hid
    rw [inner_add_left, inner_smul_left, inner_sub_left, starRingEnd_apply, star_trivial,
      hsym, ← inner_sub_right] at hid
    rw [← hid, inner_smul_right, ← neg_sub (killedHeatOp hΩ (τ (ψ k)) v) v, inner_neg_right]
    ring
  have hlim1 : Tendsto (fun k ↦ ⟪useq (ψ k), v⟫_ℝ) atTop (𝓝 ⟪u, v⟫_ℝ) := by
    have hi := (tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hweak) (innerSL ℝ v)
    rw [real_inner_comm]
    refine hi.congr fun k ↦ ?_
    rw [innerSL_apply_apply, real_inner_comm]
  have hlim2 : Tendsto
      (fun k ↦ ⟪useq (ψ k), (τ (ψ k))⁻¹ • (killedHeatOp hΩ (τ (ψ k)) v - v)⟫_ℝ)
      atTop (𝓝 ⟪u, restrictL2 (Ω : Set _) (testFunLaplacianLp φ)⟫_ℝ) := by
    have hstrong := (tendsto_inv_smul_killedHeatOp_sub_ofTestFunction φ).comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hτ_lim.comp hψ.tendsto_atTop) (Eventually.of_forall fun k ↦ hτ_pos (ψ k)))
    refine tendsto_inner_of_weak_of_tendsto (M := ‖f‖) (Eventually.of_forall fun k ↦ ?_)
      hweak hstrong
    exact (ContinuousLinearMap.le_opNorm _ f).trans
      (mul_le_of_le_one_left (norm_nonneg f) (norm_killedHeatResolvent_le_one hΩ (τ (ψ k))))
  have hlim_eq : ⟪u, v⟫_ℝ - ⟪u, restrictL2 (Ω : Set _) (testFunLaplacianLp φ)⟫_ℝ = ⟪f, v⟫_ℝ :=
    tendsto_nhds_unique (hlim1.sub hlim2) (by simp_rw [heq]; exact tendsto_const_nhds)
  have hibp := inner_value_restrictL2_laplacian_eq_neg_inner_gradient u₀ φ
  rw [hu₀_val] at hibp
  rw [hibp, sub_neg_eq_add] at hlim_eq
  have hform : energyFormH1 (fun _ ↦ (1 : Matrix ι ι ℝ)) 0 (fun _ ↦ (1 : ℝ))
      (u₀ : W1p volume Ω 2) (W1p.ofTestFunctionₗ volume Ω 2 φ) =
      ⟪u, v⟫_ℝ + ⟪W1p.gradient (u₀ : W1p volume Ω 2),
        W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 φ)⟫_ℝ := by
    rw [energyFormH1_id_zero_one_eq, hu₀_val, add_comm]
  have hfv : ⟪f, v⟫_ℝ = ∫ x in Ω, f x * φ x := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]
  change energyFormH1 (fun _ ↦ (1 : Matrix ι ι ℝ)) 0 (fun _ ↦ (1 : ℝ))
    (u₀ : W1p volume Ω 2) (W1p.ofTestFunctionₗ volume Ω 2 φ) = _
  rw [hform, hlim_eq, hfv]

private lemma tendsto_subseq_weak_killedHeatResolvent
    {Ω : Opens (EuclideanSpace ℝ ι)} (hConv : Convex ℝ (Ω : Set (EuclideanSpace ℝ ι)))
    (hNe : (Ω : Set (EuclideanSpace ℝ ι)).Nonempty)
    (hBdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ ι)))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ ι))))
    {τ : ℕ → ℝ} (hτ_pos : ∀ k, 0 < τ k) (hτ_lim : Tendsto τ atTop (𝓝 0)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Tendsto (fun k ↦ toWeakSpace ℝ _
        (killedHeatResolvent Ω.isOpen.measurableSet (τ (ψ k)) f))
        atTop (𝓝 (toWeakSpace ℝ _ (shiftedDirichletResolvent Ω f))) := by
  let hΩ : MeasurableSet (Ω : Set (EuclideanSpace ℝ ι)) := Ω.isOpen.measurableSet
  let useq : ℕ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ ι))) :=
    fun k ↦ killedHeatResolvent hΩ (τ k) f
  have hmem : ∀ k, toWeakSpace ℝ _ (useq k) ∈
      toWeakSpace ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ ι)))) ''
        Metric.closedBall (0 : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ ι)))) ‖f‖ := by
    intro k
    refine ⟨useq k, ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (ContinuousLinearMap.le_opNorm _ f).trans
      (mul_le_of_le_one_left (norm_nonneg f) (norm_killedHeatResolvent_le_one hΩ (τ k)))
  have hseqcomp := isSeqCompact_toWeakSpace_of_isCompact
    (InnerProductSpace.isCompact_toWeakSpace_closedBall (𝕜 := ℝ)
      (0 : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ ι)))) ‖f‖)
  obtain ⟨_, ⟨u, _, rfl⟩, ψ, hψ, hweak⟩ := hseqcomp hmem
  have hray_u : ∀ s : ℝ, 0 < s → heatRayleighForm s (extendByZeroL2 hΩ u) ≤ ‖f‖ ^ 2 := by
    intro s hs
    let P_s := (heatSemigroup (E := EuclideanSpace ℝ ι) (F := ℝ) (p := 2)
      (by norm_num)).realOperator s
    have h1P : 0 ≤ 1 - P_s := sub_nonneg.2 (heatSemigroup_realOperator_le_one s)
    let S_s := cfc Real.sqrt (1 - P_s)
    let T_s := S_s ∘L extendByZeroL2 hΩ
    have hS_sa : IsSelfAdjoint S_s := cfc_predicate _ _
    have hS_sq : S_s * S_s = 1 - P_s := by
      have hsp : ∀ r ∈ spectrum ℝ (1 - P_s), 0 ≤ r := spectrum_nonneg_of_nonneg h1P
      have h1P_sa : IsSelfAdjoint (1 - P_s) := h1P.isSelfAdjoint
      rw [← cfc_mul Real.sqrt Real.sqrt (1 - P_s) Real.continuous_sqrt.continuousOn
          Real.continuous_sqrt.continuousOn]
      exact (cfc_congr fun r hr ↦ Real.mul_self_sqrt (hsp r hr)).trans (cfc_id' (R := ℝ) (1 - P_s))
    have hT_sq (z : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ ι)))) :
        ‖T_s z‖ ^ 2 = s * heatRayleighForm s (extendByZeroL2 hΩ z) := by
      rw [← real_inner_self_eq_norm_sq]
      have hsym := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hS_sa)
        (extendByZeroL2 hΩ z) (S_s (extendByZeroL2 hΩ z))
      change ⟪S_s (extendByZeroL2 hΩ z), S_s (extendByZeroL2 hΩ z)⟫_ℝ =
        ⟪extendByZeroL2 hΩ z, (S_s * S_s) (extendByZeroL2 hΩ z)⟫_ℝ at hsym
      change ⟪S_s (extendByZeroL2 hΩ z), S_s (extendByZeroL2 hΩ z)⟫_ℝ = _
      rw [hsym, hS_sq, sub_apply, one_apply_eq_self, inner_sub_right,
        real_inner_self_eq_norm_sq, heatRayleighForm_def, ← mul_assoc,
        mul_inv_cancel₀ hs.ne', one_mul]
    have hT_weak : Tendsto (fun k ↦ ⟪T_s u, T_s (useq (ψ k))⟫_ℝ) atTop (𝓝 ⟪T_s u, T_s u⟫_ℝ) := by
      have hev :=
        (tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hweak) ((innerSL ℝ (T_s u)).comp T_s)
      simpa using hev
    have hT_bnd : ∀ᶠ k in atTop, ‖T_s (useq (ψ k))‖ ^ 2 ≤ s * ‖f‖ ^ 2 := by
      have hlt : ∀ᶠ k in atTop, τ (ψ k) < s :=
        (hτ_lim.comp hψ.tendsto_atTop).eventually (gt_mem_nhds hs)
      filter_upwards [hlt] with k hk
      rw [hT_sq]
      refine mul_le_mul_of_nonneg_left ?_ hs.le
      refine (heatRayleighForm_antitoneOn (extendByZeroL2 hΩ (useq (ψ k)))
        (hτ_pos (ψ k)) hs hk.le).trans ?_
      exact heatRayleighForm_extendByZeroL2_killedHeatResolvent_le hΩ (hτ_pos (ψ k)) f
    have h2 : ∀ᶠ k in atTop, 2 * ⟪T_s u, T_s (useq (ψ k))⟫_ℝ - ‖T_s u‖ ^ 2 ≤ s * ‖f‖ ^ 2 := by
      filter_upwards [hT_bnd] with k hk
      have hsq : 0 ≤ ‖T_s u - T_s (useq (ψ k))‖ ^ 2 := sq_nonneg _
      rw [norm_sub_sq_real] at hsq
      linarith
    have hlim : 2 * ⟪T_s u, T_s u⟫_ℝ - ‖T_s u‖ ^ 2 ≤ s * ‖f‖ ^ 2 :=
      le_of_tendsto ((tendsto_const_nhds.mul hT_weak).sub_const _) h2
    rw [real_inner_self_eq_norm_sq, hT_sq] at hlim
    nlinarith
  have hker : ∀ s ∈ Set.Ioo (0 : ℝ) 1, (1 / s) *
      ((∫ x : EuclideanSpace ℝ ι, (extendByZeroL2 hΩ u : _ → ℝ) x ^ 2) -
        ∫ x, ∫ y, heatKernel s (x - y) * (extendByZeroL2 hΩ u) x * (extendByZeroL2 hΩ u) y) ≤
      ‖f‖ ^ 2 := by
    intro s hs
    rw [← heatRayleighForm_eq_integral hs.1]
    exact hray_u s hs.1
  obtain ⟨g, hg_mem, hg_deriv, _⟩ := TauCeti.exists_hasWeakFDerivOn_of_heatKernel_dirichlet_le
    (Lp.memLp (extendByZeroL2 hΩ u)) (sq_nonneg ‖f‖) zero_lt_one hker
  have hmem_ext : MemLp (extendByZeroL2 hΩ u : _ → ℝ) 2
      (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ ι)) : Set (EuclideanSpace ℝ ι))) := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.memLp (extendByZeroL2 hΩ u)
  have hmem_g : MemLp (fun x ↦ innerSL ℝ (g x)) 2
      (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ ι)) : Set (EuclideanSpace ℝ ι))) := by
    have hnorm : MemLp (fun x ↦ (innerSL (E := EuclideanSpace ℝ ι) ℝ) (g x)) 2 volume :=
      ((innerSL (E := EuclideanSpace ℝ ι) ℝ).comp_memLp' hg_mem)
    simpa only [Opens.coe_top, Measure.restrict_univ] using hnorm
  obtain ⟨u_full, hu_val, _⟩ :=
    W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hmem_ext hmem_g hg_deriv
  have hu_val_vol : (W1p.value u_full : _ → ℝ) =ᵐ[volume] (extendByZeroL2 hΩ u : _ → ℝ) := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using hu_val
  have hZero : ∀ᵐ x ∂volume, x ∉ (Ω : Set _) → W1p.value u_full x = 0 := by
    filter_upwards [hu_val_vol, coeFn_extendByZeroL2 hΩ u] with x hx1 hx2 hxnot
    rw [hx1, hx2, Set.indicator_of_notMem hxnot]
  let u₀ : W1p0 volume Ω 2 :=
    ⟨W1p.restrictL le_top u_full, mem_w1p0Submodule_of_convex_zero_outside hConv hNe hBdd hZero⟩
  have hu₀_val : W1p.value (u₀ : W1p volume Ω 2) = u := by
    refine Lp.ext ?_
    refine (W1p.value_restrictL_ae le_top u_full).trans ?_
    refine (hu_val_vol.filter_mono (ae_restrict_le (s := (Ω : Set (EuclideanSpace ℝ ι))))).trans ?_
    exact ((coeFn_extendByZeroL2 hΩ u).filter_mono
      (ae_restrict_le (s := (Ω : Set (EuclideanSpace ℝ ι))))).trans
      (indicator_ae_eq_restrict hΩ.nullMeasurableSet)
  have hweak_sol :
      IsWeakSolutionDirichlet (fun _ ↦ (1 : Matrix ι ι ℝ)) 0 (fun _ ↦ (1 : ℝ)) f u₀ :=
    isWeakSolutionDirichlet_of_weak_limit_killedHeatResolvent f hτ_pos hτ_lim hψ hweak u₀ hu₀_val
  have hu₀_eq : u₀ = weakSolutionDirichlet (memLp_energyIntegrand_id_zero_one Ω)
      (isCoercive_energyFormH1L0_id_zero_one Ω) f :=
    eq_weakSolutionDirichlet _ _ hweak_sol
  have hu_eq : u = shiftedDirichletResolvent Ω f := by
    rw [← hu₀_val, hu₀_eq, ← shiftedDirichletResolvent_apply]
  rw [← hu_eq]
  exact ⟨ψ, hψ, hweak⟩

private lemma tendsto_weak_killedHeatResolvent
    {Ω : Opens (EuclideanSpace ℝ ι)} (hConv : Convex ℝ (Ω : Set (EuclideanSpace ℝ ι)))
    (hNe : (Ω : Set (EuclideanSpace ℝ ι)).Nonempty)
    (hBdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ ι)))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ ι)))) :
    Tendsto (fun τ ↦ toWeakSpace ℝ _ (killedHeatResolvent Ω.isOpen.measurableSet τ f))
      (𝓝[>] (0 : ℝ)) (𝓝 (toWeakSpace ℝ _ (shiftedDirichletResolvent Ω f))) := by
  rw [tendsto_toWeakSpace_iff_forall_eval_tendsto]
  intro ℓ
  by_contra hnot
  rw [Metric.tendsto_nhdsWithin_nhds] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hstep⟩ := hnot
  have hex : ∀ k : ℕ, ∃ τ : ℝ, 0 < τ ∧ τ < 1 / (k + 1 : ℝ) ∧
      ε ≤ dist (ℓ (killedHeatResolvent Ω.isOpen.measurableSet τ f))
        (ℓ (shiftedDirichletResolvent Ω f)) := by
    intro k
    obtain ⟨τ, hτ0, hτd, hdist⟩ := hstep (1 / (k + 1 : ℝ)) (by positivity)
    exact ⟨τ, hτ0, by simpa [Real.dist_eq, abs_of_pos hτ0] using hτd, hdist⟩
  choose τ hτ_pos hτ_lt hdist using hex
  have hτ_lim : Tendsto τ atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun k ↦ (hτ_pos k).le) (fun k ↦ (hτ_lt k).le)
  obtain ⟨ψ, hψ, hweak⟩ :=
    tendsto_subseq_weak_killedHeatResolvent hConv hNe hBdd f hτ_pos hτ_lim
  have hlim := (tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hweak) ℓ
  have hev := hlim.eventually (Metric.ball_mem_nhds _ hε)
  obtain ⟨k, hk⟩ := hev.exists
  exact (hdist (ψ k)).not_gt hk

private lemma inner_sub_inner_eq_norm_sub_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (a b : H) :
    ⟪a, a - b⟫_ℝ - ⟪a - b, b⟫_ℝ = ‖a - b‖ ^ 2 := by
  rw [inner_sub_right, inner_sub_left, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    norm_sub_sq_real]
  ring

private lemma inner_strong_limit_algebra
    {G V : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {gu gw : G} {vu vw f rest R₀ : V} {n2 : ℝ}
    (h1 : ⟪R₀ - vw, f⟫_ℝ = ⟪gu, gu - gw⟫_ℝ + ⟪vu, vu - vw⟫_ℝ)
    (h2 : ⟪R₀ - vw, vw⟫_ℝ = ⟪vu - vw, vw⟫_ℝ)
    (h3 : ⟪R₀ - vw, rest⟫_ℝ = -⟪gu - gw, gw⟫_ℝ)
    (hnorm : n2 = ‖vu - vw‖ ^ 2 + ‖gu - gw‖ ^ 2) :
    ⟪R₀ - vw, f - vw + rest⟫_ℝ = n2 := by
  rw [inner_add_right, inner_sub_right, h1, h2, h3, hnorm,
    ← inner_sub_inner_eq_norm_sub_sq gu gw, ← inner_sub_inner_eq_norm_sub_sq vu vw]
  ring

private lemma inner_strong_limit_identity_aux {Ω : Opens (EuclideanSpace ℝ ι)}
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ ι))))
    (φ : 𝓓(Ω, ℝ))
    (u₀ w : W1p0 volume Ω 2)
    (hw_eq : w = ⟨W1p.ofTestFunctionₗ volume Ω 2 φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩)
    (hu₀_eq : u₀ = weakSolutionDirichlet (memLp_energyIntegrand_id_zero_one Ω)
      (isCoercive_energyFormH1L0_id_zero_one Ω) f) :
    ⟪shiftedDirichletResolvent Ω f - W1p.value (w : W1p volume Ω 2),
        f - W1p.value (w : W1p volume Ω 2) +
          restrictL2 (Ω : Set (EuclideanSpace ℝ ι)) (testFunLaplacianLp φ)⟫_ℝ =
      ‖(u₀ : W1p volume Ω 2) - (w : W1p volume Ω 2)‖ ^ 2 := by
  let R₀ := shiftedDirichletResolvent Ω f
  let vu := W1p.value (u₀ : W1p volume Ω 2)
  let vw := W1p.value (w : W1p volume Ω 2)
  let gu := W1p.gradient (u₀ : W1p volume Ω 2)
  let gw := W1p.gradient (w : W1p volume Ω 2)
  have hR₀_val : R₀ = vu := by
    dsimp only [R₀, vu]
    rw [hu₀_eq]
    exact shiftedDirichletResolvent_apply Ω f
  let d : W1p0 volume Ω 2 := u₀ - w
  have hgrad_sub' : W1p.gradient ((u₀ : W1p volume Ω 2) - (w : W1p volume Ω 2)) = gu - gw :=
    map_sub W1p.gradient (u₀ : W1p volume Ω 2) (w : W1p volume Ω 2)
  have hval_sub' : W1p.value ((u₀ : W1p volume Ω 2) - (w : W1p volume Ω 2)) = vu - vw :=
    map_sub W1p.value (u₀ : W1p volume Ω 2) (w : W1p volume Ω 2)
  have hgrad_sub : W1p.gradient (d : W1p volume Ω 2) = gu - gw :=
    (congrArg W1p.gradient (Submodule.coe_sub _ u₀ w)).trans hgrad_sub'
  have hval_sub : W1p.value (d : W1p volume Ω 2) = vu - vw :=
    (congrArg W1p.value (Submodule.coe_sub _ u₀ w)).trans hval_sub'
  have hdiff_val : R₀ - vw = W1p.value (d : W1p volume Ω 2) :=
    (congrArg (· - vw) hR₀_val).trans hval_sub.symm
  have hweak_pair : ⟪R₀ - vw, f⟫_ℝ = ⟪gu, gu - gw⟫_ℝ + ⟪vu, vu - vw⟫_ℝ := by
    have hsol := (isWeakSolutionDirichlet_weakSolutionDirichlet
      (memLp_energyIntegrand_id_zero_one Ω)
      (isCoercive_energyFormH1L0_id_zero_one Ω) f).energyFormH1_eq_dirichletForcing d
    rw [← hu₀_eq] at hsol
    have hsol' := (energyFormH1_id_zero_one_eq (u₀ : W1p volume Ω 2)
      (d : W1p volume Ω 2)).symm.trans (hsol.trans (dirichletForcing_apply f d))
    have hsol'' := hsol'.symm.trans
      (congrArg₂ (· + ·) (congrArg (⟪gu, ·⟫_ℝ) hgrad_sub) (congrArg (⟪vu, ·⟫_ℝ) hval_sub))
    exact (real_inner_comm f (R₀ - vw)).trans
      ((congrArg (⟪f, ·⟫_ℝ) hdiff_val).trans hsol'')
  have hibp0 := inner_value_restrictL2_laplacian_eq_neg_inner_gradient d φ
  have hw_coe : W1p.ofTestFunctionₗ volume Ω 2 φ = (w : W1p volume Ω 2) :=
    (congrArg Subtype.val hw_eq).symm
  have hibp : ⟪R₀ - vw, restrictL2 (Ω : Set (EuclideanSpace ℝ ι)) (testFunLaplacianLp φ)⟫_ℝ =
      -⟪gu - gw, gw⟫_ℝ :=
    (((congrArg (fun y ↦ ⟪y, restrictL2 (Ω : Set (EuclideanSpace ℝ ι))
        (testFunLaplacianLp φ)⟫_ℝ) hdiff_val).trans hibp0).trans
      (congrArg (fun x ↦ -⟪W1p.gradient (d : W1p volume Ω 2), W1p.gradient x⟫_ℝ) hw_coe)).trans
      (congrArg (fun x ↦ -⟪x, gw⟫_ℝ) hgrad_sub)
  have h2 : ⟪R₀ - vw, vw⟫_ℝ = ⟪vu - vw, vw⟫_ℝ :=
    congrArg (⟪·, vw⟫_ℝ) (hdiff_val.trans hval_sub)
  have hnorm : ‖(u₀ : W1p volume Ω 2) - (w : W1p volume Ω 2)‖ ^ 2 = ‖vu - vw‖ ^ 2 + ‖gu - gw‖ ^ 2 :=
    (W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq
      ((u₀ : W1p volume Ω 2) - (w : W1p volume Ω 2))).trans
      (congrArg₂ (· + ·) (congrArg (· ^ 2) (congrArg norm hval_sub'))
        (congrArg (· ^ 2) (congrArg norm hgrad_sub')))
  exact inner_strong_limit_algebra hweak_pair h2 hibp hnorm

private lemma inner_strong_limit_identity {Ω : Opens (EuclideanSpace ℝ ι)}
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ ι))))
    (φ : 𝓓(Ω, ℝ)) :
    let u₀ := weakSolutionDirichlet (memLp_energyIntegrand_id_zero_one Ω)
      (isCoercive_energyFormH1L0_id_zero_one Ω) f
    let w : W1p0 volume Ω 2 :=
      ⟨W1p.ofTestFunctionₗ volume Ω 2 φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
    ⟪shiftedDirichletResolvent Ω f - W1p.value (w : W1p volume Ω 2),
        f - W1p.value (w : W1p volume Ω 2) +
          restrictL2 (Ω : Set (EuclideanSpace ℝ ι)) (testFunLaplacianLp φ)⟫_ℝ =
      ‖(u₀ : W1p volume Ω 2) - (w : W1p volume Ω 2)‖ ^ 2 :=
  inner_strong_limit_identity_aux f φ _ _ rfl rfl

/-- **Strong resolvent convergence**: for every bounded convex nonempty open set
`Ω ⊆ EuclideanSpace ℝ ι`, every `f ∈ L²(Ω)`, the killed heat resolvent converges strongly in
`L²(Ω)` to the shifted Dirichlet resolvent: `killedHeatResolvent Ω.isOpen.measurableSet τ f →
shiftedDirichletResolvent Ω f` as `τ → 0⁺`. -/
theorem tendsto_killedHeatResolvent
    {Ω : Opens (EuclideanSpace ℝ ι)} (hConv : Convex ℝ (Ω : Set (EuclideanSpace ℝ ι)))
    (hNe : (Ω : Set (EuclideanSpace ℝ ι)).Nonempty)
    (hBdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ ι)))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ ι)))) :
    Tendsto (fun τ ↦ killedHeatResolvent Ω.isOpen.measurableSet τ f)
      (𝓝[>] (0 : ℝ)) (𝓝 (shiftedDirichletResolvent Ω f)) := by
  let hΩ : MeasurableSet (Ω : Set (EuclideanSpace ℝ ι)) := Ω.isOpen.measurableSet
  let R₀ := shiftedDirichletResolvent Ω f
  let u₀ := weakSolutionDirichlet (memLp_energyIntegrand_id_zero_one Ω)
    (isCoercive_energyFormH1L0_id_zero_one Ω) f
  have hR₀_val : R₀ = W1p.value (u₀ : W1p volume Ω 2) := shiftedDirichletResolvent_apply Ω f
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hmem_clo : (u₀ : W1p volume Ω 2) ∈
      closure (Set.range (W1p.ofTestFunctionₗ volume Ω 2)) := by
    rw [← TauCeti.coe_w1p0Submodule]
    exact u₀.property
  obtain ⟨w0, ⟨φ, rfl⟩, hw0⟩ := Metric.mem_closure_iff.1 hmem_clo (ε / 3) (by positivity)
  let w : W1p0 volume Ω 2 :=
    ⟨W1p.ofTestFunctionₗ volume Ω 2 φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
  let v : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ ι))) :=
    W1p.value (w : W1p volume Ω 2)
  have hw_norm : ‖(u₀ : W1p volume Ω 2) - (w : W1p volume Ω 2)‖ < ε / 3 := by
    simpa [dist_eq_norm] using hw0
  have hR₀v_norm : ‖R₀ - v‖ < ε / 3 := by
    have hval : R₀ - v = W1p.value ((u₀ : W1p volume Ω 2) - (w : W1p volume Ω 2)) := by
      dsimp only [v]
      rw [hR₀_val, ← map_sub]
    rw [hval]
    exact (W1p.norm_value_le _).trans_lt hw_norm
  have hweak_diff : Tendsto (fun τ ↦ toWeakSpace ℝ _ (killedHeatResolvent hΩ τ f - v))
      (𝓝[>] (0 : ℝ)) (𝓝 (toWeakSpace ℝ _ (R₀ - v))) := by
    rw [tendsto_toWeakSpace_iff_forall_eval_tendsto]
    intro ℓ
    have h1 := (tendsto_toWeakSpace_iff_forall_eval_tendsto.1
      (tendsto_weak_killedHeatResolvent hConv hNe hBdd f)) ℓ
    simpa [map_sub] using h1.sub_const (ℓ v)
  have hstrong_rhs : Tendsto (fun τ ↦ f - v + τ⁻¹ • (killedHeatOp hΩ τ v - v))
      (𝓝[>] (0 : ℝ)) (𝓝 (f - v + restrictL2 (Ω : Set _) (testFunLaplacianLp φ))) :=
    tendsto_const_nhds.add (tendsto_inv_smul_killedHeatOp_sub_ofTestFunction φ)
  have hbound_diff : ∀ τ : ℝ, ‖killedHeatResolvent hΩ τ f - v‖ ≤ ‖f‖ + ‖v‖ := fun τ ↦
    (norm_sub_le _ _).trans (add_le_add
      ((ContinuousLinearMap.le_opNorm _ f).trans
        (mul_le_of_le_one_left (norm_nonneg f) (norm_killedHeatResolvent_le_one hΩ τ))) le_rfl)
  have hlim_rhs := tendsto_inner_of_weak_of_tendsto (M := ‖f‖ + ‖v‖)
    (Eventually.of_forall hbound_diff) hweak_diff hstrong_rhs
  have hlt_sq : ⟪R₀ - v, f - v + restrictL2 (Ω : Set _) (testFunLaplacianLp φ)⟫_ℝ <
      (ε / 3) ^ 2 := by
    rw [inner_strong_limit_identity f φ]
    exact pow_lt_pow_left₀ hw_norm (norm_nonneg _) (by norm_num)
  have hev_lt : ∀ᶠ τ in 𝓝[>] (0 : ℝ),
      ⟪killedHeatResolvent hΩ τ f - v, f - v + τ⁻¹ • (killedHeatOp hΩ τ v - v)⟫_ℝ <
        (ε / 3) ^ 2 :=
    hlim_rhs.eventually (gt_mem_nhds hlt_sq)
  filter_upwards [self_mem_nhdsWithin, hev_lt] with τ (hτ : 0 < τ) hτ_lt
  have hineq := norm_sub_sq_le_inner_of_resolvent_eq hτ (v := v)
    (killedHeatResolvent_eq_identity hΩ hτ f)
  have hsq_lt : ‖killedHeatResolvent hΩ τ f - v‖ ^ 2 < (ε / 3) ^ 2 :=
    hineq.trans_lt hτ_lt
  have hnorm_lt : ‖killedHeatResolvent hΩ τ f - v‖ < ε / 3 := by
    nlinarith [norm_nonneg (killedHeatResolvent hΩ τ f - v)]
  rw [dist_eq_norm]
  exact calc ‖killedHeatResolvent hΩ τ f - R₀‖
      = ‖(killedHeatResolvent hΩ τ f - v) - (R₀ - v)‖ := by rw [sub_sub_sub_cancel_right]
    _ ≤ ‖killedHeatResolvent hΩ τ f - v‖ + ‖R₀ - v‖ := norm_sub_le _ _
    _ < ε / 3 + ε / 3 := add_lt_add hnorm_lt hR₀v_norm
    _ < ε := by linarith

end ResolventConvergence

end Spectral

end
