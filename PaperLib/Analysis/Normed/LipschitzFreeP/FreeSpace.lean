module

public import PaperLib.Analysis.Normed.LipschitzFreeP.MolecularSpace
public import PaperLib.Analysis.Normed.LipschitzFreeP.FiniteSubspaceEmbedding
public import PaperLib.Topology.MetricSpace.BassoRetraction
public import Mathlib.Topology.MetricSpace.Completion

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Lipschitz-Free `p`-Spaces (`0 < p ≤ 1`): Completion, Universal Property, and Subspaces

This module constructs the Lipschitz-free `p`-space `PaperLib.NormedSpace.LipschitzFreeP p d o`
over a pointed distance carrier `(M, d, o)` and exponent `p : ℝ` (`0 < p ≤ 1`) as the completion
of `PaperLib.NormedSpace.MolecularSpace p d o` with respect to its snowflaked pseudometric
`‖μ - ν‖ ^ p` (falling back to the discrete distance off `PaperLib.Metric.IsPMetric p d`).

## Main definitions

* `PaperLib.NormedSpace.MolecularSpace.snowflakedMetricSpace`
* `PaperLib.NormedSpace.LipschitzFreeP`, `PaperLib.NormedSpace.LipschitzFreeP.ofMolecular`,
  `PaperLib.NormedSpace.LipschitzFreeP.delta`, `PaperLib.NormedSpace.LipschitzFreeP.atom`,
  `PaperLib.NormedSpace.LipschitzFreeP.moleculeSet`,
  `PaperLib.NormedSpace.LipschitzFreeP.ofMolecularLinearEquiv`,
  `PaperLib.NormedSpace.LipschitzFreeP.basisOfNe`, `PaperLib.NormedSpace.LipschitzFreeP.lift`,
  `PaperLib.NormedSpace.LipschitzFreeP.canonicalLinearization`,
  `PaperLib.NormedSpace.LipschitzFreeP.changeRoot`,
  `PaperLib.NormedSpace.LipschitzFreeP.inclusionLinearization`

## Main results

* `PaperLib.NormedSpace.MolecularSpace.snowflaked_isUniformAddGroup`,
  `PaperLib.NormedSpace.MolecularSpace.snowflaked_uniformContinuousConstSMul`
* `PaperLib.NormedSpace.LipschitzFreeP.norm_ofMolecular`,
  `PaperLib.NormedSpace.LipschitzFreeP.ofMolecular_injective`,
  `PaperLib.NormedSpace.LipschitzFreeP.isPBanachSpace`,
  `PaperLib.NormedSpace.LipschitzFreeP.dense_range_ofMolecular`,
  `PaperLib.NormedSpace.LipschitzFreeP.norm_delta_sub`,
  `PaperLib.NormedSpace.LipschitzFreeP.minDistLipschitzConst_delta`,
  `PaperLib.NormedSpace.LipschitzFreeP.pConvexHull_moleculeSet_eq_closedUnitBall`,
  `PaperLib.NormedSpace.LipschitzFreeP.norm_eq_sInf_basis_moleculeSet`,
  `PaperLib.NormedSpace.LipschitzFreeP.norm_ofMolecular_eq_sSup_lift`,
  `PaperLib.NormedSpace.LipschitzFreeP.norm_sum_delta_eq_sInf_finset`,
  `PaperLib.NormedSpace.LipschitzFreeP.norm_sum_delta_eq_sInf_finite_set`
* `PaperLib.NormedSpace.LipschitzFreeP.lift_delta`,
  `PaperLib.NormedSpace.LipschitzFreeP.norm_lift_le_minDistLipschitzConst`,
  `PaperLib.NormedSpace.LipschitzFreeP.lift_unique`,
  `PaperLib.NormedSpace.LipschitzFreeP.opNorm_canonicalLinearization_eq_minDistLipschitzConst`,
  `PaperLib.NormedSpace.LipschitzFreeP.canonicalLinearization_comp`,
  `PaperLib.NormedSpace.LipschitzFreeP.norm_changeRoot`,
  `PaperLib.NormedSpace.LipschitzFreeP.changeRoot_comp_canonicalLinearization`,
  `PaperLib.NormedSpace.LipschitzFreeP.bound_inclusionLinearization_iff`,
  `PaperLib.NormedSpace.LipschitzFreeP.exists_projection_and_bound_of_lipschitz_extension_delta`,
  `PaperLib.NormedSpace.LipschitzFreeP.bound_of_isSetRetraction`

## References

* F. Albiac, J. L. Ansorena, M. Cúth, and M. Doucha, *Lipschitz free p-spaces for 0 < p < 1*,
  Israel J. Math. **240** (2020), no. 1, 65–98, DOI `10.1007/s11856-020-2061-5`.
* F. Albiac, J. L. Ansorena, M. Cúth, and M. Doucha, *Embeddability of `ℓ_p` and bases in
  Lipschitz free p-spaces for `0 < p ≤ 1`*, J. Funct. Anal. **278** (2020), no. 4, 108354,
  DOI `10.1016/j.jfa.2019.108354`.
* N. J. Kalton, N. T. Peck, and J. W. Roberts, *An F-space Sampler*, Cambridge Univ. Press, 1984,
  DOI `10.1017/cbo9780511662447`.
* Marek Cúth, Tomáš Raunig, *Canonical embedding of Lipschitz-free $p$-spaces*, arXiv:2311.02920
  (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset Function Set
open scoped Topology

universe u v w

namespace PaperLib.NormedSpace

open _root_.NormedSpace _root_.MeasureTheory.QuasiMetric PaperLib.MeasureTheory.QuasiMetric

/-! ### 1. Snowflaked Metric Structure on Molecular Spaces and Completion Carrier -/

section SnowflakedMolecular

variable {p : ℝ} {M : Type u} {d : M → M → ℝ} {o : M}

private lemma mol_isPMetric_dist (hd : Metric.IsPMetric p d) :
    Metric.IsPMetric p (fun μ ν : MolecularSpace p d o ↦ ‖μ - ν‖) := by
  have hd0 : ∀ x : M, x ≠ o → d x o ≠ 0 := fun x hx ↦ (hd.pos_of_ne hx).ne'
  have hsub := MolecularSpace.isPSubadditiveNorm (o := o) hd.pos hd.le_one hd0
  refine Metric.isPMetric_iff.mpr
    ⟨hd.pos, hd.le_one, fun μ ν ↦ MolecularSpace.norm_nonneg (μ - ν),
      fun μ ν ↦ (MolecularSpace.norm_eq_zero_iff hd).trans sub_eq_zero,
      fun μ ν ↦ by rw [← neg_sub ν μ, MolecularSpace.norm_neg hd.pos hd0],
      fun μ ν η ↦ ?_⟩
  rw [show μ - η = (μ - ν) + (ν - η) by abel]
  exact hsub.norm_add_rpow_le (μ - ν) (ν - η)

@[instance_reducible]
private noncomputable def discreteMolMetricSpace (p : ℝ) {M : Type u} (d : M → M → ℝ) (o : M) :
    MetricSpace (MolecularSpace p d o) := by
  classical
  exact
    { dist := fun μ ν ↦ if μ = ν then 0 else 1
      dist_self := fun μ ↦ by simp
      dist_comm := fun μ ν ↦ by split_ifs <;> simp_all [eq_comm]
      dist_triangle := fun μ ν η ↦ by split_ifs <;> simp_all
      eq_of_dist_eq_zero := fun {μ ν} h ↦ by
        by_contra hne
        simp [hne] at h }

/-- Snowflaked `MetricSpace` on `MolecularSpace p d o`: distance `‖μ - ν‖ ^ p` when
`Metric.IsPMetric p d` holds, and discrete `{0, 1}` metric otherwise. Defined as a non-instance
helper so `MolecularSpace p d o` acquires no global `MetricSpace` instance. -/
@[instance_reducible]
noncomputable def MolecularSpace.snowflakedMetricSpace (p : ℝ) {M : Type u}
    (d : M → M → ℝ) (o : M) : MetricSpace (MolecularSpace p d o) := by
  classical
  exact if hd : Metric.IsPMetric p d then (mol_isPMetric_dist (o := o) hd).toMetricSpace
  else discreteMolMetricSpace p d o

private lemma snowflakedMetricSpace_eq_of_isPMetric (hd : Metric.IsPMetric p d) :
    MolecularSpace.snowflakedMetricSpace p d o =
      (mol_isPMetric_dist (o := o) hd).toMetricSpace := by
  classical simp only [MolecularSpace.snowflakedMetricSpace]; split_ifs; rfl

private lemma snowflakedMetricSpace_eq_discrete (hnd : ¬ Metric.IsPMetric p d) :
    MolecularSpace.snowflakedMetricSpace p d o = discreteMolMetricSpace p d o := by
  classical simp only [MolecularSpace.snowflakedMetricSpace]; split_ifs; rfl

private lemma snowflakedMetricSpace_dist (hd : Metric.IsPMetric p d)
    (μ ν : MolecularSpace p d o) :
    @Dist.dist (MolecularSpace p d o) (MolecularSpace.snowflakedMetricSpace p d o).toDist μ ν =
      ‖μ - ν‖ ^ p := by
  rw [snowflakedMetricSpace_eq_of_isPMetric hd]; rfl

private lemma snowflakedMetricSpace_dist_of_not_isPMetric (hnd : ¬ Metric.IsPMetric p d)
    {μ ν : MolecularSpace p d o} (hne : μ ≠ ν) :
    @Dist.dist (MolecularSpace p d o) (MolecularSpace.snowflakedMetricSpace p d o).toDist μ ν =
      1 := by
  rw [snowflakedMetricSpace_eq_discrete hnd]
  classical change (if μ = ν then (0 : ℝ) else 1) = 1; simp [hne]

/-- The snowflaked metric on `MolecularSpace p d o` makes it a uniform additive group. -/
theorem MolecularSpace.snowflaked_isUniformAddGroup (p : ℝ) {M : Type u} (d : M → M → ℝ) (o : M) :
    @IsUniformAddGroup (MolecularSpace p d o)
      (MolecularSpace.snowflakedMetricSpace p d o).toUniformSpace _ := by
  let _ : MetricSpace (MolecularSpace p d o) := MolecularSpace.snowflakedMetricSpace p d o
  by_cases hd : Metric.IsPMetric p d
  · have hd0 : ∀ x : M, x ≠ o → d x o ≠ 0 := fun x hx ↦ (hd.pos_of_ne hx).ne'
    have hsub := MolecularSpace.isPSubadditiveNorm (o := o) hd.pos hd.le_one hd0
    refine ⟨Metric.uniformContinuous_iff.mpr fun ε hε ↦ ⟨ε / 2, half_pos hε, fun {a b} hab ↦ ?_⟩⟩
    have h1 : ‖a.1 - b.1‖ ^ p < ε / 2 := by
      simpa only [snowflakedMetricSpace_dist hd] using (max_lt_iff.mp hab).1
    have h2 : ‖a.2 - b.2‖ ^ p < ε / 2 := by
      simpa only [snowflakedMetricSpace_dist hd] using (max_lt_iff.mp hab).2
    rw [snowflakedMetricSpace_dist hd,
      show (a.1 - a.2) - (b.1 - b.2) = (a.1 - b.1) + -(a.2 - b.2) by abel]
    calc ‖(a.1 - b.1) + -(a.2 - b.2)‖ ^ p
        ≤ ‖a.1 - b.1‖ ^ p + ‖-(a.2 - b.2)‖ ^ p := hsub.norm_add_rpow_le _ _
      _ = ‖a.1 - b.1‖ ^ p + ‖a.2 - b.2‖ ^ p := by rw [MolecularSpace.norm_neg hd.pos hd0]
      _ < ε / 2 + ε / 2 := add_lt_add h1 h2
      _ = ε := add_halves ε
  · refine ⟨Metric.uniformContinuous_iff.mpr fun ε hε ↦ ⟨1 / 2, by positivity, fun {a b} hab ↦ ?_⟩⟩
    have h1 : a.1 = b.1 := by
      by_contra hne
      have hd1 : dist a.1 b.1 = 1 := snowflakedMetricSpace_dist_of_not_isPMetric hd hne
      linarith [(max_lt_iff.mp hab).1]
    have h2 : a.2 = b.2 := by
      by_contra hne
      have hd2 : dist a.2 b.2 = 1 := snowflakedMetricSpace_dist_of_not_isPMetric hd hne
      linarith [(max_lt_iff.mp hab).2]
    simpa [h1, h2] using hε

/-- Real scalar multiplication is uniformly continuous on `MolecularSpace p d o` with respect to
`MolecularSpace.snowflakedMetricSpace`. -/
theorem MolecularSpace.snowflaked_uniformContinuousConstSMul (p : ℝ) {M : Type u}
    (d : M → M → ℝ) (o : M) :
    @UniformContinuousConstSMul ℝ (MolecularSpace p d o)
      (MolecularSpace.snowflakedMetricSpace p d o).toUniformSpace _ := by
  let _ : MetricSpace (MolecularSpace p d o) := MolecularSpace.snowflakedMetricSpace p d o
  by_cases hd : Metric.IsPMetric p d
  · have hd0 : ∀ x : M, x ≠ o → d x o ≠ 0 := fun x hx ↦ (hd.pos_of_ne hx).ne'
    refine ⟨fun c ↦ Metric.uniformContinuous_iff.mpr fun ε hε ↦ ?_⟩
    rcases eq_or_ne c 0 with rfl | hc
    · exact ⟨1, zero_lt_one, fun {x y} _ ↦ by
        rw [snowflakedMetricSpace_dist hd]
        simpa [MolecularSpace.norm_zero hd.pos, Real.zero_rpow hd.pos.ne'] using hε⟩
    · have hcp : 0 < |c| ^ p := Real.rpow_pos_of_pos (abs_pos.mpr hc) p
      refine ⟨ε / |c| ^ p, div_pos hε hcp, fun {x y} hxy ↦ ?_⟩
      rw [snowflakedMetricSpace_dist hd] at hxy ⊢
      rw [← smul_sub, MolecularSpace.norm_smul hd.pos hd0,
        Real.mul_rpow (abs_nonneg c) (MolecularSpace.norm_nonneg _)]
      calc |c| ^ p * ‖x - y‖ ^ p < |c| ^ p * (ε / |c| ^ p) := mul_lt_mul_of_pos_left hxy hcp
        _ = ε := mul_div_cancel₀ ε hcp.ne'
  · refine ⟨fun c ↦ Metric.uniformContinuous_iff.mpr fun ε hε ↦
      ⟨1 / 2, by positivity, fun {x y} hxy ↦ ?_⟩⟩
    have heq : x = y := by
      by_contra hne
      have hd1 : dist x y = 1 := snowflakedMetricSpace_dist_of_not_isPMetric hd hne
      linarith
    simpa [heq] using hε

private lemma rpow_le_cancel {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 < p)
    (h : a ^ p ≤ b ^ p) : a ≤ b := by
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg ha p) h (one_div_pos.mpr hp).le
  rwa [← Real.rpow_mul ha, ← Real.rpow_mul hb, mul_one_div_cancel hp.ne',
    Real.rpow_one, Real.rpow_one] at hpow

private lemma rpow_lt_cancel {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 < p)
    (h : a ^ p < b ^ p) : a < b := by
  have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg ha p) h (one_div_pos.mpr hp)
  rwa [← Real.rpow_mul ha, ← Real.rpow_mul hb, mul_one_div_cancel hp.ne',
    Real.rpow_one, Real.rpow_one] at hpow

end SnowflakedMolecular

/-! ### 2. The Lipschitz-Free `p`-Space Carrier, Algebraic / Norm Instances, and Completeness -/

/-- The *Lipschitz-free `p`-space* `LipschitzFreeP p d o` over a pointed distance carrier
`(M, d, o)` and exponent `p : ℝ` (`0 < p ≤ 1`), constructed as the completion of
`MolecularSpace p d o` with respect to its snowflaked metric `MolecularSpace.snowflakedMetricSpace`.
-/
structure LipschitzFreeP (p : ℝ) {M : Type u} (d : M → M → ℝ) (o : M) : Type u where
  /-- Construct an element of `LipschitzFreeP p d o` from the underlying completion. -/
  ofCompl ::
  /-- Underlying point in the snowflaked completion of `MolecularSpace p d o`. -/
  toCompl : @UniformSpace.Completion (MolecularSpace p d o)
    (MolecularSpace.snowflakedMetricSpace p d o).toUniformSpace

namespace LipschitzFreeP

section CoreInstances

variable {p : ℝ} {M : Type u} {d : M → M → ℝ} {o : M}

private abbrev RawCompl (p : ℝ) {M : Type u} (d : M → M → ℝ) (o : M) : Type u :=
  @UniformSpace.Completion (MolecularSpace p d o)
    (MolecularSpace.snowflakedMetricSpace p d o).toUniformSpace

/-- Additive commutative group structure on `LipschitzFreeP p d o`. -/
noncomputable instance instAddCommGroup : AddCommGroup (LipschitzFreeP p d o) :=
  let _ : MetricSpace (MolecularSpace p d o) := MolecularSpace.snowflakedMetricSpace p d o
  let _ : IsUniformAddGroup (MolecularSpace p d o) :=
    MolecularSpace.snowflaked_isUniformAddGroup p d o
  (Equiv.mk toCompl ofCompl (fun ⟨_⟩ ↦ rfl) (fun _ ↦ rfl)).addCommGroup

/-- Real vector space structure on `LipschitzFreeP p d o`. -/
noncomputable instance instModule : Module ℝ (LipschitzFreeP p d o) :=
  let _ : MetricSpace (MolecularSpace p d o) := MolecularSpace.snowflakedMetricSpace p d o
  let _ : IsUniformAddGroup (MolecularSpace p d o) :=
    MolecularSpace.snowflaked_isUniformAddGroup p d o
  let _ : UniformContinuousConstSMul ℝ (MolecularSpace p d o) :=
    MolecularSpace.snowflaked_uniformContinuousConstSMul p d o
  AddEquiv.module ℝ
    { toFun := toCompl, invFun := ofCompl
      left_inv := fun ⟨_⟩ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }

/-- Intrinsic `p`-norm on `LipschitzFreeP p d o`, given by `dist z.toCompl 0 ^ (1 / p)`. -/
noncomputable instance instNorm : Norm (LipschitzFreeP p d o) :=
  let _ : MetricSpace (MolecularSpace p d o) := MolecularSpace.snowflakedMetricSpace p d o
  let _ : IsUniformAddGroup (MolecularSpace p d o) :=
    MolecularSpace.snowflaked_isUniformAddGroup p d o
  ⟨fun z ↦ (dist z.toCompl 0) ^ (1 / p)⟩

private lemma ext_toCompl {z w : LipschitzFreeP p d o} (h : z.toCompl = w.toCompl) : z = w := by
  cases z; cases w; exact congrArg ofCompl h

private lemma norm_rpow_eq_dist (hd : Metric.IsPMetric p d) (z : LipschitzFreeP p d o) :
    let _ : MetricSpace (MolecularSpace p d o) := MolecularSpace.snowflakedMetricSpace p d o
    let _ : IsUniformAddGroup (MolecularSpace p d o) :=
      MolecularSpace.snowflaked_isUniformAddGroup p d o
    ‖z‖ ^ p = dist z.toCompl 0 := by
  let _ : MetricSpace (MolecularSpace p d o) := MolecularSpace.snowflakedMetricSpace p d o
  let _ : IsUniformAddGroup (MolecularSpace p d o) :=
    MolecularSpace.snowflaked_isUniformAddGroup p d o
  change ((dist z.toCompl 0) ^ (1 / p)) ^ p = dist z.toCompl 0
  rw [← Real.rpow_mul dist_nonneg, one_div_mul_cancel hd.pos.ne', Real.rpow_one]

private lemma dist_toCompl_eq_norm_sub_rpow (hd : Metric.IsPMetric p d)
    (z w : LipschitzFreeP p d o) :
    let _ : MetricSpace (MolecularSpace p d o) := MolecularSpace.snowflakedMetricSpace p d o
    let _ : IsUniformAddGroup (MolecularSpace p d o) :=
      MolecularSpace.snowflaked_isUniformAddGroup p d o
    dist z.toCompl w.toCompl = ‖z - w‖ ^ p := by
  let _ : MetricSpace (MolecularSpace p d o) := MolecularSpace.snowflakedMetricSpace p d o
  let _ : IsUniformAddGroup (MolecularSpace p d o) :=
    MolecularSpace.snowflaked_isUniformAddGroup p d o
  rw [norm_rpow_eq_dist hd]
  change dist z.toCompl w.toCompl = dist (z.toCompl - w.toCompl) 0
  refine UniformSpace.Completion.induction_on₂ z.toCompl w.toCompl
    (isClosed_eq continuous_dist (continuous_dist.comp (continuous_sub.prodMk continuous_const)))
    (fun μ ν ↦ ?_)
  rw [← UniformSpace.Completion.coe_sub, ← UniformSpace.Completion.coe_zero,
    UniformSpace.Completion.dist_eq, UniformSpace.Completion.dist_eq,
    snowflakedMetricSpace_dist hd, snowflakedMetricSpace_dist hd, sub_zero]

/-- The canonical real-linear inclusion `MolecularSpace p d o →ₗ[ℝ] LipschitzFreeP p d o`. -/
noncomputable def ofMolecular : MolecularSpace p d o →ₗ[ℝ] LipschitzFreeP p d o :=
  let _ : MetricSpace (MolecularSpace p d o) := MolecularSpace.snowflakedMetricSpace p d o
  let _ : IsUniformAddGroup (MolecularSpace p d o) :=
    MolecularSpace.snowflaked_isUniformAddGroup p d o
  let _ : UniformContinuousConstSMul ℝ (MolecularSpace p d o) :=
    MolecularSpace.snowflaked_uniformContinuousConstSMul p d o
  { toFun := fun μ ↦ ofCompl (μ : RawCompl p d o)
    map_add' := fun μ ν ↦ ext_toCompl (UniformSpace.Completion.coe_add μ ν)
    map_smul' := fun c μ ↦ ext_toCompl (UniformSpace.Completion.coe_smul c μ) }

/-- `ofMolecular` preserves the intrinsic `p`-norm isometrically whenever `Metric.IsPMetric p d`. -/
theorem norm_ofMolecular (hd : Metric.IsPMetric p d) (μ : MolecularSpace p d o) :
    ‖ofMolecular μ‖ = ‖μ‖ := by
  let _ : MetricSpace (MolecularSpace p d o) := MolecularSpace.snowflakedMetricSpace p d o
  let _ : IsUniformAddGroup (MolecularSpace p d o) :=
    MolecularSpace.snowflaked_isUniformAddGroup p d o
  change (dist (μ : RawCompl p d o) 0) ^ (1 / p) = ‖μ‖
  rw [← UniformSpace.Completion.coe_zero, UniformSpace.Completion.dist_eq,
    snowflakedMetricSpace_dist hd, sub_zero,
    ← Real.rpow_mul (MolecularSpace.norm_nonneg μ), mul_one_div_cancel hd.pos.ne', Real.rpow_one]

/-- `ofMolecular` is injective whenever `Metric.IsPMetric p d`. -/
theorem ofMolecular_injective (_hd : Metric.IsPMetric p d) :
    Function.Injective (ofMolecular (p := p) (d := d) (o := o)) := by
  let _ : MetricSpace (MolecularSpace p d o) := MolecularSpace.snowflakedMetricSpace p d o
  exact fun _ _ h ↦ UniformSpace.Completion.coe_injective _ (congrArg toCompl h)

/-- `LipschitzFreeP p d o` is a `p`-Banach space whenever `Metric.IsPMetric p d`. -/
theorem isPBanachSpace (hd : Metric.IsPMetric p d) :
    IsPBanachSpace (LipschitzFreeP p d o) p := by
  let _ : MetricSpace (MolecularSpace p d o) := MolecularSpace.snowflakedMetricSpace p d o
  let _ : IsUniformAddGroup (MolecularSpace p d o) :=
    MolecularSpace.snowflaked_isUniformAddGroup p d o
  let _ : UniformContinuousConstSMul ℝ (MolecularSpace p d o) :=
    MolecularSpace.snowflaked_uniformContinuousConstSMul p d o
  have hd0 : ∀ x : M, x ≠ o → d x o ≠ 0 := fun x hx ↦ (hd.pos_of_ne hx).ne'
  have hsub := MolecularSpace.isPSubadditiveNorm (o := o) hd.pos hd.le_one hd0
  have hnn : ∀ z : LipschitzFreeP p d o, 0 ≤ ‖z‖ := fun _ ↦ Real.rpow_nonneg dist_nonneg (1 / p)
  rw [isPBanachSpace_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isPSubadditiveNorm_iff]
    refine ⟨hd.pos, hd.le_one, hnn, fun z w ↦ ?_⟩
    rw [norm_rpow_eq_dist hd, norm_rpow_eq_dist hd, norm_rpow_eq_dist hd]
    change dist (z.toCompl + w.toCompl) 0 ≤ dist z.toCompl 0 + dist w.toCompl 0
    refine UniformSpace.Completion.induction_on₂ z.toCompl w.toCompl
      (isClosed_le (continuous_dist.comp (continuous_add.prodMk continuous_const))
        ((continuous_dist.comp (continuous_fst.prodMk continuous_const)).add
          (continuous_dist.comp (continuous_snd.prodMk continuous_const))))
      (fun μ ν ↦ ?_)
    rw [← UniformSpace.Completion.coe_add, ← UniformSpace.Completion.coe_zero,
      UniformSpace.Completion.dist_eq, UniformSpace.Completion.dist_eq,
      UniformSpace.Completion.dist_eq, snowflakedMetricSpace_dist hd,
      snowflakedMetricSpace_dist hd, snowflakedMetricSpace_dist hd]
    simpa only [sub_zero] using hsub.norm_add_rpow_le μ ν
  · intro z
    change (dist z.toCompl 0) ^ (1 / p) = 0 ↔ z = 0
    rw [Real.rpow_eq_zero dist_nonneg (one_div_ne_zero hd.pos.ne'), dist_eq_zero]
    exact ⟨fun h ↦ ext_toCompl h, fun h ↦ by rw [h]; rfl⟩
  · intro c z
    have hrpow : ‖c • z‖ ^ p = (|c| * ‖z‖) ^ p := by
      rw [norm_rpow_eq_dist hd, Real.mul_rpow (abs_nonneg c) (hnn z), norm_rpow_eq_dist hd]
      change dist (c • z.toCompl) 0 = |c| ^ p * dist z.toCompl 0
      refine UniformSpace.Completion.induction_on z.toCompl
        (isClosed_eq
          (continuous_dist.comp ((continuous_const_smul c).prodMk continuous_const))
          (continuous_const.mul (continuous_dist.comp (continuous_id.prodMk continuous_const))))
        (fun μ ↦ ?_)
      rw [← UniformSpace.Completion.coe_smul, ← UniformSpace.Completion.coe_zero,
        UniformSpace.Completion.dist_eq, UniformSpace.Completion.dist_eq,
        snowflakedMetricSpace_dist hd, snowflakedMetricSpace_dist hd, sub_zero, sub_zero,
        MolecularSpace.norm_smul hd.pos hd0,
        Real.mul_rpow (abs_nonneg c) (MolecularSpace.norm_nonneg μ)]
    exact le_antisymm (rpow_le_cancel (hnn _) (mul_nonneg (abs_nonneg c) (hnn z)) hd.pos hrpow.le)
      (rpow_le_cancel (mul_nonneg (abs_nonneg c) (hnn z)) (hnn _) hd.pos hrpow.ge)
  · rw [isQuasiComplete_iff]
    intro u hu
    have hcauchy : CauchySeq (fun n ↦ (u n).toCompl) := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := hu (ε ^ (1 / p)) (Real.rpow_pos_of_pos hε _)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      rw [dist_toCompl_eq_norm_sub_rpow hd]
      calc ‖u m - u n‖ ^ p < (ε ^ (1 / p)) ^ p :=
            Real.rpow_lt_rpow (hnn _) (hN m hm n hn) hd.pos
        _ = ε := by rw [← Real.rpow_mul hε.le, one_div_mul_cancel hd.pos.ne', Real.rpow_one]
    obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hcauchy
    refine ⟨ofCompl l, (_root_.NormedSpace.quasiTendsto_iff_forall_lt hnn).mpr fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hl (ε ^ p) (Real.rpow_pos_of_pos hε p)
    exact ⟨N, fun n hn ↦ rpow_lt_cancel (hnn _) hε.le hd.pos
      (by rw [← dist_toCompl_eq_norm_sub_rpow hd]; exact hN n hn)⟩

/-- `ofMolecular` has dense range in `LipschitzFreeP p d o` for the `p`-norm topology. -/
theorem dense_range_ofMolecular (hd : Metric.IsPMetric p d) :
    ∀ z : LipschitzFreeP p d o, ∀ ε > 0, ∃ μ : MolecularSpace p d o, ‖z - ofMolecular μ‖ < ε := by
  intro z ε hε
  let _ : MetricSpace (MolecularSpace p d o) := MolecularSpace.snowflakedMetricSpace p d o
  let _ : IsUniformAddGroup (MolecularSpace p d o) :=
    MolecularSpace.snowflaked_isUniformAddGroup p d o
  have hmem : Metric.ball z.toCompl (ε ^ p) ∈ 𝓝 z.toCompl :=
    Metric.ball_mem_nhds _ (Real.rpow_pos_of_pos hε p)
  obtain ⟨_, ⟨μ, rfl⟩, hμ⟩ := UniformSpace.Completion.denseRange_coe.inter_nhds_nonempty hmem
  refine ⟨μ, rpow_lt_cancel ((isPBanachSpace hd).norm_nonneg _) hε.le hd.pos ?_⟩
  rw [← dist_toCompl_eq_norm_sub_rpow hd]
  change dist z.toCompl (μ : RawCompl p d o) < ε ^ p
  simpa [Metric.mem_ball, dist_comm] using hμ

/-- Sequential approximation by molecular elements: every `z : LipschitzFreeP p d o` is the
`p`-norm limit of a sequence `ofMolecular (u n)`. -/
theorem exists_seq_ofMolecular_tendsto (hd : Metric.IsPMetric p d) (z : LipschitzFreeP p d o) :
    ∃ u : ℕ → MolecularSpace p d o, QuasiTendsto (fun n ↦ ofMolecular (u n)) z := by
  choose u hu using fun n : ℕ ↦
    dense_range_ofMolecular hd z ((1 : ℝ) / ((n : ℝ) + 1)) (by positivity)
  refine ⟨u, QuasiTendsto.of_le_tendsto_zero (isPBanachSpace hd).norm_nonneg
    (f := fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) (fun n ↦ ?_)
    tendsto_one_div_add_atTop_nhds_zero_nat⟩
  rw [(isPBanachSpace hd).norm_sub_rev]; exact (hu n).le

end CoreInstances

/-! ### 3. Pointed Dirac Embedding, Elementary Molecules, and Molecule Set -/

section DiracAndMolecules

variable {p : ℝ} {M : Type u} {d : M → M → ℝ} {o : M}

/-- The pointed Dirac element `δ(x) : LipschitzFreeP p d o`. -/
noncomputable def delta (x : M) : LipschitzFreeP p d o :=
  ofMolecular (MolecularSpace.delta x)

/-- Defining equation for `delta`. -/
theorem delta_def (x : M) :
    (delta x : LipschitzFreeP p d o) = ofMolecular (MolecularSpace.delta x) := by rfl

/-- Applying `ofMolecular` to `MolecularSpace.delta x` yields `delta x`. -/
@[simp] theorem ofMolecular_delta (x : M) :
    ofMolecular (MolecularSpace.delta x : MolecularSpace p d o) = delta x := by rfl

/-- The pointed Dirac element at the basepoint `o` vanishes. -/
@[simp] theorem delta_root : (delta o : LipschitzFreeP p d o) = 0 := by
  rw [delta_def, MolecularSpace.delta_root, map_zero]

/-- Isometric Dirac embedding: `‖delta x - delta y‖ = d x y` for all `x, y : M`. -/
theorem norm_delta_sub (hd : Metric.IsPMetric p d) (x y : M) :
    ‖(delta x - delta y : LipschitzFreeP p d o)‖ = d x y := by
  rw [delta_def, delta_def, ← map_sub, norm_ofMolecular hd, MolecularSpace.norm_delta_sub hd]

/-- Distance to the basepoint: `‖delta x‖ = d x o` for all `x : M`. -/
theorem norm_delta (hd : Metric.IsPMetric p d) (x : M) :
    ‖(delta x : LipschitzFreeP p d o)‖ = d x o := by
  rw [delta_def, norm_ofMolecular hd, MolecularSpace.norm_delta hd]

/-- The pointed Dirac map `delta` is `1`-Lipschitz from `(M, d)` into `LipschitzFreeP p d o`. -/
theorem isDistLipschitzWith_one_delta (hd : Metric.IsPMetric p d) :
    MeasureTheory.QuasiMetric.IsDistLipschitzWith d (fun u v : LipschitzFreeP p d o ↦ ‖u - v‖)
      1 delta := by
  rw [MeasureTheory.QuasiMetric.isDistLipschitzWith_iff]
  exact ⟨zero_le_one, fun x y ↦ by rw [one_mul, norm_delta_sub hd]⟩

/-- The minimal Lipschitz constant of `delta` equals `1` on every nontrivial `p`-metric space. -/
theorem minDistLipschitzConst_delta (hd : Metric.IsPMetric p d) [Nontrivial M] :
    MeasureTheory.QuasiMetric.minDistLipschitzConst
      d (fun u v : LipschitzFreeP p d o ↦ ‖u - v‖) delta = 1 := by
  have heq : MeasureTheory.QuasiMetric.minDistLipschitzConst
        d (fun u v : LipschitzFreeP p d o ↦ ‖u - v‖) delta =
      MeasureTheory.QuasiMetric.minDistLipschitzConst d d id := by
    simp only [MeasureTheory.QuasiMetric.minDistLipschitzConst_def,
      MeasureTheory.QuasiMetric.isDistLipschitzWith_iff, id_eq, norm_delta_sub hd]
  rw [heq]; exact hd.minDistLipschitzConst_id_eq_one

/-- Normalized elementary molecule `m_{x, y} = (d x y)⁻¹ • (delta x - delta y)` (`0` if `x = y`). -/
noncomputable def atom (x y : M) : LipschitzFreeP p d o :=
  ofMolecular (MolecularSpace.atom x y)

/-- Defining equation for `atom`. -/
theorem atom_def (x y : M) :
    (atom x y : LipschitzFreeP p d o) = ofMolecular (MolecularSpace.atom x y) := by rfl

/-- Applying `ofMolecular` to `MolecularSpace.atom x y` yields `atom x y`. -/
@[simp] theorem ofMolecular_atom (x y : M) :
    ofMolecular (MolecularSpace.atom x y : MolecularSpace p d o) = atom x y := by rfl

/-- Every diagonal elementary molecule `atom x x` vanishes. -/
@[simp] theorem atom_self (x : M) : (atom x x : LipschitzFreeP p d o) = 0 := by
  rw [atom_def, MolecularSpace.atom_self, map_zero]

/-- Explicit formula for `atom x y` when `x ≠ y`. -/
theorem atom_of_ne {x y : M} (hxy : x ≠ y) :
    (atom x y : LipschitzFreeP p d o) = (d x y)⁻¹ • (delta x - delta y) := by
  rw [atom_def, MolecularSpace.atom_of_ne hxy, map_smul, map_sub, ofMolecular_delta,
    ofMolecular_delta]

/-- Negating an elementary molecule swaps its endpoints when `d` is symmetric. -/
theorem atom_neg (hd_symm : ∀ x y, d x y = d y x) (x y : M) :
    -(atom x y : LipschitzFreeP p d o) = atom y x := by
  rw [atom_def, atom_def, ← map_neg, MolecularSpace.atom_neg hd_symm]

/-- Every elementary molecule `atom x y` (`x ≠ y`) has unit `p`-norm. -/
theorem norm_atom (hd : Metric.IsPMetric p d) {x y : M} (hxy : x ≠ y) :
    ‖(atom x y : LipschitzFreeP p d o)‖ = 1 := by
  rw [atom_def, norm_ofMolecular hd, MolecularSpace.norm_atom hd hxy]

/-- The set of elementary molecules `{atom x y | x ≠ y}` inside `LipschitzFreeP p d o`. -/
noncomputable def moleculeSet (p : ℝ) {M : Type u} (d : M → M → ℝ) (o : M) :
    Set (LipschitzFreeP p d o) :=
  ofMolecular '' MolecularSpace.moleculeSet p d o

/-- Defining equation for `moleculeSet`. -/
theorem moleculeSet_def (p : ℝ) {M : Type u} (d : M → M → ℝ) (o : M) :
    moleculeSet p d o = ofMolecular '' MolecularSpace.moleculeSet p d o := by rfl

/-- Membership characterization for `moleculeSet`. -/
@[grind =] theorem mem_moleculeSet_iff {z : LipschitzFreeP p d o} :
    z ∈ moleculeSet p d o ↔ ∃ x y : M, x ≠ y ∧ atom x y = z := by
  simp only [moleculeSet_def, Set.mem_image, MolecularSpace.mem_moleculeSet_iff, atom_def]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨x, y, hxy, rfl⟩, rfl⟩; exact ⟨x, y, hxy, rfl⟩
  · rintro ⟨x, y, hxy, rfl⟩; exact ⟨MolecularSpace.atom x y, ⟨x, y, hxy, rfl⟩, rfl⟩

/-- Every off-diagonal elementary molecule lies in `moleculeSet`. -/
theorem atom_mem_moleculeSet {x y : M} (hxy : x ≠ y) :
    (atom x y : LipschitzFreeP p d o) ∈ moleculeSet p d o :=
  mem_moleculeSet_iff.mpr ⟨x, y, hxy, rfl⟩

/-- Every elementary molecule lies in the closed unit ball of `LipschitzFreeP p d o`. -/
theorem moleculeSet_subset_closedUnitBall (hd : Metric.IsPMetric p d) :
    moleculeSet p d o ⊆ {z : LipschitzFreeP p d o | ‖z‖ ≤ 1} := by
  rintro _ ⟨μ, hμ, rfl⟩
  change ‖ofMolecular μ‖ ≤ 1
  rw [norm_ofMolecular hd]; exact MolecularSpace.moleculeSet_subset_closedUnitBall hd.pos hμ

end DiracAndMolecules

/-! ### 4. Finite-Space Equivalence, `p`-Convex Hull, and Variational Norm Formulas -/

section FiniteAndVariational

variable {p : ℝ} {M : Type u} {d : M → M → ℝ} {o : M}

/-- When `M` is finite, `ofMolecular` is surjective because `MolecularSpace p d o` is already
complete. -/
theorem ofMolecular_surjective [Finite M] (hd : Metric.IsPMetric p d) :
    Function.Surjective (ofMolecular (p := p) (d := d) (o := o)) := by
  intro z
  obtain ⟨u, hu⟩ := exists_seq_ofMolecular_tendsto hd z
  have hcu : IsQuasiCauchy u := fun ε hε ↦ by
    obtain ⟨N, hN⟩ := hu.isQuasiCauchy (isPBanachSpace hd).isQuasiNorm ε hε
    exact ⟨N, fun m hm n hn ↦ by
      have hlt := hN m hm n hn; rwa [← map_sub, norm_ofMolecular hd] at hlt⟩
  obtain ⟨μ, hμ⟩ := (isQuasiComplete_iff _).mp
    (MolecularSpace.isPBanachSpace_of_finite (o := o) hd).isQuasiComplete u hcu
  have hμ' : QuasiTendsto (fun n ↦ ofMolecular (u n)) (ofMolecular μ) := by
    rw [_root_.NormedSpace.quasiTendsto_iff_forall_lt (isPBanachSpace hd).norm_nonneg]
    intro ε hε
    obtain ⟨N, hN⟩ := (_root_.NormedSpace.quasiTendsto_iff_forall_lt
      (MolecularSpace.isPBanachSpace_of_finite (o := o) hd).norm_nonneg).mp hμ ε hε
    exact ⟨N, fun n hn ↦ by rw [← map_sub, norm_ofMolecular hd]; exact hN n hn⟩
  exact ⟨μ, (isPBanachSpace hd).isQuasiNorm.eq_of_quasiTendsto hμ' hu⟩

/-- Linear isometric equivalence `MolecularSpace p d o ≃ₗ[ℝ] LipschitzFreeP p d o` whenever `M` is
finite and `Metric.IsPMetric p d`. -/
noncomputable def ofMolecularLinearEquiv [Finite M] (hd : Metric.IsPMetric p d) :
    MolecularSpace p d o ≃ₗ[ℝ] LipschitzFreeP p d o :=
  LinearEquiv.ofBijective ofMolecular ⟨ofMolecular_injective hd, ofMolecular_surjective hd⟩

/-- Applying `ofMolecularLinearEquiv` reduces to `ofMolecular`. -/
@[simp] theorem ofMolecularLinearEquiv_apply [Finite M] (hd : Metric.IsPMetric p d)
    (μ : MolecularSpace p d o) :
    ofMolecularLinearEquiv hd μ = ofMolecular μ := by rfl

/-- The inverse of `ofMolecularLinearEquiv` preserves the `p`-norm isometrically. -/
@[simp] theorem norm_ofMolecularLinearEquiv_symm [Finite M] (hd : Metric.IsPMetric p d)
    (z : LipschitzFreeP p d o) :
    ‖(ofMolecularLinearEquiv hd).symm z‖ = ‖z‖ := by
  have h := norm_ofMolecular hd ((ofMolecularLinearEquiv hd).symm z)
  rw [← ofMolecularLinearEquiv_apply hd, LinearEquiv.apply_symm_apply] at h
  exact h.symm

/-- Finite-dimensionality of `LipschitzFreeP p d o` whenever `M` is finite. -/
theorem finiteDimensional_of_finite [Finite M] : FiniteDimensional ℝ (LipschitzFreeP p d o) := by
  by_cases hd : Metric.IsPMetric p d
  · exact Module.Finite.equiv (ofMolecularLinearEquiv hd)
  · let _ : MetricSpace (MolecularSpace p d o) := MolecularSpace.snowflakedMetricSpace p d o
    have hsurj : Function.Surjective (ofMolecular (p := p) (d := d) (o := o)) := by
      intro ⟨z⟩
      have hmem : Metric.ball z (1 / 2) ∈ 𝓝 z := Metric.ball_mem_nhds z (by positivity)
      obtain ⟨_, ⟨μ, rfl⟩, hμ⟩ := UniformSpace.Completion.denseRange_coe.inter_nhds_nonempty hmem
      refine ⟨μ, ext_toCompl ?_⟩
      change (μ : RawCompl p d o) = z
      by_contra hne
      have hpos : 0 < dist (μ : RawCompl p d o) z := dist_pos.mpr hne
      have hmem2 : Metric.ball z (min (1 / 2) (dist (μ : RawCompl p d o) z)) ∈ 𝓝 z :=
        Metric.ball_mem_nhds z (lt_min (by positivity) hpos)
      obtain ⟨_, ⟨ν, rfl⟩, hν⟩ := UniformSpace.Completion.denseRange_coe.inter_nhds_nonempty hmem2
      have hdist_lt : dist (μ : RawCompl p d o) (ν : RawCompl p d o) < 1 := by
        calc dist (μ : RawCompl p d o) (ν : RawCompl p d o)
            ≤ dist (μ : RawCompl p d o) z + dist z (ν : RawCompl p d o) := dist_triangle _ _ _
          _ < 1 / 2 + 1 / 2 := add_lt_add (by simpa [Metric.mem_ball] using hμ)
              (lt_of_lt_of_le (by simpa [Metric.mem_ball, dist_comm] using hν) (min_le_left _ _))
          _ = 1 := by norm_num
      have hμν : μ = ν := by
        by_contra hne'
        rw [UniformSpace.Completion.dist_eq, snowflakedMetricSpace_dist_of_not_isPMetric hd hne']
          at hdist_lt
        linarith
      subst hμν
      have hlt : dist (μ : RawCompl p d o) z < dist (μ : RawCompl p d o) z :=
        lt_of_lt_of_le (Metric.mem_ball.mp hν) (min_le_right _ _)
      exact lt_irrefl _ hlt
    have hbij : Function.Bijective (ofMolecular (p := p) (d := d) (o := o)) :=
      ⟨fun μ ν h ↦ UniformSpace.Completion.coe_injective _ (congrArg toCompl h), hsurj⟩
    exact Module.Finite.equiv (LinearEquiv.ofBijective ofMolecular hbij)

/-- `LipschitzFreeP p d o` is finite-dimensional whenever `M` is finite. -/
instance instFiniteDimensional [Finite M] : FiniteDimensional ℝ (LipschitzFreeP p d o) :=
  finiteDimensional_of_finite

/-- Finite-dimensionality of `LipschitzFreeP p d o` for a finite `p`-metric space. -/
theorem finiteDimensional [Finite M] (hd : Metric.IsPMetric p d) :
    FiniteDimensional ℝ (LipschitzFreeP p d o) :=
  Module.Finite.equiv (ofMolecularLinearEquiv hd)

/-- Dimension formula: `Module.finrank ℝ (LipschitzFreeP p d o) = Fintype.card M - 1`. -/
theorem finrank_eq_card_sub_one [Fintype M] (hd : Metric.IsPMetric p d) :
    Module.finrank ℝ (LipschitzFreeP p d o) = Fintype.card M - 1 := by
  rw [← (ofMolecularLinearEquiv hd).finrank_eq, MolecularSpace.finrank_eq_card_sub_one]

/-- Canonical algebraic basis `{delta u.1}_{u : {x : M // x ≠ o}}` of `LipschitzFreeP p d o` when
`M` is finite. -/
noncomputable def basisOfNe [Finite M] (hd : Metric.IsPMetric p d) :
    Module.Basis {x : M // x ≠ o} ℝ (LipschitzFreeP p d o) :=
  (MolecularSpace.basisOfNe p d o).map (ofMolecularLinearEquiv hd)

/-- Evaluating `basisOfNe` at a non-basepoint `u` yields `delta u.1`. -/
@[simp] theorem basisOfNe_apply [Finite M] (hd : Metric.IsPMetric p d) (u : {x : M // x ≠ o}) :
    basisOfNe hd u = delta u.val := by simp [basisOfNe]

/-- On any finite nontrivial `p`-metric space, the closed unit ball of `LipschitzFreeP p d o`
equals the `p`-convex hull of its elementary molecules. -/
theorem pConvexHull_moleculeSet_eq_closedUnitBall [Finite M] [Nontrivial M]
    (hd : Metric.IsPMetric p d) :
    Convex.pConvexHull p (moleculeSet p d o) = {z : LipschitzFreeP p d o | ‖z‖ ≤ 1} := by
  rw [moleculeSet_def, ← Convex.linear_image_pConvexHull,
    MolecularSpace.pConvexHull_moleculeSet_eq_closedUnitBall hd]
  ext z; simp only [Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨fun ⟨μ, hμ, h⟩ ↦ h ▸ by rwa [norm_ofMolecular hd], fun hz ↦ ?_⟩
  exact ⟨(ofMolecularLinearEquiv hd).symm z, by rwa [norm_ofMolecularLinearEquiv_symm hd],
    (ofMolecularLinearEquiv hd).apply_symm_apply z⟩

/-- Algebraic-basis `p`-norm attainment on finite nontrivial `p`-metric spaces. -/
theorem exists_basis_moleculeSet_norm_rpow_eq_sum [Finite M] [Nontrivial M]
    (hd : Metric.IsPMetric p d) (z : LipschitzFreeP p d o) :
    ∃ (b : Module.Basis (Fin (Module.finrank ℝ (LipschitzFreeP p d o))) ℝ (LipschitzFreeP p d o))
      (a : Fin (Module.finrank ℝ (LipschitzFreeP p d o)) → ℝ),
      (∀ i, b i ∈ moleculeSet p d o) ∧ z = ∑ i, a i • b i ∧ ‖z‖ ^ p = ∑ i, |a i| ^ p :=
  (isPBanachSpace hd).exists_basis_norm_rpow_eq_sum (moleculeSet_subset_closedUnitBall hd)
    (pConvexHull_moleculeSet_eq_closedUnitBall hd) z

/-- Algebraic-basis `p`-norm infimum formula on finite nontrivial `p`-metric spaces. -/
theorem norm_eq_sInf_basis_moleculeSet [Finite M] [Nontrivial M]
    (hd : Metric.IsPMetric p d) (z : LipschitzFreeP p d o) :
    ‖z‖ =
      sInf {r : ℝ |
        ∃ (b : Module.Basis (Fin (Module.finrank ℝ (LipschitzFreeP p d o))) ℝ
            (LipschitzFreeP p d o))
          (a : Fin (Module.finrank ℝ (LipschitzFreeP p d o)) → ℝ),
          (∀ i, b i ∈ moleculeSet p d o) ∧ z = ∑ i, a i • b i ∧
            r = (∑ i, |a i| ^ p) ^ (1 / p)} :=
  (isPBanachSpace hd).norm_eq_sInf_basis (moleculeSet_subset_closedUnitBall hd)
    (pConvexHull_moleculeSet_eq_closedUnitBall hd) z

/-- Universal `p`-Banach upper bound for `MolecularSpace.lift` in any target universe `Type w`. -/
theorem norm_molecularLift_le {Y : Type w} [AddCommGroup Y] [Module ℝ Y] [Norm Y]
    (hd : Metric.IsPMetric p d) (hY : IsPBanachSpace Y p) {L : ℝ} (hL : 0 ≤ L)
    {f : M → Y} (hf : ∀ x y : M, ‖f x - f y‖ ≤ L * d x y) (μ : MolecularSpace p d o) :
    ‖MolecularSpace.lift f μ‖ ≤ L * ‖ofMolecular μ‖ := by
  rw [norm_ofMolecular hd]
  exact MolecularSpace.norm_lift_le hd hY.isPSubadditiveNorm hY.norm_smul hL hf μ

/-- **Supremum norm characterization**: for every `μ : MolecularSpace p d o`, `‖ofMolecular μ‖`
equals the supremum of `‖MolecularSpace.lift f μ‖` over all `p`-Banach spaces `Y : Type u` and
`1`-Lipschitz pointed maps `f : M → Y` (`f o = 0`), attained at `Y = LipschitzFreeP p d o`,
`f = delta`. -/
theorem norm_ofMolecular_eq_sSup_lift (hd : Metric.IsPMetric p d) (μ : MolecularSpace p d o) :
    ‖ofMolecular μ‖ =
      sSup {r : ℝ | ∃ (Y : Type u) (_ : AddCommGroup Y) (_ : Module ℝ Y) (_ : Norm Y)
        (_ : IsPBanachSpace Y p) (f : M → Y),
        f o = 0 ∧ (∀ x y : M, ‖f x - f y‖ ≤ d x y) ∧ r = ‖MolecularSpace.lift f μ‖} := by
  let S : Set ℝ := {r : ℝ | ∃ (Y : Type u) (_ : AddCommGroup Y) (_ : Module ℝ Y) (_ : Norm Y)
    (_ : IsPBanachSpace Y p) (f : M → Y),
    f o = 0 ∧ (∀ x y : M, ‖f x - f y‖ ≤ d x y) ∧ r = ‖MolecularSpace.lift f μ‖}
  have hmem : ‖ofMolecular μ‖ ∈ S := by
    refine ⟨LipschitzFreeP p d o, inferInstance, inferInstance, inferInstance,
      isPBanachSpace hd, delta, delta_root, fun x y ↦ (norm_delta_sub hd x y).le, ?_⟩
    have hl : MolecularSpace.lift (p := p) (d := d) (o := o) delta = ofMolecular :=
      (MolecularSpace.basisOfNe p d o).ext fun u ↦ by simp [delta_root]
    rw [hl]
  have hbdd : ∀ r ∈ S, r ≤ ‖ofMolecular μ‖ := by
    rintro _ ⟨Y, _, _, _, hY, f, _, hf, rfl⟩
    simpa only [one_mul] using
      norm_molecularLift_le hd hY zero_le_one (fun x y ↦ by simpa using hf x y) μ
  exact le_antisymm (le_csSup ⟨‖ofMolecular μ‖, hbdd⟩ hmem) (csSup_le ⟨_, hmem⟩ hbdd)

/-- **Finite-subspace exhaustion of the free `p`-norm (`Finset M` formulation)**. -/
theorem norm_sum_delta_eq_sInf_finset (hd : Metric.IsPMetric p d)
    {F : Finset M} (hoF : o ∈ F) (a : M → ℝ) :
    ‖∑ x ∈ F, a x • (delta x : LipschitzFreeP p d o)‖ =
      sInf {r : ℝ | ∃ (N : Finset M) (hFN : F ⊆ N),
        r = ‖∑ x ∈ F.attach, a x.val •
          (delta (⟨x.val, hFN x.property⟩ : N) :
            LipschitzFreeP p (fun u v : N ↦ d u.val v.val) ⟨o, hFN hoF⟩)‖} := by
  have hL : ‖∑ x ∈ F, a x • (delta x : LipschitzFreeP p d o)‖ =
      ‖∑ x ∈ F, a x • (MolecularSpace.delta x : MolecularSpace p d o)‖ := by
    rw [← norm_ofMolecular hd, map_sum]
    congr 1; exact Finset.sum_congr rfl fun x _ ↦ by rw [map_smul, ofMolecular_delta]
  rw [hL, MolecularSpace.norm_sum_delta_eq_sInf_finset hd hoF a]
  congr 1; ext r; constructor <;>
  · rintro ⟨N, hFN, rfl⟩
    refine ⟨N, hFN, ?_⟩
    rw [← norm_ofMolecular (hd.restrict (N : Set M)), map_sum]
    congr 1; exact Finset.sum_congr rfl fun x _ ↦ by rw [map_smul, ofMolecular_delta]

/-- **Finite-subspace exhaustion of the free `p`-norm (`Set.Finite` formulation)**. -/
theorem norm_sum_delta_eq_sInf_finite_set (hd : Metric.IsPMetric p d)
    {F : Finset M} (hoF : o ∈ F) (a : M → ℝ) :
    ‖∑ x ∈ F, a x • (delta x : LipschitzFreeP p d o)‖ =
      sInf {r : ℝ | ∃ (N : Set M) (_ : N.Finite) (hFN : (F : Set M) ⊆ N),
        r = ‖∑ x ∈ F.attach, a x.val •
          (delta (⟨x.val, hFN x.property⟩ : N) :
            LipschitzFreeP p (fun u v : N ↦ d u.val v.val) ⟨o, hFN hoF⟩)‖} := by
  have hL : ‖∑ x ∈ F, a x • (delta x : LipschitzFreeP p d o)‖ =
      ‖∑ x ∈ F, a x • (MolecularSpace.delta x : MolecularSpace p d o)‖ := by
    rw [← norm_ofMolecular hd, map_sum]
    congr 1; exact Finset.sum_congr rfl fun x _ ↦ by rw [map_smul, ofMolecular_delta]
  rw [hL, MolecularSpace.norm_sum_delta_eq_sInf_finite_set hd hoF a]
  congr 1; ext r; constructor <;>
  · rintro ⟨N, hNfin, hFN, rfl⟩
    refine ⟨N, hNfin, hFN, ?_⟩
    rw [← norm_ofMolecular (hd.restrict N), map_sum]
    congr 1; exact Finset.sum_congr rfl fun x _ ↦ by rw [map_smul, ofMolecular_delta]

end FiniteAndVariational

/-! ### 5. Universal Property (`lift`) and Canonical Linearization (`canonicalLinearization`) -/

section UniversalAndLinearization

variable {p : ℝ} {M : Type u} {d : M → M → ℝ} {o : M}

private lemma exists_unique_bounded_extension {Y : Type w} [AddCommGroup Y] [Module ℝ Y] [Norm Y]
    (hd : Metric.IsPMetric p d) (hY : IsPBanachSpace Y p)
    (T₀ : MolecularSpace p d o →ₗ[ℝ] Y) {C : ℝ} (hC : 0 ≤ C)
    (hT₀ : ∀ μ : MolecularSpace p d o, ‖T₀ μ‖ ≤ C * ‖μ‖) :
    ∃ T : LipschitzFreeP p d o →ₗ[ℝ] Y,
      (∀ μ : MolecularSpace p d o, T (ofMolecular μ) = T₀ μ) ∧
      (∀ z : LipschitzFreeP p d o, ‖T z‖ ≤ C * ‖z‖) := by
  let _ : MetricSpace (MolecularSpace p d o) := MolecularSpace.snowflakedMetricSpace p d o
  let _ : IsUniformAddGroup (MolecularSpace p d o) :=
    MolecularSpace.snowflaked_isUniformAddGroup p d o
  let _ : UniformContinuousConstSMul ℝ (MolecularSpace p d o) :=
    MolecularSpace.snowflaked_uniformContinuousConstSMul p d o
  let _ : MetricSpace Y := hY.metricSpaceRpow
  have : CompleteSpace Y := hY.completeSpace_metricSpaceRpow
  have huc : UniformContinuous T₀ := Metric.uniformContinuous_iff.mpr fun ε hε ↦ by
    rcases eq_or_lt_of_le hC with rfl | hCpos
    · refine ⟨1, zero_lt_one, fun {μ ν} _ ↦ ?_⟩
      change ‖T₀ μ - T₀ ν‖ ^ p < ε
      have h0 : ‖T₀ (μ - ν)‖ = 0 :=
        le_antisymm (by simpa using hT₀ (μ - ν)) (hY.norm_nonneg _)
      rw [← map_sub, h0, Real.zero_rpow hd.pos.ne']; exact hε
    · have hCp : 0 < C ^ p := Real.rpow_pos_of_pos hCpos p
      refine ⟨ε / C ^ p, div_pos hε hCp, fun {μ ν} hμν ↦ ?_⟩
      rw [snowflakedMetricSpace_dist hd] at hμν
      change ‖T₀ μ - T₀ ν‖ ^ p < ε
      calc ‖T₀ μ - T₀ ν‖ ^ p = ‖T₀ (μ - ν)‖ ^ p := by rw [← map_sub]
        _ ≤ (C * ‖μ - ν‖) ^ p :=
            Real.rpow_le_rpow (hY.norm_nonneg _) (hT₀ (μ - ν)) hd.pos.le
        _ = C ^ p * ‖μ - ν‖ ^ p := Real.mul_rpow hC (MolecularSpace.norm_nonneg _)
        _ < C ^ p * (ε / C ^ p) := mul_lt_mul_of_pos_left hμν hCp
        _ = ε := mul_div_cancel₀ ε hCp.ne'
  let extFun : RawCompl p d o → Y := UniformSpace.Completion.extension T₀
  have hext_cont : Continuous extFun := UniformSpace.Completion.continuous_extension
  have hext_coe : ∀ μ : MolecularSpace p d o, extFun (μ : RawCompl p d o) = T₀ μ :=
    fun μ ↦ UniformSpace.Completion.extension_coe huc μ
  have hY_add_cont : Continuous (fun q : Y × Y ↦ q.1 + q.2) :=
    Metric.continuous_iff.mpr fun q ε hε ↦ ⟨ε / 2, half_pos hε, fun q' hq' ↦ by
      change ‖(q'.1 + q'.2) - (q.1 + q.2)‖ ^ p < ε
      rw [show (q'.1 + q'.2) - (q.1 + q.2) = (q'.1 - q.1) + (q'.2 - q.2) by abel]
      calc ‖(q'.1 - q.1) + (q'.2 - q.2)‖ ^ p
          ≤ ‖q'.1 - q.1‖ ^ p + ‖q'.2 - q.2‖ ^ p := hY.norm_add_rpow_le _ _
        _ < ε / 2 + ε / 2 := add_lt_add (max_lt_iff.mp hq').1 (max_lt_iff.mp hq').2
        _ = ε := add_halves ε⟩
  have hY_smul_cont : ∀ c : ℝ, Continuous (fun y : Y ↦ c • y) := fun c ↦
    Metric.continuous_iff.mpr fun y ε hε ↦ by
      rcases eq_or_ne c 0 with rfl | hc
      · exact ⟨1, zero_lt_one, fun y' _ ↦ by
          change ‖(0 : ℝ) • y' - (0 : ℝ) • y‖ ^ p < ε
          simpa [hY.norm_zero, Real.zero_rpow hd.pos.ne'] using hε⟩
      · have hcp : 0 < |c| ^ p := Real.rpow_pos_of_pos (abs_pos.mpr hc) p
        refine ⟨ε / |c| ^ p, div_pos hε hcp, fun y' hy' ↦ ?_⟩
        change ‖c • y' - c • y‖ ^ p < ε
        rw [← smul_sub, hY.norm_smul, Real.mul_rpow (abs_nonneg c) (hY.norm_nonneg _)]
        calc |c| ^ p * ‖y' - y‖ ^ p < |c| ^ p * (ε / |c| ^ p) :=
              mul_lt_mul_of_pos_left hy' hcp
          _ = ε := mul_div_cancel₀ ε hcp.ne'
  have hext_add : ∀ z w : RawCompl p d o, extFun (z + w) = extFun z + extFun w := fun z w ↦
    UniformSpace.Completion.induction_on₂ z w
      (isClosed_eq (hext_cont.comp continuous_add)
        (hY_add_cont.comp ((hext_cont.comp continuous_fst).prodMk (hext_cont.comp continuous_snd))))
      (fun μ ν ↦ by rw [← UniformSpace.Completion.coe_add, hext_coe, hext_coe, hext_coe, map_add])
  have hext_smul : ∀ (c : ℝ) (z : RawCompl p d o), extFun (c • z) = c • extFun z := fun c z ↦
    UniformSpace.Completion.induction_on z
      (isClosed_eq (hext_cont.comp (continuous_const_smul c)) ((hY_smul_cont c).comp hext_cont))
      (fun μ ↦ by rw [← UniformSpace.Completion.coe_smul, hext_coe, hext_coe, map_smul])
  have hext_norm : ∀ z : LipschitzFreeP p d o, ‖extFun z.toCompl‖ ≤ C * ‖z‖ := fun z ↦ by
    have hrpow : ‖extFun z.toCompl‖ ^ p ≤ (C * ‖z‖) ^ p := by
      rw [Real.mul_rpow hC ((isPBanachSpace hd).norm_nonneg z), norm_rpow_eq_dist hd]
      have h1 : Continuous (fun w : RawCompl p d o ↦ dist (extFun w) (0 : Y)) :=
        continuous_dist.comp (hext_cont.prodMk continuous_const)
      have h2 : Continuous (fun w : RawCompl p d o ↦ C ^ p * dist w 0) :=
        continuous_const.mul (continuous_dist.comp (continuous_id.prodMk continuous_const))
      have hle : dist (extFun z.toCompl) (0 : Y) ≤ C ^ p * dist z.toCompl 0 :=
        UniformSpace.Completion.induction_on z.toCompl (isClosed_le h1 h2) fun μ ↦ by
          rw [hext_coe, ← UniformSpace.Completion.coe_zero, UniformSpace.Completion.dist_eq,
            snowflakedMetricSpace_dist hd]
          change ‖T₀ μ - 0‖ ^ p ≤ C ^ p * ‖μ - 0‖ ^ p
          rw [sub_zero, sub_zero, ← Real.mul_rpow hC (MolecularSpace.norm_nonneg μ)]
          exact Real.rpow_le_rpow (hY.norm_nonneg _) (hT₀ μ) hd.pos.le
      simpa only [IsPBanachSpace.metricSpaceRpow_dist, sub_zero] using hle
    exact rpow_le_cancel (hY.norm_nonneg _) (mul_nonneg hC ((isPBanachSpace hd).norm_nonneg z))
      hd.pos hrpow
  exact ⟨{ toFun := fun z ↦ extFun z.toCompl
           map_add' := fun z w ↦ hext_add z.toCompl w.toCompl
           map_smul' := fun c z ↦ hext_smul c z.toCompl }, hext_coe, hext_norm⟩

/-- Uniqueness of bounded linear operators on `LipschitzFreeP p d o` determined on `ofMolecular`. -/
theorem linearMap_eq_of_eq_ofMolecular {Y : Type w} [AddCommGroup Y] [Module ℝ Y] [Norm Y]
    (hd : Metric.IsPMetric p d) (hY : IsPBanachSpace Y p)
    {T₁ T₂ : LipschitzFreeP p d o →ₗ[ℝ] Y}
    (hT₁ : ∃ C₁ ≥ 0, ∀ z, ‖T₁ z‖ ≤ C₁ * ‖z‖) (hT₂ : ∃ C₂ ≥ 0, ∀ z, ‖T₂ z‖ ≤ C₂ * ‖z‖)
    (heq : ∀ μ : MolecularSpace p d o, T₁ (ofMolecular μ) = T₂ (ofMolecular μ)) :
    T₁ = T₂ := by
  obtain ⟨C₁, hC₁, hb₁⟩ := hT₁
  obtain ⟨C₂, hC₂, hb₂⟩ := hT₂
  ext z
  have hnorm0 : ‖T₁ z - T₂ z‖ = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (hY.norm_nonneg _)
    rw [zero_add]
    have hKpos : 0 < C₁ ^ p + C₂ ^ p + 1 := by
      linarith [Real.rpow_nonneg hC₁ p, Real.rpow_nonneg hC₂ p]
    have hδ : 0 < (ε ^ p / (C₁ ^ p + C₂ ^ p + 1)) ^ (1 / p) :=
      Real.rpow_pos_of_pos (div_pos (Real.rpow_pos_of_pos hε p) hKpos) _
    obtain ⟨μ, hμ⟩ := dense_range_ofMolecular hd z _ hδ
    refine rpow_le_cancel (hY.norm_nonneg _) hε.le hd.pos ?_
    rw [show T₁ z - T₂ z = T₁ (z - ofMolecular μ) + -(T₂ (z - ofMolecular μ)) by
      rw [map_sub, map_sub, heq μ]; abel]
    have hμp : ‖z - ofMolecular μ‖ ^ p ≤ ε ^ p / (C₁ ^ p + C₂ ^ p + 1) := by
      have hlt := Real.rpow_lt_rpow ((isPBanachSpace hd).norm_nonneg _) hμ hd.pos
      rw [← Real.rpow_mul (div_pos (Real.rpow_pos_of_pos hε p) hKpos).le,
        one_div_mul_cancel hd.pos.ne', Real.rpow_one] at hlt
      exact hlt.le
    calc ‖T₁ (z - ofMolecular μ) + -(T₂ (z - ofMolecular μ))‖ ^ p
        ≤ ‖T₁ (z - ofMolecular μ)‖ ^ p + ‖-(T₂ (z - ofMolecular μ))‖ ^ p :=
          hY.norm_add_rpow_le _ _
      _ = ‖T₁ (z - ofMolecular μ)‖ ^ p + ‖T₂ (z - ofMolecular μ)‖ ^ p := by rw [hY.norm_neg]
      _ ≤ (C₁ * ‖z - ofMolecular μ‖) ^ p + (C₂ * ‖z - ofMolecular μ‖) ^ p :=
          add_le_add (Real.rpow_le_rpow (hY.norm_nonneg _) (hb₁ _) hd.pos.le)
            (Real.rpow_le_rpow (hY.norm_nonneg _) (hb₂ _) hd.pos.le)
      _ = (C₁ ^ p + C₂ ^ p) * ‖z - ofMolecular μ‖ ^ p := by
          rw [Real.mul_rpow hC₁ ((isPBanachSpace hd).norm_nonneg _),
            Real.mul_rpow hC₂ ((isPBanachSpace hd).norm_nonneg _)]; ring
      _ ≤ (C₁ ^ p + C₂ ^ p + 1) * (ε ^ p / (C₁ ^ p + C₂ ^ p + 1)) :=
          mul_le_mul (by linarith) hμp (Real.rpow_nonneg
            ((isPBanachSpace hd).norm_nonneg _) p) hKpos.le
      _ = ε ^ p := mul_div_cancel₀ _ hKpos.ne'
  exact sub_eq_zero.mp ((hY.norm_eq_zero _).mp hnorm0)

/-- **Universal property of `LipschitzFreeP p d o`**: given `hd : Metric.IsPMetric p d`, a
`p`-Banach space `Y` (in any universe), and `f : M → Y`, `lift hd hY f` is the unique bounded
real-linear extension `LipschitzFreeP p d o →ₗ[ℝ] Y` satisfying `lift hd hY f (delta x) = f x`
whenever `f o = 0` and `f` is Lipschitz (and `0` otherwise). -/
noncomputable def lift {Y : Type w} [AddCommGroup Y] [Module ℝ Y] [Norm Y]
    (hd : Metric.IsPMetric p d) (hY : IsPBanachSpace Y p) (f : M → Y) :
    LipschitzFreeP p d o →ₗ[ℝ] Y := by
  classical
  exact if hf : f o = 0 ∧
      ∃ L : ℝ, MeasureTheory.QuasiMetric.IsDistLipschitzWith d (fun u v : Y ↦ ‖u - v‖) L f then
    Classical.choose (exists_unique_bounded_extension (o := o) hd hY (MolecularSpace.lift f)
      (MeasureTheory.QuasiMetric.minDistLipschitzConst_nonneg d (fun u v : Y ↦ ‖u - v‖) f)
      (fun μ ↦ MolecularSpace.norm_lift_le hd hY.isPSubadditiveNorm hY.norm_smul
        (MeasureTheory.QuasiMetric.minDistLipschitzConst_nonneg _ _ _)
        (MeasureTheory.QuasiMetric.isDistLipschitzWith_minDistLipschitzConst_of_exists
          hf.2).dist_le_mul μ))
  else 0

/-- Agreement of `lift hd hY f` with `MolecularSpace.lift f` on `ofMolecular`. -/
theorem lift_ofMolecular {Y : Type w} [AddCommGroup Y] [Module ℝ Y] [Norm Y]
    (hd : Metric.IsPMetric p d) (hY : IsPBanachSpace Y p) {f : M → Y}
    (hfo : f o = 0)
    (hf : ∃ L : ℝ, MeasureTheory.QuasiMetric.IsDistLipschitzWith d (fun u v : Y ↦ ‖u - v‖) L f)
    (μ : MolecularSpace p d o) :
    lift (o := o) hd hY f (ofMolecular μ) = MolecularSpace.lift f μ := by
  classical
  have hcond : f o = 0 ∧
      ∃ L : ℝ, MeasureTheory.QuasiMetric.IsDistLipschitzWith d (fun u v : Y ↦ ‖u - v‖) L f :=
    ⟨hfo, hf⟩
  have hval : lift (o := o) hd hY f =
      Classical.choose (exists_unique_bounded_extension (o := o) hd hY (MolecularSpace.lift f)
        (MeasureTheory.QuasiMetric.minDistLipschitzConst_nonneg d (fun u v : Y ↦ ‖u - v‖) f)
        (fun ν ↦ MolecularSpace.norm_lift_le hd hY.isPSubadditiveNorm hY.norm_smul
          (MeasureTheory.QuasiMetric.minDistLipschitzConst_nonneg _ _ _)
          (MeasureTheory.QuasiMetric.isDistLipschitzWith_minDistLipschitzConst_of_exists
            hcond.2).dist_le_mul ν)) := by
    simp only [lift]; split_ifs; rfl
  rw [hval]
  exact (Classical.choose_spec (exists_unique_bounded_extension (o := o) hd hY
    (MolecularSpace.lift f)
    (MeasureTheory.QuasiMetric.minDistLipschitzConst_nonneg d (fun u v : Y ↦ ‖u - v‖) f)
    (fun ν ↦ MolecularSpace.norm_lift_le hd hY.isPSubadditiveNorm hY.norm_smul
      (MeasureTheory.QuasiMetric.minDistLipschitzConst_nonneg _ _ _)
      (MeasureTheory.QuasiMetric.isDistLipschitzWith_minDistLipschitzConst_of_exists
        hcond.2).dist_le_mul ν))).1 μ

/-- `lift hd hY f (delta x) = f x` whenever `f o = 0` and `f` is Lipschitz. -/
theorem lift_delta {Y : Type w} [AddCommGroup Y] [Module ℝ Y] [Norm Y]
    (hd : Metric.IsPMetric p d) (hY : IsPBanachSpace Y p) {f : M → Y}
    (hfo : f o = 0)
    (hf : ∃ L : ℝ, MeasureTheory.QuasiMetric.IsDistLipschitzWith d (fun u v : Y ↦ ‖u - v‖) L f)
    (x : M) :
    lift (o := o) hd hY f (delta x) = f x := by
  rw [delta_def, lift_ofMolecular hd hY hfo hf, MolecularSpace.lift_delta, hfo, sub_zero]

/-- Optimal Lipschitz norm bound for `lift hd hY f`:
`‖lift hd hY f z‖ ≤ minDistLipschitzConst d (fun u v ↦ ‖u - v‖) f * ‖z‖`. -/
theorem norm_lift_le_minDistLipschitzConst {Y : Type w} [AddCommGroup Y] [Module ℝ Y] [Norm Y]
    (hd : Metric.IsPMetric p d) (hY : IsPBanachSpace Y p) (f : M → Y) (z : LipschitzFreeP p d o) :
    ‖lift (o := o) hd hY f z‖ ≤
      MeasureTheory.QuasiMetric.minDistLipschitzConst d (fun u v : Y ↦ ‖u - v‖) f * ‖z‖ := by
  classical
  by_cases hcond : f o = 0 ∧
      ∃ L : ℝ, MeasureTheory.QuasiMetric.IsDistLipschitzWith d (fun u v : Y ↦ ‖u - v‖) L f
  · have hval : lift (o := o) hd hY f =
        Classical.choose (exists_unique_bounded_extension (o := o) hd hY (MolecularSpace.lift f)
          (MeasureTheory.QuasiMetric.minDistLipschitzConst_nonneg d (fun u v : Y ↦ ‖u - v‖) f)
          (fun ν ↦ MolecularSpace.norm_lift_le hd hY.isPSubadditiveNorm hY.norm_smul
            (MeasureTheory.QuasiMetric.minDistLipschitzConst_nonneg _ _ _)
            (MeasureTheory.QuasiMetric.isDistLipschitzWith_minDistLipschitzConst_of_exists
              hcond.2).dist_le_mul ν)) := by
      simp only [lift]; split_ifs; rfl
    rw [hval]
    exact (Classical.choose_spec (exists_unique_bounded_extension (o := o) hd hY
      (MolecularSpace.lift f)
      (MeasureTheory.QuasiMetric.minDistLipschitzConst_nonneg d (fun u v : Y ↦ ‖u - v‖) f)
      (fun ν ↦ MolecularSpace.norm_lift_le hd hY.isPSubadditiveNorm hY.norm_smul
        (MeasureTheory.QuasiMetric.minDistLipschitzConst_nonneg _ _ _)
        (MeasureTheory.QuasiMetric.isDistLipschitzWith_minDistLipschitzConst_of_exists
          hcond.2).dist_le_mul ν))).2 z
  · have hval : lift (o := o) hd hY f = (0 : LipschitzFreeP p d o →ₗ[ℝ] Y) := by
      simp only [lift]; split_ifs; rfl
    rw [hval, LinearMap.zero_apply, hY.norm_zero]
    exact mul_nonneg (MeasureTheory.QuasiMetric.minDistLipschitzConst_nonneg _ _ _)
      ((isPBanachSpace hd).norm_nonneg z)

/-- Explicit Lipschitz norm bound for `lift hd hY f`: if `0 ≤ L` and
`∀ x y, ‖f x - f y‖ ≤ L * d x y`, then `‖lift hd hY f z‖ ≤ L * ‖z‖`. -/
theorem norm_lift_le {Y : Type w} [AddCommGroup Y] [Module ℝ Y] [Norm Y]
    (hd : Metric.IsPMetric p d) (hY : IsPBanachSpace Y p) {L : ℝ} (hL : 0 ≤ L)
    {f : M → Y} (hf : ∀ x y : M, ‖f x - f y‖ ≤ L * d x y) (z : LipschitzFreeP p d o) :
    ‖lift (o := o) hd hY f z‖ ≤ L * ‖z‖ :=
  (norm_lift_le_minDistLipschitzConst hd hY f z).trans
    (mul_le_mul_of_nonneg_right
      (MeasureTheory.QuasiMetric.minDistLipschitzConst_le_of_forall hL hf)
      ((isPBanachSpace hd).norm_nonneg z))

/-- Uniqueness in the universal property: any bounded linear operator `T : LipschitzFreeP p d o
→ₗ[ℝ] Y` satisfying `∀ x, T (delta x) = f x` equals `lift hd hY f`. -/
theorem lift_unique {Y : Type w} [AddCommGroup Y] [Module ℝ Y] [Norm Y]
    (hd : Metric.IsPMetric p d) (hY : IsPBanachSpace Y p) {f : M → Y}
    {T : LipschitzFreeP p d o →ₗ[ℝ] Y} (hTbdd : ∃ C ≥ 0, ∀ z, ‖T z‖ ≤ C * ‖z‖)
    (hTdelta : ∀ x : M, T (delta x) = f x) :
    T = lift (o := o) hd hY f := by
  have hfo : f o = 0 := by rw [← hTdelta o, delta_root, map_zero]
  obtain ⟨C, hC, hCb⟩ := hTbdd
  have hf : ∃ L : ℝ,
      MeasureTheory.QuasiMetric.IsDistLipschitzWith d (fun u v : Y ↦ ‖u - v‖) L f := by
    refine ⟨C, MeasureTheory.QuasiMetric.isDistLipschitzWith_iff.mpr ⟨hC, fun x y ↦ ?_⟩⟩
    rw [← hTdelta x, ← hTdelta y, ← map_sub]
    calc ‖T (delta x - delta y)‖ ≤ C * ‖(delta x - delta y : LipschitzFreeP p d o)‖ :=
          hCb (delta x - delta y)
      _ = C * d x y := by rw [norm_delta_sub hd]
  refine linearMap_eq_of_eq_ofMolecular hd hY ⟨C, hC, hCb⟩
    ⟨MeasureTheory.QuasiMetric.minDistLipschitzConst d (fun u v : Y ↦ ‖u - v‖) f,
      MeasureTheory.QuasiMetric.minDistLipschitzConst_nonneg _ _ _,
      norm_lift_le_minDistLipschitzConst hd hY f⟩ (fun μ ↦ ?_)
  rw [lift_ofMolecular hd hY hfo hf]
  have hlin : T.comp ofMolecular = MolecularSpace.lift f :=
    (MolecularSpace.basisOfNe p d o).ext fun u ↦ by simp [hTdelta, hfo]
  exact LinearMap.congr_fun hlin μ

/-- **Canonical linearization** `L_f : LipschitzFreeP p dM oM →ₗ[ℝ] LipschitzFreeP p dN oN` of a
map `f : M → N`, obtained by applying the universal property `lift` to `delta ∘ f`. -/
noncomputable def canonicalLinearization {N : Type v} {dN : N → N → ℝ} {oN : N}
    (hdM : Metric.IsPMetric p d) (hdN : Metric.IsPMetric p dN) (f : M → N) :
    LipschitzFreeP p d o →ₗ[ℝ] LipschitzFreeP p dN oN :=
  lift hdM (isPBanachSpace hdN) (fun x ↦ delta (f x))

/-- Defining equation for `canonicalLinearization`. -/
theorem canonicalLinearization_def {N : Type v} {dN : N → N → ℝ} {oN : N}
    (hdM : Metric.IsPMetric p d) (hdN : Metric.IsPMetric p dN) (f : M → N) :
    canonicalLinearization (o := o) (oN := oN) hdM hdN f =
      lift hdM (isPBanachSpace hdN) (fun x ↦ delta (f x)) := by rfl

private lemma isDistLipschitz_delta_comp_iff {N : Type v} {dN : N → N → ℝ} {oN : N}
    (hdN : Metric.IsPMetric p dN) (f : M → N) (L : ℝ) :
    MeasureTheory.QuasiMetric.IsDistLipschitzWith d
        (fun u v : LipschitzFreeP p dN oN ↦ ‖u - v‖) L (fun x ↦ delta (f x)) ↔
      MeasureTheory.QuasiMetric.IsDistLipschitzWith d dN L f := by
  simp only [MeasureTheory.QuasiMetric.isDistLipschitzWith_iff, norm_delta_sub hdN]

private lemma minDistLipschitzConst_delta_comp {N : Type v} {dN : N → N → ℝ} {oN : N}
    (hdN : Metric.IsPMetric p dN) (f : M → N) :
    MeasureTheory.QuasiMetric.minDistLipschitzConst d
        (fun u v : LipschitzFreeP p dN oN ↦ ‖u - v‖) (fun x ↦ delta (f x)) =
      MeasureTheory.QuasiMetric.minDistLipschitzConst d dN f := by
  simp only [MeasureTheory.QuasiMetric.minDistLipschitzConst_def,
    MeasureTheory.QuasiMetric.isDistLipschitzWith_iff, norm_delta_sub hdN]

/-- `canonicalLinearization hdM hdN f (delta x) = delta (f x)` when `f o = oN` and `f` is
Lipschitz. -/
theorem canonicalLinearization_delta {N : Type v} {dN : N → N → ℝ} {oN : N}
    (hdM : Metric.IsPMetric p d) (hdN : Metric.IsPMetric p dN) {f : M → N}
    (hfo : f o = oN) (hf : ∃ L, MeasureTheory.QuasiMetric.IsDistLipschitzWith d dN L f) (x : M) :
    canonicalLinearization (o := o) (oN := oN) hdM hdN f (delta x) = delta (f x) :=
  lift_delta hdM (isPBanachSpace hdN) (by rw [hfo, delta_root])
    (let ⟨L, hL⟩ := hf; ⟨L, (isDistLipschitz_delta_comp_iff hdN f L).mpr hL⟩) x

/-- `canonicalLinearization hdM hdN f` agrees with `ofMolecular ∘ MolecularSpace.map f` on
`ofMolecular`. -/
theorem canonicalLinearization_ofMolecular {N : Type v} {dN : N → N → ℝ} {oN : N}
    (hdM : Metric.IsPMetric p d) (hdN : Metric.IsPMetric p dN) {f : M → N}
    (hfo : f o = oN) (hf : ∃ L, MeasureTheory.QuasiMetric.IsDistLipschitzWith d dN L f)
    (μ : MolecularSpace p d o) :
    canonicalLinearization (o := o) (oN := oN) hdM hdN f (ofMolecular μ) =
      ofMolecular (MolecularSpace.map (oN := oN) f μ) := by
  rw [canonicalLinearization_def,
    lift_ofMolecular hdM (isPBanachSpace hdN) (by rw [hfo, delta_root])
      (let ⟨L, hL⟩ := hf; ⟨L, (isDistLipschitz_delta_comp_iff hdN f L).mpr hL⟩)]
  have hlin : MolecularSpace.lift (p := p) (d := d) (o := o)
        (fun x ↦ (delta (f x) : LipschitzFreeP p dN oN)) =
      ofMolecular.comp (MolecularSpace.map (oN := oN) f) :=
    (MolecularSpace.basisOfNe p d o).ext fun u ↦ by simp [hfo, MolecularSpace.map_delta_of_eq f hfo]
  exact LinearMap.congr_fun hlin μ

/-- Optimal norm bound for `canonicalLinearization`:
`‖canonicalLinearization hdM hdN f z‖ ≤ minDistLipschitzConst d dN f * ‖z‖`. -/
theorem norm_canonicalLinearization_le_minDistLipschitzConst {N : Type v} {dN : N → N → ℝ} {oN : N}
    (hdM : Metric.IsPMetric p d) (hdN : Metric.IsPMetric p dN) (f : M → N)
    (z : LipschitzFreeP p d o) :
    ‖canonicalLinearization (o := o) (oN := oN) hdM hdN f z‖ ≤
      MeasureTheory.QuasiMetric.minDistLipschitzConst d dN f * ‖z‖ := by
  rw [canonicalLinearization_def, ← minDistLipschitzConst_delta_comp (oN := oN) hdN f]
  exact norm_lift_le_minDistLipschitzConst hdM (isPBanachSpace hdN) _ z

/-- Explicit norm bound for `canonicalLinearization` from any Lipschitz constant `L ≥ 0`. -/
theorem norm_canonicalLinearization_le {N : Type v} {dN : N → N → ℝ} {oN : N}
    (hdM : Metric.IsPMetric p d) (hdN : Metric.IsPMetric p dN) {L : ℝ} (hL : 0 ≤ L)
    {f : M → N} (hf : ∀ x y : M, dN (f x) (f y) ≤ L * d x y) (z : LipschitzFreeP p d o) :
    ‖canonicalLinearization (o := o) (oN := oN) hdM hdN f z‖ ≤ L * ‖z‖ :=
  (norm_canonicalLinearization_le_minDistLipschitzConst hdM hdN f z).trans
    (mul_le_mul_of_nonneg_right
      (MeasureTheory.QuasiMetric.minDistLipschitzConst_le_of_forall hL hf)
      ((isPBanachSpace hdM).norm_nonneg z))

/-- **Exact operator norm of `canonicalLinearization`**: for any pointed Lipschitz map `f : M → N`
(`f o = oN`), the unit-ball supremum of `‖canonicalLinearization hdM hdN f z‖` equals
`MeasureTheory.QuasiMetric.minDistLipschitzConst d dN f`. -/
theorem opNorm_canonicalLinearization_eq_minDistLipschitzConst {N : Type v} {dN : N → N → ℝ}
    {oN : N} (hdM : Metric.IsPMetric p d) (hdN : Metric.IsPMetric p dN) {f : M → N}
    (hfo : f o = oN) (hf : ∃ L, MeasureTheory.QuasiMetric.IsDistLipschitzWith d dN L f) :
    sSup {r : ℝ | ∃ z : LipschitzFreeP p d o, ‖z‖ ≤ 1 ∧
        r = ‖canonicalLinearization (o := o) (oN := oN) hdM hdN f z‖} =
      MeasureTheory.QuasiMetric.minDistLipschitzConst d dN f := by
  let S : Set ℝ := {r : ℝ | ∃ z : LipschitzFreeP p d o, ‖z‖ ≤ 1 ∧
    r = ‖canonicalLinearization (o := o) (oN := oN) hdM hdN f z‖}
  have hS0 : (0 : ℝ) ∈ S :=
    ⟨0, by rw [(isPBanachSpace hdM).norm_zero]; exact zero_le_one,
      by rw [map_zero, (isPBanachSpace hdN).norm_zero]⟩
  have hSbdd : ∀ r ∈ S, r ≤ MeasureTheory.QuasiMetric.minDistLipschitzConst d dN f := by
    rintro _ ⟨z, hz, rfl⟩
    exact (norm_canonicalLinearization_le_minDistLipschitzConst hdM hdN f z).trans
      (mul_le_of_le_one_right
        (MeasureTheory.QuasiMetric.minDistLipschitzConst_nonneg d dN f) hz)
  refine le_antisymm (csSup_le ⟨0, hS0⟩ hSbdd) ?_
  have hsup_nonneg : 0 ≤ sSup S :=
    le_csSup ⟨MeasureTheory.QuasiMetric.minDistLipschitzConst d dN f, hSbdd⟩ hS0
  refine MeasureTheory.QuasiMetric.minDistLipschitzConst_le_of_forall hsup_nonneg fun x y ↦ ?_
  by_cases hxy : x = y
  · subst hxy; rw [hdN.self, hdM.self, mul_zero]
  · have hdpos : 0 < d x y := hdM.pos_of_ne hxy
    have hle := le_csSup ⟨MeasureTheory.QuasiMetric.minDistLipschitzConst d dN f, hSbdd⟩
      ⟨atom x y, (norm_atom hdM hxy).le, rfl⟩
    have heval : ‖canonicalLinearization (o := o) (oN := oN) hdM hdN f (atom x y)‖ =
        (d x y)⁻¹ * dN (f x) (f y) := by
      rw [atom_of_ne hxy, map_smul, map_sub, canonicalLinearization_delta hdM hdN hfo hf x,
        canonicalLinearization_delta hdM hdN hfo hf y, (isPBanachSpace hdN).norm_smul,
        abs_inv, abs_of_pos hdpos, norm_delta_sub hdN]
    rw [heval] at hle
    simpa only [mul_comm (d x y)] using (inv_mul_le_iff₀ hdpos).mp hle

/-- Functoriality: `canonicalLinearization hdM hdM id = LinearMap.id`. -/
@[simp] theorem canonicalLinearization_id (hdM : Metric.IsPMetric p d) :
    canonicalLinearization (o := o) (oN := o) hdM hdM id = LinearMap.id :=
  (lift_unique (o := o) hdM (isPBanachSpace hdM) (T := LinearMap.id)
    ⟨1, zero_le_one, fun z ↦ by simp⟩ (fun _ ↦ rfl)).symm

/-- Functoriality: `canonicalLinearization hdM hdP (g ∘ f) = L_g ∘ L_f` for pointed Lipschitz
maps `f : M → N` and `g : N → P`. -/
theorem canonicalLinearization_comp {N : Type v} {P : Type w}
    {dN : N → N → ℝ} {oN : N} {dP : P → P → ℝ} {oP : P}
    (hdM : Metric.IsPMetric p d) (hdN : Metric.IsPMetric p dN) (hdP : Metric.IsPMetric p dP)
    {f : M → N} {g : N → P} (hfo : f o = oN) (hgo : g oN = oP)
    (hf : ∃ L₁, MeasureTheory.QuasiMetric.IsDistLipschitzWith d dN L₁ f)
    (hg : ∃ L₂, MeasureTheory.QuasiMetric.IsDistLipschitzWith dN dP L₂ g) :
    canonicalLinearization (o := o) (oN := oP) hdM hdP (g ∘ f) =
      (canonicalLinearization (o := oN) (oN := oP) hdN hdP g).comp
        (canonicalLinearization (o := o) (oN := oN) hdM hdN f) := by
  symm
  refine lift_unique hdM (isPBanachSpace hdP) ?_ fun x ↦ ?_
  · refine ⟨MeasureTheory.QuasiMetric.minDistLipschitzConst dN dP g *
        MeasureTheory.QuasiMetric.minDistLipschitzConst d dN f,
      mul_nonneg (MeasureTheory.QuasiMetric.minDistLipschitzConst_nonneg _ _ _)
        (MeasureTheory.QuasiMetric.minDistLipschitzConst_nonneg _ _ _), fun z ↦ ?_⟩
    exact (norm_canonicalLinearization_le_minDistLipschitzConst hdN hdP g _).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (norm_canonicalLinearization_le_minDistLipschitzConst hdM hdN f z)
        (MeasureTheory.QuasiMetric.minDistLipschitzConst_nonneg _ _ _))
  · simp only [LinearMap.coe_comp, Function.comp_apply,
      canonicalLinearization_delta hdM hdN hfo hf x,
      canonicalLinearization_delta hdN hdP hgo hg (f x)]

/-- **Basepoint-shift linear isometric equivalence** `changeRoot hd o' : LipschitzFreeP p d o ≃ₗ[ℝ]
LipschitzFreeP p d o'`, sending `delta x ↦ delta x - delta o`. -/
noncomputable def changeRoot (hd : Metric.IsPMetric p d) (o' : M) :
    LipschitzFreeP p d o ≃ₗ[ℝ] LipschitzFreeP p d o' := by
  let fwd : LipschitzFreeP p d o →ₗ[ℝ] LipschitzFreeP p d o' :=
    lift hd (isPBanachSpace hd) (fun x ↦ delta x - delta o)
  let bwd : LipschitzFreeP p d o' →ₗ[ℝ] LipschitzFreeP p d o :=
    lift hd (isPBanachSpace hd) (fun x ↦ delta x - delta o')
  have hlip : ∀ a b : M, ∃ L, MeasureTheory.QuasiMetric.IsDistLipschitzWith d
      (fun u v : LipschitzFreeP p d b ↦ ‖u - v‖) L (fun x ↦ delta x - delta a) := fun a b ↦
    ⟨1, MeasureTheory.QuasiMetric.isDistLipschitzWith_iff.mpr ⟨zero_le_one, fun x y ↦ by
      rw [sub_sub_sub_cancel_right, norm_delta_sub hd, one_mul]⟩⟩
  have hnorm : ∀ a b : M, ∀ z : LipschitzFreeP p d a,
      ‖lift hd (isPBanachSpace (o := b) hd) (fun x ↦ delta x - delta a) z‖ ≤ 1 * ‖z‖ := fun a b ↦
    norm_lift_le hd (isPBanachSpace hd) zero_le_one fun x y ↦ by
      rw [sub_sub_sub_cancel_right, norm_delta_sub hd, one_mul]
  refine LinearEquiv.ofLinearMap fwd bwd ?_ ?_
  · refine linearMap_eq_of_eq_ofMolecular hd (isPBanachSpace hd)
      ⟨1, zero_le_one, fun z ↦ (hnorm o o' (bwd z)).trans (by simpa using hnorm o' o z)⟩
      ⟨1, zero_le_one, fun z ↦ by simp⟩ fun μ ↦ ?_
    have hcomp : (fwd.comp bwd).comp ofMolecular = ofMolecular :=
      (MolecularSpace.basisOfNe p d o').ext fun u ↦ by
        simp only [LinearMap.coe_comp, Function.comp_apply, MolecularSpace.basisOfNe_apply,
          ofMolecular_delta, bwd, fwd]
        rw [lift_delta hd (isPBanachSpace hd) (sub_self _) (hlip o' o) u.val, map_sub,
          lift_delta hd (isPBanachSpace hd) (sub_self _) (hlip o o') u.val,
          lift_delta hd (isPBanachSpace hd) (sub_self _) (hlip o o') o', delta_root,
          zero_sub, sub_neg_eq_add, sub_add_cancel]
    exact LinearMap.congr_fun hcomp μ
  · refine linearMap_eq_of_eq_ofMolecular hd (isPBanachSpace hd)
      ⟨1, zero_le_one, fun z ↦ (hnorm o' o (fwd z)).trans (by simpa using hnorm o o' z)⟩
      ⟨1, zero_le_one, fun z ↦ by simp⟩ fun μ ↦ ?_
    have hcomp : (bwd.comp fwd).comp ofMolecular = ofMolecular :=
      (MolecularSpace.basisOfNe p d o).ext fun u ↦ by
        simp only [LinearMap.coe_comp, Function.comp_apply, MolecularSpace.basisOfNe_apply,
          ofMolecular_delta, bwd, fwd]
        rw [lift_delta hd (isPBanachSpace hd) (sub_self _) (hlip o o') u.val, map_sub,
          lift_delta hd (isPBanachSpace hd) (sub_self _) (hlip o' o) u.val,
          lift_delta hd (isPBanachSpace hd) (sub_self _) (hlip o' o) o, delta_root,
          zero_sub, sub_neg_eq_add, sub_add_cancel]
    exact LinearMap.congr_fun hcomp μ

private lemma changeRoot_toLinearMap (hd : Metric.IsPMetric p d) (o' : M) :
    (changeRoot (o := o) hd o').toLinearMap =
      lift hd (isPBanachSpace hd) (fun x ↦ delta x - delta o) := rfl

private lemma changeRoot_symm_toLinearMap (hd : Metric.IsPMetric p d) (o' : M) :
    (changeRoot (o := o) hd o').symm.toLinearMap =
      lift hd (isPBanachSpace hd) (fun x ↦ delta x - delta o') := rfl

/-- Applying `changeRoot` to a pointed Dirac element `delta x` gives `delta x - delta o`. -/
@[simp] theorem changeRoot_delta (hd : Metric.IsPMetric p d) (o' x : M) :
    changeRoot (o := o) hd o' (delta x) = delta x - delta o := by
  have hlip : ∃ L, MeasureTheory.QuasiMetric.IsDistLipschitzWith d
      (fun u v : LipschitzFreeP p d o' ↦ ‖u - v‖) L (fun z ↦ delta z - delta o) :=
    ⟨1, MeasureTheory.QuasiMetric.isDistLipschitzWith_iff.mpr ⟨zero_le_one, fun u v ↦ by
      rw [sub_sub_sub_cancel_right, norm_delta_sub hd, one_mul]⟩⟩
  rw [← LinearEquiv.coe_toLinearMap, changeRoot_toLinearMap hd o']
  exact lift_delta hd (isPBanachSpace hd) (sub_self _) hlip x

/-- `changeRoot` fixes every difference `delta x - delta y`. -/
@[simp] theorem changeRoot_delta_sub (hd : Metric.IsPMetric p d) (o' x y : M) :
    changeRoot (o := o) hd o' (delta x - delta y) = delta x - delta y := by
  rw [map_sub, changeRoot_delta, changeRoot_delta, sub_sub_sub_cancel_right]

/-- `changeRoot` agrees with `MolecularSpace.changeRoot` on `ofMolecular`. -/
theorem changeRoot_ofMolecular (hd : Metric.IsPMetric p d) (o' : M) (μ : MolecularSpace p d o) :
    changeRoot (o := o) hd o' (ofMolecular μ) =
      ofMolecular (MolecularSpace.changeRoot o' μ) := by
  have hlin : (changeRoot (o := o) hd o').toLinearMap.comp ofMolecular =
      ofMolecular.comp (MolecularSpace.changeRoot o').toLinearMap :=
    (MolecularSpace.basisOfNe p d o).ext fun u ↦ by
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap,
        MolecularSpace.basisOfNe_apply, ofMolecular_delta, changeRoot_delta hd o' u.val]
      have hcr : MolecularSpace.changeRoot (p := p) (d := d) (o := o) o'
          (MolecularSpace.delta u.val) = MolecularSpace.delta u.val - MolecularSpace.delta o := by
        have h := MolecularSpace.changeRoot_delta_sub (p := p) (d := d) (o := o) o' u.val o
        rwa [MolecularSpace.delta_root, sub_zero] at h
      rw [hcr, map_sub, ofMolecular_delta, ofMolecular_delta]
  exact LinearMap.congr_fun hlin μ

/-- `changeRoot` preserves the `p`-norm isometrically. -/
@[simp] theorem norm_changeRoot (hd : Metric.IsPMetric p d) (o' : M) (z : LipschitzFreeP p d o) :
    ‖changeRoot (o := o) hd o' z‖ = ‖z‖ := by
  have hfwd : ∀ w : LipschitzFreeP p d o, ‖changeRoot (o := o) hd o' w‖ ≤ ‖w‖ := fun w ↦ by
    rw [← LinearEquiv.coe_toLinearMap, changeRoot_toLinearMap hd o']
    simpa only [one_mul] using norm_lift_le hd (isPBanachSpace hd) zero_le_one
      (fun x y ↦ by rw [sub_sub_sub_cancel_right, norm_delta_sub hd, one_mul]) w
  have hbwd : ∀ w : LipschitzFreeP p d o', ‖(changeRoot (o := o) hd o').symm w‖ ≤ ‖w‖ := fun w ↦ by
    rw [← LinearEquiv.coe_toLinearMap, changeRoot_symm_toLinearMap hd o']
    simpa only [one_mul] using norm_lift_le hd (isPBanachSpace hd) zero_le_one
      (fun x y ↦ by rw [sub_sub_sub_cancel_right, norm_delta_sub hd, one_mul]) w
  exact le_antisymm (hfwd z)
    (by simpa only [LinearEquiv.symm_apply_apply] using hbwd (changeRoot (o := o) hd o' z))

/-- Compatibility of `changeRoot` with `canonicalLinearization`: shifting basepoint from `o` to
`o'` in `M` and from `f o` to `f o'` in `N` commutes with `canonicalLinearization`. -/
theorem changeRoot_comp_canonicalLinearization {N : Type v} {dN : N → N → ℝ}
    (hdM : Metric.IsPMetric p d) (hdN : Metric.IsPMetric p dN)
    {f : M → N} (hf : ∃ L, MeasureTheory.QuasiMetric.IsDistLipschitzWith d dN L f)
    (o' : M) :
    (changeRoot (o := f o) hdN (f o')).toLinearMap.comp
        (canonicalLinearization (o := o) (oN := f o) hdM hdN f) =
      (canonicalLinearization (o := o') (oN := f o') hdM hdN f).comp
        (changeRoot (o := o) hdM o').toLinearMap := by
  let L := MeasureTheory.QuasiMetric.minDistLipschitzConst d dN f
  have hL : 0 ≤ L := MeasureTheory.QuasiMetric.minDistLipschitzConst_nonneg d dN f
  refine linearMap_eq_of_eq_ofMolecular hdM (isPBanachSpace hdN)
    ⟨L, hL, fun z ↦ by
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap,
        norm_changeRoot hdN]
      exact norm_canonicalLinearization_le_minDistLipschitzConst hdM hdN f z⟩
    ⟨L, hL, fun z ↦ by
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap]
      simpa only [norm_changeRoot hdM] using
        norm_canonicalLinearization_le_minDistLipschitzConst hdM hdN f
          (changeRoot (o := o) hdM o' z)⟩
    fun μ ↦ ?_
  have hlin :
      ((changeRoot (o := f o) hdN (f o')).toLinearMap.comp
        (canonicalLinearization (o := o) (oN := f o) hdM hdN f)).comp ofMolecular =
      ((canonicalLinearization (o := o') (oN := f o') hdM hdN f).comp
        (changeRoot (o := o) hdM o').toLinearMap).comp ofMolecular :=
    (MolecularSpace.basisOfNe p d o).ext fun u ↦ by
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap,
        MolecularSpace.basisOfNe_apply, ofMolecular_delta,
        canonicalLinearization_delta hdM hdN rfl hf, changeRoot_delta, map_sub]
  exact LinearMap.congr_fun hlin μ

end UniversalAndLinearization

/-! ### 6. Subspace Inclusion Linearization, Projections, and Retractions -/

section SubspaceInclusion

variable {p : ℝ} {M : Type u} {d : M → M → ℝ} {o : M}

/-- The canonical inclusion linearization
`L_j : LipschitzFreeP p (fun u v : S ↦ d u.1 v.1) ⟨o, ho⟩ →ₗ[ℝ] LipschitzFreeP p d o`
associated to a subset `S : Set M` containing the basepoint `o`. -/
noncomputable def inclusionLinearization (hd : Metric.IsPMetric p d) (S : Set M) (ho : o ∈ S) :
    LipschitzFreeP p (fun u v : S ↦ d u.val v.val) ⟨o, ho⟩ →ₗ[ℝ] LipschitzFreeP p d o :=
  canonicalLinearization (hd.restrict S) hd Subtype.val

/-- Defining equation for `inclusionLinearization`. -/
theorem inclusionLinearization_def (hd : Metric.IsPMetric p d) (S : Set M) (ho : o ∈ S) :
    inclusionLinearization hd S ho =
      canonicalLinearization (hd.restrict S) hd Subtype.val := by rfl

/-- Applying `inclusionLinearization` to `delta x` (`x : S`) yields `delta x.1`. -/
@[simp] theorem inclusionLinearization_delta (hd : Metric.IsPMetric p d) (S : Set M) (ho : o ∈ S)
    (x : S) :
    inclusionLinearization hd S ho (delta x) = delta x.val := by
  rw [inclusionLinearization_def]
  exact canonicalLinearization_delta (hd.restrict S) hd rfl
    ⟨1, MeasureTheory.QuasiMetric.isDistLipschitzWith_iff.mpr
      ⟨zero_le_one, fun _ _ ↦ by simp⟩⟩ x

/-- `inclusionLinearization` agrees with `ofMolecular ∘ MolecularSpace.map Subtype.val`. -/
theorem inclusionLinearization_ofMolecular (hd : Metric.IsPMetric p d) (S : Set M) (ho : o ∈ S)
    (μ : MolecularSpace p (fun u v : S ↦ d u.val v.val) ⟨o, ho⟩) :
    inclusionLinearization hd S ho (ofMolecular μ) =
      ofMolecular (MolecularSpace.map (dN := d) (oN := o) Subtype.val μ) := by
  rw [inclusionLinearization_def]
  exact canonicalLinearization_ofMolecular (hd.restrict S) hd rfl
    ⟨1, MeasureTheory.QuasiMetric.isDistLipschitzWith_iff.mpr
      ⟨zero_le_one, fun _ _ ↦ by simp⟩⟩ μ

/-- `inclusionLinearization` is always a contraction (`‖L_j z‖ ≤ ‖z‖`). -/
theorem norm_inclusionLinearization_le (hd : Metric.IsPMetric p d) (S : Set M) (ho : o ∈ S)
    (z : LipschitzFreeP p (fun u v : S ↦ d u.val v.val) ⟨o, ho⟩) :
    ‖inclusionLinearization hd S ho z‖ ≤ ‖z‖ := by
  rw [inclusionLinearization_def]
  simpa only [one_mul] using
    norm_canonicalLinearization_le (hd.restrict S) hd zero_le_one (fun _ _ ↦ by simp) z

/-- Density equivalence for `p`-amenability / isomorphic embedding bounds: `L_j` satisfies the
lower norm bound `∀ z, ‖z‖ ≤ C * ‖L_j z‖` on all of `LipschitzFreeP(S)` if and only if the same
bound holds on the dense molecular subspace `MolecularSpace(S)`. -/
theorem bound_inclusionLinearization_iff (hd : Metric.IsPMetric p d) (S : Set M) (ho : o ∈ S)
    {C : ℝ} (hC : 0 ≤ C) :
    (∀ z : LipschitzFreeP p (fun u v : S ↦ d u.val v.val) ⟨o, ho⟩,
      ‖z‖ ≤ C * ‖inclusionLinearization hd S ho z‖) ↔
    (∀ μ : MolecularSpace p (fun u v : S ↦ d u.val v.val) ⟨o, ho⟩,
      ‖μ‖ ≤ C * ‖MolecularSpace.map (dN := d) (oN := o) Subtype.val μ‖) := by
  refine ⟨fun h μ ↦ ?_, fun h z ↦ ?_⟩
  · have hμ := h (ofMolecular μ)
    rwa [norm_ofMolecular (hd.restrict S), inclusionLinearization_ofMolecular hd S ho,
      norm_ofMolecular hd] at hμ
  · have hFS := isPBanachSpace (o := ⟨o, ho⟩) (hd.restrict S)
    have hFM := isPBanachSpace (o := o) hd
    refine rpow_le_cancel (hFS.norm_nonneg z) (mul_nonneg hC (hFM.norm_nonneg _)) hd.pos ?_
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hKpos : 0 < 1 + C ^ p := by linarith [Real.rpow_nonneg hC p]
    have hδ : 0 < (ε / (1 + C ^ p)) ^ (1 / p) :=
      Real.rpow_pos_of_pos (div_pos hε hKpos) _
    obtain ⟨μ, hμ⟩ := dense_range_ofMolecular (hd.restrict S) z _ hδ
    have hμp : ‖z - ofMolecular μ‖ ^ p ≤ ε / (1 + C ^ p) := by
      have hlt := Real.rpow_lt_rpow (hFS.norm_nonneg _) hμ hd.pos
      rw [← Real.rpow_mul (div_pos hε hKpos).le, one_div_mul_cancel hd.pos.ne',
        Real.rpow_one] at hlt
      exact hlt.le
    have h1 : ‖z‖ ^ p ≤ ‖ofMolecular μ‖ ^ p + ‖z - ofMolecular μ‖ ^ p := by
      conv_lhs => rw [show z = ofMolecular μ + (z - ofMolecular μ) by abel]
      exact hFS.norm_add_rpow_le (ofMolecular μ) (z - ofMolecular μ)
    have h2 :
        ‖ofMolecular μ‖ ^ p ≤ (C * ‖inclusionLinearization hd S ho (ofMolecular μ)‖) ^ p := by
      refine Real.rpow_le_rpow (hFS.norm_nonneg _) ?_ hd.pos.le
      rw [norm_ofMolecular (hd.restrict S), inclusionLinearization_ofMolecular hd S ho,
        norm_ofMolecular hd]
      exact h μ
    have h3 : ‖inclusionLinearization hd S ho (ofMolecular μ)‖ ^ p ≤
        ‖inclusionLinearization hd S ho z‖ ^ p + ‖z - ofMolecular μ‖ ^ p := by
      rw [show inclusionLinearization hd S ho (ofMolecular μ) =
          inclusionLinearization hd S ho z +
            -(inclusionLinearization hd S ho (z - ofMolecular μ)) by rw [map_sub]; abel]
      calc ‖inclusionLinearization hd S ho z +
              -(inclusionLinearization hd S ho (z - ofMolecular μ))‖ ^ p
          ≤ ‖inclusionLinearization hd S ho z‖ ^ p +
              ‖-(inclusionLinearization hd S ho (z - ofMolecular μ))‖ ^ p :=
            hFM.norm_add_rpow_le _ _
        _ = ‖inclusionLinearization hd S ho z‖ ^ p +
              ‖inclusionLinearization hd S ho (z - ofMolecular μ)‖ ^ p := by rw [hFM.norm_neg]
        _ ≤ ‖inclusionLinearization hd S ho z‖ ^ p + ‖z - ofMolecular μ‖ ^ p :=
            add_le_add_right (Real.rpow_le_rpow (hFM.norm_nonneg _)
              (norm_inclusionLinearization_le hd S ho _) hd.pos.le) _
    calc ‖z‖ ^ p
        ≤ ‖ofMolecular μ‖ ^ p + ‖z - ofMolecular μ‖ ^ p := h1
      _ ≤ C ^ p * ‖inclusionLinearization hd S ho (ofMolecular μ)‖ ^ p +
            ‖z - ofMolecular μ‖ ^ p := by
          rw [Real.mul_rpow hC (hFM.norm_nonneg _)] at h2; linarith
      _ ≤ C ^ p * (‖inclusionLinearization hd S ho z‖ ^ p + ‖z - ofMolecular μ‖ ^ p) +
            ‖z - ofMolecular μ‖ ^ p := by gcongr
      _ = C ^ p * ‖inclusionLinearization hd S ho z‖ ^ p +
            (1 + C ^ p) * ‖z - ofMolecular μ‖ ^ p := by ring
      _ ≤ (C * ‖inclusionLinearization hd S ho z‖) ^ p +
            (1 + C ^ p) * (ε / (1 + C ^ p)) := by
          rw [Real.mul_rpow hC (hFM.norm_nonneg _)]; gcongr
      _ = (C * ‖inclusionLinearization hd S ho z‖) ^ p + ε := by
          rw [mul_div_cancel₀ _ hKpos.ne']

/-- **Projection and isomorphic embedding from a Lipschitz extension of `delta_S`**: if `delta_S`
admits a `C`-Lipschitz extension `r : M → LipschitzFreeP p (d|_S) ⟨o, ho⟩` (`0 ≤ C`), then
`P := lift hd (isPBanachSpace hdS) r` is a bounded linear left inverse to `inclusionLinearization`
of norm at most `C`, so `inclusionLinearization` is injective and satisfies `‖z‖ ≤ C * ‖L_j z‖`. -/
theorem exists_projection_and_bound_of_lipschitz_extension_delta
    (hd : Metric.IsPMetric p d) (S : Set M) (ho : o ∈ S) {C : ℝ} (hC : 0 ≤ C)
    {r : M → LipschitzFreeP p (fun u v : S ↦ d u.val v.val) ⟨o, ho⟩}
    (hr_ext : ∀ x : S, r x.val = delta x)
    (hr_lip : ∀ x y : M, ‖r x - r y‖ ≤ C * d x y) :
    ∃ P : LipschitzFreeP p d o →ₗ[ℝ] LipschitzFreeP p (fun u v : S ↦ d u.val v.val) ⟨o, ho⟩,
      P.comp (inclusionLinearization hd S ho) = LinearMap.id ∧
      (∀ w : LipschitzFreeP p d o, ‖P w‖ ≤ C * ‖w‖) ∧
      (∀ z : LipschitzFreeP p (fun u v : S ↦ d u.val v.val) ⟨o, ho⟩,
        ‖z‖ ≤ C * ‖inclusionLinearization hd S ho z‖) ∧
      Function.Injective (inclusionLinearization hd S ho) := by
  have hdS := hd.restrict S
  have hFS := isPBanachSpace (o := ⟨o, ho⟩) hdS
  let P := lift (o := o) hd hFS r
  have hro : r o = 0 := by simpa only [delta_root] using hr_ext ⟨o, ho⟩
  have hrlip : ∃ L, MeasureTheory.QuasiMetric.IsDistLipschitzWith d
      (fun u v : LipschitzFreeP p (fun u v : S ↦ d u.val v.val) ⟨o, ho⟩ ↦ ‖u - v‖) L r :=
    ⟨C, MeasureTheory.QuasiMetric.isDistLipschitzWith_iff.mpr ⟨hC, hr_lip⟩⟩
  have hPnorm : ∀ w : LipschitzFreeP p d o, ‖P w‖ ≤ C * ‖w‖ := norm_lift_le hd hFS hC hr_lip
  have hcomp : P.comp (inclusionLinearization hd S ho) = LinearMap.id := by
    have hcomp_id : P.comp (inclusionLinearization hd S ho) =
        lift (o := ⟨o, ho⟩) hdS hFS delta := by
      refine lift_unique hdS hFS ?_ fun x ↦ ?_
      · exact ⟨C, hC, fun z ↦ (hPnorm _).trans
          (mul_le_mul_of_nonneg_left (norm_inclusionLinearization_le hd S ho z) hC)⟩
      · simp only [LinearMap.coe_comp, Function.comp_apply, inclusionLinearization_delta, P]
        rw [lift_delta hd hFS hro hrlip x.val, hr_ext x]
    rw [hcomp_id]
    exact (lift_unique (o := ⟨o, ho⟩) hdS hFS
      (T := LinearMap.id) ⟨1, zero_le_one, fun z ↦ by simp⟩ (fun _ ↦ rfl)).symm
  have hbound : ∀ z : LipschitzFreeP p (fun u v : S ↦ d u.val v.val) ⟨o, ho⟩,
      ‖z‖ ≤ C * ‖inclusionLinearization hd S ho z‖ := fun z ↦ by
    have hz : P (inclusionLinearization hd S ho z) = z := LinearMap.congr_fun hcomp z
    simpa only [hz] using hPnorm (inclusionLinearization hd S ho z)
  exact ⟨P, hcomp, hPnorm, hbound, Function.LeftInverse.injective (LinearMap.congr_fun hcomp)⟩

/-- If `C > 0` and `delta_S` admits a `C`-Lipschitz extension `r : M → LipschitzFreeP p (d|_S)
⟨o, ho⟩`, then `inclusionLinearization hd S ho` is a `C`-linear isomorphic embedding. -/
theorem isLinearIsomorphicEmbeddingWith_inclusionLinearization_of_lipschitz_extension_delta
    (hd : Metric.IsPMetric p d) (S : Set M) (ho : o ∈ S) {C : ℝ} (hC : 0 < C)
    {r : M → LipschitzFreeP p (fun u v : S ↦ d u.val v.val) ⟨o, ho⟩}
    (hr_ext : ∀ x : S, r x.val = delta x)
    (hr_lip : ∀ x y : M, ‖r x - r y‖ ≤ C * d x y) :
    IsLinearIsomorphicEmbeddingWith C (inclusionLinearization hd S ho) := by
  obtain ⟨_, _, _, hbound, _⟩ :=
    exists_projection_and_bound_of_lipschitz_extension_delta hd S ho hC.le hr_ext hr_lip
  rw [isLinearIsomorphicEmbeddingWith_iff]
  refine ⟨C⁻¹, 1, inv_pos.mpr hC, zero_lt_one, by rw [div_inv_eq_mul, one_mul], fun z ↦ ?_⟩
  refine ⟨(inv_mul_le_iff₀ hC).mpr (hbound z),
    by simpa only [one_mul] using norm_inclusionLinearization_le hd S ho z⟩

/-- **Lipschitz retraction corollary**: if `r : M → M` is a `C`-Lipschitz set retraction onto
`S : Set M` (`o ∈ S`, `0 ≤ C`), then `inclusionLinearization hd S ho` admits a bounded linear left
inverse `P` of norm at most `C` and satisfies `‖z‖ ≤ C * ‖inclusionLinearization hd S ho z‖`. -/
theorem bound_of_isSetRetraction (hd : Metric.IsPMetric p d) (S : Set M) (ho : o ∈ S)
    {C : ℝ} (hC : 0 ≤ C) {r : M → M} (hr : _root_.Metric.IsSetRetraction S r)
    (hr_lip : ∀ x y : M, d (r x) (r y) ≤ C * d x y) :
    ∃ P : LipschitzFreeP p d o →ₗ[ℝ] LipschitzFreeP p (fun u v : S ↦ d u.val v.val) ⟨o, ho⟩,
      P.comp (inclusionLinearization hd S ho) = LinearMap.id ∧
      (∀ w : LipschitzFreeP p d o, ‖P w‖ ≤ C * ‖w‖) ∧
      (∀ z : LipschitzFreeP p (fun u v : S ↦ d u.val v.val) ⟨o, ho⟩,
        ‖z‖ ≤ C * ‖inclusionLinearization hd S ho z‖) ∧
      Function.Injective (inclusionLinearization hd S ho) := by
  let rδ : M → LipschitzFreeP p (fun u v : S ↦ d u.val v.val) ⟨o, ho⟩ :=
    fun x ↦ delta ⟨r x, hr.apply_mem x⟩
  refine exists_projection_and_bound_of_lipschitz_extension_delta hd S ho hC (r := rδ)
    (fun x ↦ by simp only [rδ, hr.eq_of_mem x.property]) (fun x y ↦ ?_)
  dsimp only [rδ]; rw [norm_delta_sub (hd.restrict S)]; exact hr_lip x y

end SubspaceInclusion

/-! ### 7. Concrete Nontrivial Witnesses -/

section Witnesses

/-- `LipschitzFreeP p (dist : ℝ → ℝ → ℝ) 0` is a `p`-Banach space for every `0 < p ≤ 1`. -/
theorem isPBanachSpace_real {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    IsPBanachSpace (LipschitzFreeP p (dist : ℝ → ℝ → ℝ) 0) p :=
  isPBanachSpace (Metric.isPMetric_dist_real hp0 hp1)

/-- In `LipschitzFreeP p (dist : ℝ → ℝ → ℝ) 0`, `‖delta 1‖ = 1` for every `0 < p ≤ 1`. -/
theorem norm_delta_one_real {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ‖(delta (1 : ℝ) : LipschitzFreeP p (dist : ℝ → ℝ → ℝ) 0)‖ = 1 := by
  rw [norm_delta (Metric.isPMetric_dist_real hp0 hp1), Real.dist_eq, sub_zero, abs_one]

/-- `LipschitzFreeP p (dist : ℝ → ℝ → ℝ) 0` is nontrivial (`delta 1 ≠ 0`) for `0 < p ≤ 1`. -/
theorem delta_one_ne_zero_real {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (delta (1 : ℝ) : LipschitzFreeP p (dist : ℝ → ℝ → ℝ) 0) ≠ 0 := by
  intro h
  have h1 := norm_delta_one_real hp0 hp1
  rw [h, (isPBanachSpace_real hp0 hp1).norm_zero] at h1
  norm_num at h1

/-- Exact Dirac distance in `LipschitzFreeP p (dist : ℝ → ℝ → ℝ) 0`. -/
theorem norm_delta_sub_real {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (x y : ℝ) :
    ‖(delta x - delta y : LipschitzFreeP p (dist : ℝ → ℝ → ℝ) 0)‖ = |x - y| := by
  rw [norm_delta_sub (Metric.isPMetric_dist_real hp0 hp1), Real.dist_eq]

/-- Exact Dirac distance in the snowflaked real line free space
`LipschitzFreeP p (fun u v : ℝ ↦ |u - v| ^ (1 / p)) 0` (whose continuous dual vanishes for
`0 < p < 1`). -/
theorem norm_delta_sub_abs_rpow_inv {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (x y : ℝ) :
    ‖(delta x - delta y : LipschitzFreeP p (fun u v : ℝ ↦ |u - v| ^ (1 / p)) 0)‖ =
      |x - y| ^ (1 / p) :=
  norm_delta_sub (Metric.isPMetric_abs_rpow_inv hp0 hp1) x y

end Witnesses

end LipschitzFreeP

end PaperLib.NormedSpace
