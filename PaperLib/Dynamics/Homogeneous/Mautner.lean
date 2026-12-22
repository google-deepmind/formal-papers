module

public import PaperLib.Dynamics.Ergodic.KoopmanSpectrum
public import PaperLib.Dynamics.Homogeneous.QuotientMeasure
public import PaperLib.RepresentationTheory.Reductive.SmoothAdmissible.Averaging
public import PaperLib.RepresentationTheory.Reductive.SmoothAdmissible.Basic
public import PaperLib.RepresentationTheory.Reductive.SmoothAdmissible.Contragredient
public import Mathlib.RepresentationTheory.Stabilizer
public import Mathlib.Topology.Algebra.Group.Matrix

import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv
import TauCeti.RepresentationTheory.Continuous.Invariants

/-!
# Mautner's Phenomenon, Moore's Ergodicity Criterion, and Howe–Moore Mixing

Mautner's horospherical propagation phenomenon, planar $\mathrm{SL}(2, \mathbb{R})$
geodesic–horocycle and single-horocycle invariance propagation, vanishing at infinity of unitary
matrix coefficients, Moore's subgroup ergodicity criterion, and Howe–Moore strong mixing on
probability spaces.

## Main declarations
- `Dynamics.forwardHorosphericalSubgroup`, `Dynamics.backwardHorosphericalSubgroup`,
  `Dynamics.mautnerSubgroup`, `ContRepresentation.HasC0MatrixCoeffs`,
  `ContRepresentation.HasHoweMooreProperty`, `Dynamics.closure_range_sl2Horocycles_eq_top`.
- `Dynamics.sl2Geodesic_zero`, `Dynamics.sl2Geodesic_add`, `Dynamics.sl2UpperHorocycle_add`,
  `Dynamics.sl2UpperHorocycle_inv`, `Dynamics.continuous_sl2UpperHorocycle`.
- `ContRepresentation.IsUnitary.apply_eq_self_of_mem_mautnerSubgroup_of_smul`,
  `ContRepresentation.IsUnitary.mautnerClosure_le_stabilizerSubgroup`,
  `Dynamics.sl2_apply_eq_self_of_sl2Geodesic_smul`,
  `Dynamics.sl2_apply_eq_self_of_forall_sl2UpperHorocycle_eq`,
  `Dynamics.sl2_apply_eq_self_of_forall_sl2LowerHorocycle_eq`,
  `Dynamics.sl2_apply_eq_self_of_tendsto_weak_sl2Geodesic_atTop`,
  `Dynamics.sl2_apply_eq_self_of_tendsto_weak_sl2Geodesic_atBot`.
- `ContRepresentation.HasHoweMooreProperty.hasC0MatrixCoeffs_koopmanMeanZeroRep`,
  `ContRepresentation.HasC0MatrixCoeffs.ergodicSMul_subgroup`,
  `ContRepresentation.HasC0MatrixCoeffs.eq_one_and_ae_eq_const_of_isKoopmanEigenfunction`,
  `ContRepresentation.HasC0MatrixCoeffs.isStronglyMixing_smul`,
  `ContRepresentation.hasHoweMooreProperty_of_compactSpace`,
  `ContRepresentation.not_hasHoweMooreProperty_multiplicative_real`,
  `ContRepresentation.not_hasC0MatrixCoeffs_trivial_multiplicative_real`,
  `ContRepresentation.exists_nontrivial_hasHoweMooreProperty`.
-/
public section
open Filter Function MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace MatrixGroups
/-! ### 1. Contracted horospherical subgroups and Mautner subgroup -/
namespace Dynamics
section HorosphericalSubgroups
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
/-- The **forward-contracted horospherical subgroup** `U⁺(a)` of `G`, consisting of `u : G` with
`a ^ n * u * (a ^ n)⁻¹ → 1` as `n → ∞`. -/
def forwardHorosphericalSubgroup (a : G) : Subgroup G where
  carrier := {u : G | Tendsto (fun n : ℕ ↦ a ^ n * u * (a ^ n)⁻¹) atTop (𝓝 1)}
  one_mem' := by simpa using tendsto_const_nhds
  mul_mem' {u₁ u₂} hu₁ hu₂ := by
    rw [Set.mem_ofPred_eq, show (fun n : ℕ ↦ a ^ n * (u₁ * u₂) * (a ^ n)⁻¹) =
      fun n ↦ (a ^ n * u₁ * (a ^ n)⁻¹) * (a ^ n * u₂ * (a ^ n)⁻¹) by funext n; group,
      ← mul_one (1 : G)]; exact hu₁.mul hu₂
  inv_mem' {u} hu := by
    rw [Set.mem_ofPred_eq, show (fun n : ℕ ↦ a ^ n * u⁻¹ * (a ^ n)⁻¹) =
      fun n ↦ (a ^ n * u * (a ^ n)⁻¹)⁻¹ by funext n; group, ← inv_one]; exact hu.inv

/-- Definitional carrier formula for `Dynamics.forwardHorosphericalSubgroup`. -/
lemma forwardHorosphericalSubgroup_def (a : G) : (forwardHorosphericalSubgroup a : Set G) =
    {u : G | Tendsto (fun n : ℕ ↦ a ^ n * u * (a ^ n)⁻¹) atTop (𝓝 1)} := by
  rw [forwardHorosphericalSubgroup]; rfl

/-- Membership characterization of `Dynamics.forwardHorosphericalSubgroup`. -/
@[simp, grind =] lemma mem_forwardHorosphericalSubgroup_iff {a u : G} :
    u ∈ forwardHorosphericalSubgroup a ↔ Tendsto (fun n : ℕ ↦ a ^ n * u * (a ^ n)⁻¹) atTop (𝓝 1) :=
  by rw [← SetLike.mem_coe, forwardHorosphericalSubgroup_def]; rfl

/-- The **backward-contracted horospherical subgroup** `U⁻(a)` of `G`, consisting of `u : G` with
`(a ^ n)⁻¹ * u * a ^ n → 1` as `n → ∞`. -/
def backwardHorosphericalSubgroup (a : G) : Subgroup G where
  carrier := {u : G | Tendsto (fun n : ℕ ↦ (a ^ n)⁻¹ * u * a ^ n) atTop (𝓝 1)}
  one_mem' := by simpa using tendsto_const_nhds
  mul_mem' {u₁ u₂} hu₁ hu₂ := by
    rw [Set.mem_ofPred_eq, show (fun n : ℕ ↦ (a ^ n)⁻¹ * (u₁ * u₂) * a ^ n) =
      fun n ↦ ((a ^ n)⁻¹ * u₁ * a ^ n) * ((a ^ n)⁻¹ * u₂ * a ^ n) by funext n; group,
      ← mul_one (1 : G)]; exact hu₁.mul hu₂
  inv_mem' {u} hu := by
    rw [Set.mem_ofPred_eq, show (fun n : ℕ ↦ (a ^ n)⁻¹ * u⁻¹ * a ^ n) =
      fun n ↦ ((a ^ n)⁻¹ * u * a ^ n)⁻¹ by funext n; group, ← inv_one]; exact hu.inv

/-- Definitional carrier formula for `Dynamics.backwardHorosphericalSubgroup`. -/
lemma backwardHorosphericalSubgroup_def (a : G) : (backwardHorosphericalSubgroup a : Set G) =
    {u : G | Tendsto (fun n : ℕ ↦ (a ^ n)⁻¹ * u * a ^ n) atTop (𝓝 1)} := by
  rw [backwardHorosphericalSubgroup]; rfl

/-- Membership characterization of `Dynamics.backwardHorosphericalSubgroup`. -/
@[simp, grind =] lemma mem_backwardHorosphericalSubgroup_iff {a u : G} :
    u ∈ backwardHorosphericalSubgroup a ↔ Tendsto (fun n : ℕ ↦ (a ^ n)⁻¹ * u * a ^ n) atTop (𝓝 1) :=
  by rw [← SetLike.mem_coe, backwardHorosphericalSubgroup_def]; rfl

/-- Inversion swaps `forwardHorosphericalSubgroup` with `backwardHorosphericalSubgroup`. -/
@[simp] lemma forwardHorosphericalSubgroup_inv (a : G) :
    forwardHorosphericalSubgroup a⁻¹ = backwardHorosphericalSubgroup a := by ext u; simp [inv_pow]

/-- Inversion swaps `backwardHorosphericalSubgroup` with `forwardHorosphericalSubgroup`. -/
@[simp] lemma backwardHorosphericalSubgroup_inv (a : G) :
    backwardHorosphericalSubgroup a⁻¹ = forwardHorosphericalSubgroup a := by ext u; simp [inv_pow]

/-- The **Mautner horospherical subgroup** `M(a)`, defined as the topological closure of
`forwardHorosphericalSubgroup a ⊔ backwardHorosphericalSubgroup a`. -/
def mautnerSubgroup (a : G) : Subgroup G :=
  (forwardHorosphericalSubgroup a ⊔ backwardHorosphericalSubgroup a).topologicalClosure

/-- Definitional formula for `Dynamics.mautnerSubgroup`. -/
lemma mautnerSubgroup_def (a : G) : mautnerSubgroup a = (forwardHorosphericalSubgroup a ⊔
    backwardHorosphericalSubgroup a).topologicalClosure := by rw [mautnerSubgroup]

/-- `forwardHorosphericalSubgroup a` is contained in `mautnerSubgroup a`. -/
lemma forwardHorosphericalSubgroup_le_mautnerSubgroup (a : G) :
    forwardHorosphericalSubgroup a ≤ mautnerSubgroup a :=
  (mautnerSubgroup_def a).symm ▸ le_sup_left.trans (Subgroup.le_topologicalClosure _)

/-- `backwardHorosphericalSubgroup a` is contained in `mautnerSubgroup a`. -/
lemma backwardHorosphericalSubgroup_le_mautnerSubgroup (a : G) :
    backwardHorosphericalSubgroup a ≤ mautnerSubgroup a :=
  (mautnerSubgroup_def a).symm ▸ le_sup_right.trans (Subgroup.le_topologicalClosure _)

/-- `mautnerSubgroup a` is a closed subgroup of `G`. -/
lemma isClosed_mautnerSubgroup (a : G) : IsClosed (mautnerSubgroup a : Set G) :=
  (mautnerSubgroup_def a).symm ▸ Subgroup.isClosed_topologicalClosure _

/-- `mautnerSubgroup` is invariant under replacing `a` by `a⁻¹`. -/
@[simp] lemma mautnerSubgroup_inv (a : G) : mautnerSubgroup a⁻¹ = mautnerSubgroup a := by
  rw [mautnerSubgroup_def, mautnerSubgroup_def, forwardHorosphericalSubgroup_inv,
    backwardHorosphericalSubgroup_inv, sup_comm]
end HorosphericalSubgroups
end Dynamics
/-! ### 2. `C₀` matrix coefficients, Howe–Moore property, and closed stabilizers -/
namespace ContRepresentation
section C0Defs
variable {𝕜 G V : Type*} [RCLike 𝕜] [Monoid G] [TopologicalSpace G]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
/-- A continuous representation `π` on `V` **has `C₀` matrix coefficients** if `g ↦ ⟪π g v, w⟫_𝕜`
converges to `0` along `Filter.cocompact G` for all `v, w : V`. -/
def HasC0MatrixCoeffs (π : ContRepresentation 𝕜 G V) : Prop :=
  ∀ v w : V, Tendsto (fun g : G ↦ ⟪π g v, w⟫_𝕜) (cocompact G) (𝓝 0)

/-- Definitional unfolding of `ContRepresentation.HasC0MatrixCoeffs`. -/
lemma hasC0MatrixCoeffs_def (π : ContRepresentation 𝕜 G V) : π.HasC0MatrixCoeffs =
    ∀ v w : V, Tendsto (fun g : G ↦ ⟪π g v, w⟫_𝕜) (cocompact G) (𝓝 0) := by rw [HasC0MatrixCoeffs]

/-- Logical characterization of `ContRepresentation.HasC0MatrixCoeffs`. -/
@[simp, grind =] lemma hasC0MatrixCoeffs_iff {π : ContRepresentation 𝕜 G V} : π.HasC0MatrixCoeffs ↔
    ∀ v w : V, Tendsto (fun g : G ↦ ⟪π g v, w⟫_𝕜) (cocompact G) (𝓝 0) := by
  rw [hasC0MatrixCoeffs_def]

/-- Matrix coefficients of a `HasC0MatrixCoeffs` representation tend to `0` along `cocompact G`. -/
lemma HasC0MatrixCoeffs.tendsto_inner {π : ContRepresentation 𝕜 G V} (hπ : π.HasC0MatrixCoeffs)
    (v w : V) : Tendsto (fun g : G ↦ ⟪π g v, w⟫_𝕜) (cocompact G) (𝓝 0) :=
  hasC0MatrixCoeffs_iff.mp hπ v w

/-- Compact-exhaustion `ε`-characterization of `ContRepresentation.HasC0MatrixCoeffs`. -/
lemma hasC0MatrixCoeffs_iff_forall_pos_exists_isCompact {π : ContRepresentation 𝕜 G V} :
    π.HasC0MatrixCoeffs ↔ ∀ (v w : V) {ε : ℝ}, 0 < ε →
      ∃ K : Set G, IsCompact K ∧ ∀ g ∉ K, ‖⟪π g v, w⟫_𝕜‖ < ε := by
  rw [hasC0MatrixCoeffs_iff]; refine forall₂_congr fun v w ↦ ?_; rw [Metric.tendsto_nhds]
  refine forall₂_congr fun _ _ ↦ ?_; rw [hasBasis_cocompact.eventually_iff]
  simp only [mem_compl_iff, dist_zero_right]
end C0Defs
section HoweMooreDefs
universe u v w
/-- A topological group `G` **has the Howe–Moore property** (in universe `u` over `𝕜`) if every
strongly continuous unitary representation `π` on a Hilbert space `V : Type u` with
`π.invariants = ⊥` has `C₀` matrix coefficients. -/
def HasHoweMooreProperty (𝕜 : Type v) (G : Type w) [RCLike 𝕜] [Group G] [TopologicalSpace G] :
    Prop := ∀ (V : Type u) [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]
      (π : ContRepresentation 𝕜 G V),
      π.IsUnitary → π.IsJointlyContinuous → π.invariants = ⊥ → π.HasC0MatrixCoeffs

/-- Definitional unfolding of `ContRepresentation.HasHoweMooreProperty`. -/
lemma hasHoweMooreProperty_def (𝕜 : Type v) (G : Type w) [RCLike 𝕜] [Group G] [TopologicalSpace G] :
    HasHoweMooreProperty.{u} 𝕜 G = ∀ (V : Type u) [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
      [CompleteSpace V] (π : ContRepresentation 𝕜 G V), π.IsUnitary → π.IsJointlyContinuous →
      π.invariants = ⊥ → π.HasC0MatrixCoeffs := by rw [HasHoweMooreProperty]

/-- Logical characterization of `ContRepresentation.HasHoweMooreProperty`. -/
@[simp, grind =] lemma hasHoweMooreProperty_iff {𝕜 : Type v} {G : Type w} [RCLike 𝕜] [Group G]
    [TopologicalSpace G] : HasHoweMooreProperty.{u} 𝕜 G ↔ ∀ (V : Type u) [NormedAddCommGroup V]
      [InnerProductSpace 𝕜 V] [CompleteSpace V] (π : ContRepresentation 𝕜 G V), π.IsUnitary →
      π.IsJointlyContinuous → π.invariants = ⊥ → π.HasC0MatrixCoeffs := by
  rw [hasHoweMooreProperty_def]

/-- Strongly continuous unitary representations of a Howe–Moore group (`invariants = ⊥`) are C₀. -/
lemma HasHoweMooreProperty.hasC0MatrixCoeffs {𝕜 : Type v} {G : Type w} {V : Type u} [RCLike 𝕜]
    [Group G] [TopologicalSpace G] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]
    (hm : HasHoweMooreProperty.{u} 𝕜 G) {π : ContRepresentation 𝕜 G V} (hu : π.IsUnitary)
    (hsc : π.IsJointlyContinuous) (hinv : π.invariants = ⊥) : π.HasC0MatrixCoeffs :=
  hasHoweMooreProperty_iff.mp hm V π hu hsc hinv
end HoweMooreDefs
section StabilizerSubgroup
variable {R G V : Type*} [Ring R] [Group G] [TopologicalSpace G] [AddCommGroup V]
  [TopologicalSpace V] [IsTopologicalAddGroup V] [T1Space V] [Module R V]
/-- `π.toRepresentation.stabilizer v` is closed when `g ↦ π g v` is continuous. -/
theorem isClosed_stabilizerSubgroup_of_continuous {π : ContRepresentation R G V} {v : V}
    (hv : Continuous fun g : G ↦ π g v) :
    IsClosed (π.toRepresentation.stabilizer v : Set G) := by
  rw [show (π.toRepresentation.stabilizer v : Set G) = {g : G | π g v = v} by ext g; simp]
  exact isClosed_singleton.preimage hv

/-- For strongly continuous `π`, every `π.toRepresentation.stabilizer v` is closed. -/
lemma IsJointlyContinuous.isClosed_stabilizerSubgroup {π : ContRepresentation R G V}
    (hsc : π.IsJointlyContinuous) (v : V) :
    IsClosed (π.toRepresentation.stabilizer v : Set G) :=
  isClosed_stabilizerSubgroup_of_continuous (hsc.continuous_apply v)
end StabilizerSubgroup
/-! ### 3. Mautner's phenomenon and horospherical propagation -/
section MautnerWeakHelper
private lemma apply_eq_self_of_tendsto_norm_sub_and_weak {𝕜 G V : Type*} [RCLike 𝕜] [Group G]
    [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] {π : ContRepresentation 𝕜 G V} (hπ : π.IsUnitary)
    {u : G} {x : ℕ → V} {w : V} (hnorm : Tendsto (fun m : ℕ ↦ ‖π u (x m) - x m‖) atTop (𝓝 0))
    (hweak : ∀ z : V, Tendsto (fun m : ℕ ↦ ⟪x m, z⟫_𝕜) atTop (𝓝 ⟪w, z⟫_𝕜)) : π u w = w := by
  suffices h0 : ∀ z : V, ⟪π u w - w, z⟫_𝕜 = 0 from
    sub_eq_zero.mp (inner_self_eq_zero.mp (h0 (π u w - w)))
  intro z
  have hu_wk : Tendsto (fun m : ℕ ↦ ⟪π u (x m), z⟫_𝕜) atTop (𝓝 ⟪π u w, z⟫_𝕜) := by
    simpa only [hπ.inner_map_left] using hweak (π u⁻¹ z)
  have hsub : Tendsto (fun m : ℕ ↦ ⟪π u (x m) - x m, z⟫_𝕜) atTop (𝓝 ⟪π u w - w, z⟫_𝕜) := by
    simpa only [inner_sub_left] using hu_wk.sub (hweak z)
  exact tendsto_nhds_unique hsub <| squeeze_zero_norm (fun m ↦ norm_inner_le_norm _ z)
    (by simpa only [zero_mul] using hnorm.mul_const ‖z‖)

private lemma apply_pow_of_smul {𝕜 G V : Type*} [RCLike 𝕜] [Group G] [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] {π : ContRepresentation 𝕜 G V} {a : G} {v : V} {c : 𝕜}
    (heig : π a v = c • v) : ∀ n : ℕ, π (a ^ n) v = (c ^ n) • v
  | 0 => by simp
  | n + 1 => by rw [pow_succ, map_mul, mul_apply_eq_comp, heig, map_smul, apply_pow_of_smul heig n,
      smul_smul, pow_succ']

private lemma apply_pow_inv_of_smul {𝕜 G V : Type*} [RCLike 𝕜] [Group G] [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] {π : ContRepresentation 𝕜 G V} {a : G} {v : V} {c : 𝕜}
    (heig : π a v = c • v) (hc0 : c ≠ 0) (n : ℕ) : π ((a ^ n)⁻¹) v = (c ^ n)⁻¹ • v := by
  calc π ((a ^ n)⁻¹) v = π ((a ^ n)⁻¹) ((c ^ n)⁻¹ • (c ^ n) • v) := by
        rw [inv_smul_smul₀ (pow_ne_zero n hc0)]
    _ = (c ^ n)⁻¹ • π ((a ^ n)⁻¹) (π (a ^ n) v) := by rw [map_smul, apply_pow_of_smul heig n]
    _ = (c ^ n)⁻¹ • v := by
        rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]

private lemma tendsto_norm_conj_sub_zero {𝕜 G V : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G]
    [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] {π : ContRepresentation 𝕜 G V} (hπ : π.IsUnitary)
    {u : G} {g : ℕ → G} {v : V} (hconj : Tendsto (fun k : ℕ ↦ g k * u * (g k)⁻¹) atTop (𝓝 1))
    (hv : Continuous fun x : G ↦ π x v) :
    Tendsto (fun k : ℕ ↦ ‖π u (π ((g k)⁻¹) v) - π ((g k)⁻¹) v‖) atTop (𝓝 0) := by
  rw [show (fun k : ℕ ↦ ‖π u (π ((g k)⁻¹) v) - π ((g k)⁻¹) v‖) =
    fun k : ℕ ↦ ‖π (g k * u * (g k)⁻¹) v - v‖ from funext fun k ↦ by
      rw [← hπ.norm_map (g k), map_sub, ← mul_apply_eq_comp, ← mul_apply_eq_comp,
        ← mul_apply_eq_comp, ← map_mul, ← map_mul, ← map_mul, mul_inv_cancel, map_one,
        one_apply_eq_self], ← tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Function.comp_def, map_one, one_apply_eq_self] using
    hv.continuousAt.tendsto.comp hconj
end MautnerWeakHelper
section MautnerPhenomenon
variable {𝕜 G V : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] {π : ContRepresentation 𝕜 G V}
/-- **Asymptotic horospherical norm alignment.** For a strongly continuous unitary representation
`π` and `u ∈ forwardHorosphericalSubgroup a`, `‖π u (π ((a ^ n)⁻¹) v) - π ((a ^ n)⁻¹) v‖ → 0`. -/
theorem IsUnitary.tendsto_norm_apply_pow_inv_sub (hπ : π.IsUnitary) (hsc : π.IsJointlyContinuous)
    {a u : G} (hu : u ∈ Dynamics.forwardHorosphericalSubgroup a) (v : V) :
    Tendsto (fun n : ℕ ↦ ‖π u (π ((a ^ n)⁻¹) v) - π ((a ^ n)⁻¹) v‖) atTop (𝓝 0) :=
  tendsto_norm_conj_sub_zero hπ (Dynamics.mem_forwardHorosphericalSubgroup_iff.mp hu)
    (hsc.continuous_apply v)

/-- **Weak-limit horospherical invariance.** In a strongly continuous unitary representation `π`, if
`k m → ∞` and `π ((a ^ k m)⁻¹) v` converges weakly to `w`, then `π u w = w` for `u ∈ U⁺(a)`. -/
theorem IsUnitary.apply_eq_self_of_tendsto_weak_pow_inv (hπ : π.IsUnitary)
    (hsc : π.IsJointlyContinuous) {a u : G} (hu : u ∈ Dynamics.forwardHorosphericalSubgroup a)
    {v w : V} {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    (hw : ∀ z : V, Tendsto (fun m : ℕ ↦ ⟪π ((a ^ k m)⁻¹) v, z⟫_𝕜) atTop (𝓝 ⟪w, z⟫_𝕜)) : π u w = w :=
  apply_eq_self_of_tendsto_norm_sub_and_weak hπ
    ((hπ.tendsto_norm_apply_pow_inv_sub hsc hu v).comp hk) hw

/-- **Mautner's phenomenon on `U⁺(a)` for unit-modulus eigenvectors**: in a strongly continuous
unitary representation `π`, `π a v = c • v` with `‖c‖ = 1` implies `π u v = v` on `U⁺(a)`. -/
theorem IsUnitary.apply_eq_self_of_mem_forwardHorosphericalSubgroup_of_smul (hπ : π.IsUnitary)
    (hsc : π.IsJointlyContinuous) {a u : G} (hu : u ∈ Dynamics.forwardHorosphericalSubgroup a)
    {v : V} {c : 𝕜} (heig : π a v = c • v) (hc : ‖c‖ = 1) : π u v = v := by
  have hc0 : c ≠ 0 := norm_ne_zero_iff.mp (hc.symm ▸ one_ne_zero)
  have hlim := hπ.tendsto_norm_apply_pow_inv_sub hsc hu v
  rw [show (fun n : ℕ ↦ ‖π u (π ((a ^ n)⁻¹) v) - π ((a ^ n)⁻¹) v‖) = fun _ : ℕ ↦ ‖π u v - v‖ from
    funext fun n ↦ by rw [apply_pow_inv_of_smul heig hc0 n, map_smul, ← smul_sub, norm_smul,
      norm_inv, norm_pow, hc, one_pow, inv_one, one_mul]] at hlim
  exact sub_eq_zero.mp (norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hlim))

/-- **Mautner's phenomenon on `U⁻(a)` for unit-modulus eigenvectors**: in a strongly continuous
unitary representation `π`, `π a v = c • v` with `‖c‖ = 1` implies `π u v = v` on `U⁻(a)`. -/
theorem IsUnitary.apply_eq_self_of_mem_backwardHorosphericalSubgroup_of_smul (hπ : π.IsUnitary)
    (hsc : π.IsJointlyContinuous) {a u : G} (hu : u ∈ Dynamics.backwardHorosphericalSubgroup a)
    {v : V} {c : 𝕜} (heig : π a v = c • v) (hc : ‖c‖ = 1) : π u v = v := by
  have hc0 : c ≠ 0 := norm_ne_zero_iff.mp (hc.symm ▸ one_ne_zero)
  refine hπ.apply_eq_self_of_mem_forwardHorosphericalSubgroup_of_smul hsc
    (by rwa [Dynamics.forwardHorosphericalSubgroup_inv])
    (by simpa only [pow_one] using apply_pow_inv_of_smul heig hc0 1) (by rw [norm_inv, hc, inv_one])

/-- **Mautner's phenomenon on `M(a)` for unit-modulus eigenvectors**: in a strongly continuous
unitary representation `π`, `π a v = c • v` with `‖c‖ = 1` implies `π h v = v` on `M(a)`. -/
theorem IsUnitary.apply_eq_self_of_mem_mautnerSubgroup_of_smul (hπ : π.IsUnitary)
    (hsc : π.IsJointlyContinuous) {a h : G} (hh : h ∈ Dynamics.mautnerSubgroup a) {v : V} {c : 𝕜}
    (heig : π a v = c • v) (hc : ‖c‖ = 1) : π h v = v := by
  have hle : Dynamics.mautnerSubgroup a ≤ π.toRepresentation.stabilizer v := by
    rw [Dynamics.mautnerSubgroup_def]; refine Subgroup.topologicalClosure_minimal _ (sup_le
      (fun u hu ↦ Representation.mem_stabilizer.mpr (by
        simpa using hπ.apply_eq_self_of_mem_forwardHorosphericalSubgroup_of_smul hsc hu heig hc))
      (fun u hu ↦ Representation.mem_stabilizer.mpr (by
        simpa using hπ.apply_eq_self_of_mem_backwardHorosphericalSubgroup_of_smul hsc hu heig hc)))
      (hsc.isClosed_stabilizerSubgroup v)
  simpa using Representation.mem_stabilizer.mp (hle hh)

/-- Fixed-vector Mautner phenomenon: `π a v = v` implies `π h v = v` on `mautnerSubgroup a`. -/
theorem IsUnitary.apply_eq_self_of_mem_mautnerSubgroup (hπ : π.IsUnitary)
    (hsc : π.IsJointlyContinuous) {a h : G} (hh : h ∈ Dynamics.mautnerSubgroup a) {v : V}
    (hv : π a v = v) : π h v = v :=
  hπ.apply_eq_self_of_mem_mautnerSubgroup_of_smul hsc hh (c := (1 : 𝕜)) (by simpa using hv) norm_one

/-- **Stabilizer propagation**: if `∀ a ∈ A, π a v = v`, `π.toRepresentation.stabilizer v`
contains the closed subgroup generated by `A` and `U⁺(a) ∪ U⁻(a)` (`a ∈ A`). -/
theorem IsUnitary.mautnerClosure_le_stabilizerSubgroup (hπ : π.IsUnitary)
    (hsc : π.IsJointlyContinuous) {v : V} {A : Set G} (hA : ∀ a ∈ A, π a v = v) :
    (Subgroup.closure (A ∪ ⋃ a ∈ A, ((Dynamics.forwardHorosphericalSubgroup a : Set G) ∪
      Dynamics.backwardHorosphericalSubgroup a))).topologicalClosure ≤
      π.toRepresentation.stabilizer v := by
  refine Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).mpr ?_)
    (hsc.isClosed_stabilizerSubgroup v)
  rintro g (hgA | hgU)
  · exact Representation.mem_stabilizer.mpr (by simpa using hA g hgA)
  have hm : ∃ a ∈ A, g ∈ Dynamics.mautnerSubgroup a := by
    rcases mem_iUnion₂.mp hgU with ⟨a, haA, hg | hg⟩
    · exact ⟨a, haA, Dynamics.forwardHorosphericalSubgroup_le_mautnerSubgroup a hg⟩
    · exact ⟨a, haA, Dynamics.backwardHorosphericalSubgroup_le_mautnerSubgroup a hg⟩
  rcases hm with ⟨a, haA, hgm⟩
  exact Representation.mem_stabilizer.mpr
    (by simpa using hπ.apply_eq_self_of_mem_mautnerSubgroup hsc hgm (hA a haA))
end MautnerPhenomenon
end ContRepresentation
/-! ### 4. Planar `SL(2, ℝ)` geodesic–horocycle Mautner propagation -/
namespace Dynamics
section SL2Mautner
/-- The planar **geodesic flow matrix** `g_t = diag(e^t, e^{-t})` in `SL(2, ℝ)`. -/
noncomputable def sl2Geodesic (t : ℝ) : SL(2, ℝ) :=
  ⟨Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then Real.exp t else
    if i = 1 ∧ j = 1 then Real.exp (-t) else 0, by rw [Matrix.det_fin_two]; simp [← Real.exp_add]⟩

/-- Definitional matrix formula for `Dynamics.sl2Geodesic`. -/
lemma sl2Geodesic_def (t : ℝ) : (sl2Geodesic t : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.of
    fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then Real.exp t else if i = 1 ∧ j = 1 then Real.exp (-t)
      else 0 := by rw [sl2Geodesic]

/-- Matrix entry formula for `Dynamics.sl2Geodesic`. -/
@[simp, grind =] lemma sl2Geodesic_apply (t : ℝ) (i j : Fin 2) : sl2Geodesic t i j =
    if i = 0 ∧ j = 0 then Real.exp t else if i = 1 ∧ j = 1 then Real.exp (-t) else 0 := by
  rw [sl2Geodesic_def, Matrix.of_apply]

/-- At parameter $0$, `sl2Geodesic 0` is the identity in $\mathrm{SL}_2(\mathbb{R})$. -/
@[simp, grind =] theorem sl2Geodesic_zero : sl2Geodesic 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Addition of real parameters maps to matrix multiplication under `sl2Geodesic`. -/
theorem sl2Geodesic_add (s t : ℝ) : sl2Geodesic (s + t) = sl2Geodesic s * sl2Geodesic t := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Real.exp_add, add_comm]

/-- Inversion negates the parameter of `Dynamics.sl2Geodesic`. -/
@[simp] lemma sl2Geodesic_inv (t : ℝ) : (sl2Geodesic t)⁻¹ = sl2Geodesic (-t) :=
  inv_eq_of_mul_eq_one_right (by rw [← sl2Geodesic_add, add_neg_cancel, sl2Geodesic_zero])

/-- Natural-number powers scale the parameter of `Dynamics.sl2Geodesic`. -/
@[simp] lemma sl2Geodesic_pow (t : ℝ) (n : ℕ) : sl2Geodesic t ^ n = sl2Geodesic (n * t) := by
  induction n with
  | zero => simp
  | succ m ih => rw [pow_succ, ih, ← sl2Geodesic_add]; congr 1; push_cast; ring

/-- The planar **upper unipotent horocycle matrix** `u⁺(s) = I + s E_{0,1}` in `SL(2, ℝ)`. -/
def sl2UpperHorocycle (s : ℝ) : SL(2, ℝ) := ⟨Matrix.of fun i j : Fin 2 ↦
  if i = j then 1 else if i = 0 ∧ j = 1 then s else 0, by rw [Matrix.det_fin_two]; simp⟩

/-- Definitional matrix formula for `Dynamics.sl2UpperHorocycle`. -/
lemma sl2UpperHorocycle_def (s : ℝ) : (sl2UpperHorocycle s : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.of
    fun i j : Fin 2 ↦ if i = j then 1 else if i = 0 ∧ j = 1 then s else 0 := by
  rw [sl2UpperHorocycle]

/-- Matrix entry formula for `Dynamics.sl2UpperHorocycle`. -/
@[simp, grind =] lemma sl2UpperHorocycle_apply (s : ℝ) (i j : Fin 2) : sl2UpperHorocycle s i j =
    if i = j then 1 else if i = 0 ∧ j = 1 then s else 0 := by
  rw [sl2UpperHorocycle_def, Matrix.of_apply]

/-- At parameter $0$, `sl2UpperHorocycle 0` is the identity in $\mathrm{SL}_2(\mathbb{R})$. -/
@[simp] lemma sl2UpperHorocycle_zero : sl2UpperHorocycle 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Addition of real parameters maps to matrix multiplication under `sl2UpperHorocycle`. -/
theorem sl2UpperHorocycle_add (s₁ s₂ : ℝ) :
    sl2UpperHorocycle (s₁ + s₂) = sl2UpperHorocycle s₁ * sl2UpperHorocycle s₂ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, add_comm]

/-- Inversion negates the parameter of `sl2UpperHorocycle`. -/
@[simp, grind =] lemma sl2UpperHorocycle_inv (s : ℝ) :
    (sl2UpperHorocycle s)⁻¹ = sl2UpperHorocycle (-s) :=
  inv_eq_of_mul_eq_one_right
    (by rw [← sl2UpperHorocycle_add, add_neg_cancel, sl2UpperHorocycle_zero])

/-- The upper horocycle one-parameter map `sl2UpperHorocycle` is continuous. -/
lemma continuous_sl2UpperHorocycle : Continuous sl2UpperHorocycle := by
  refine continuous_induced_rng.mpr (continuous_pi_iff.mpr fun i ↦ continuous_pi_iff.mpr fun j ↦ ?_)
  fin_cases i <;> fin_cases j <;> first | exact continuous_const | exact continuous_id

/-- The planar **lower unipotent horocycle matrix** `u⁻(s) = I + s E_{1,0}` in `SL(2, ℝ)`. -/
def sl2LowerHorocycle (s : ℝ) : SL(2, ℝ) := ⟨Matrix.of fun i j : Fin 2 ↦
  if i = j then 1 else if i = 1 ∧ j = 0 then s else 0, by rw [Matrix.det_fin_two]; simp⟩

/-- Definitional matrix formula for `Dynamics.sl2LowerHorocycle`. -/
lemma sl2LowerHorocycle_def (s : ℝ) : (sl2LowerHorocycle s : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.of
    fun i j : Fin 2 ↦ if i = j then 1 else if i = 1 ∧ j = 0 then s else 0 := by
  rw [sl2LowerHorocycle]

/-- Matrix entry formula for `Dynamics.sl2LowerHorocycle`. -/
@[simp, grind =] lemma sl2LowerHorocycle_apply (s : ℝ) (i j : Fin 2) : sl2LowerHorocycle s i j =
    if i = j then 1 else if i = 1 ∧ j = 0 then s else 0 := by
  rw [sl2LowerHorocycle_def, Matrix.of_apply]

/-- At parameter $0$, `sl2LowerHorocycle 0` is the identity in $\mathrm{SL}_2(\mathbb{R})$. -/
@[simp] lemma sl2LowerHorocycle_zero : sl2LowerHorocycle 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma continuous_sl2LowerHorocycle : Continuous sl2LowerHorocycle := by
  refine continuous_induced_rng.mpr (continuous_pi_iff.mpr fun i ↦ continuous_pi_iff.mpr fun j ↦ ?_)
  fin_cases i <;> fin_cases j <;> first | exact continuous_const | exact continuous_id

private lemma sl2Geodesic_conj_sl2UpperHorocycle (t s : ℝ) :
    sl2Geodesic t * sl2UpperHorocycle s * (sl2Geodesic t)⁻¹ =
      sl2UpperHorocycle (Real.exp (2 * t) * s) := by
  have hexp : Real.exp t * s * Real.exp t = Real.exp (2 * t) * s := by
    rw [mul_right_comm, ← Real.exp_add, two_mul]
  rw [sl2Geodesic_inv]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, ← Real.exp_add, hexp]

/-- Iterated geodesic conjugation scales `sl2UpperHorocycle s` by `exp (2 * n * t)`. -/
theorem sl2Geodesic_pow_conj_sl2UpperHorocycle (t s : ℝ) (n : ℕ) :
    sl2Geodesic t ^ n * sl2UpperHorocycle s * (sl2Geodesic t ^ n)⁻¹ =
      sl2UpperHorocycle (Real.exp (2 * n * t) * s) := by
  rw [sl2Geodesic_pow, sl2Geodesic_conj_sl2UpperHorocycle]; ring_nf

private lemma sl2Geodesic_conj_sl2LowerHorocycle (t s : ℝ) :
    sl2Geodesic t * sl2LowerHorocycle s * (sl2Geodesic t)⁻¹ =
      sl2LowerHorocycle (Real.exp (-(2 * t)) * s) := by
  have hexp : Real.exp (-t) * s * Real.exp (-t) = Real.exp (-(2 * t)) * s := by
    rw [mul_right_comm, ← Real.exp_add]; ring_nf
  rw [sl2Geodesic_inv]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, ← Real.exp_add, hexp]

/-- Iterated geodesic conjugation scales `sl2LowerHorocycle s` by `exp (-(2 * n * t))`. -/
theorem sl2Geodesic_pow_conj_sl2LowerHorocycle (t s : ℝ) (n : ℕ) :
    sl2Geodesic t ^ n * sl2LowerHorocycle s * (sl2Geodesic t ^ n)⁻¹ =
      sl2LowerHorocycle (Real.exp (-(2 * n * t)) * s) := by
  rw [sl2Geodesic_pow, sl2Geodesic_conj_sl2LowerHorocycle]; ring_nf

private lemma tendsto_exp_neg_two_mul_nat_mul_zero {t : ℝ} (ht : 0 < t) (s : ℝ) :
    Tendsto (fun n : ℕ ↦ Real.exp (-(2 * n * t)) * s) atTop (𝓝 0) := by
  simpa only [Function.comp_def, zero_mul] using (Real.tendsto_exp_atBot.comp <|
    tendsto_neg_atTop_atBot.comp <| (tendsto_natCast_atTop_atTop.atTop_mul_const
      (by positivity : 0 < 2 * t)).congr fun n ↦ by ring).mul_const s

private lemma sl2LowerHorocycle_mem_forwardHorosphericalSubgroup {t : ℝ} (ht : 0 < t) (s : ℝ) :
    sl2LowerHorocycle s ∈ forwardHorosphericalSubgroup (sl2Geodesic t) := by
  rw [mem_forwardHorosphericalSubgroup_iff]
  simp_rw [sl2Geodesic_pow_conj_sl2LowerHorocycle, ← sl2LowerHorocycle_zero]
  simpa only [Function.comp_def] using continuous_sl2LowerHorocycle.continuousAt.tendsto.comp
    (tendsto_exp_neg_two_mul_nat_mul_zero ht s)

private lemma sl2UpperHorocycle_mem_forwardHorosphericalSubgroup {t : ℝ} (ht : t < 0) (s : ℝ) :
    sl2UpperHorocycle s ∈ forwardHorosphericalSubgroup (sl2Geodesic t) := by
  rw [mem_forwardHorosphericalSubgroup_iff, show
    (fun n : ℕ ↦ sl2Geodesic t ^ n * sl2UpperHorocycle s * (sl2Geodesic t ^ n)⁻¹) =
      fun n : ℕ ↦ sl2UpperHorocycle (Real.exp (-(2 * n * (-t))) * s) from funext fun n ↦ by
        rw [sl2Geodesic_pow_conj_sl2UpperHorocycle]; ring_nf, ← sl2UpperHorocycle_zero]
  simpa only [Function.comp_def] using continuous_sl2UpperHorocycle.continuousAt.tendsto.comp
    (tendsto_exp_neg_two_mul_nat_mul_zero (neg_pos.mpr ht) s)

/-- For `t ≠ 0`, `sl2UpperHorocycle s` belongs to `U⁺(sl2Geodesic t) ∪ U⁻(sl2Geodesic t)`. -/
theorem sl2UpperHorocycle_mem_horospherical_union {t : ℝ} (ht : t ≠ 0) (s : ℝ) :
    sl2UpperHorocycle s ∈ (forwardHorosphericalSubgroup (sl2Geodesic t) : Set SL(2, ℝ)) ∪
      backwardHorosphericalSubgroup (sl2Geodesic t) :=
  (lt_or_gt_of_ne ht).elim (fun h ↦ Or.inl (sl2UpperHorocycle_mem_forwardHorosphericalSubgroup h s))
    fun h ↦ Or.inr <| by rw [← forwardHorosphericalSubgroup_inv, sl2Geodesic_inv]; exact
      sl2UpperHorocycle_mem_forwardHorosphericalSubgroup (neg_lt_zero.mpr h) s

/-- For `t ≠ 0`, `sl2LowerHorocycle s` belongs to `U⁺(sl2Geodesic t) ∪ U⁻(sl2Geodesic t)`. -/
theorem sl2LowerHorocycle_mem_horospherical_union {t : ℝ} (ht : t ≠ 0) (s : ℝ) :
    sl2LowerHorocycle s ∈ (forwardHorosphericalSubgroup (sl2Geodesic t) : Set SL(2, ℝ)) ∪
      backwardHorosphericalSubgroup (sl2Geodesic t) := (lt_or_gt_of_ne ht).elim
  (fun h ↦ Or.inr <| by rw [← forwardHorosphericalSubgroup_inv, sl2Geodesic_inv]; exact
    sl2LowerHorocycle_mem_forwardHorosphericalSubgroup (neg_pos.mpr h) s)
  fun h ↦ Or.inl (sl2LowerHorocycle_mem_forwardHorosphericalSubgroup h s)

private noncomputable def sl2DiagElem (a : ℝ) (ha : a ≠ 0) : SL(2, ℝ) :=
  ⟨Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then a else if i = 1 ∧ j = 1 then a⁻¹ else 0,
    by rw [Matrix.det_fin_two]; simp [mul_inv_cancel₀ ha]⟩

@[simp] private lemma sl2DiagElem_apply (a : ℝ) (ha : a ≠ 0) (i j : Fin 2) :
    sl2DiagElem a ha i j = if i = 0 ∧ j = 0 then a else if i = 1 ∧ j = 1 then a⁻¹ else 0 := rfl

private lemma sl2_eq_bruhat_of_apply_zero_zero_ne_zero {M : SL(2, ℝ)} (ha : M 0 0 ≠ 0) :
    M = sl2LowerHorocycle (M 1 0 * (M 0 0)⁻¹) * sl2DiagElem (M 0 0) ha *
      sl2UpperHorocycle ((M 0 0)⁻¹ * M 0 1) := by
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
    have h := M.det_coe; rwa [Matrix.det_fin_two] at h
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.mul_apply, Fin.sum_univ_two, sl2LowerHorocycle_apply, sl2DiagElem_apply,
      sl2UpperHorocycle_apply, zero_ne_one, one_ne_zero, and_self, and_false, false_and, ↓reduceIte]
     field_simp; linarith)

/-- **Gauss–Bruhat horocycle generation of `SL(2, ℝ)`.** The upper and lower unipotent horocycle
subgroups generate the entire special linear group `SL(2, ℝ)`. -/
theorem closure_range_sl2Horocycles_eq_top :
    Subgroup.closure (Set.range sl2UpperHorocycle ∪ Set.range sl2LowerHorocycle) = ⊤ := by
  let H := Subgroup.closure (Set.range sl2UpperHorocycle ∪ Set.range sl2LowerHorocycle)
  have hu_pos (s : ℝ) : sl2UpperHorocycle s ∈ H := Subgroup.subset_closure (Or.inl ⟨s, rfl⟩)
  have hu_neg (s : ℝ) : sl2LowerHorocycle s ∈ H := Subgroup.subset_closure (Or.inr ⟨s, rfl⟩)
  have hdiag {a : ℝ} (ha : a ≠ 0) : sl2DiagElem a ha ∈ H := by
    rw [show sl2DiagElem a ha = sl2UpperHorocycle a * sl2LowerHorocycle (-a⁻¹) *
        sl2UpperHorocycle a * sl2UpperHorocycle (-1) * sl2LowerHorocycle 1 *
        sl2UpperHorocycle (-1) by
      ext i j; fin_cases i <;> fin_cases j <;>
        (simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.SpecialLinearGroup.coe_mul,
          Matrix.mul_apply, Fin.sum_univ_two, sl2UpperHorocycle_apply, sl2LowerHorocycle_apply,
          sl2DiagElem_apply, zero_ne_one, one_ne_zero, and_self, and_false, false_and, ↓reduceIte]
         field_simp; ring)]
    exact H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem
      (hu_pos a) (hu_neg (-a⁻¹))) (hu_pos a)) (hu_pos (-1))) (hu_neg 1)) (hu_pos (-1))
  have hmem_of_ne {M : SL(2, ℝ)} (ha : M 0 0 ≠ 0) : M ∈ H :=
    (sl2_eq_bruhat_of_apply_zero_zero_ne_zero ha) ▸
      H.mul_mem (H.mul_mem (hu_neg _) (hdiag ha)) (hu_pos _)
  rw [eq_top_iff]; intro M _; by_cases ha : M 0 0 ≠ 0
  · exact hmem_of_ne ha
  · push Not at ha
    have hc : M 1 0 ≠ 0 := fun hc0 ↦ by
      have hdet := M.det_coe; rw [Matrix.det_fin_two] at hdet
      change M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 at hdet; rw [ha, hc0] at hdet; norm_num at hdet
    have hshift_ne : (sl2UpperHorocycle 1 * M) 0 0 ≠ 0 := by
      simpa [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, ha] using hc
    rw [show M = sl2UpperHorocycle (-1) * (sl2UpperHorocycle 1 * M) by
      rw [← mul_assoc, ← sl2UpperHorocycle_add, neg_add_cancel, sl2UpperHorocycle_zero, one_mul]]
    exact H.mul_mem (hu_pos (-1)) (hmem_of_ne hshift_ne)

private lemma mautnerSubgroup_sl2Geodesic_eq_top {t : ℝ} (ht : t ≠ 0) :
    mautnerSubgroup (sl2Geodesic t) = ⊤ := by
  have hsub {g : SL(2, ℝ)} (h : g ∈ (forwardHorosphericalSubgroup (sl2Geodesic t) : Set _) ∪
      backwardHorosphericalSubgroup (sl2Geodesic t)) : g ∈ mautnerSubgroup (sl2Geodesic t) :=
    h.elim (fun hg ↦ forwardHorosphericalSubgroup_le_mautnerSubgroup _ hg)
      (fun hg ↦ backwardHorosphericalSubgroup_le_mautnerSubgroup _ hg)
  rw [eq_top_iff, ← closure_range_sl2Horocycles_eq_top, Subgroup.closure_le]
  rintro g (⟨s, rfl⟩ | ⟨s, rfl⟩)
  · exact hsub (sl2UpperHorocycle_mem_horospherical_union ht s)
  · exact hsub (sl2LowerHorocycle_mem_horospherical_union ht s)

private lemma sl2_horocycle_geodesic_one_identity {ε : ℝ} (hε : ε ≠ 0) :
    sl2UpperHorocycle ((Real.exp 1 - 1) / ε) * sl2LowerHorocycle ε *
      sl2UpperHorocycle (-Real.exp (-1) * ((Real.exp 1 - 1) / ε)) =
      sl2Geodesic 1 * sl2LowerHorocycle (Real.exp 1 * ε) := by
  set s := (Real.exp 1 - 1) / ε
  have hsε : s * ε = Real.exp 1 - 1 := div_mul_cancel₀ (Real.exp 1 - 1) hε
  have hexp : Real.exp 1 * Real.exp (-1) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.mul_apply, Fin.sum_univ_two, sl2UpperHorocycle_apply, sl2LowerHorocycle_apply,
      sl2Geodesic_apply, zero_ne_one, one_ne_zero, and_self, and_false, false_and, ↓reduceIte,
      mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul]
  · linarith
  · linear_combination -s * hexp - Real.exp (-1) * s * hsε
  · linear_combination -ε * hexp
  · linear_combination -hexp - Real.exp (-1) * hsε

private def sl2Weyl : SL(2, ℝ) := ⟨Matrix.of fun i j : Fin 2 ↦
  if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0, by rw [Matrix.det_fin_two]; simp⟩

@[simp] private lemma sl2Weyl_apply (i j : Fin 2) :
    sl2Weyl i j = if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0 := rfl

private lemma sl2UpperHorocycle_mul_sl2Weyl (s : ℝ) :
    sl2UpperHorocycle s * sl2Weyl = sl2Weyl * sl2LowerHorocycle (-s) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
section SL2Unitary
variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  {π : ContRepresentation 𝕜 SL(2, ℝ) V}
/-- **Planar `SL(2, ℝ)` Mautner phenomenon**: in any strongly continuous unitary representation `π`
of `SL(2, ℝ)`, any unit-modulus eigenvector of `π (sl2Geodesic t)` (`t ≠ 0`) is `SL(2, ℝ)`-fixed. -/
theorem sl2_apply_eq_self_of_sl2Geodesic_smul (hπ : π.IsUnitary) (hsc : π.IsJointlyContinuous)
    {t : ℝ} (ht : t ≠ 0) {v : V} {c : 𝕜} (heig : π (sl2Geodesic t) v = c • v) (hc : ‖c‖ = 1)
    (g : SL(2, ℝ)) : π g v = v :=
  hπ.apply_eq_self_of_mem_mautnerSubgroup_of_smul hsc
    (by rw [mautnerSubgroup_sl2Geodesic_eq_top ht]; trivial) heig hc

/-- Fixed-vector `SL(2, ℝ)` Mautner phenomenon: `π (sl2Geodesic t) v = v` (`t ≠ 0`) fixes `v`. -/
theorem sl2_apply_eq_self_of_sl2Geodesic_eq (hπ : π.IsUnitary) (hsc : π.IsJointlyContinuous)
    {t : ℝ} (ht : t ≠ 0) {v : V} (hv : π (sl2Geodesic t) v = v) (g : SL(2, ℝ)) : π g v = v :=
  sl2_apply_eq_self_of_sl2Geodesic_smul hπ hsc ht (c := (1 : 𝕜)) (by simpa using hv) norm_one g

/-- **Planar `SL(2, ℝ)` upper-horocycle Mautner phenomenon**: in strongly continuous unitary `π`,
invariance under `sl2UpperHorocycle s` (`s : ℝ`) forces `SL(2, ℝ)`-invariance. -/
theorem sl2_apply_eq_self_of_forall_sl2UpperHorocycle_eq (hπ : π.IsUnitary)
    (hsc : π.IsJointlyContinuous) {v : V} (hv : ∀ s : ℝ, π (sl2UpperHorocycle s) v = v)
    (g : SL(2, ℝ)) : π g v = v := by
  have hid_inner (n : ℕ) : ⟪π (sl2LowerHorocycle (1 / ((n : ℝ) + 1))) v, v⟫_𝕜 =
      ⟪π (sl2Geodesic 1) (π (sl2LowerHorocycle (Real.exp 1 * (1 / ((n : ℝ) + 1)))) v), v⟫_𝕜 := by
    have hmat := congrArg (fun m : SL(2, ℝ) ↦ ⟪π m v, v⟫_𝕜)
      (sl2_horocycle_geodesic_one_identity (by positivity : (1 : ℝ) / ((n : ℝ) + 1) ≠ 0))
    rwa [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, hv, hπ.inner_map_left,
      sl2UpperHorocycle_inv, hv, map_mul, mul_apply_eq_comp] at hmat
  have hlim_l : Tendsto (fun n : ℕ ↦ ⟪π (sl2LowerHorocycle (1 / ((n : ℝ) + 1))) v, v⟫_𝕜)
      atTop (𝓝 ⟪v, v⟫_𝕜) := by
    have hc : Continuous fun x : ℝ ↦ ⟪π (sl2LowerHorocycle x) v, v⟫_𝕜 :=
      ((hsc.continuous_apply v).comp continuous_sl2LowerHorocycle).inner continuous_const
    simpa only [Function.comp_def, sl2LowerHorocycle_zero, map_one, one_apply_eq_self] using
      hc.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim_r : Tendsto (fun n : ℕ ↦
      ⟪π (sl2Geodesic 1) (π (sl2LowerHorocycle (Real.exp 1 * (1 / ((n : ℝ) + 1)))) v), v⟫_𝕜)
      atTop (𝓝 ⟪π (sl2Geodesic 1) v, v⟫_𝕜) := by
    have hc : Continuous fun x : ℝ ↦
        ⟪π (sl2Geodesic 1) (π (sl2LowerHorocycle (Real.exp 1 * x)) v), v⟫_𝕜 :=
      ((π (sl2Geodesic 1)).continuous.comp ((hsc.continuous_apply v).comp
        (continuous_sl2LowerHorocycle.comp (continuous_const.mul continuous_id)))).inner
        continuous_const
    simpa only [Function.comp_def, mul_zero, sl2LowerHorocycle_zero, map_one,
      one_apply_eq_self] using hc.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
  have hsq : ‖π (sl2Geodesic 1) v - v‖ ^ 2 = 0 := by
    rw [hπ.norm_sub_sq_eq, tendsto_nhds_unique hlim_r (hlim_l.congr hid_inner),
      inner_self_eq_norm_sq (𝕜 := 𝕜), sub_self]
  exact sl2_apply_eq_self_of_sl2Geodesic_eq hπ hsc one_ne_zero
    (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))) g

/-- **Planar `SL(2, ℝ)` lower-horocycle Mautner phenomenon**: in strongly continuous unitary `π`,
invariance under `sl2LowerHorocycle s` (`s : ℝ`) forces `SL(2, ℝ)`-invariance. -/
theorem sl2_apply_eq_self_of_forall_sl2LowerHorocycle_eq (hπ : π.IsUnitary)
    (hsc : π.IsJointlyContinuous) {v : V} (hv : ∀ s : ℝ, π (sl2LowerHorocycle s) v = v)
    (g : SL(2, ℝ)) : π g v = v := by
  have hw_up (s : ℝ) : π (sl2UpperHorocycle s) (π sl2Weyl v) = π sl2Weyl v := by
    rw [← mul_apply_eq_comp, ← map_mul, sl2UpperHorocycle_mul_sl2Weyl, map_mul,
      mul_apply_eq_comp, hv]
  rw [show g = sl2Weyl⁻¹ * (sl2Weyl * g * sl2Weyl⁻¹) * sl2Weyl by group, map_mul, map_mul,
    mul_apply_eq_comp, mul_apply_eq_comp,
    sl2_apply_eq_self_of_forall_sl2UpperHorocycle_eq hπ hsc hw_up (sl2Weyl * g * sl2Weyl⁻¹),
    ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]

/-- **Weak-limit upper-horocycle invariance along `sl2Geodesic`**: if `τ k → +∞` and
`π (sl2Geodesic (τ k)) v` converges weakly to `w`, then `sl2UpperHorocycle s` fixes `w`. -/
theorem sl2UpperHorocycle_apply_eq_self_of_tendsto_weak_sl2Geodesic (hπ : π.IsUnitary)
    (hsc : π.IsJointlyContinuous) {v w : V} {τ : ℕ → ℝ} (hτ : Tendsto τ atTop atTop)
    (hw : ∀ z : V, Tendsto (fun k : ℕ ↦ ⟪π (sl2Geodesic (τ k)) v, z⟫_𝕜) atTop (𝓝 ⟪w, z⟫_𝕜))
    (s : ℝ) : π (sl2UpperHorocycle s) w = w := by
  have hexp : Tendsto (fun k : ℕ ↦ Real.exp (2 * -(τ k)) * s) atTop (𝓝 0) := by
    simpa only [Function.comp_def, zero_mul] using (Real.tendsto_exp_atBot.comp
      ((tendsto_neg_atTop_atBot.comp hτ).const_mul_atBot zero_lt_two)).mul_const s
  have hconj : Tendsto (fun k : ℕ ↦ sl2Geodesic (-(τ k)) * sl2UpperHorocycle s *
      (sl2Geodesic (-(τ k)))⁻¹) atTop (𝓝 1) := by
    simp_rw [sl2Geodesic_conj_sl2UpperHorocycle, ← sl2UpperHorocycle_zero]
    simpa only [Function.comp_def] using continuous_sl2UpperHorocycle.continuousAt.tendsto.comp hexp
  exact ContRepresentation.apply_eq_self_of_tendsto_norm_sub_and_weak hπ
    (by simpa only [sl2Geodesic_inv, neg_neg] using
      ContRepresentation.tendsto_norm_conj_sub_zero hπ hconj (hsc.continuous_apply v)) hw

/-- **Weak-limit lower-horocycle invariance along `sl2Geodesic`**: if `τ k → -∞` and
`π (sl2Geodesic (τ k)) v` converges weakly to `w`, then `sl2LowerHorocycle s` fixes `w`. -/
theorem sl2LowerHorocycle_apply_eq_self_of_tendsto_weak_sl2Geodesic (hπ : π.IsUnitary)
    (hsc : π.IsJointlyContinuous) {v w : V} {τ : ℕ → ℝ} (hτ : Tendsto τ atTop atBot)
    (hw : ∀ z : V, Tendsto (fun k : ℕ ↦ ⟪π (sl2Geodesic (τ k)) v, z⟫_𝕜) atTop (𝓝 ⟪w, z⟫_𝕜))
    (s : ℝ) : π (sl2LowerHorocycle s) w = w := by
  have hexp : Tendsto (fun k : ℕ ↦ Real.exp (-(2 * -(τ k))) * s) atTop (𝓝 0) := by
    simpa only [Function.comp_def, zero_mul] using (Real.tendsto_exp_atBot.comp
      ((hτ.const_mul_atBot zero_lt_two).congr fun k ↦ by ring)).mul_const s
  have hconj : Tendsto (fun k : ℕ ↦ sl2Geodesic (-(τ k)) * sl2LowerHorocycle s *
      (sl2Geodesic (-(τ k)))⁻¹) atTop (𝓝 1) := by
    simp_rw [sl2Geodesic_conj_sl2LowerHorocycle, ← sl2LowerHorocycle_zero]
    simpa only [Function.comp_def] using continuous_sl2LowerHorocycle.continuousAt.tendsto.comp hexp
  exact ContRepresentation.apply_eq_self_of_tendsto_norm_sub_and_weak hπ
    (by simpa only [sl2Geodesic_inv, neg_neg] using
      ContRepresentation.tendsto_norm_conj_sub_zero hπ hconj (hsc.continuous_apply v)) hw

/-- **Full `SL(2, ℝ)` invariance of forward geodesic weak limits**: if `τ k → +∞` and
`π (sl2Geodesic (τ k)) v` converges weakly to `w`, then `π g w = w` for all `g : SL(2, ℝ)`. -/
theorem sl2_apply_eq_self_of_tendsto_weak_sl2Geodesic_atTop (hπ : π.IsUnitary)
    (hsc : π.IsJointlyContinuous) {v w : V} {τ : ℕ → ℝ} (hτ : Tendsto τ atTop atTop)
    (hw : ∀ z : V, Tendsto (fun k : ℕ ↦ ⟪π (sl2Geodesic (τ k)) v, z⟫_𝕜) atTop (𝓝 ⟪w, z⟫_𝕜))
    (g : SL(2, ℝ)) : π g w = w :=
  sl2_apply_eq_self_of_forall_sl2UpperHorocycle_eq hπ hsc
    (sl2UpperHorocycle_apply_eq_self_of_tendsto_weak_sl2Geodesic hπ hsc hτ hw) g

/-- **Full `SL(2, ℝ)` invariance of backward geodesic weak limits**: if `τ k → -∞` and
`π (sl2Geodesic (τ k)) v` converges weakly to `w`, then `π g w = w` for all `g : SL(2, ℝ)`. -/
theorem sl2_apply_eq_self_of_tendsto_weak_sl2Geodesic_atBot (hπ : π.IsUnitary)
    (hsc : π.IsJointlyContinuous) {v w : V} {τ : ℕ → ℝ} (hτ : Tendsto τ atTop atBot)
    (hw : ∀ z : V, Tendsto (fun k : ℕ ↦ ⟪π (sl2Geodesic (τ k)) v, z⟫_𝕜) atTop (𝓝 ⟪w, z⟫_𝕜))
    (g : SL(2, ℝ)) : π g w = w :=
  sl2_apply_eq_self_of_forall_sl2LowerHorocycle_eq hπ hsc
    (sl2LowerHorocycle_apply_eq_self_of_tendsto_weak_sl2Geodesic hπ hsc hτ hw) g
end SL2Unitary
end SL2Mautner
end Dynamics
/-! ### 5. Howe–Moore vanishing criterion, Moore ergodicity, and strong mixing -/
namespace ContRepresentation
section DenseAndNoncompactSubgroups
variable {𝕜 G V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
/-- **Dense-subset reduction for `HasC0MatrixCoeffs`**: for unitary `π`, if `⟪π g v, w⟫_𝕜 → 0` along
`cocompact G` for all `v, w` in a dense subset `D ⊆ V`, then `π.HasC0MatrixCoeffs`. -/
theorem IsUnitary.hasC0MatrixCoeffs_of_dense [Monoid G] [TopologicalSpace G]
    {π : ContRepresentation 𝕜 G V} (hπ : π.IsUnitary) {D : Set V} (hD : Dense D)
    (h0 : ∀ v ∈ D, ∀ w ∈ D, Tendsto (fun g : G ↦ ⟪π g v, w⟫_𝕜) (cocompact G) (𝓝 0)) :
    π.HasC0MatrixCoeffs := by
  rw [hasC0MatrixCoeffs_iff]; intro v w; rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨v₀, hv₀D, hv₀⟩ := Metric.mem_closure_iff.mp (hD v) (ε / (3 * (‖w‖ + 1))) (by positivity)
  obtain ⟨w₀, hw₀D, hw₀⟩ := Metric.mem_closure_iff.mp (hD w) (ε / (3 * (‖v₀‖ + 1))) (by positivity)
  rw [dist_eq_norm] at hv₀ hw₀
  filter_upwards [Metric.tendsto_nhds.mp (h0 v₀ hv₀D w₀ hw₀D) (ε / 3) (by positivity)] with g hg
  rw [dist_zero_right] at hg ⊢
  have h1 : ‖⟪π g (v - v₀), w⟫_𝕜‖ < ε / 3 := ((hπ.norm_inner_map_le g (v - v₀) w).trans
    (mul_le_mul_of_nonneg_left (by linarith : ‖w‖ ≤ ‖w‖ + 1) (norm_nonneg _))).trans_lt <|
    (mul_lt_mul_of_pos_right hv₀ (by positivity : 0 < ‖w‖ + 1)).trans_eq (by field_simp)
  have h2 : ‖⟪π g v₀, w - w₀⟫_𝕜‖ < ε / 3 := ((hπ.norm_inner_map_le g v₀ (w - w₀)).trans
    (mul_le_mul_of_nonneg_right (by linarith : ‖v₀‖ ≤ ‖v₀‖ + 1) (norm_nonneg _))).trans_lt <|
    (mul_lt_mul_of_pos_left hw₀ (by positivity : 0 < ‖v₀‖ + 1)).trans_eq (by field_simp)
  rw [show ⟪π g v, w⟫_𝕜 = ⟪π g (v - v₀), w⟫_𝕜 + ⟪π g v₀, w - w₀⟫_𝕜 + ⟪π g v₀, w₀⟫_𝕜 by
    rw [map_sub, inner_sub_left, inner_sub_right]; ring]; exact norm_add₃_le.trans_lt (by linarith)

/-- **Absence of non-compactly stabilized nonzero vectors**: if `π.HasC0MatrixCoeffs` and `H ≤ G` is
contained in no compact subset of `G`, then `∀ h ∈ H, ‖⟪π h v, v⟫_𝕜‖ = ‖v‖ ^ 2` forces `v = 0`. -/
theorem HasC0MatrixCoeffs.eq_zero_of_forall_norm_inner_eq_sq [Group G] [TopologicalSpace G]
    {π : ContRepresentation 𝕜 G V} (hπ : π.HasC0MatrixCoeffs) {H : Subgroup G}
    (hH : ∀ K : Set G, IsCompact K → ¬ (H : Set G) ⊆ K) {v : V}
    (hv : ∀ h ∈ H, ‖⟪π h v, v⟫_𝕜‖ = ‖v‖ ^ 2) : v = 0 := by
  by_contra hv0; obtain ⟨K, hK, hlt⟩ := (hasC0MatrixCoeffs_iff_forall_pos_exists_isCompact.mp hπ)
    v v (sq_pos_of_pos (norm_pos_iff.mpr hv0))
  obtain ⟨h, hhH, hhK⟩ := not_subset.mp (hH K hK); exact (hlt h hhK).ne (hv h hhH)

/-- **Trivial `H`-invariants of `C₀` representations**: if `π.HasC0MatrixCoeffs` and `H ≤ G` is
contained in no compact subset of `G`, then `(π.restrict H.subtype).invariants = ⊥`. -/
theorem HasC0MatrixCoeffs.invariants_restrict_eq_bot [Group G] [TopologicalSpace G]
    {π : ContRepresentation 𝕜 G V} (hπ : π.HasC0MatrixCoeffs) {H : Subgroup G}
    (hH : ∀ K : Set G, IsCompact K → ¬ (H : Set G) ⊆ K) : (π.restrict H.subtype).invariants = ⊥ :=
  (Submodule.eq_bot_iff _).mpr fun v hv ↦ hπ.eq_zero_of_forall_norm_inner_eq_sq hH fun h hh ↦ by
    rw [mem_invariants_restrict.mp hv h hh, inner_self_eq_norm_sq_to_K, norm_pow,
      RCLike.norm_ofReal, abs_norm]
end DenseAndNoncompactSubgroups
section KoopmanDynamics
/-- **Howe–Moore vanishing of mean-zero Koopman matrix coefficients** for an ergodic action on a
probability space `(X, ν)` when `HasHoweMooreProperty.{max u v} 𝕜 G` holds. -/
theorem HasHoweMooreProperty.hasC0MatrixCoeffs_koopmanMeanZeroRep.{u, v} {𝕜 : Type u} {G : Type*}
    {X : Type v} [RCLike 𝕜] [Group G] [TopologicalSpace G] [MeasurableSpace X] [MulAction G X]
    [MeasurableConstSMul G X] (ν : Measure X) [IsProbabilityMeasure ν] [ErgodicSMul G X ν]
    (hm : HasHoweMooreProperty.{max u v} 𝕜 G)
    (hsc : (koopmanRep G ν 𝕜 𝕜).IsJointlyContinuous) :
    (koopmanMeanZeroRep 𝕜 ν G).HasC0MatrixCoeffs := by
  have := (isClosed_meanZeroLp 𝕜 ν).completeSpace_coe
  have hu0 := isUnitary_koopmanMeanZeroRep 𝕜 ν G
  have hsc0 : (koopmanMeanZeroRep 𝕜 ν G).IsJointlyContinuous :=
    hu0.isJointlyContinuous_iff_forall_continuous_apply.mpr fun u ↦
      Topology.IsInducing.subtypeVal.continuous_iff.mpr <|
        (hsc.continuous_apply u.val).congr fun g ↦ (coe_koopmanMeanZeroRep_apply 𝕜 ν g u).symm
  have herg_top : ErgodicSMul (⊤ : Subgroup G) X ν := ⟨fun {_} hA hinv ↦
    ErgodicSMul.aeconst_of_forall_preimage_smul_ae_eq hA fun g ↦ hinv ⟨g, Subgroup.mem_top g⟩⟩
  refine hm.hasC0MatrixCoeffs hu0 hsc0 ?_; rw [← invariants_restrict_top]
  exact (ergodicSMul_subgroup_iff_invariants_meanZeroLp_eq_bot 𝕜 ν _).mp herg_top

private lemma ergodic_smul_of_ergodicSMul_zpowers {G X : Type*} [Group G] [MeasurableSpace X]
    [MulAction G X] [MeasurableConstSMul G X] {ν : Measure X} [SMulInvariantMeasure G X ν] {h : G}
    (herg : ErgodicSMul (Subgroup.zpowers h) X ν) : Ergodic (h • ·) ν := by
  refine Ergodic.of_preimage_eq (measurePreserving_smul h ν) fun s hs hinv ↦
    herg.aeconst_of_forall_preimage_smul_ae_eq hs ?_
  have hpos (n : ℕ) : (h ^ n • ·) ⁻¹' s = s := Nat.rec (by ext x; simp)
    (fun m ih ↦ by rw [show (h ^ (m + 1) • ·) ⁻¹' s = (h • ·) ⁻¹' ((h ^ m • ·) ⁻¹' s) by
      ext x; simp [pow_succ, mul_smul], ih, hinv]) n
  rintro ⟨_, k, rfl⟩; cases k with
  | ofNat n => simp [Subgroup.mk_smul, hpos n]
  | negSucc n =>
    have h2 : ((h ^ (n + 1))⁻¹ • ·) ⁻¹' s = s := by
      nth_rw 1 [← hpos (n + 1)]; ext x; simp [← mul_smul]
    rw [show (fun x : X ↦ (⟨h ^ Int.negSucc n, Subgroup.zpow_mem_zpowers h (Int.negSucc n)⟩ :
        Subgroup.zpowers h) • x) = ((h ^ (n + 1))⁻¹ • ·) by
      funext x; rw [Subgroup.mk_smul, zpow_negSucc], h2]
section ProbMixingHelpers
variable {𝕜 X : Type*} [RCLike 𝕜] [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν]
private lemma lp_const_eq_smul_one (c : 𝕜) : Lp.const 2 ν c =
    c • indicatorConstLp 2 MeasurableSet.univ (measure_ne_top ν Set.univ) (1 : 𝕜) := by
  rw [indicatorConstLp_univ]; simpa using (Lp.constₗ 2 ν 𝕜).map_smul c (1 : 𝕜)

private lemma inner_const_left_eq_zero_of_mem_meanZeroLp (c : 𝕜) {u : Lp 𝕜 2 ν}
    (hu : u ∈ meanZeroLp 𝕜 ν) : ⟪Lp.const 2 ν c, u⟫_𝕜 = 0 := by
  rw [lp_const_eq_smul_one c, inner_smul_left, L2.inner_indicatorConstLp_one .univ
    (measure_ne_top ν _) u, Measure.restrict_univ,
    (mem_meanZeroLp_iff 𝕜 ν).mp hu, mul_zero]

private lemma sub_integral_const_mem_meanZeroLp (f : Lp 𝕜 2 ν) :
    f - Lp.const 2 ν (∫ x, f x ∂ν) ∈ meanZeroLp 𝕜 ν := by
  rw [mem_meanZeroLp_iff, integral_congr_ae (Lp.coeFn_sub f _),
    integral_sub' ((Lp.memLp f).integrable one_le_two) ((Lp.memLp _).integrable one_le_two),
    ← indicatorConstLp_univ, integral_indicatorConstLp .univ (measure_ne_top ν _), probReal_univ,
    one_smul, sub_self]

private lemma koopmanRep_const {G : Type*} [Group G] [MulAction G X] [MeasurableConstSMul G X]
    [SMulInvariantMeasure G X ν] (g : G) (c : 𝕜) :
    koopmanRep G ν 𝕜 𝕜 g (Lp.const 2 ν c) = Lp.const 2 ν c := by
  rw [koopmanRep_apply, ← indicatorConstLp_univ]
  exact Lp.indicatorConstLp_compMeasurePreserving .univ (measure_ne_top ν _) c
    (measurePreserving_smul g⁻¹ ν)
end ProbMixingHelpers
section ProbMixing
variable {𝕜 G X : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [MeasurableSpace X]
  [MulAction G X] [MeasurableConstSMul G X] {ν : Measure X} [SMulInvariantMeasure G X ν]
  [IsProbabilityMeasure ν]
/-- **Dynamical Moore ergodicity criterion**: if `(koopmanMeanZeroRep 𝕜 ν G).HasC0MatrixCoeffs`,
every subgroup `H ≤ G` contained in no compact subset of `G` acts ergodically on `(X, ν)`. -/
theorem HasC0MatrixCoeffs.ergodicSMul_subgroup (hc0 : (koopmanMeanZeroRep 𝕜 ν G).HasC0MatrixCoeffs)
    {H : Subgroup G} (hH : ∀ K : Set G, IsCompact K → ¬ (H : Set G) ⊆ K) : ErgodicSMul H X ν :=
  (ergodicSMul_subgroup_iff_invariants_meanZeroLp_eq_bot 𝕜 ν H).mpr
    (hc0.invariants_restrict_eq_bot hH)

private lemma tendsto_inner_koopmanRep (hc0 : (koopmanMeanZeroRep 𝕜 ν G).HasC0MatrixCoeffs)
    {g : ℕ → G} (hg : Tendsto g atTop (cocompact G)) (φ ψ : Lp 𝕜 2 ν) :
    Tendsto (fun n : ℕ ↦ ⟪koopmanRep G ν 𝕜 𝕜 (g n) φ, ψ⟫_𝕜) atTop
      (𝓝 (star (∫ x, φ x ∂ν) * ∫ x, ψ x ∂ν)) := by
  let cφ : 𝕜 := ∫ x, φ x ∂ν; let cψ : 𝕜 := ∫ x, ψ x ∂ν
  let φ₀ : meanZeroLp 𝕜 ν := ⟨φ - Lp.const 2 ν cφ, sub_integral_const_mem_meanZeroLp φ⟩
  let ψ₀ : meanZeroLp 𝕜 ν := ⟨ψ - Lp.const 2 ν cψ, sub_integral_const_mem_meanZeroLp ψ⟩
  have hid (n : ℕ) : ⟪koopmanRep G ν 𝕜 𝕜 (g n) φ, ψ⟫_𝕜 =
      star cφ * cψ + ⟪koopmanMeanZeroRep 𝕜 ν G (g n) φ₀, ψ₀⟫_𝕜 := by
    conv_lhs => rw [(add_sub_cancel (Lp.const 2 ν cφ) φ).symm,
      (add_sub_cancel (Lp.const 2 ν cψ) ψ).symm]
    rw [map_add, koopmanRep_const, inner_add_left, inner_add_right, inner_add_right]
    have horth1 : ⟪Lp.const 2 ν cφ, ψ₀.val⟫_𝕜 = 0 :=
      inner_const_left_eq_zero_of_mem_meanZeroLp cφ ψ₀.property
    have horth2 : ⟪koopmanRep G ν 𝕜 𝕜 (g n) φ₀.val, Lp.const 2 ν cψ⟫_𝕜 = 0 := inner_eq_zero_symm.mp
      (inner_const_left_eq_zero_of_mem_meanZeroLp cψ (koopmanRep_mem_meanZeroLp 𝕜 ν φ₀.property
          (g n)))
    have hconst : ⟪Lp.const 2 ν cφ, Lp.const 2 ν cψ⟫_𝕜 = star cφ * cψ := by
      rw [lp_const_eq_smul_one (ν := ν) cφ, lp_const_eq_smul_one (ν := ν) cψ, inner_smul_left,
        inner_smul_right, L2.inner_indicatorConstLp_one .univ (measure_ne_top ν _),
        Measure.restrict_univ, integral_indicatorConstLp .univ (measure_ne_top ν _), probReal_univ,
        one_smul, RCLike.star_def, mul_one]
    rw [horth1, horth2, hconst, Submodule.coe_inner, coe_koopmanMeanZeroRep_apply]; ring
  simp_rw [hid]; simpa only [Function.comp_def, add_zero] using
    tendsto_const_nhds.add ((hc0.tendsto_inner φ₀ ψ₀).comp hg)

/-- **Howe–Moore correlation decay**: on a probability space `(X, ν)` with `C₀` mean-zero Koopman
coefficients and `g n → cocompact G`, `∫ φ((g n)⁻¹ • x) * star (ψ x) ∂ν → (∫ φ) * star (∫ ψ)`. -/
theorem HasC0MatrixCoeffs.tendsto_integral_smul_mul_star
    (hc0 : (koopmanMeanZeroRep 𝕜 ν G).HasC0MatrixCoeffs) {g : ℕ → G}
    (hg : Tendsto g atTop (cocompact G)) (φ ψ : Lp 𝕜 2 ν) :
    Tendsto (fun n : ℕ ↦ ∫ x, φ ((g n)⁻¹ • x) * star (ψ x) ∂ν) atTop
      (𝓝 ((∫ x, φ x ∂ν) * star (∫ x, ψ x ∂ν))) := by
  have hlim := (continuous_star.tendsto _).comp (tendsto_inner_koopmanRep hc0 hg φ ψ)
  rw [show star (star (∫ x, φ x ∂ν) * ∫ x, ψ x ∂ν) = (∫ x, φ x ∂ν) * star (∫ x, ψ x ∂ν) by
    rw [star_mul', star_star, mul_comm]] at hlim; refine hlim.congr fun n ↦ ?_
  dsimp only [Function.comp_apply]; rw [L2.inner_def, RCLike.star_def, ← integral_conj]
  refine integral_congr_ae ((coeFn_koopmanRep (G := G) (𝕜 := 𝕜) (V := 𝕜) ν (g n) φ).mono
    fun x hx ↦ ?_)
  dsimp only at hx ⊢; rw [hx, RCLike.inner_apply, map_mul, RingHomCompTriple.comp_apply,
    RingHom.id_apply, ← RCLike.star_def, mul_comm]

/-- **Howe–Moore asymptotic set-independence (`ν.real`)**: for `(koopmanMeanZeroRep 𝕜 ν G)` `C₀` and
`g n → cocompact G`, `ν.real (((g n • ·) ⁻¹' A) ∩ B) → ν.real A * ν.real B`. -/
theorem HasC0MatrixCoeffs.tendsto_measureReal_preimage_smul_inter [IsTopologicalGroup G]
    (hc0 : (koopmanMeanZeroRep 𝕜 ν G).HasC0MatrixCoeffs) {g : ℕ → G}
    (hg : Tendsto g atTop (cocompact G)) {A B : Set X} (hA : MeasurableSet A)
    (hB : MeasurableSet B) :
    Tendsto (fun n : ℕ ↦ ν.real (((g n • ·) ⁻¹' A) ∩ B)) atTop (𝓝 (ν.real A * ν.real B)) := by
  have hg_inv : Tendsto (fun n : ℕ ↦ (g n)⁻¹) atTop (cocompact G) := by
    rw [← (Homeomorph.inv G).map_cocompact]; exact tendsto_map.comp hg
  let uA : Lp 𝕜 2 ν := indicatorConstLp 2 hA (measure_ne_top ν A) (1 : 𝕜)
  let uB : Lp 𝕜 2 ν := indicatorConstLp 2 hB (measure_ne_top ν B) (1 : 𝕜)
  have hlim := ((RCLike.continuous_re (K := 𝕜)).tendsto _).comp
    (tendsto_inner_koopmanRep hc0 hg_inv uA uB)
  have hterm (n : ℕ) : RCLike.re ⟪koopmanRep G ν 𝕜 𝕜 (g n)⁻¹ uA, uB⟫_𝕜 =
      ν.real (((g n • ·) ⁻¹' A) ∩ B) := by
    rw [koopmanRep_apply, inv_inv, Lp.indicatorConstLp_compMeasurePreserving hA
      (measure_ne_top ν A) (1 : 𝕜) (measurePreserving_smul (g n) ν),
      L2.inner_indicatorConstLp_one_indicatorConstLp_one (hA.preimage (measurable_const_smul _)) hB,
      RCLike.ofReal_re]
  have hrhs : RCLike.re (star (∫ x, uA x ∂ν) * ∫ x, uB x ∂ν) = ν.real A * ν.real B := by
    have hIA : ∫ x, uA x ∂ν = (ν.real A : 𝕜) := by
      simpa [uA, RCLike.ofReal_alg] using integral_indicatorConstLp hA (measure_ne_top ν A) (1 : 𝕜)
    have hIB : ∫ x, uB x ∂ν = (ν.real B : 𝕜) := by
      simpa [uB, RCLike.ofReal_alg] using integral_indicatorConstLp hB (measure_ne_top ν B) (1 : 𝕜)
    rw [hIA, hIB, RCLike.star_def, RCLike.conj_ofReal, ← RCLike.ofReal_mul, RCLike.ofReal_re]
  simpa only [Function.comp_def, hterm, hrhs] using hlim

/-- **Howe–Moore asymptotic set-independence (`ν`)**: for `(koopmanMeanZeroRep 𝕜 ν G)` `C₀` and
`g n → cocompact G`, `ν (((g n • ·) ⁻¹' A) ∩ B) → ν A * ν B`. -/
theorem HasC0MatrixCoeffs.tendsto_measure_preimage_smul_inter [IsTopologicalGroup G]
    (hc0 : (koopmanMeanZeroRep 𝕜 ν G).HasC0MatrixCoeffs) {g : ℕ → G}
    (hg : Tendsto g atTop (cocompact G)) {A B : Set X} (hA : MeasurableSet A)
    (hB : MeasurableSet B) :
    Tendsto (fun n : ℕ ↦ ν (((g n • ·) ⁻¹' A) ∩ B)) atTop (𝓝 (ν A * ν B)) := by
  have hreal := (ENNReal.continuous_ofReal.tendsto _).comp
    (hc0.tendsto_measureReal_preimage_smul_inter hg hA hB)
  rw [ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal, ofReal_measureReal] at hreal
  exact hreal.congr fun n ↦ by simp [Function.comp_apply, ofReal_measureReal]

/-- **Howe–Moore strong mixing** on `(X, ν)` when `(koopmanMeanZeroRep 𝕜 ν G)` is `C₀`. -/
theorem HasC0MatrixCoeffs.isStronglyMixing_smul [IsTopologicalGroup G]
    (hc0 : (koopmanMeanZeroRep 𝕜 ν G).HasC0MatrixCoeffs) {h : G}
    (hh : Tendsto (fun n : ℕ ↦ h ^ n) atTop (cocompact G)) : IsStronglyMixing (h • ·) ν := by
  rw [isStronglyMixing_prob_iff]; refine ⟨measurePreserving_smul h ν, fun A B hA hB ↦ ?_⟩
  have hiter (n : ℕ) : (h • ·)^[n] = (h ^ n • · : X → X) := Nat.rec (by funext x; simp)
    (fun m ih ↦ by funext x; rw [Function.iterate_succ_apply', ih, pow_succ', mul_smul]) n
  simpa only [hiter] using hc0.tendsto_measureReal_preimage_smul_inter hh hA hB
end ProbMixing
/-- **Koopman eigenfunction rigidity**: if `(koopmanMeanZeroRep ℂ ν G).HasC0MatrixCoeffs` and
`Subgroup.zpowers h` lies in no compact set, every Koopman eigenfunction of `(h • ·)` has eigenvalue
`1` and is `ν`-a.e. constant. -/
theorem HasC0MatrixCoeffs.eq_one_and_ae_eq_const_of_isKoopmanEigenfunction {G X : Type*} [Group G]
    [TopologicalSpace G] [MeasurableSpace X] [MulAction G X] [MeasurableConstSMul G X]
    {ν : Measure X} [SMulInvariantMeasure G X ν] [IsProbabilityMeasure ν]
    (hc0 : (koopmanMeanZeroRep ℂ ν G).HasC0MatrixCoeffs) {h : G}
    (hh : ∀ K : Set G, IsCompact K → ¬ (Subgroup.zpowers h : Set G) ⊆ K) {c : ℂ} {f : X → ℂ}
    (hf : IsKoopmanEigenfunction (h • ·) ν c f) :
    c = 1 ∧ ∃ a : ℂ, a ≠ 0 ∧ f =ᵐ[ν] Function.const X a := by
  have herg := ergodic_smul_of_ergodicSMul_zpowers (hc0.ergodicSMul_subgroup hh)
  have hc_norm : ‖c‖ = 1 := herg.toMeasurePreserving.norm_eq_one_of_isKoopmanEigenfunction hf
  have hc0_ne : c ≠ 0 := norm_ne_zero_iff.mp (hc_norm.symm ▸ one_ne_zero)
  have hf2 : MemLp f 2 ν := Ergodic.memLp_two_of_isKoopmanEigenfunction herg hf
  let u : Lp ℂ 2 ν := hf2.toLp f
  have hu_ne : u ≠ 0 := fun h0 ↦
    hf.not_ae_eq_zero (hf2.coeFn_toLp.symm.trans ((Lp.ext_iff.mp h0).trans (Lp.coeFn_zero _ _ _)))
  have hu_smul : koopmanRep G ν ℂ ℂ h⁻¹ u = c • u := Lp.ext_iff.mpr <|
    (coeFn_koopmanRep (G := G) (𝕜 := ℂ) (V := ℂ) ν h⁻¹ u).trans <| by
      simp only [inv_inv]; exact ((herg.quasiMeasurePreserving.ae_eq_comp hf2.coeFn_toLp).trans
        hf.comp_ae_eq).trans ((Lp.coeFn_smul c u).trans
          (hf2.coeFn_toLp.mono fun _ hx ↦ congrArg (c * ·) hx)).symm
  have hc1 : c = 1 := by
    by_contra hne1
    have hu_mean0 : u ∈ meanZeroLp ℂ ν := by
      rw [mem_meanZeroLp_iff]
      have hint1 : ∫ x, (koopmanRep G ν ℂ ℂ h⁻¹ u) x ∂ν = ∫ x, u x ∂ν := by
        rw [integral_congr_ae (coeFn_koopmanRep (G := G) (𝕜 := ℂ) (V := ℂ) ν h⁻¹ u),
          (measurePreserving_smul h⁻¹⁻¹ ν).integral_comp (measurableEmbedding_const_smul h⁻¹⁻¹)]
      have hint2 : ∫ x, (koopmanRep G ν ℂ ℂ h⁻¹ u) x ∂ν = c * ∫ x, u x ∂ν := by
        rw [hu_smul, integral_congr_ae (Lp.coeFn_smul c u)]
        simpa only [Pi.smul_apply, smul_eq_mul] using integral_const_mul c (u : X → ℂ)
      have hsub : (c - 1) * ∫ x, u x ∂ν = 0 := by linear_combination hint2.symm.trans hint1
      exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne1)
    let u₀ : meanZeroLp ℂ ν := ⟨u, hu_mean0⟩
    have hu₀_inv : koopmanMeanZeroRep ℂ ν G h⁻¹ u₀ = c • u₀ := Subtype.ext <| by
      rw [coe_koopmanMeanZeroRep_apply, Submodule.coe_smul, hu_smul]
    have hu₀_h : koopmanMeanZeroRep ℂ ν G h u₀ = c⁻¹ • u₀ := by
      simpa only [inv_inv, pow_one] using apply_pow_inv_of_smul hu₀_inv hc0_ne 1
    have hzpow : ∀ k : ℤ, koopmanMeanZeroRep ℂ ν G (h ^ k) u₀ = (c ^ (-k)) • u₀
      | .ofNat n => by rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_neg, zpow_natCast, ← inv_pow]
                       exact apply_pow_of_smul hu₀_h n
      | .negSucc n => by
        rw [zpow_negSucc, ← inv_pow, Int.negSucc_eq, neg_neg, ← Nat.cast_add_one, zpow_natCast]
        exact apply_pow_of_smul hu₀_inv (n + 1)
    refine hu_ne (congrArg Subtype.val (hc0.eq_zero_of_forall_norm_inner_eq_sq hh (v := u₀) ?_))
    rintro _ ⟨k, rfl⟩; rw [hzpow k, Submodule.coe_inner, Submodule.coe_smul, inner_smul_left,
      inner_self_eq_norm_sq_to_K, norm_mul, RCLike.norm_conj, norm_zpow, hc_norm, one_zpow,
      one_mul, norm_pow, RCLike.norm_ofReal, abs_norm, Submodule.norm_coe]
  subst hc1; obtain ⟨a, ha_ne, hae⟩ := herg.exists_smul_of_isKoopmanEigenfunction_of_isFiniteMeasure
    (isKoopmanEigenfunction_const_one (h • ·) hf.measure_ne_zero) hf
  exact ⟨rfl, a, ha_ne, hae.mono fun _ hx ↦ by simpa using hx⟩
end KoopmanDynamics
/-! ### 6. Compact Howe–Moore groups, Euclidean counterexample, and `[Nontrivial]` witnesses -/
section CompactAndWitnesses
/-- **Compact vacuity of `HasC0MatrixCoeffs`**: on compact `G`, `cocompact G = ⊥`. -/
theorem hasC0MatrixCoeffs_of_compactSpace {𝕜 G V : Type*} [RCLike 𝕜] [Monoid G]
    [TopologicalSpace G] [CompactSpace G] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    (π : ContRepresentation 𝕜 G V) : π.HasC0MatrixCoeffs :=
  hasC0MatrixCoeffs_iff.mpr fun _ _ ↦ by rw [cocompact_eq_bot]; exact tendsto_bot

/-- **Compact groups have the Howe–Moore property** (`cocompact G = ⊥`). -/
theorem hasHoweMooreProperty_of_compactSpace.{u, v, w} {𝕜 : Type v} {G : Type w} [RCLike 𝕜]
    [Group G] [TopologicalSpace G] [CompactSpace G] : HasHoweMooreProperty.{u} 𝕜 G :=
  hasHoweMooreProperty_iff.mpr fun _ _ _ _ π _ _ _ ↦ hasC0MatrixCoeffs_of_compactSpace π

/-- `[Nontrivial]` positive witness for `HasHoweMooreProperty` on `Circle` (with active `π`). -/
theorem exists_nontrivial_hasHoweMooreProperty.{u} :
    Nontrivial Circle ∧ HasHoweMooreProperty.{u} ℂ Circle ∧
      ∃ π : ContRepresentation ℂ Circle ℂ,
        π.IsUnitary ∧ π.IsJointlyContinuous ∧ π.invariants = ⊥ ∧ π.HasC0MatrixCoeffs := by
  have hnt : Nontrivial Circle := ⟨1, Circle.exp Real.pi, fun h ↦ by
    have h1 := congrArg (↑· : Circle → ℂ) h; simp [Complex.exp_pi_mul_I] at h1; norm_num at h1⟩
  let π : ContRepresentation ℂ Circle ℂ := .ofMonoidHom
    { toFun z := (z : ℂ) • ContinuousLinearMap.id ℂ ℂ, map_one' := by ext; simp
      map_mul' z₁ z₂ := ContinuousLinearMap.ext fun w ↦ mul_assoc (z₁ : ℂ) (z₂ : ℂ) w }
  have hπ_apply (z : Circle) (w : ℂ) : π z w = (z : ℂ) * w := rfl
  have hu : π.IsUnitary := (isUnitary_iff_norm_map _).mpr fun z w ↦ by
    rw [hπ_apply, norm_mul, Circle.norm_coe, one_mul]
  have hsc : π.IsJointlyContinuous :=
    IsJointlyContinuous.of_continuous (continuous_subtypeVal.smul continuous_const)
  have hinv : π.invariants = ⊥ := (Submodule.eq_bot_iff _).mpr fun w hw ↦ by
    have hpi := hw (Circle.exp Real.pi); rw [hπ_apply, Circle.coe_exp, Complex.exp_pi_mul_I] at hpi
    exact (mul_eq_zero.mp (by linear_combination -hpi : (2 : ℂ) * w = 0)).resolve_left (by norm_num)
  have hm0 : HasHoweMooreProperty.{0} ℂ Circle := hasHoweMooreProperty_of_compactSpace
  exact ⟨hnt, hasHoweMooreProperty_of_compactSpace, π, hu, hsc, hinv,
    hm0.hasC0MatrixCoeffs hu hsc hinv⟩

/-- **Abelian failure**: `Multiplicative ℝ` fails `HasHoweMooreProperty.{0} ℂ`. -/
theorem not_hasHoweMooreProperty_multiplicative_real :
    ¬ HasHoweMooreProperty.{0} ℂ (Multiplicative ℝ) := fun hm ↦ by
  let ξ : ℝ := 2 * Real.pi; have hξ : ξ ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hinv : (expAddCharRep ξ).invariants = ⊥ := (Submodule.eq_bot_iff _).mpr fun z hz ↦ by
    have hpi := hz (Multiplicative.ofAdd (Real.pi / ξ))
    rw [expAddCharRep_apply, toAdd_ofAdd, mul_div_cancel₀ _ hξ, Complex.exp_pi_mul_I] at hpi
    exact (mul_eq_zero.mp (by linear_combination -hpi : (2 : ℂ) * z = 0)).resolve_left (by norm_num)
  obtain ⟨K, hK, hlt⟩ := (hasC0MatrixCoeffs_iff_forall_pos_exists_isCompact.mp
    (hm.hasC0MatrixCoeffs (isUnitary_expAddCharRep ξ) (isJointlyContinuous_expAddCharRep ξ) hinv))
    1 1 (ε := 1 / 2) (by norm_num)
  have hK' : IsCompact (Multiplicative.toAdd '' K) := hK.image continuous_id
  obtain ⟨M, hM_pos, hM⟩ := hK'.isBounded.exists_pos_norm_le
  let g₀ : Multiplicative ℝ := Multiplicative.ofAdd (M + 1)
  have hg₀ : g₀ ∉ K := fun hmem ↦ by
    have hle := hM _ ⟨g₀, hmem, rfl⟩
    rw [toAdd_ofAdd, Real.norm_of_nonneg (by linarith : 0 ≤ M + 1)] at hle; linarith
  have h1 := hlt g₀ hg₀; rw [expAddCharRep_apply, mul_one, RCLike.inner_apply, one_mul,
    Complex.norm_conj, Complex.norm_exp_ofReal_mul_I] at h1; norm_num at h1

/-- `[Nontrivial]` negative witness: the trivial unitary representation of `Multiplicative ℝ` on
`ℂ` does not have `C₀` matrix coefficients. -/
theorem not_hasC0MatrixCoeffs_trivial_multiplicative_real :
    ¬ (ContRepresentation.trivial ℂ (Multiplicative ℝ) ℂ).HasC0MatrixCoeffs := fun hc0 ↦ by
  obtain ⟨K, hK, hlt⟩ :=
    (hasC0MatrixCoeffs_iff_forall_pos_exists_isCompact.mp hc0) 1 1 (ε := 1 / 2) (by norm_num)
  have hK' : IsCompact (Multiplicative.toAdd '' K) := hK.image continuous_id
  obtain ⟨M, hM_pos, hM⟩ := hK'.isBounded.exists_pos_norm_le
  let g₀ : Multiplicative ℝ := Multiplicative.ofAdd (M + 1)
  have hg₀ : g₀ ∉ K := fun hmem ↦ by
    have hle := hM _ ⟨g₀, hmem, rfl⟩
    rw [toAdd_ofAdd, Real.norm_of_nonneg (by linarith : 0 ≤ M + 1)] at hle; linarith
  have h1 := hlt g₀ hg₀; simp at h1; norm_num at h1

private lemma hasC0MatrixCoeffs_lpPerm_int (𝕜 : Type*) [RCLike 𝕜] :
    (lpPerm 𝕜 (Multiplicative ℤ) ℤ).HasC0MatrixCoeffs := by
  refine (isUnitary_lpPerm 𝕜 (Multiplicative ℤ) ℤ).hasC0MatrixCoeffs_of_dense
    (dense_lpIntFiniteSupportSubmodule 𝕜) ?_
  have : DiscreteTopology (Multiplicative ℤ) := DiscreteTopology.of_continuous_injective
    (f := Multiplicative.toAdd) continuous_id Multiplicative.toAdd.injective
  intro v hv w hw; rw [SetLike.mem_coe, mem_lpIntFiniteSupportSubmodule_iff] at hv hw
  classical
  let F : Finset (Multiplicative ℤ) :=
    hw.toFinset.biUnion fun b ↦ hv.toFinset.image fun a ↦ Multiplicative.ofAdd (b - a)
  rw [cocompact_eq_cofinite]; refine tendsto_nhds_of_eventually_eq ?_
  filter_upwards [F.finite_toSet.compl_mem_cofinite] with g hg
  rw [lp.inner_eq_tsum]; refine (tsum_congr fun b ↦ ?_).trans tsum_zero
  by_cases hwb : (w : ℤ → 𝕜) b = 0
  · rw [hwb, inner_zero_right]
  · rw [lpPerm_apply_apply]
    have hva : (v : ℤ → 𝕜) (g⁻¹ • b) = 0 := by
      by_contra hv_ne
      refine hg (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨b,
        hw.mem_toFinset.mpr (Function.mem_support.mpr hwb),
        Finset.mem_image.mpr ⟨g⁻¹ • b, hv.mem_toFinset.mpr (Function.mem_support.mpr hv_ne), ?_⟩⟩))
      exact Multiplicative.toAdd.injective
        (by change b - (-Multiplicative.toAdd g + b) = Multiplicative.toAdd g; ring)
    rw [hva, inner_zero_left]

/-- `[Nontrivial]` positive/negative witnesses for `HasC0MatrixCoeffs` on `Multiplicative ℤ`. -/
theorem exists_nontrivial_hasC0MatrixCoeffs_and_not :
    Nontrivial (Multiplicative ℤ) ∧ Nontrivial (lp (fun _ : ℤ ↦ ℂ) 2) ∧
      (lpPerm ℂ (Multiplicative ℤ) ℤ).HasC0MatrixCoeffs ∧ ¬ (ContRepresentation.trivial ℂ
        (Multiplicative ℤ) (lp (fun _ : ℤ ↦ ℂ) 2)).HasC0MatrixCoeffs := by
  have hntG : Nontrivial (Multiplicative ℤ) := ⟨Multiplicative.ofAdd (0 : ℤ),
    Multiplicative.ofAdd (1 : ℤ), fun h ↦ zero_ne_one (Multiplicative.ofAdd.injective h)⟩
  have hntV : Nontrivial (lp (fun _ : ℤ ↦ ℂ) 2) := ⟨0, lpIntBasisVec ℂ 0, fun h ↦ by
    have h1 := norm_lpIntBasisVec ℂ 0; rw [← h, norm_zero] at h1; exact zero_ne_one h1⟩
  refine ⟨hntG, hntV, hasC0MatrixCoeffs_lpPerm_int ℂ, fun hc0 ↦ ?_⟩
  have : DiscreteTopology (Multiplicative ℤ) := DiscreteTopology.of_continuous_injective
    (f := Multiplicative.toAdd) continuous_id Multiplicative.toAdd.injective
  have := Infinite.of_injective (α := ℤ) Multiplicative.ofAdd Multiplicative.ofAdd.injective
  have hlim := hc0.tendsto_inner (lpIntBasisVec ℂ 0) (lpIntBasisVec ℂ 0)
  rw [cocompact_eq_cofinite, show (fun g : Multiplicative ℤ ↦
      ⟪ContRepresentation.trivial ℂ (Multiplicative ℤ) (lp (fun _ : ℤ ↦ ℂ) 2) g
        (lpIntBasisVec ℂ 0), lpIntBasisVec ℂ 0⟫_ℂ) = fun _ ↦ (1 : ℂ) from funext fun _ ↦ by
    simp [inner_self_eq_norm_sq_to_K, norm_lpIntBasisVec]] at hlim
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim)
end CompactAndWitnesses
end ContRepresentation
namespace Dynamics
/-- `[Nontrivial]` positive/negative witnesses for `forwardHorosphericalSubgroup` in `SL(2, ℝ)`. -/
theorem exists_nontrivial_mem_and_notMem_forwardHorosphericalSubgroup :
    Nontrivial SL(2, ℝ) ∧ sl2LowerHorocycle 1 ≠ 1 ∧
      sl2LowerHorocycle 1 ∈ forwardHorosphericalSubgroup (sl2Geodesic 1) ∧
      sl2UpperHorocycle 1 ∉ forwardHorosphericalSubgroup (sl2Geodesic 1) := by
  have hlo_ne : sl2LowerHorocycle 1 ≠ 1 := fun h ↦ by simpa using congrArg (· 1 0) h
  refine ⟨⟨sl2LowerHorocycle 1, 1, hlo_ne⟩, hlo_ne,
    sl2LowerHorocycle_mem_forwardHorosphericalSubgroup zero_lt_one 1, fun hup ↦ ?_⟩
  rw [mem_forwardHorosphericalSubgroup_iff] at hup
  have hcont : Continuous fun M : SL(2, ℝ) ↦ (M : Matrix (Fin 2) (Fin 2) ℝ) 0 1 :=
    (continuous_apply 1).comp ((continuous_apply 0).comp continuous_subtypeVal)
  have h01 : Tendsto (fun n : ℕ ↦ Real.exp (2 * n)) atTop (𝓝 0) := by
    have h := hcont.continuousAt.tendsto.comp hup
    rw [Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply_ne zero_ne_one] at h
    exact h.congr fun n ↦ by
      dsimp only [Function.comp_apply]; rw [sl2Geodesic_pow_conj_sl2UpperHorocycle]; simp
  obtain ⟨N, hN⟩ := (Metric.tendsto_nhds.mp h01 (1 / 2) (by norm_num)).exists
  rw [Real.dist_eq, sub_zero, abs_of_pos (Real.exp_pos _)] at hN
  linarith [Real.one_le_exp (by positivity : (0 : ℝ) ≤ 2 * (N : ℝ))]
end Dynamics
