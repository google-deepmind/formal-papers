/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Lie.Unitary
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import TauCeti.Geometry.Lie.ContinuousFunctor
public import TauCeti.Geometry.Lie.Subgroup.Immersed.Differential
public import TauCeti.Geometry.Lie.Subgroup.Unitary.Basic
public import TauCeti.Geometry.Lie.Subgroup.Unitary.Matrix
public import TauCeti.Geometry.Manifold.Algebra.TypeTags

import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import TauCeti.Analysis.Matrix.Normal
import TauCeti.Analysis.Matrix.UnitaryGroup.Basic
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Geometry.Lie.Adjoint.Compact
import TauCeti.Geometry.Lie.Exponential.CommutativeGroup.Basic
import TauCeti.Geometry.Lie.Subgroup.Center
import TauCeti.Geometry.Lie.Subgroup.Immersed.Uniqueness
import TauCeti.Geometry.Lie.Subgroup.Kernel
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.RepresentationTheory.Compact.RepresentativeDensity
import TauCeti.RepresentationTheory.Compact.UnitaryModel
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic

/-!
# Mostow's Closedness Theorem for Compact Lie Groups and Unitary Embeddings

This module establishes Cartan's no-small-subgroups theorem for finite-dimensional real Lie
groups, faithful unitary embeddings of compact Lie groups into `U(D)` and `GL (Fin D) ℂ`,
Mostow's closedness theorem for connected semisimple immersed Lie subgroups of compact Lie groups,
finiteness of the center and local infinitude, and the irrational torus line negative witness.

## Main declarations

* `LieGroup.hasNoSmallSubgroups_of_lieGroup`: Cartan's no-small-subgroups theorem for
  finite-dimensional real Lie groups without a boundaryless-model hypothesis.
* `LieGroup.exists_faithful_unitary_embedding`, `LieGroup.toGLContinuousMonoidHom`,
  `LieGroup.exists_faithful_gl_unitary_embedding`: faithful continuous `U(D)` and smooth
  `GL (Fin D) ℂ` embeddings of compact Lie groups.
* `LieGroup.isClosed_of_isSemisimple`,
  `LieGroup.range_lieMapToHom_eq_lieSubalgebraOfSubgroup`: Mostow's closedness theorem and
  Lie-subalgebra identification.
* `LieGroup.finite_center_of_isSemisimple`,
  `LieGroup.infinite_inter_nhds_one_of_nontrivial`, `LieGroup.infinite_of_nontrivial`:
  finite center and local infinitude.
* `LieGroup.irrationalLineHom`, `LieGroup.irrationalLineData`,
  `LieGroup.irrationalLine_not_isClosed_and_not_isSemisimple`: irrational torus line negative
  witness showing semisimplicity cannot be dropped.

## References

* Lorenzo Mattioli, Adam Sawicki, *On the universality and membership problems for quantum
  gates*, arXiv:2110.04210 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology Manifold
open scoped ContDiff Manifold Matrix

namespace LieGroup

open TauCeti TauCeti.Lie

section FaithfulUnitaryEmbedding

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-- Every finite-dimensional smooth real Lie group has no small subgroups, without requiring a
boundaryless model with corners. -/
theorem hasNoSmallSubgroups_of_lieGroup
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    (K : Type*) [TopologicalSpace K] [ChartedSpace H K] [Group K] [LieGroup I ∞ K] :
    ∃ U ∈ 𝓝 (1 : K), ∀ S : Subgroup K, (S : Set K) ⊆ U → S = ⊥ := by
  let _ : T2Space K := I.t2Space_of_lieGroup ∞
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation I K) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  obtain ⟨r, hr_pos, hr_log⟩ :=
    Metric.eventually_nhds_iff.mp (eventually_lieLog_lieExp (I := I) (G := K))
  let U : Set K :=
    {g : K | lieExp (lieLog (I := I) (G := K) g) = g ∧ ‖lieLog (I := I) (G := K) g‖ < r / 2}
  have hU_mem : U ∈ 𝓝 (1 : K) := (eventually_lieExp_lieLog (I := I) (G := K)).and <|
    (contMDiffAt_lieLog_one (I := I) (G := K)).continuousAt.norm.preimage_mem_nhds
      (Iio_mem_nhds (by rw [lieLog_one, norm_zero]; exact half_pos hr_pos))
  refine ⟨U, hU_mem, fun S hSU ↦ eq_bot_iff.mpr fun g hgS ↦ ?_⟩
  let X := lieLog (I := I) (G := K) g; have hX_exp : lieExp X = g := (hSU hgS).1
  have hX_zero : X = 0 := by
    by_contra hX_ne
    have hex : ∃ k : ℕ, r / 2 ≤ (2 : ℝ) ^ k * ‖X‖ :=
      ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const
        (norm_pos_iff.mpr hX_ne) |>.eventually_ge_atTop (r / 2)).exists
    classical
    let k : ℕ := Nat.find hex; have hk_ge : r / 2 ≤ (2 : ℝ) ^ k * ‖X‖ := Nat.find_spec hex
    have hk_ne : k ≠ 0 := fun hk0 ↦ by
      have h0 : r / 2 ≤ (2 : ℝ) ^ 0 * ‖X‖ := by simpa [hk0] using hk_ge
      rw [pow_zero, one_mul] at h0; linarith [(hSU hgS).2]
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne
    have hm_lt : (2 : ℝ) ^ m * ‖X‖ < r / 2 := by
      by_contra hle
      exact Nat.find_min hex (lt_of_lt_of_eq (Nat.lt_succ_self m) hm.symm) (not_lt.mp hle)
    have hnorm_scaled : ‖((2 ^ (m + 1) : ℕ) : ℝ) • X‖ < r := by
      rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _), Nat.cast_pow, Nat.cast_ofNat,
        pow_succ']
      linarith
    have hlog_pow :
        lieLog (I := I) (G := K) (g ^ (2 ^ (m + 1))) = ((2 ^ (m + 1) : ℕ) : ℝ) • X := by
      rw [show g ^ (2 ^ (m + 1)) = lieExp (((2 ^ (m + 1) : ℕ) : ℝ) • X) by
        rw [← hX_exp, ← lieExp_nsmul, Nat.cast_smul_eq_nsmul]]
      exact hr_log (by simpa [dist_zero_right] using hnorm_scaled)
    have hlt_half := (hSU (S.pow_mem hgS (2 ^ (m + 1)))).2
    rw [hlog_pow, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _), Nat.cast_pow,
      Nat.cast_ofNat] at hlt_half
    have hpow_ge : r / 2 ≤ (2 : ℝ) ^ (m + 1) * ‖X‖ := by simpa [hm] using hk_ge
    linarith
  rw [← hX_exp, hX_zero, lieExp_zero, Subgroup.mem_bot]

private def reindexUnitaryGroup {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (e : m ≃ n) :
    Matrix.unitaryGroup m ℂ →* Matrix.unitaryGroup n ℂ where
  toFun A := ⟨Matrix.reindex e e
      (A : Matrix m m ℂ), Matrix.submatrix_equiv_mem_unitary.mpr A.property⟩
  map_one' := Subtype.ext (by simp [Matrix.reindex_apply])
  map_mul' _ _ := Subtype.ext
    (by simp only [Matrix.reindex_apply, Submonoid.coe_mul, Matrix.submatrix_mul_equiv])

private lemma continuous_reindexUnitaryGroup {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (e : m ≃ n) : Continuous (reindexUnitaryGroup e) :=
  continuous_induced_rng.mpr (continuous_pi fun i ↦ continuous_pi fun j ↦
    (continuous_apply (e.symm j)).comp ((continuous_apply (e.symm i)).comp continuous_subtypeVal))

private lemma continuous_unitarySum {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] :
    Continuous (Matrix.UnitaryGroup.sum (α := ℂ) (n := m) (m := n)) := by
  refine continuous_induced_rng.mpr (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_)
  have heq : (fun p : Matrix.unitaryGroup m ℂ × Matrix.unitaryGroup n ℂ ↦
      (Matrix.UnitaryGroup.sum p : Matrix (m ⊕ n) (m ⊕ n) ℂ) i j) =
      fun p ↦ Matrix.fromBlocks (p.1 : Matrix m m ℂ) 0 0 (p.2 : Matrix n n ℂ) i j :=
    funext fun p ↦ by simp only [Matrix.UnitaryGroup.coe_sum]
  change Continuous fun p : Matrix.unitaryGroup m ℂ × Matrix.unitaryGroup n ℂ ↦
    (Matrix.UnitaryGroup.sum p : Matrix (m ⊕ n) (m ⊕ n) ℂ) i j
  rw [heq]
  have h1 : Continuous
      fun p : Matrix.unitaryGroup m ℂ × Matrix.unitaryGroup n ℂ ↦ (p.1 : Matrix m m ℂ) :=
    (continuous_subtypeVal : Continuous fun u : Matrix.unitaryGroup m ℂ ↦ (u : Matrix m m ℂ)).comp
      continuous_fst
  have h2 : Continuous
      fun p : Matrix.unitaryGroup m ℂ × Matrix.unitaryGroup n ℂ ↦ (p.2 : Matrix n n ℂ) :=
    (continuous_subtypeVal : Continuous fun u : Matrix.unitaryGroup n ℂ ↦ (u : Matrix n n ℂ)).comp
      continuous_snd
  cases i with
  | inl a => cases j with
    | inl b => exact (continuous_apply b).comp ((continuous_apply a).comp h1)
    | inr _ => exact continuous_const
  | inr a => cases j with
    | inl _ => exact continuous_const
    | inr b => exact (continuous_apply b).comp ((continuous_apply a).comp h2)

private def combineUnitaryReps {K : Type*} [Group K] [TopologicalSpace K] :
    (L : List (Σ n : ℕ, {φ : K →* Matrix.unitaryGroup (Fin n) ℂ // Continuous φ})) →
    Σ D : ℕ,
      {Φ : K →* Matrix.unitaryGroup (Fin D) ℂ //
        Continuous Φ ∧ ∀ g, Φ g = 1 ↔ ∀ p ∈ L, p.2.val g = 1}
  | [] => ⟨0, ⟨1, continuous_const, fun _ ↦ by simp⟩⟩
  | ⟨n, ⟨φ, hφ⟩⟩ :: rest =>
    let ⟨D', ⟨Ψ, hΨ, hker⟩⟩ := combineUnitaryReps rest
    let inc := reindexUnitaryGroup (finSumFinEquiv : Fin n ⊕ Fin D' ≃ Fin (n + D'))
    let Φ : K →* Matrix.unitaryGroup (Fin (n + D')) ℂ :=
      inc.comp (Matrix.UnitaryGroup.sum.comp (φ.prod Ψ))
    ⟨n + D', ⟨Φ, (continuous_reindexUnitaryGroup finSumFinEquiv).comp
      (continuous_unitarySum.comp (hφ.prodMk hΨ)), fun g ↦ ⟨fun hg p hp ↦ by
        have hsum : Matrix.UnitaryGroup.sum (φ g, Ψ g) = 1 := Subtype.ext <| by
          have hval : Matrix.reindex finSumFinEquiv finSumFinEquiv
              ((Matrix.UnitaryGroup.sum (φ g, Ψ g) :
                  Matrix.unitaryGroup (Fin n ⊕ Fin D') ℂ) :
                Matrix (Fin n ⊕ Fin D') (Fin n ⊕ Fin D') ℂ) = 1 := by
            simpa [Φ, inc, reindexUnitaryGroup] using congrArg Subtype.val hg
          ext i j; simpa [Matrix.reindex_apply, Matrix.one_apply] using
            congrFun (congrFun hval (finSumFinEquiv i)) (finSumFinEquiv j)
        have hpair := Matrix.UnitaryGroup.sum_injective (hsum.trans (map_one _).symm)
        rcases List.mem_cons.mp hp with rfl | hp
        · exact congrArg Prod.fst hpair
        · exact (hker g).mp (congrArg Prod.snd hpair) p hp,
      fun hall ↦ by
        have h1 : φ g = 1 := hall ⟨n, ⟨φ, hφ⟩⟩ (by simp)
        have h2 : Ψ g = 1 := (hker g).mpr fun p hp ↦ hall p (by simp [hp])
        change Φ g = 1; simp only [Φ, MonoidHom.comp_apply, MonoidHom.prod_apply, h1, h2]
        have hone :
            ((1 : Matrix.unitaryGroup (Fin n) ℂ), (1 : Matrix.unitaryGroup (Fin D') ℂ)) = 1 := rfl
        rw [hone, map_one, map_one]⟩⟩⟩

private noncomputable def unitaryRepToMatrixHom {K : Type*} [Group K] {n : ℕ}
    (ρ : ContRepresentation ℂ K (EuclideanSpace ℂ (Fin n))) (hρ : ContRepresentation.IsUnitary ρ) :
    K →* Matrix.unitaryGroup (Fin n) ℂ where
  toFun g := ⟨(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).symm (ρ g),
    Matrix.mem_unitaryGroup_iff_inner_toEuclideanCLM.mpr fun x y ↦ by
      simp only [StarAlgEquiv.apply_symm_apply]; exact hρ.inner_map_map g x y⟩
  map_one' := Subtype.ext (by simp)
  map_mul' _ _ := Subtype.ext (by simp)

/-- **Faithful unitary embedding of a compact Lie group**: every compact Hausdorff
finite-dimensional smooth real Lie group admits a continuous injective homomorphism into
`Matrix.unitaryGroup (Fin D) ℂ` for some `D : ℕ`. -/
theorem exists_faithful_unitary_embedding
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    (K : Type*) [TopologicalSpace K] [ChartedSpace H K] [Group K]
    [LieGroup I ∞ K] [CompactSpace K] [T2Space K] :
    ∃ (D : ℕ) (Φ : K →* Matrix.unitaryGroup (Fin D) ℂ), Continuous Φ ∧ Function.Injective Φ := by
  let _ : IsTopologicalGroup K := topologicalGroup_of_lieGroup I ∞
  obtain ⟨U, hU_nhds, hU_nss⟩ := hasNoSmallSubgroups_of_lieGroup (I := I) K
  obtain ⟨V, hVU, hV_open, h1V⟩ := mem_nhds_iff.mp hU_nhds
  have hsep : ∀ g ∈ (Vᶜ : Set K),
      ∃ (n : ℕ) (φ : K →* Matrix.unitaryGroup (Fin n) ℂ), Continuous φ ∧ φ g ≠ 1 := by
    intro g hgV
    obtain ⟨n, π, hπ_cont, hπ_ne⟩ :=
      TauCeti.exists_contRepresentation_apply_ne (𝕜 := ℂ) g 1 (fun h ↦ hgV (h ▸ h1V))
    obtain ⟨e, he_unit⟩ := π.exists_isUnitary_congr hπ_cont
    let ρ := ContinuousLinearEquiv.congr e π; let φ := unitaryRepToMatrixHom ρ he_unit
    refine ⟨n, φ, continuous_induced_rng.mpr (Matrix.continuous_toEuclideanCLM_symm.comp
      (ContinuousLinearEquiv.continuous_congr e hπ_cont)), fun h1 ↦ hπ_ne ?_⟩
    have hclm := congrArg (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)) (congrArg Subtype.val h1)
    have hρ1 : ρ g = 1 := by simpa [φ, unitaryRepToMatrixHom] using hclm
    rw [map_one] at hπ_ne ⊢
    exact ContinuousLinearMap.ext fun x ↦ e.injective <| by
      simpa [ρ, one_apply_eq_self] using DFunLike.congr_fun hρ1 (e x)
  choose dim rep hrep_cont hrep_ne using hsep
  obtain ⟨s, hs⟩ := hV_open.isClosed_compl.isCompact.elim_finite_subcover
    (fun g : (Vᶜ : Set K) ↦ {x : K | rep g.val g.property x ≠ 1})
    (fun g ↦ isOpen_ne.preimage (hrep_cont g.val g.property))
    (fun g hg ↦ Set.mem_iUnion.mpr ⟨⟨g, hg⟩, hrep_ne g hg⟩)
  let L : List (Σ n : ℕ, {φ : K →* Matrix.unitaryGroup (Fin n) ℂ // Continuous φ}) :=
    s.toList.map fun g ↦ ⟨dim g.val g.property, ⟨rep g.val g.property, hrep_cont g.val g.property⟩⟩
  obtain ⟨D, Φ, hΦ_cont, hΦ_ker⟩ := combineUnitaryReps L
  refine ⟨D, Φ, hΦ_cont, (injective_iff_map_eq_one Φ).mpr fun g hg ↦ ?_⟩
  have hker_sub : (Φ.ker : Set K) ⊆ U := fun x hx ↦ hVU <| by
    by_contra hxVc; obtain ⟨q, hqs, hxq⟩ := Set.mem_iUnion₂.mp (hs hxVc)
    exact hxq ((hΦ_ker x).mp hx _ (List.mem_map.mpr ⟨q, Finset.mem_toList.mpr hqs, rfl⟩))
  exact Subgroup.mem_bot.mp ((hU_nss Φ.ker hker_sub) ▸ (MonoidHom.mem_ker.mpr hg))

section GLLift

attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar
attribute [local instance 100] LieRing.ofAssociativeRing
open scoped Matrix.Norms.Operator

/-- Lift a continuous unitary representation to a `ContinuousMonoidHom` into invertible
matrices. -/
@[expose]
noncomputable def toGLContinuousMonoidHom {K : Type*} [Group K] [TopologicalSpace K] {D : ℕ}
    (Φ : K →* Matrix.unitaryGroup (Fin D) ℂ) (hΦ : Continuous Φ) :
    K →ₜ* (Matrix (Fin D) (Fin D) ℂ)ˣ where
  toMonoidHom := Unitary.toUnits.comp Φ
  continuous_toFun := (Unitary.continuous_toUnits (M := Matrix (Fin D) (Fin D) ℂ)).comp hΦ

/-- Definitional underlying `MonoidHom` of `toGLContinuousMonoidHom`. -/
theorem toGLContinuousMonoidHom_def {K : Type*} [Group K] [TopologicalSpace K] {D : ℕ}
    (Φ : K →* Matrix.unitaryGroup (Fin D) ℂ) (hΦ : Continuous Φ) :
    (toGLContinuousMonoidHom Φ hΦ).toMonoidHom = Unitary.toUnits.comp Φ := rfl

@[simp, grind =]
theorem toGLContinuousMonoidHom_apply {K : Type*} [Group K] [TopologicalSpace K] {D : ℕ}
    (Φ : K →* Matrix.unitaryGroup (Fin D) ℂ) (hΦ : Continuous Φ) (k : K) :
    ((toGLContinuousMonoidHom Φ hΦ k : (Matrix (Fin D) (Fin D) ℂ)ˣ) : Matrix (Fin D) (Fin D) ℂ) =
      (Φ k : Matrix (Fin D) (Fin D) ℂ) := rfl

/-- Every value of `toGLContinuousMonoidHom Φ hΦ` lies in `unitarySubgroup`. -/
theorem toGLContinuousMonoidHom_mem_unitarySubgroup {K : Type*} [Group K] [TopologicalSpace K]
    {D : ℕ} (Φ : K →* Matrix.unitaryGroup (Fin D) ℂ) (hΦ : Continuous Φ) (k : K) :
    toGLContinuousMonoidHom Φ hΦ k ∈ unitarySubgroup (Matrix (Fin D) (Fin D) ℂ)ˣ :=
  TauCeti.mem_unitary_units_iff.mpr (Φ k).property

/-- Injectivity of `Φ` lifts to injectivity of `toGLContinuousMonoidHom Φ hΦ`. -/
theorem toGLContinuousMonoidHom_injective {K : Type*} [Group K] [TopologicalSpace K] {D : ℕ}
    {Φ : K →* Matrix.unitaryGroup (Fin D) ℂ} (hΦ : Continuous Φ) (hinj : Function.Injective Φ) :
    Function.Injective (toGLContinuousMonoidHom Φ hΦ) := fun _ _ hxy ↦
  hinj (Subtype.ext
    (congrArg (fun g : (Matrix (Fin D) (Fin D) ℂ)ˣ ↦ (g : Matrix (Fin D) (Fin D) ℂ)) hxy))

/-- Smoothness of `toGLContinuousMonoidHom Φ hΦ` by automatic smoothness. -/
theorem contMDiff_toGLContinuousMonoidHom
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {K : Type*} [TopologicalSpace K] [ChartedSpace H K] [Group K] [LieGroup I ∞ K]
    {D : ℕ} (Φ : K →* Matrix.unitaryGroup (Fin D) ℂ) (hΦ : Continuous Φ) :
    ContMDiff I 𝓘(ℝ, Matrix (Fin D) (Fin D) ℂ) ∞ (toGLContinuousMonoidHom Φ hΦ) :=
  contMDiff_of_continuous_monoidHom _ (toGLContinuousMonoidHom Φ hΦ).continuous

/-- Injectivity of `lieMap (toGLContinuousMonoidHom Φ hΦ)` when `Φ` is injective. -/
theorem injective_lieMap_toGLContinuousMonoidHom
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {K : Type*} [TopologicalSpace K] [ChartedSpace H K] [Group K] [LieGroup I ∞ K]
    {D : ℕ} {Φ : K →* Matrix.unitaryGroup (Fin D) ℂ} (hΦ : Continuous Φ)
    (hinj : Function.Injective Φ) :
    Function.Injective (ContinuousMonoidHom.lieMap (I := I)
      (I' := 𝓘(ℝ, Matrix (Fin D) (Fin D) ℂ)) (toGLContinuousMonoidHom Φ hΦ)) := by
  let _ : Subsingleton (toGLContinuousMonoidHom Φ hΦ).ker := ⟨fun x y ↦ Subtype.ext <|
    ((toGLContinuousMonoidHom_injective hΦ hinj) (x.property.trans (map_one _).symm)).trans
      ((toGLContinuousMonoidHom_injective hΦ hinj) (y.property.trans (map_one _).symm)).symm⟩
  let _ : DiscreteTopology (toGLContinuousMonoidHom Φ hΦ).ker := Finite.instDiscreteTopology
  exact ContinuousMonoidHom.lieMap_injective_of_discreteTopology_ker
    (I := I) (I' := 𝓘(ℝ, Matrix (Fin D) (Fin D) ℂ)) (toGLContinuousMonoidHom Φ hΦ)

/-- Skew-Hermitianness of `lieMap (toGLContinuousMonoidHom Φ hΦ)` in `LieAlgebra.Unitary.u`. -/
theorem unitsLieAlgebraLieEquiv_lieMap_toGLContinuousMonoidHom_mem_u
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {K : Type*} [TopologicalSpace K] [ChartedSpace H K] [Group K] [LieGroup I ∞ K]
    {D : ℕ} (Φ : K →* Matrix.unitaryGroup (Fin D) ℂ) (hΦ : Continuous Φ)
    (X : LeftInvariantDerivation I K) :
    unitsLieAlgebraLieEquiv (R := Matrix (Fin D) (Fin D) ℂ)
      (ContinuousMonoidHom.lieMap (I := I) (I' := 𝓘(ℝ, Matrix (Fin D) (Fin D) ℂ))
        (toGLContinuousMonoidHom Φ hΦ) X) ∈ LieAlgebra.Unitary.u (Fin D) := by
  let _ : T2Space K := I.t2Space_of_lieGroup ∞
  let ψ := (toGLContinuousMonoidHom Φ hΦ).toContMDiffMonoidMorphism
    I 𝓘(ℝ, Matrix (Fin D) (Fin D) ℂ)
  have hrange : MonoidHom.range ψ.toMonoidHom ≤ unitarySubgroup (Matrix (Fin D) (Fin D) ℂ)ˣ := by
    rintro _ ⟨k, rfl⟩
    exact (congrFun (ContinuousMonoidHom.coe_toContMDiffMonoidMorphism
      (I := I) (I' := 𝓘(ℝ, Matrix (Fin D) (Fin D) ℂ)) (toGLContinuousMonoidHom Φ hΦ)) k) ▸
      toGLContinuousMonoidHom_mem_unitarySubgroup Φ hΦ k
  have hmem := range_lieMap_le_lieSubalgebraOfSubgroup ψ hrange ⟨X, rfl⟩
  rw [ContinuousMonoidHom.lieMap_def]
  have hsymm : (unitsLieAlgebraLieEquiv (R := Matrix (Fin D) (Fin D) ℂ)).symm
      (unitsLieAlgebraLieEquiv (R := Matrix (Fin D) (Fin D) ℂ) (_root_.lieMap ψ X)) ∈
      lieSubalgebraOfSubgroup (unitarySubgroup (Matrix (Fin D) (Fin D) ℂ)ˣ) := by
    rw [LieEquiv.symm_apply_apply]; exact hmem
  exact LieAlgebra.Unitary.mem_u.mpr
    ((unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_iff_conjTranspose_eq_neg
      (n := Fin D) (𝕜 := ℂ) _).mp hsymm)

/-- **Smooth faithful unitary `GL` embedding of a compact Lie group**: every compact Hausdorff
finite-dimensional smooth real Lie group admits a smooth injective homomorphism into
`(Matrix (Fin D) (Fin D) ℂ)ˣ` taking values in `Matrix.unitaryGroup (Fin D) ℂ` whose `lieMap`
is injective and takes values in skew-Hermitian matrices `LieAlgebra.Unitary.u (Fin D)`. -/
theorem exists_faithful_gl_unitary_embedding
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    (K : Type*) [TopologicalSpace K] [ChartedSpace H K] [Group K]
    [LieGroup I ∞ K] [CompactSpace K] [T2Space K] :
    ∃ (D : ℕ) (Φ : K →ₜ* (Matrix (Fin D) (Fin D) ℂ)ˣ),
      Function.Injective Φ ∧ ContMDiff I 𝓘(ℝ, Matrix (Fin D) (Fin D) ℂ) ∞ Φ ∧
      Function.Injective (ContinuousMonoidHom.lieMap
        (I := I) (I' := 𝓘(ℝ, Matrix (Fin D) (Fin D) ℂ)) Φ) ∧
      (∀ X, unitsLieAlgebraLieEquiv (R := Matrix (Fin D) (Fin D) ℂ)
        (ContinuousMonoidHom.lieMap (I := I) (I' := 𝓘(ℝ, Matrix (Fin D) (Fin D) ℂ)) Φ X) ∈
          LieAlgebra.Unitary.u (Fin D)) ∧
      (∀ k, (Φ k : Matrix (Fin D) (Fin D) ℂ) ∈ Matrix.unitaryGroup (Fin D) ℂ) := by
  obtain ⟨D, Φ₀, hcont, hinj⟩ := exists_faithful_unitary_embedding (I := I) K
  have hcont' : Continuous Φ₀ := by convert hcont; exact Matrix.linftyOpTopologicalSpace_eq _ _ _
  refine ⟨D, toGLContinuousMonoidHom Φ₀ hcont', toGLContinuousMonoidHom_injective hcont' hinj,
    contMDiff_toGLContinuousMonoidHom Φ₀ hcont',
    injective_lieMap_toGLContinuousMonoidHom hcont' hinj,
    unitsLieAlgebraLieEquiv_lieMap_toGLContinuousMonoidHom_mem_u Φ₀ hcont', fun k ↦ ?_⟩
  rw [toGLContinuousMonoidHom_apply]; exact (Φ₀ k).property

end GLLift

end FaithfulUnitaryEmbedding

section MostowClosedness

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold
attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] ImmersedLieSubgroupData.group
  ImmersedLieSubgroupData.topologicalSpace ImmersedLieSubgroupData.normedAddCommGroup
  ImmersedLieSubgroupData.normedSpace ImmersedLieSubgroupData.finiteDimensional
  ImmersedLieSubgroupData.modelTopology ImmersedLieSubgroupData.chartedSpace
  ImmersedLieSubgroupData.lieGroup

open scoped Matrix.Norms.Operator

private lemma coe_lieExp_units_matrix {N : Type*} [Fintype N] [DecidableEq N]
    (X : LeftInvariantDerivation 𝓘(ℝ, Matrix N N ℂ) (Matrix N N ℂ)ˣ) :
    ((lieExp X : (Matrix N N ℂ)ˣ) : Matrix N N ℂ) =
      NormedSpace.exp (unitsLieAlgebraEquiv (R := Matrix N N ℂ) X) := by
  let _ : NormedAlgebra ℚ (Matrix N N ℂ) := @TauCeti.normedAlgebraRatOfReal (Matrix N N ℂ) _ _
  rw [lieExp_eq_expUnit, TauCeti.expUnit_coe]

private lemma matrix_det_exp_linfty {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    (NormedSpace.exp A).det = Complex.exp A.trace := by
  convert (Matrix.det_exp A).trans (congrFun Complex.exp_eq_exp_ℂ.symm A.trace)
  exact Matrix.linftyOpTopologicalSpace_eq _ _ _

private lemma commute_units_inv_of_commute {D : ℕ} {u : (Matrix (Fin D) (Fin D) ℂ)ˣ}
    {A : Matrix (Fin D) (Fin D) ℂ} (h : Commute (u : Matrix (Fin D) (Fin D) ℂ) A) :
    Commute ((u⁻¹ : (Matrix (Fin D) (Fin D) ℂ)ˣ) : Matrix (Fin D) (Fin D) ℂ) A := by
  have h1 : ((u⁻¹ : (Matrix (Fin D) (Fin D) ℂ)ˣ) : Matrix (Fin D) (Fin D) ℂ) *
      (u : Matrix (Fin D) (Fin D) ℂ) = 1 := congrArg Units.val (inv_mul_cancel u)
  have h2 : (u : Matrix (Fin D) (Fin D) ℂ) *
      ((u⁻¹ : (Matrix (Fin D) (Fin D) ℂ)ˣ) : Matrix (Fin D) (Fin D) ℂ) = 1 :=
    congrArg Units.val (mul_inv_cancel u)
  rw [Commute, SemiconjBy]
  calc ((u⁻¹ : (Matrix (Fin D) (Fin D) ℂ)ˣ) : Matrix (Fin D) (Fin D) ℂ) * A
      = ((u⁻¹ : (Matrix (Fin D) (Fin D) ℂ)ˣ) : Matrix (Fin D) (Fin D) ℂ) *
          (A * ((u : Matrix (Fin D) (Fin D) ℂ) *
            ((u⁻¹ : (Matrix (Fin D) (Fin D) ℂ)ˣ) : Matrix (Fin D) (Fin D) ℂ))) := by
        rw [h2, Matrix.mul_one]
    _ = ((u⁻¹ : (Matrix (Fin D) (Fin D) ℂ)ˣ) : Matrix (Fin D) (Fin D) ℂ) *
          ((u : Matrix (Fin D) (Fin D) ℂ) * A) *
          ((u⁻¹ : (Matrix (Fin D) (Fin D) ℂ)ˣ) : Matrix (Fin D) (Fin D) ℂ) := by
        rw [h.eq]; simp only [Matrix.mul_assoc]
    _ = A * ((u⁻¹ : (Matrix (Fin D) (Fin D) ℂ)ˣ) : Matrix (Fin D) (Fin D) ℂ) := by
        rw [← Matrix.mul_assoc, h1, Matrix.one_mul]

section PrivateClosednessHelpers

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {K : Type*} [TopologicalSpace K] [ChartedSpace H K] [Group K]

private lemma Ad_toHom_lieMapToHom [LieGroup I ∞ K] [T2Space K] {G : Subgroup K}
    (d : ImmersedLieSubgroupData I G) (x : d.X) (Y : LeftInvariantDerivation d.I' d.X) :
    Ad (I := I) (d.toHom x) (d.lieMapToHom Y) = d.lieMapToHom (Ad (I := d.I') x Y) := by
  let _ : T2Space d.X := d.I'.t2Space_of_lieGroup ∞
  apply oneParameterSubgroup_injective (I := I) (G := K)
  apply ContinuousMonoidHom.ext; intro t; obtain ⟨t, rfl⟩ := Multiplicative.ofAdd.surjective t
  have hs₁ : t • d.lieMapToHom Y = d.lieMapToHom (t • Y) := (map_smul d.lieMapToHom t Y).symm
  rw [oneParameterSubgroup_apply, oneParameterSubgroup_apply, ← map_smul, ← conj_lieExp (I := I),
    hs₁, ← d.toHom_lieExp, ← map_inv, ← map_mul, ← map_mul,
    conj_lieExp (I := d.I') x (t • Y), map_smul, d.toHom_lieExp, map_smul]

private lemma Ad_mem_range_lieMapToHom_of_mem_topologicalClosure [LieGroup I ∞ K] [T2Space K]
    [IsTopologicalGroup K] {G : Subgroup K} (d : ImmersedLieSubgroupData I G) {h : K}
    (hh : h ∈ G.topologicalClosure) {Y : LeftInvariantDerivation I K}
    (hY : Y ∈ d.lieMapToHom.range) :
    Ad (I := I) h Y ∈ d.lieMapToHom.range := by
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation I K) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  refine closure_minimal (fun g hg ↦ ?_)
    ((d.lieMapToHom.range.toSubmodule.isClosed_of_finiteDimensional).preimage
      ((contMDiff_Ad_apply (I := I) (G := K)).continuous.comp
        (continuous_id.prodMk continuous_const)))
    (by rwa [← Subgroup.topologicalClosure_coe])
  obtain ⟨x, rfl⟩ := d.range_eq.symm ▸ hg; obtain ⟨Y₀, rfl⟩ := hY
  change Ad (I := I) (d.toHom x) (d.lieMapToHom Y₀) ∈ d.lieMapToHom.range
  rw [Ad_toHom_lieMapToHom]; exact ⟨Ad (I := d.I') x Y₀, rfl⟩

private lemma lie_mem_range_lieMapToHom_of_mem_lieSubalgebraOfSubgroup_topologicalClosure
    [LieGroup I ∞ K] [T2Space K] [IsTopologicalGroup K] {G : Subgroup K}
    (d : ImmersedLieSubgroupData I G) {X : LeftInvariantDerivation I K}
    (hX : X ∈ lieSubalgebraOfSubgroup (I := I) G.topologicalClosure)
    {Y : LeftInvariantDerivation I K} (hY : Y ∈ d.lieMapToHom.range) :
    ⁅X, Y⁆ ∈ d.lieMapToHom.range := by
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation I K) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  have hexp := (mem_lieSubalgebraOfSubgroup G.isClosed_topologicalClosure).mp hX
  let φ : ℝ → LeftInvariantDerivation I K := fun s ↦ Ad (I := I) (lieExp (I := I) (s • X)) Y
  have hφ_mem : ∀ s : ℝ, φ s ∈ d.lieMapToHom.range.toSubmodule := fun s ↦
    Ad_mem_range_lieMapToHom_of_mem_topologicalClosure d (hexp s) hY
  exact d.lieMapToHom.range.toSubmodule.isClosed_of_finiteDimensional.mem_of_tendsto
    (hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_Ad_lieExp_smul_apply_zero (I := I) X Y))
    (Eventually.of_forall fun s ↦ by
      rw [slope_def_module]; exact d.lieMapToHom.range.toSubmodule.smul_mem _
        (d.lieMapToHom.range.toSubmodule.sub_mem (hφ_mem s) (by simpa [φ] using hφ_mem 0)))

private lemma derivedSeries_one_eq_top_of_isSemisimple_subalgebra
    [LieGroup I ∞ K] [CompactSpace K] [T2Space K]
    (L : LieSubalgebra ℝ (LeftInvariantDerivation I K)) [LieAlgebra.IsSemisimple ℝ L] :
    LieAlgebra.derivedSeries ℝ L 1 = ⊤ := by
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation I K) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  obtain ⟨B₀, hsymm₀, hpos₀, hAd₀⟩ := exists_isSymm_bilinForm_Ad_invariant (I := I) (G := K)
  let B : LinearMap.BilinForm ℝ L := B₀.compl₁₂ L.incl.toLinearMap L.incl.toLinearMap
  have hpos : B.toQuadraticMap.PosDef := fun x hx ↦ hpos₀ x.val (fun h ↦ hx (Subtype.ext h))
  have hcompl := B.isCompl_center_derivedSeries_one_of_anisotropic (hsymm₀.compl₁₂ _).isRefl
    hpos.anisotropic ((lieInvariant_of_isInvariantForm hAd₀).compl₁₂ L.incl)
  rw [LieAlgebra.center_eq_bot] at hcompl; simpa using hcompl.sup_eq_top

end PrivateClosednessHelpers

private lemma commute_normedSpace_exp_of_commute {D : ℕ} {A B : Matrix (Fin D) (Fin D) ℂ}
    (hAB : Commute B A) : Commute (NormedSpace.exp B) A := by
  let S : Submodule ℂ (Matrix (Fin D) (Fin D) ℂ) :=
    { carrier := {M | Commute M A}, zero_mem' := by simp [Commute, SemiconjBy]
      add_mem' := fun {X Y} hX hY ↦ hX.add_left hY,
      smul_mem' := fun c {X} hX ↦ hX.smul_left c }
  refine S.isClosed_of_finiteDimensional.mem_of_tendsto
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℚ) B).tendsto_sum_nat
    (Eventually.of_forall fun n ↦ S.sum_mem fun k _ ↦ ?_)
  rw [← Rat.cast_smul_eq_qsmul ℂ]; exact S.smul_mem ((k.factorial⁻¹ : ℚ) : ℂ) (hAB.pow_left k)

private noncomputable def eigenspaceProjMap {D d : ℕ}
    (E_μ : Submodule ℂ (EuclideanSpace ℂ (Fin D)))
    (b : Module.Basis (Fin d) ℂ E_μ) (proj : EuclideanSpace ℂ (Fin D) →ₗ[ℂ] E_μ) :
    Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ where
  toFun M := LinearMap.toMatrix b b (proj ∘ₗ Matrix.toEuclideanLin M ∘ₗ E_μ.subtype)
  map_add' _ _ := by simp [map_add, LinearMap.comp_add, LinearMap.add_comp]
  map_smul' _ _ := by simp [map_smul, LinearMap.comp_smul, LinearMap.smul_comp]

section EigenspaceProjHelpers

variable {D d : ℕ} (E_μ : Submodule ℂ (EuclideanSpace ℂ (Fin D)))
  (b : Module.Basis (Fin d) ℂ E_μ) (proj : EuclideanSpace ℂ (Fin D) →ₗ[ℂ] E_μ)

private lemma eigenspaceProjMap_mul (hproj : ∀ w : E_μ, proj w.val = w)
    {B₁ B₂ : Matrix (Fin D) (Fin D) ℂ}
    (_hB₁ : ∀ v ∈ E_μ, Matrix.toEuclideanLin B₁ v ∈ E_μ)
    (hB₂ : ∀ v ∈ E_μ, Matrix.toEuclideanLin B₂ v ∈ E_μ) :
    eigenspaceProjMap E_μ b proj (B₁ * B₂) =
      eigenspaceProjMap E_μ b proj B₁ * eigenspaceProjMap E_μ b proj B₂ := by
  change LinearMap.toMatrix b b (proj ∘ₗ Matrix.toEuclideanLin (B₁ * B₂) ∘ₗ E_μ.subtype) =
    LinearMap.toMatrix b b (proj ∘ₗ Matrix.toEuclideanLin B₁ ∘ₗ E_μ.subtype) *
      LinearMap.toMatrix b b (proj ∘ₗ Matrix.toEuclideanLin B₂ ∘ₗ E_μ.subtype)
  rw [← LinearMap.toMatrix_comp b b b]; congr 1; ext ⟨v, hv⟩ i
  simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
    Matrix.toLpLin_mul_same]
  rw [hproj ⟨Matrix.toEuclideanLin B₂ v, hB₂ v hv⟩]

private lemma eigenspaceProjMap_one (hproj : ∀ w : E_μ, proj w.val = w) :
    eigenspaceProjMap E_μ b proj 1 = 1 := by
  change LinearMap.toMatrix b b (proj ∘ₗ Matrix.toEuclideanLin 1 ∘ₗ E_μ.subtype) = 1
  rw [← LinearMap.toMatrix_one b]; congr 1; ext ⟨v, hv⟩ i
  simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
    Matrix.toLpLin_apply, Matrix.one_mulVec, WithLp.toLp_ofLp]
  exact congrArg (fun w : E_μ ↦ (w : EuclideanSpace ℂ (Fin D)) i) (hproj ⟨v, hv⟩)

private lemma eigenspaceProjMap_exp {μ : ℂ} (hproj : ∀ w : E_μ, proj w.val = w)
    {A B : Matrix (Fin D) (Fin D) ℂ} (hE : E_μ = Module.End.eigenspace (Matrix.toEuclideanLin A) μ)
    (hAB : Commute B A) : eigenspaceProjMap E_μ b proj (NormedSpace.exp B) =
      NormedSpace.exp (eigenspaceProjMap E_μ b proj B) := by
  have hinv : ∀ {M : Matrix (Fin D) (Fin D) ℂ},
      Commute M A → ∀ v ∈ E_μ, Matrix.toEuclideanLin M v ∈ E_μ := by
    intro M hMA v hv; rw [hE, Module.End.mem_eigenspace_iff] at hv ⊢
    change Matrix.toEuclideanLin A (Matrix.toEuclideanLin M v) = μ • Matrix.toEuclideanLin M v
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, ← hMA.eq, Matrix.toLpLin_mul_same,
      LinearMap.comp_apply, hv, map_smul]
  have hpow : ∀ k : ℕ,
      eigenspaceProjMap E_μ b proj (B ^ k) = (eigenspaceProjMap E_μ b proj B) ^ k := fun k ↦ by
    induction k with
    | zero => simpa using eigenspaceProjMap_one E_μ b proj hproj
    | succ k ih => rw [pow_succ, pow_succ, eigenspaceProjMap_mul E_μ b proj hproj
        (hinv (hAB.pow_left k)) (hinv hAB), ih]
  have h1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℚ) B).mapL
    (eigenspaceProjMap E_μ b proj).toContinuousLinearMap
  simp only [LinearMap.coe_toContinuousLinearMap'] at h1
  have hsum : HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • (eigenspaceProjMap E_μ b proj B) ^ k)
      (eigenspaceProjMap E_μ b proj (NormedSpace.exp B)) := by
    convert h1 using 1; ext k; simp [hpow]
  exact hsum.unique
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℚ) (eigenspaceProjMap E_μ b proj B))

private lemma eigenspace_trace_eq_zero_of_derivedSeries
    {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] (hderived : LieAlgebra.derivedSeries ℝ 𝔤 1 = ⊤)
    (hproj : ∀ w : E_μ, proj w.val = w) (ψ : 𝔤 →ₗ⁅ℝ⁆ Matrix (Fin D) (Fin D) ℂ)
    (hinv : ∀ W : 𝔤, ∀ v ∈ E_μ, Matrix.toEuclideanLin (ψ W) v ∈ E_μ) (Y : 𝔤) :
    (eigenspaceProjMap E_μ b proj (ψ Y)).trace = 0 := by
  let τ : 𝔤 →ₗ[ℝ] ℂ :=
    { toFun := fun W ↦ (eigenspaceProjMap E_μ b proj (ψ W)).trace
      map_add' := fun W₁ W₂ ↦ by rw [map_add, map_add, Matrix.trace_add]
      map_smul' := fun c W ↦ by
        have hsmul : ψ (c • W) = (c : ℂ) • ψ W := by
          rw [map_smul]; ext i j; simp [Complex.real_smul]
        rw [hsmul, (eigenspaceProjMap E_μ b proj).map_smul, Matrix.trace_smul, RingHom.id_apply,
          smul_eq_mul]
        exact (Complex.real_smul (x := c)).symm }
  have hW_mem : Y ∈ (LieAlgebra.derivedSeries ℝ 𝔤 1).toSubmodule := by
    rw [hderived, LieSubmodule.top_toSubmodule]; exact Submodule.mem_top
  rw [← LieIdeal.toLieSubalgebra_toSubmodule, LieAlgebra.coe_derivedSeries_one_eq] at hW_mem
  change τ Y = 0
  induction hW_mem using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨W₁, W₂, rfl⟩ := hx; change (eigenspaceProjMap E_μ b proj (ψ ⁅W₁, W₂⁆)).trace = 0
    rw [ψ.map_lie, LieRing.of_associative_ring_bracket, map_sub,
      eigenspaceProjMap_mul E_μ b proj hproj (hinv W₁) (hinv W₂),
      eigenspaceProjMap_mul E_μ b proj hproj (hinv W₂) (hinv W₁),
      Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
  | zero => exact τ.map_zero
  | add _ _ _ _ h1 h2 => rw [τ.map_add, h1, h2, add_zero]
  | smul c _ _ h1 => rw [τ.map_smul, h1, smul_zero]

end EigenspaceProjHelpers

private lemma eigenspace_det_vanishing_step {D : ℕ}
    {A : Matrix (Fin D) (Fin D) ℂ} (hAu : A ∈ LieAlgebra.Unitary.u (Fin D))
    (H : Type*) [Group H] [TopologicalSpace H] (Φ : H →ₜ* (Matrix (Fin D) (Fin D) ℂ)ˣ)
    (G_sub : Subgroup H) (hG_dense : Dense (G_sub : Set H))
    (h_comm_gen : ∀ g ∈ G_sub, Commute (Φ g : Matrix (Fin D) (Fin D) ℂ) A)
    (h_det_gen : ∀ g ∈ G_sub, ∀ {d : ℕ} (E_μ : Submodule ℂ (EuclideanSpace ℂ (Fin D)))
      (b : Module.Basis (Fin d) ℂ E_μ) (proj : EuclideanSpace ℂ (Fin D) →ₗ[ℂ] E_μ) (μ : ℂ),
      E_μ = Module.End.eigenspace (Matrix.toEuclideanLin A) μ → (∀ w : E_μ, proj w.val = w) →
      (∀ M : H, Commute (Φ M : Matrix _ _ ℂ) A) →
      (∀ M : Matrix (Fin D) (Fin D) ℂ, Commute M A → ∀ v ∈ E_μ, Matrix.toEuclideanLin M v ∈ E_μ) →
      (eigenspaceProjMap E_μ b proj (Φ g : Matrix (Fin D) (Fin D) ℂ)).det = 1)
    (hexp : ∀ t : ℝ, ∃ h : H, (Φ h : Matrix (Fin D) (Fin D) ℂ) = NormedSpace.exp (t • A)) :
    A = 0 := by
  by_contra hA_ne
  let H_mat : Matrix (Fin D) (Fin D) ℂ := Complex.I • A
  have hH_herm : H_mat.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul,
      LieAlgebra.Unitary.conjTranspose_eq_neg_of_mem_u hAu]
    simp [H_mat, smul_neg, neg_smul]
  obtain ⟨v, r, hr_ne, hv_ne, hv_eig⟩ :=
    hH_herm.exists_eigenvector_of_ne_zero (smul_ne_zero Complex.I_ne_zero hA_ne)
  let μ : ℂ := -((r : ℂ) * Complex.I); have hμ_ne : μ ≠ 0 := by simp [μ, hr_ne, Complex.I_ne_zero]
  have hvA : A *ᵥ v = μ • v := by
    have hr_smul : r • v = (r : ℂ) • v := funext fun i ↦ by simp [Complex.real_smul]
    have hmul : (-Complex.I) • (H_mat *ᵥ v) = (-Complex.I) • ((r : ℂ) • v) := by
      rw [hv_eig, hr_smul]
    simp only [H_mat, Matrix.smul_mulVec, smul_smul, neg_mul, Complex.I_mul_I, neg_neg,
      one_smul] at hmul
    rw [hmul, mul_comm Complex.I (r : ℂ)]
  let E_μ := Module.End.eigenspace (Matrix.toEuclideanLin A) μ
  have hv_mem : WithLp.toLp 2 v ∈ E_μ := by
    rw [Module.End.mem_eigenspace_iff]
    ext i; simpa [Matrix.toEuclideanCLM_apply] using congrFun hvA i
  have hfin_pos : 0 < Module.finrank ℂ E_μ := Module.finrank_pos_iff.mpr ⟨⟨⟨_, hv_mem⟩, 0,
    fun h ↦ hv_ne (congrArg (fun z : E_μ ↦ (z : EuclideanSpace ℂ (Fin D)).ofLp) h)⟩⟩
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl E_μ; let proj := E_μ.projectionOnto Q hQ
  have hproj_id : ∀ w : E_μ, proj w.val = w := fun w ↦ E_μ.projectionOnto_apply_left hQ w
  let b := Module.finBasis ℂ E_μ
  have hcomm_all : ∀ h : H, Commute (Φ h : Matrix (Fin D) (Fin D) ℂ) A := fun h ↦ by
    have hcont : Continuous fun h : H ↦ (Φ h : Matrix (Fin D) (Fin D) ℂ) :=
      Units.continuous_val.comp Φ.continuous
    exact closure_minimal (fun g hg ↦ h_comm_gen g hg)
      (isClosed_eq (hcont.mul continuous_const) (continuous_const.mul hcont)) (hG_dense h)
  have hinv_E : ∀ M : Matrix (Fin D) (Fin D) ℂ,
      Commute M A → ∀ v ∈ E_μ, Matrix.toEuclideanLin M v ∈ E_μ := fun M hMA w hw ↦ by
    rw [Module.End.mem_eigenspace_iff] at hw ⊢
    change Matrix.toEuclideanLin A (Matrix.toEuclideanLin M w) = μ • Matrix.toEuclideanLin M w
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, ← hMA.eq, Matrix.toLpLin_mul_same,
      LinearMap.comp_apply, hw, map_smul]
  have hdet_all : ∀ h : H,
      (eigenspaceProjMap E_μ b proj (Φ h : Matrix (Fin D) (Fin D) ℂ)).det = 1 := fun h ↦
    closure_minimal (fun g hg ↦ h_det_gen g hg E_μ b proj μ rfl hproj_id hcomm_all hinv_E)
      (isClosed_singleton.preimage (Continuous.matrix_det
        ((eigenspaceProjMap E_μ b proj).continuous_of_finiteDimensional.comp
          (Units.continuous_val.comp Φ.continuous)))) (hG_dense h)
  have hres_A : eigenspaceProjMap E_μ b proj A = μ • 1 := by
    change LinearMap.toMatrix b b (proj ∘ₗ Matrix.toEuclideanLin A ∘ₗ E_μ.subtype) = μ • 1
    rw [← LinearMap.toMatrix_one b, ← map_smul]; congr 1; ext ⟨w, hw⟩ i
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
      Module.End.mem_eigenspace_iff.mp hw, map_smul, LinearMap.smul_apply, one_apply_eq_self]
    exact congrArg (fun z : E_μ ↦ (μ • (z : EuclideanSpace ℂ (Fin D))) i) (hproj_id ⟨w, hw⟩)
  have hexp_one : ∀ t : ℝ, Complex.exp ((t : ℂ) * ((Module.finrank ℂ E_μ : ℂ) * μ)) = 1 := by
    intro t; obtain ⟨h, hh⟩ := hexp t; have hdet := hdet_all h
    have hsmul : (t • A : Matrix (Fin D) (Fin D) ℂ) = (t : ℂ) • A := by
      ext i j; simp [Complex.real_smul]
    rw [hh, hsmul, eigenspaceProjMap_exp E_μ b proj hproj_id rfl
        ((Commute.refl A).smul_left (t : ℂ)),
      map_smul, hres_A, matrix_det_exp_linfty, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_one, Fintype.card_fin, smul_eq_mul, smul_eq_mul] at hdet
    rw [mul_comm (Module.finrank ℂ E_μ : ℂ) μ]; simpa [mul_assoc] using hdet
  have hd1 : HasDerivAt (fun t : ℝ ↦ Complex.exp ((t : ℂ) * ((Module.finrank ℂ E_μ : ℂ) * μ)))
      ((Module.finrank ℂ E_μ : ℂ) * μ) 0 := by
    simpa using ((Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := (0 : ℝ))).mul_const
      ((Module.finrank ℂ E_μ : ℂ) * μ)).cexp
  have hd1' : HasDerivAt (fun _ : ℝ ↦ (1 : ℂ)) ((Module.finrank ℂ E_μ : ℂ) * μ) 0 := by
    simpa only [funext hexp_one] using hd1
  rcases mul_eq_zero.mp (hd1'.unique (hasDerivAt_const 0 (1 : ℂ))) with hdim | hμ0
  · exact (Nat.cast_ne_zero.mpr hfin_pos.ne') hdim
  · exact hμ_ne hμ0

private lemma range_lieMapToHom_eq_lieSubalgebraOfSubgroup_topologicalClosure
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {K : Type*} [TopologicalSpace K] [ChartedSpace H K] [Group K]
    [CompactSpace K] [T2Space K] [LieGroup I ∞ K] [IsTopologicalGroup K]
    {G : Subgroup K} (d : TauCeti.Lie.ImmersedLieSubgroupData I G)
    [LieAlgebra.IsSemisimple ℝ d.lieMapToHom.range] :
    d.lieMapToHom.range = lieSubalgebraOfSubgroup (I := I) G.topologicalClosure := by
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation I K) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let H_gp : Subgroup K := G.topologicalClosure
  have hH_closed : IsClosed (H_gp : Set K) := G.isClosed_topologicalClosure
  let 𝔤 := d.lieMapToHom.range; let 𝔥 := lieSubalgebraOfSubgroup (I := I) H_gp
  have h𝔤_le_𝔥 : 𝔤 ≤ 𝔥 :=
    d.range_lieMapToHom_le.trans (lieSubalgebraOfSubgroup_mono (Subgroup.le_topologicalClosure G))
  refine le_antisymm h𝔤_le_𝔥 ?_
  let 𝔤_ideal : LieIdeal ℝ 𝔥 :=
    { carrier := {X : 𝔥 | (X : LeftInvariantDerivation I K) ∈ 𝔤}, zero_mem' := 𝔤.zero_mem
      add_mem' := fun hX hY ↦ 𝔤.add_mem hX hY, smul_mem' := fun c {_} hX ↦ 𝔤.smul_mem c hX
      lie_mem := fun {X _} hY ↦
        lie_mem_range_lieMapToHom_of_mem_lieSubalgebraOfSubgroup_topologicalClosure d X.property
            hY }
  have hderived_𝔤 := derivedSeries_one_eq_top_of_isSemisimple_subalgebra 𝔤
  obtain ⟨B₀, hsymm₀, hpos₀, hAd₀⟩ := exists_isSymm_bilinForm_Ad_invariant (I := I) (G := K)
  let B_𝔥 : LinearMap.BilinForm ℝ 𝔥 := B₀.compl₁₂ 𝔥.incl.toLinearMap 𝔥.incl.toLinearMap
  have hpos_𝔥 : B_𝔥.toQuadraticMap.PosDef := fun x hx ↦ by
    change 0 < B₀ x.val x.val; exact hpos₀ x.val (fun h ↦ hx (Subtype.ext h))
  let 𝔞 : LieIdeal ℝ 𝔥 :=
    LieAlgebra.InvariantForm.orthogonal B_𝔥 ((lieInvariant_of_isInvariantForm hAd₀).compl₁₂ 𝔥.incl)
      𝔤_ideal
  have hrestrict_nd : (B_𝔥.restrict 𝔤_ideal.toSubmodule).Nondegenerate := by
    rw [LinearMap.BilinForm.restrict_eq_compl₁₂]
    exact LinearMap.BilinForm.nondegenerate_of_anisotropic _
      (B_𝔥.anisotropic_toQuadraticMap_compl₁₂ hpos_𝔥.anisotropic 𝔤_ideal.toSubmodule.subtype
        𝔤_ideal.toSubmodule.injective_subtype)
  have hcompl : IsCompl 𝔤_ideal.toSubmodule 𝔞.toSubmodule := by
    rw [LieAlgebra.InvariantForm.orthogonal_toSubmodule]
    exact B_𝔥.isCompl_orthogonal_of_restrict_nondegenerate (hsymm₀.compl₁₂ _).isRefl hrestrict_nd
  have hinf_bot : 𝔤_ideal ⊓ 𝔞 = ⊥ := by
    rw [← LieSubmodule.toSubmodule_inj, LieSubmodule.inf_toSubmodule,
      LieSubmodule.bot_toSubmodule]
    exact hcompl.inf_eq_bot
  have hcomm_ideals : ∀ Z ∈ 𝔞, ∀ Y ∈ 𝔤_ideal, ⁅Z, Y⁆ = 0 := fun Z hZ Y hY ↦ by
    have hmem : ⁅Z, Y⁆ ∈ 𝔤_ideal ⊓ 𝔞 :=
      ⟨𝔤_ideal.lie_mem hY, by rw [← lie_skew]; exact 𝔞.neg_mem (𝔞.lie_mem hZ)⟩
    rw [hinf_bot, LieSubmodule.mem_bot] at hmem; exact hmem
  let eH := EmbeddedLieSubgroupData.ofIsClosed (I := I) hH_closed
  let _ : ChartedSpace 𝔥.toSubmodule H_gp := eH.chartedSpace
  let _ : LieGroup 𝓘(ℝ, 𝔥.toSubmodule) ∞ H_gp := eH.lieGroup
  let _ : CompactSpace H_gp := isCompact_iff_compactSpace.mp hH_closed.isCompact
  obtain ⟨D, Φ, _, _, hlieΦ_inj, hlieΦ_u, _⟩ :=
    exists_faithful_gl_unitary_embedding (I := 𝓘(ℝ, 𝔥.toSubmodule)) H_gp
  let ψ : 𝔥 →ₗ⁅ℝ⁆ Matrix (Fin D) (Fin D) ℂ :=
    (unitsLieAlgebraLieEquiv (R := Matrix (Fin D) (Fin D) ℂ)).toLieHom.comp
      ((ContinuousMonoidHom.lieMap (I := 𝓘(ℝ, 𝔥.toSubmodule))
        (I' := 𝓘(ℝ, Matrix (Fin D) (Fin D) ℂ)) Φ).comp
        eH.lieEquivLieSubalgebraOfSubgroup.symm.toLieHom)
  have hψ_inj : Function.Injective ψ :=
    (unitsLieAlgebraLieEquiv (R := Matrix (Fin D) (Fin D) ℂ)).injective.comp
      (hlieΦ_inj.comp eH.lieEquivLieSubalgebraOfSubgroup.symm.injective)
  have hΦ_exp : ∀ (X : 𝔥) (t : ℝ), (Φ ⟨lieExp (I := I) (t • (X : LeftInvariantDerivation I K)),
      (mem_lieSubalgebraOfSubgroup hH_closed).mp X.property t⟩ : Matrix (Fin D) (Fin D) ℂ) =
      NormedSpace.exp (t • ψ X) := fun X t ↦ by
    let XH := eH.lieEquivLieSubalgebraOfSubgroup.symm X
    have hsub : lieExp (I := 𝓘(ℝ, 𝔥.toSubmodule)) (t • XH) =
        ⟨lieExp (I := I) (t • (X : LeftInvariantDerivation I K)),
          (mem_lieSubalgebraOfSubgroup hH_closed).mp X.property t⟩ := Subtype.ext <| by
      rw [← eH.subtypeVal_apply, map_lieExp eH.subtypeVal (t • XH), map_smul,
        ← eH.lieMapSubtypeVal_apply, ← eH.lieEquivLieSubalgebraOfSubgroup_apply XH]
      simp [XH]
    have h2 := congrArg (fun g : (Matrix (Fin D) (Fin D) ℂ)ˣ ↦ (g : Matrix (Fin D) (Fin D) ℂ))
      (ContinuousMonoidHom.map_lieExp (I := 𝓘(ℝ, 𝔥.toSubmodule))
        (I' := 𝓘(ℝ, Matrix (Fin D) (Fin D) ℂ)) Φ (t • XH))
    rw [hsub, map_smul] at h2; rw [coe_lieExp_units_matrix, map_smul] at h2
    exact h2.trans (by simp [ψ, XH, unitsLieAlgebraEquiv_apply])
  let mkH (Y₀ : LeftInvariantDerivation I K) (hY₀ : Y₀ ∈ 𝔤) : H_gp :=
    ⟨lieExp (I := I) Y₀, by simpa using (mem_lieSubalgebraOfSubgroup hH_closed).mp (h𝔤_le_𝔥 hY₀) 1⟩
  have hΦ_mkH (Y₀ : LeftInvariantDerivation I K) (hY₀ : Y₀ ∈ 𝔤) :
      (Φ (mkH Y₀ hY₀) : Matrix (Fin D) (Fin D) ℂ) = NormedSpace.exp (ψ ⟨Y₀, h𝔤_le_𝔥 hY₀⟩) := by
    simpa [mkH] using hΦ_exp ⟨Y₀, h𝔤_le_𝔥 hY₀⟩ 1
  have hG_dense : Dense (G.subgroupOf H_gp : Set H_gp) := by
    rw [dense_iff_inter_open]; intro U hU_open ⟨h, hhU⟩
    obtain ⟨V, hV_open, rfl⟩ := isOpen_induced_iff.mp hU_open
    obtain ⟨g, hgV, hgG⟩ :=
      (mem_closure_iff.mp (by rw [← Subgroup.topologicalClosure_coe]; exact h.property)) V hV_open
          hhU
    exact ⟨⟨g, Subgroup.le_topologicalClosure G hgG⟩, hgV, hgG⟩
  have h𝔞_bot : 𝔞 = ⊥ := by
    rw [eq_bot_iff]; intro Z hZ; rw [LieSubmodule.mem_bot]; apply hψ_inj; rw [map_zero]
    have hcomm_Z : ∀ {Y₀ : LeftInvariantDerivation I K} (hY₀ : Y₀ ∈ 𝔤),
        Commute (ψ ⟨Y₀, h𝔤_le_𝔥 hY₀⟩) (ψ Z) := fun {Y₀} hY₀ ↦ by
      have h0 := congrArg ψ (hcomm_ideals Z hZ ⟨Y₀, h𝔤_le_𝔥 hY₀⟩ hY₀)
      rw [map_zero, ψ.map_lie, LieRing.of_associative_ring_bracket] at h0
      exact (sub_eq_zero.mp h0).symm
    refine eigenspace_det_vanishing_step (hlieΦ_u (eH.lieEquivLieSubalgebraOfSubgroup.symm Z))
      H_gp Φ (G.subgroupOf H_gp) hG_dense ?_ ?_ ?_
    · intro g hg
      let C_gp : Subgroup H_gp :=
        { carrier := {h : H_gp | Commute (Φ h : Matrix (Fin D) (Fin D) ℂ) (ψ Z)}
          mul_mem' := fun ha hb ↦ by
            change Commute (Φ (_ * _) : Matrix (Fin D) (Fin D) ℂ) (ψ Z)
            rw [map_mul, Units.val_mul]; exact ha.mul_left hb
          one_mem' := by change Commute (Φ 1 : Matrix (Fin D) (Fin D) ℂ) (ψ Z); simp [Commute]
          inv_mem' := fun {x} hx ↦ by
            change Commute (Φ x⁻¹ : Matrix (Fin D) (Fin D) ℂ) (ψ Z)
            rw [map_inv]; exact commute_units_inv_of_commute hx }
      have hcomm_sub : G ≤ Subgroup.map H_gp.subtype C_gp := by
        rw [d.eq_closure_lieExp_image, Subgroup.closure_le]
        rintro _ ⟨Y₀, hY₀, rfl⟩; refine ⟨mkH Y₀ hY₀, ?_, rfl⟩
        change Commute (Φ (mkH Y₀ hY₀) : Matrix (Fin D) (Fin D) ℂ) (ψ Z)
        rw [hΦ_mkH Y₀ hY₀]; exact commute_normedSpace_exp_of_commute (hcomm_Z hY₀)
      obtain ⟨h', hh', hval⟩ := hcomm_sub (Subgroup.mem_subgroupOf.mp hg)
      exact (Subtype.ext hval.symm : g = h') ▸ hh'
    · intro g hg d_dim E_μ b proj μ hE hproj hcomm_all hinv_E
      let S : Subgroup H_gp :=
        { carrier := {h : H_gp |
            (eigenspaceProjMap E_μ b proj (Φ h : Matrix (Fin D) (Fin D) ℂ)).det = 1}
          one_mem' := by
            change (eigenspaceProjMap E_μ b proj (Φ 1 : Matrix (Fin D) (Fin D) ℂ)).det = 1
            rw [map_one, Units.val_one, eigenspaceProjMap_one E_μ b proj hproj, Matrix.det_one]
          mul_mem' := fun {x y} hx hy ↦ by
            change (eigenspaceProjMap E_μ b proj (Φ (x * y) : Matrix (Fin D) (Fin D) ℂ)).det = 1
            rw [map_mul, Units.val_mul, eigenspaceProjMap_mul E_μ b proj hproj
              (hinv_E _ (hcomm_all x)) (hinv_E _ (hcomm_all y)), Matrix.det_mul, hx, hy, mul_one]
          inv_mem' := fun {x} hx ↦ by
            change (eigenspaceProjMap E_μ b proj (Φ x⁻¹ : Matrix (Fin D) (Fin D) ℂ)).det = 1
            have hmul :
                (eigenspaceProjMap E_μ b proj (Φ x⁻¹ : Matrix (Fin D) (Fin D) ℂ)).det *
                  (eigenspaceProjMap E_μ b proj (Φ x : Matrix (Fin D) (Fin D) ℂ)).det = 1 := by
              rw [← Matrix.det_mul, ← eigenspaceProjMap_mul E_μ b proj hproj
                (hinv_E _ (hcomm_all x⁻¹)) (hinv_E _ (hcomm_all x)), ← Units.val_mul, ← map_mul,
                inv_mul_cancel, map_one, Units.val_one, eigenspaceProjMap_one E_μ b proj hproj,
                Matrix.det_one]
            rwa [hx, mul_one] at hmul }
      let ψ𝔤 : 𝔤 →ₗ⁅ℝ⁆ Matrix (Fin D) (Fin D) ℂ := ψ.comp (LieSubalgebra.inclusion h𝔤_le_𝔥)
      have hG_le : G ≤ Subgroup.map H_gp.subtype S := by
        rw [d.eq_closure_lieExp_image, Subgroup.closure_le]
        rintro _ ⟨Y₀, hY₀, rfl⟩; refine ⟨mkH Y₀ hY₀, ?_, rfl⟩
        change (eigenspaceProjMap E_μ b proj (Φ (mkH Y₀ hY₀) : Matrix (Fin D) (Fin D) ℂ)).det = 1
        rw [hΦ_mkH Y₀ hY₀, eigenspaceProjMap_exp E_μ b proj hproj hE (hcomm_Z hY₀),
          matrix_det_exp_linfty]
        have htr := eigenspace_trace_eq_zero_of_derivedSeries E_μ b proj hderived_𝔤 hproj ψ𝔤
          (fun W ↦ hinv_E _ (hcomm_Z W.property)) ⟨Y₀, hY₀⟩
        change (eigenspaceProjMap E_μ b proj (ψ ⟨Y₀, h𝔤_le_𝔥 hY₀⟩)).trace = 0 at htr
        rw [htr, Complex.exp_zero]
      obtain ⟨h', hh', hval⟩ := hG_le (Subgroup.mem_subgroupOf.mp hg)
      exact (Subtype.ext hval.symm : g = h') ▸ hh'
    · intro t
      exact ⟨⟨lieExp (I := I) (t • (Z : LeftInvariantDerivation I K)),
        (mem_lieSubalgebraOfSubgroup hH_closed).mp Z.property t⟩, hΦ_exp Z t⟩
  have htop_𝔤 : 𝔤_ideal.toSubmodule = ⊤ := by simpa [h𝔞_bot] using hcompl.sup_eq_top
  intro X hX; exact (htop_𝔤 ▸ Submodule.mem_top : (⟨X, hX⟩ : 𝔥) ∈ 𝔤_ideal.toSubmodule)

/-- **Mostow's Closedness Theorem**: every connected semisimple immersed Lie subgroup of a
compact finite-dimensional smooth real Lie group is closed. -/
theorem isClosed_of_isSemisimple
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {K : Type*} [TopologicalSpace K] [ChartedSpace H K] [Group K]
    [CompactSpace K] [T2Space K] [LieGroup I ∞ K]
    {G : Subgroup K} (d : TauCeti.Lie.ImmersedLieSubgroupData I G)
    [LieAlgebra.IsSemisimple ℝ d.lieMapToHom.range] :
    IsClosed (G : Set K) := by
  let _ : IsTopologicalGroup K := topologicalGroup_of_lieGroup I ∞
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation I K) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let H_gp : Subgroup K := G.topologicalClosure
  have hH_closed : IsClosed (H_gp : Set K) := G.isClosed_topologicalClosure
  let eH := EmbeddedLieSubgroupData.ofIsClosed (I := I) hH_closed
  let 𝔥_sub := (lieSubalgebraOfSubgroup (I := I) H_gp).toSubmodule
  let _ : ChartedSpace 𝔥_sub H_gp := eH.chartedSpace
  let _ : LieGroup 𝓘(ℝ, 𝔥_sub) ∞ H_gp := eH.lieGroup
  have hd_mem : ∀ x : d.X, d.toHom x ∈ G :=
    fun x ↦ (Set.ext_iff.mp (congrArg SetLike.coe d.range_eq) _).mp ⟨x, rfl⟩
  let φ_cont : d.X →ₜ* H_gp :=
    ⟨d.toHom.codRestrict H_gp fun x ↦ Subgroup.le_topologicalClosure G (hd_mem x),
      d.contMDiff_toHom.continuous.subtype_mk _⟩
  let φ_smooth := φ_cont.toContMDiffMonoidMorphism d.I' 𝓘(ℝ, 𝔥_sub)
  have hcomp : eH.subtypeVal.comp φ_smooth = d.toContMDiffMonoidMorphism := by
    apply DFunLike.coe_injective; rw [ContMDiffMonoidMorphism.coe_comp]; funext x
    simp only [Function.comp_apply, eH.subtypeVal_apply, φ_smooth,
      ContinuousMonoidHom.coe_toContMDiffMonoidMorphism, d.toContMDiffMonoidMorphism_apply]
    rfl
  have hlie_comp : eH.lieMapSubtypeVal.comp (lieMap φ_smooth) = d.lieMapToHom := by
    have h := congrArg lieMap hcomp; rw [lieMap_comp] at h
    exact LieHom.ext fun X ↦ (eH.lieMapSubtypeVal_apply ((lieMap φ_smooth) X)).trans
      ((DFunLike.congr_fun h X).trans (DFunLike.congr_fun d.lieMap_toContMDiffMonoidMorphism X))
  have hlie_inj : Function.Injective (lieMap φ_smooth) := fun X Y hXY ↦
    d.injective_lieMapToHom (by
      rw [← DFunLike.congr_fun hlie_comp X, ← DFunLike.congr_fun hlie_comp Y,
        LieHom.comp_apply, LieHom.comp_apply, hXY])
  have hlie_surj : Function.Surjective (lieMap φ_smooth) := fun Y ↦ by
    obtain ⟨X, hX⟩ := (SetLike.ext_iff.mp
      (range_lieMapToHom_eq_lieSubalgebraOfSubgroup_topologicalClosure d)
      (eH.lieMapSubtypeVal Y)).mpr (eH.lieMapSubtypeVal_mem_lieSubalgebraOfSubgroup Y)
    exact ⟨X, eH.injective_lieMapSubtypeVal ((DFunLike.congr_fun hlie_comp X).trans hX)⟩
  let S : OpenSubgroup H_gp := ⟨MonoidHom.range φ_smooth.toMonoidHom, by
    change IsOpen (Set.range (φ_smooth : d.X → H_gp))
    exact (φ_smooth.isLocalDiffeomorph_of_lieMap_bijective ⟨hlie_inj, hlie_surj⟩).isOpen_range⟩
  have hG_eq : (G : Set K) = Subtype.val '' (S : Set H_gp) := by
    ext k; simp only [S, SetLike.mem_coe, Set.mem_image, Subtype.exists]; constructor
    · intro hk; obtain ⟨x, rfl⟩ := (Set.ext_iff.mp (congrArg SetLike.coe d.range_eq) k).mpr hk
      refine ⟨d.toHom x, Subgroup.le_topologicalClosure G (hd_mem x), ⟨x, Subtype.ext ?_⟩, rfl⟩
      exact congrArg (fun u : H_gp ↦ (u : K)) (congrFun
        (ContinuousMonoidHom.coe_toContMDiffMonoidMorphism
          (I := d.I') (I' := 𝓘(ℝ, 𝔥_sub)) φ_cont) x)
    · rintro ⟨w, hw, ⟨x, hx⟩, rfl⟩
      have hx' : d.toHom x = w := (congrArg (fun u : H_gp ↦ (u : K)) (congrFun
        (ContinuousMonoidHom.coe_toContMDiffMonoidMorphism
          (I := d.I') (I' := 𝓘(ℝ, 𝔥_sub)) φ_cont) x)).symm.trans
        (congrArg (fun u : H_gp ↦ (u : K)) hx)
      exact hx' ▸ hd_mem x
  rw [hG_eq]; exact hH_closed.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed.mp S.isClosed

/-- For a compact ambient Lie group and a connected semisimple immersed Lie subgroup `d`,
the differential range `d.lieMapToHom.range` equals `lieSubalgebraOfSubgroup G`. -/
theorem range_lieMapToHom_eq_lieSubalgebraOfSubgroup
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {K : Type*} [TopologicalSpace K] [ChartedSpace H K] [Group K]
    [CompactSpace K] [T2Space K] [LieGroup I ∞ K]
    {G : Subgroup K} (d : TauCeti.Lie.ImmersedLieSubgroupData I G)
    [LieAlgebra.IsSemisimple ℝ d.lieMapToHom.range] :
    d.lieMapToHom.range = lieSubalgebraOfSubgroup (I := I) G := by
  let _ : IsTopologicalGroup K := topologicalGroup_of_lieGroup I ∞
  have hG_closed : IsClosed (G : Set K) := isClosed_of_isSemisimple d
  have hcl : G.topologicalClosure = G :=
    SetLike.ext' (by rw [Subgroup.topologicalClosure_coe, hG_closed.closure_eq])
  simpa only [hcl] using range_lieMapToHom_eq_lieSubalgebraOfSubgroup_topologicalClosure d

end MostowClosedness

section CenterAndLocalSize

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-- **Finite center of a compact connected semisimple Lie subgroup**: under the hypotheses of
Mostow's theorem, `G` is a compact Lie group with trivial Lie-algebra center, so `Subgroup.center G`
is finite. -/
theorem finite_center_of_isSemisimple
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {K : Type*} [TopologicalSpace K] [ChartedSpace H K] [Group K]
    [CompactSpace K] [T2Space K] [LieGroup I ∞ K]
    {G : Subgroup K} (d : TauCeti.Lie.ImmersedLieSubgroupData I G)
    [LieAlgebra.IsSemisimple ℝ d.lieMapToHom.range] : Finite (Subgroup.center G) := by
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation I K) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  have hG_closed : IsClosed (G : Set K) := isClosed_of_isSemisimple d
  let eG := EmbeddedLieSubgroupData.ofIsClosed (I := I) hG_closed
  let 𝔤_sub := (lieSubalgebraOfSubgroup (I := I) G).toSubmodule
  let _ : ChartedSpace 𝔤_sub G := eG.chartedSpace
  let _ : LieGroup 𝓘(ℝ, 𝔤_sub) ∞ G := eG.lieGroup
  let _ : CompactSpace G := isCompact_iff_compactSpace.mp hG_closed.isCompact
  let equiv_center : LeftInvariantDerivation 𝓘(ℝ, 𝔤_sub) G ≃ₗ⁅ℝ⁆ d.lieMapToHom.range :=
    eG.lieEquivLieSubalgebraOfSubgroup.trans (LieEquiv.ofEq _ _
      (congrArg SetLike.coe (range_lieMapToHom_eq_lieSubalgebraOfSubgroup d).symm))
  have hcenter_bot : LieAlgebra.center ℝ (LeftInvariantDerivation 𝓘(ℝ, 𝔤_sub) G) = ⊥ := by
    rw [eq_bot_iff]; intro X hX; rw [LieSubmodule.mem_bot]
    have hX' : equiv_center X ∈ LieAlgebra.center ℝ d.lieMapToHom.range := by
      rw [LieModule.mem_maxTrivSubmodule] at hX ⊢
      intro Y; obtain ⟨Y₀, rfl⟩ := equiv_center.surjective Y
      change ⁅equiv_center Y₀, equiv_center X⁆ = 0; rw [← equiv_center.map_lie, hX Y₀, map_zero]
    rw [LieAlgebra.center_eq_bot, LieSubmodule.mem_bot] at hX'
    exact equiv_center.injective (hX'.trans (map_zero _).symm)
  exact finite_center_of_center_eq_bot (I := 𝓘(ℝ, 𝔤_sub)) (G := G) hcenter_bot

/-- Every identity neighborhood in `K` intersects a nontrivial immersed Lie subgroup in an
infinite set. -/
theorem infinite_inter_nhds_one_of_nontrivial
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {K : Type*} [TopologicalSpace K] [ChartedSpace H K] [Group K] [T2Space K] [LieGroup I ∞ K]
    {G : Subgroup K} (d : TauCeti.Lie.ImmersedLieSubgroupData I G)
    [Nontrivial d.lieMapToHom.range] {U : Set K} (hU : U ∈ 𝓝 (1 : K)) :
    ((G : Set K) ∩ U).Infinite := by
  let _ : Group d.X := d.group; let _ : TopologicalSpace d.X := d.topologicalSpace
  let _ : NormedAddCommGroup d.E' := d.normedAddCommGroup
  let _ : NormedSpace ℝ d.E' := d.normedSpace
  let _ : FiniteDimensional ℝ d.E' := d.finiteDimensional
  let _ : TopologicalSpace d.H' := d.modelTopology; let _ : ChartedSpace d.H' d.X := d.chartedSpace
  let _ : LieGroup d.I' ∞ d.X := d.lieGroup; let _ : T2Space d.X := d.I'.t2Space_of_lieGroup ∞
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation I K) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  obtain ⟨X, hX_ne⟩ := exists_ne (0 : d.lieMapToHom.range)
  have hX_val_ne : (X : LeftInvariantDerivation I K) ≠ 0 := fun h ↦ hX_ne (Subtype.ext h)
  obtain ⟨X₀, hX₀⟩ := X.property
  let γ : ℝ → K := fun t ↦ lieExp (I := I) (t • (X : LeftInvariantDerivation I K))
  have hγ_cont : Continuous γ :=
    (contMDiff_lieExp (I := I) (G := K)).continuous.comp (continuous_id.smul continuous_const)
  have hγ0 : U ∈ 𝓝 (γ 0) := by simpa only [γ, zero_smul, lieExp_zero] using hU
  obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
    Metric.mem_nhds_iff.mp (hγ_cont.continuousAt.preimage_mem_nhds hγ0)
  obtain ⟨r, hr_pos, hr_log⟩ :=
    Metric.eventually_nhds_iff.mp (eventually_lieLog_lieExp (I := I) (G := K))
  let ε : ℝ := min δ (r / ‖(X : LeftInvariantDerivation I K)‖)
  have hX_norm_pos : 0 < ‖(X : LeftInvariantDerivation I K)‖ := norm_pos_iff.mpr hX_val_ne
  have hε_pos : 0 < ε := lt_min hδ_pos (div_pos hr_pos hX_norm_pos)
  have hinj : Set.InjOn γ (Set.Ioo (-ε) ε) := fun t₁ ht₁ t₂ ht₂ heq ↦ by
    have hnorm : ∀ {t : ℝ}, t ∈ Set.Ioo (-ε) ε → ‖t • (X : LeftInvariantDerivation I K)‖ < r :=
      fun ht ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        exact (lt_div_iff₀ hX_norm_pos).mp ((abs_lt.mpr ht).trans_le (min_le_right _ _))
    have hlog₁ := hr_log (by rw [dist_zero_right]; exact hnorm ht₁)
    have hlog₂ := hr_log (by rw [dist_zero_right]; exact hnorm ht₂)
    have hsmul :
        t₁ • (X : LeftInvariantDerivation I K) = t₂ • (X : LeftInvariantDerivation I K) := by
      rw [← hlog₁, ← hlog₂]; exact congrArg (lieLog (I := I) (G := K)) heq
    exact sub_eq_zero.mp
      ((smul_eq_zero.mp (by rw [sub_smul, hsmul, sub_self])).resolve_right hX_val_ne)
  have himg_sub : γ '' Set.Ioo (-ε) ε ⊆ (G : Set K) ∩ U := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨?_, hδ_ball (by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
      exact (abs_lt.mpr ht).trans_le (min_le_left _ _))⟩
    have hmem : γ t = d.toHom (lieExp (I := d.I') (t • X₀)) := by
      dsimp only [γ]; rw [d.toHom_lieExp, map_smul]
      exact congrArg (fun Z ↦ lieExp (t • Z)) hX₀.symm
    rw [hmem]; exact (Set.ext_iff.mp (congrArg SetLike.coe d.range_eq) _).mp ⟨_, rfl⟩
  exact ((Set.Ioo_infinite (by linarith)).image hinj).mono himg_sub

/-- Every nontrivial immersed Lie subgroup is infinite. -/
theorem infinite_of_nontrivial
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {K : Type*} [TopologicalSpace K] [ChartedSpace H K] [Group K] [T2Space K] [LieGroup I ∞ K]
    {G : Subgroup K} (d : TauCeti.Lie.ImmersedLieSubgroupData I G)
    [Nontrivial d.lieMapToHom.range] : Infinite G := by
  have hinf := infinite_inter_nhds_one_of_nontrivial d Filter.univ_mem
  rw [Set.inter_univ] at hinf; exact Set.infinite_coe_iff.mpr hinf

end CenterAndLocalSize

section IrrationalTorusWitness

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-- The irrational-slope homomorphism `t ↦ (e^{2πit}, e^{2πi√2 t})` from `Multiplicative ℝ`
into the compact torus `Circle × Circle`. -/
@[expose] noncomputable def irrationalLineHom : Multiplicative ℝ →* Circle × Circle where
  toFun t := (Circle.exp (2 * Real.pi * Multiplicative.toAdd t),
    Circle.exp (2 * Real.pi * (Real.sqrt 2 * Multiplicative.toAdd t)))
  map_one' := by simp
  map_mul' _ _ := by simp only [toAdd_mul, mul_add, Circle.exp_add, Prod.mk_mul_mk]

@[simp]
theorem irrationalLineHom_apply (t : ℝ) : irrationalLineHom (Multiplicative.ofAdd t) =
    (Circle.exp (2 * Real.pi * t), Circle.exp (2 * Real.pi * (Real.sqrt 2 * t))) := rfl

/-- Continuity of `irrationalLineHom`. -/
theorem continuous_irrationalLineHom : Continuous irrationalLineHom :=
  (Circle.exp.continuous.comp (continuous_const.mul continuous_toAdd)).prodMk
    (Circle.exp.continuous.comp (continuous_const.mul (continuous_const.mul continuous_toAdd)))

/-- Injectivity of `irrationalLineHom`, following from irrationality of `√2`. -/
theorem injective_irrationalLineHom : Function.Injective irrationalLineHom := by
  intro s t hst
  obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective s
  obtain ⟨b, rfl⟩ := Multiplicative.ofAdd.surjective t
  have h1 : Circle.exp (2 * Real.pi * (a - b)) = 1 := by
    have ha := congrArg Prod.fst hst; simp only [irrationalLineHom_apply] at ha
    rw [mul_sub, Circle.exp_sub, ha, div_self']
  have h2 : Circle.exp (2 * Real.pi * (Real.sqrt 2 * (a - b))) = 1 := by
    have hb := congrArg Prod.snd hst; simp only [irrationalLineHom_apply] at hb
    rw [mul_sub, mul_sub, Circle.exp_sub, hb, div_self']
  obtain ⟨k, hk⟩ := Circle.exp_eq_one.mp h1; obtain ⟨m, hm⟩ := Circle.exp_eq_one.mp h2
  have hk' : a - b = k := by nlinarith [Real.pi_pos]
  have hm' : Real.sqrt 2 * (a - b) = m := by nlinarith [Real.pi_pos]
  by_cases hab : a = b
  · rw [hab]
  · have hk_ne : (k : ℝ) ≠ 0 := hk' ▸ sub_ne_zero.mpr hab
    refine absurd ⟨(m : ℚ) / (k : ℚ), ?_⟩ irrational_sqrt_two
    push_cast; rw [div_eq_iff hk_ne, ← hm', hk', mul_comm]

private noncomputable def circleWrapHom (c : ℝ) : Multiplicative ℝ →ₜ* Circle where
  toFun t := Circle.exp (c * Multiplicative.toAdd t)
  map_one' := by simp
  map_mul' _ _ := by simp [mul_add, Circle.exp_add]
  continuous_toFun := Circle.exp.continuous.comp (continuous_const.mul continuous_toAdd)

private lemma injective_mfderiv_mul_left {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {G : Type*} [TopologicalSpace G]
    [ChartedSpace H G] [Group G] [LieGroup I ∞ G] (a x : G) :
    Function.Injective (mfderiv I I (fun y : G ↦ a * y) x) := by
  have hcomp : (fun y : G ↦ a⁻¹ * y) ∘ (fun y : G ↦ a * y) = id := funext fun y ↦ by simp
  have hmf := mfderiv_comp x
    ((contMDiff_mul_left (I := I) (n := ∞) (a := a⁻¹)).mdifferentiableAt (by simp))
    ((contMDiff_mul_left (I := I) (n := ∞) (a := a)).mdifferentiableAt (by simp))
  rw [mfderiv_congr hcomp (x := x), mfderiv_id] at hmf
  exact Function.Injective.of_comp (f := mfderiv I I (fun y : G ↦ a⁻¹ * y) (a * x))
    (by rw [← ContinuousLinearMap.coe_comp, ← hmf]; exact Function.injective_id)

private lemma isImmersion_circleWrapHom_two_pi :
    Manifold.IsImmersion 𝓘(ℝ, ℝ) (𝓡 1) ∞ (circleWrapHom (2 * Real.pi)) := by
  let _ : PreconnectedSpace (Multiplicative ℝ) := inferInstanceAs (PreconnectedSpace ℝ)
  let f := circleWrapHom (2 * Real.pi)
  have hf_smooth : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ f := contMDiff_of_continuous_monoidHom f f.continuous
  refine hf_smooth.isImmersion_of_injective_mfderiv (by simp) fun x ↦ ?_
  have hlie_ne : ContinuousMonoidHom.lieMap (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 1) f ≠ 0 := fun hzero ↦ by
    obtain ⟨X, hX⟩ := lieExp_surjective_of_preconnectedSpace (I := 𝓘(ℝ, ℝ))
      (G := Multiplicative ℝ) (Multiplicative.ofAdd (1 / 4 : ℝ))
    have hmap := ContinuousMonoidHom.map_lieExp (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 1) f X
    dsimp only at hmap; rw [hX, hzero, zero_apply, lieExp_zero] at hmap
    have hcos := congrArg (fun z : Circle ↦ (z : ℂ).re) hmap
    simp only [f, circleWrapHom, ContinuousMonoidHom.coe_mk, MonoidHom.coe_mk,
      OneHom.coe_mk, toAdd_ofAdd, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Circle.coe_one, Complex.one_re] at hcos
    rw [show (2 * Real.pi * (1 / 4 : ℝ)) = Real.pi / 2 by ring, Real.cos_pi_div_two] at hcos
    norm_num at hcos
  have hmf_one_inj : Function.Injective (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) f (1 : Multiplicative ℝ)) := by
    have hmf_one_ne : mfderiv 𝓘(ℝ, ℝ) (𝓡 1) f (1 : Multiplicative ℝ) ≠ 0 := fun hmf0 ↦
      hlie_ne <| LieHom.ext fun X ↦ by
        let e₂ := leftInvariantDerivationLieEquivGroupLieAlgebra (I := 𝓡 1) (G := Circle)
          BoundarylessManifold.isInteriorPoint
        apply e₂.injective
        have h1 := leftInvariantDerivationLieEquivGroupLieAlgebra_lieMap
          (f.toContMDiffMonoidMorphism 𝓘(ℝ, ℝ) (𝓡 1)) X
        rw [ContinuousMonoidHom.coe_toContMDiffMonoidMorphism,
          ← ContinuousMonoidHom.lieMap_def, hmf0, zero_apply] at h1
        change e₂ (f.lieMap X) = e₂ (0 : LeftInvariantDerivation (𝓡 1) Circle)
        rw [map_zero]; exact h1
    let oneT : TangentSpace 𝓘(ℝ, ℝ) (1 : Multiplicative ℝ) := show ℝ from 1
    have h1_ne : mfderiv 𝓘(ℝ, ℝ) (𝓡 1) f (1 : Multiplicative ℝ) oneT ≠ 0 := fun h0 ↦
      hmf_one_ne <| ContinuousLinearMap.ext
        fun (u : TangentSpace 𝓘(ℝ, ℝ) (1 : Multiplicative ℝ)) ↦ by
          let uR : ℝ := u; have hu : u = uR • oneT := by change uR = uR * 1; simp
          rw [hu, map_smul, h0, smul_zero, zero_apply]
    intro u v huv; let uR : ℝ := u; let vR : ℝ := v
    have hsub : (uR - vR) • mfderiv 𝓘(ℝ, ℝ) (𝓡 1) f (1 : Multiplicative ℝ) oneT = 0 := by
      have h_uv : u - v = (uR - vR) • oneT := by change uR - vR = (uR - vR) * 1; simp
      rw [← map_smul, ← h_uv, map_sub, huv, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right h1_ne)
  have hfun : (f : Multiplicative ℝ → Circle) =
      (fun z : Circle ↦ f x * z) ∘ f ∘ (fun y : Multiplicative ℝ ↦ x⁻¹ * y) := by
    funext y; simp [map_mul, map_inv]
  have hchain : mfderiv 𝓘(ℝ, ℝ) (𝓡 1) f x =
      (mfderiv (𝓡 1) (𝓡 1) (fun z : Circle ↦ f x * z) 1).comp
        ((mfderiv 𝓘(ℝ, ℝ) (𝓡 1) f 1).comp
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun y : Multiplicative ℝ ↦ x⁻¹ * y) x)) := by
    have h := mfderiv_congr (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 1) hfun (x := x)
    have hmd1 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun y : Multiplicative ℝ ↦ x⁻¹ * y) x :=
      (contMDiff_mul_left (I := 𝓘(ℝ, ℝ)) (n := ∞) (a := x⁻¹)).mdifferentiableAt (by simp)
    have hmd2 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) f (x⁻¹ * x) := hf_smooth.mdifferentiable (by simp) _
    have hmd3 : MDifferentiableAt (𝓡 1) (𝓡 1) (fun z : Circle ↦ f x * z) (f (x⁻¹ * x)) :=
      (contMDiff_mul_left (I := 𝓡 1) (n := ∞) (a := f x)).mdifferentiableAt (by simp)
    rw [mfderiv_comp x hmd3 (hmd2.comp x hmd1), mfderiv_comp x hmd2 hmd1,
      Function.comp_apply, inv_mul_cancel, map_one] at h
    exact h
  rw [hchain]
  exact (injective_mfderiv_mul_left (𝓡 1) (f x) (1 : Circle)).comp
    (hmf_one_inj.comp (injective_mfderiv_mul_left 𝓘(ℝ, ℝ) x⁻¹ x))

/-- Immersed Lie-subgroup data for the irrational line in `Circle × Circle`. -/
noncomputable def irrationalLineData :
    ImmersedLieSubgroupData ((𝓡 1).prod (𝓡 1)) irrationalLineHom.range where
  X := Multiplicative ℝ; E' := ℝ; H' := ℝ; I' := 𝓘(ℝ, ℝ)
  toHom := irrationalLineHom; injective := injective_irrationalLineHom; range_eq := rfl
  connectedSpace := inferInstanceAs (ConnectedSpace ℝ)
  isImmersion := by
    have h1 := isImmersion_circleWrapHom_two_pi
    have h2 : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ (circleWrapHom (2 * Real.pi * Real.sqrt 2)) :=
      contMDiff_of_continuous_monoidHom _ (circleWrapHom (2 * Real.pi * Real.sqrt 2)).continuous
    refine (Manifold.IsImmersion.prodMk h1 h2 (by simp)).congr (funext fun t ↦ ?_)
    simp [irrationalLineHom, circleWrapHom, mul_assoc]

/-- **Negative witness**: the irrational line in the compact abelian Lie group `Circle × Circle`
has abelian nontrivial (hence non-semisimple) Lie algebra `𝔤 ≅ ℝ` and fails to be closed. -/
theorem irrationalLine_not_isClosed_and_not_isSemisimple :
    ¬ IsClosed (irrationalLineHom.range : Set (Circle × Circle)) ∧
    ¬ LieAlgebra.IsSemisimple ℝ irrationalLineData.lieMapToHom.range ∧
    IsLieAbelian irrationalLineData.lieMapToHom.range ∧
    Nontrivial irrationalLineData.lieMapToHom.range := by
  let _ : PreconnectedSpace (Multiplicative ℝ) := inferInstanceAs (PreconnectedSpace ℝ)
  have habel : IsLieAbelian irrationalLineData.lieMapToHom.range := by
    let h_ab : IsLieAbelian (LeftInvariantDerivation 𝓘(ℝ, ℝ) (Multiplicative ℝ)) :=
      isLieAbelian_of_isMulCommutative
    refine ⟨fun X Y ↦ Subtype.ext ?_⟩; obtain ⟨X₀, hX₀⟩ := X.property; obtain ⟨Y₀, hY₀⟩ :=
        Y.property
    rw [LieSubalgebra.coe_bracket, ← hX₀, ← hY₀]
    change ⁅irrationalLineData.lieMapToHom X₀, irrationalLineData.lieMapToHom Y₀⁆ = 0
    have htriv : ⁅(X₀ : LeftInvariantDerivation 𝓘(ℝ, ℝ) (Multiplicative ℝ)),
        (Y₀ : LeftInvariantDerivation 𝓘(ℝ, ℝ) (Multiplicative ℝ))⁆ = 0 := h_ab.trivial _ _
    rw [← irrationalLineData.lieMapToHom.map_lie]
    exact (congrArg irrationalLineData.lieMapToHom htriv).trans (map_zero _)
  have hnontriv : Nontrivial irrationalLineData.lieMapToHom.range := by
    obtain ⟨X, hX⟩ := lieExp_surjective_of_preconnectedSpace (I := 𝓘(ℝ, ℝ))
      (G := Multiplicative ℝ) (Multiplicative.ofAdd (1 : ℝ))
    have hX_ne : X ≠ 0 := fun h0 ↦ by
      rw [h0, lieExp_zero] at hX; have h01 := congrArg (Multiplicative.toAdd (α := ℝ)) hX
      rw [toAdd_one, toAdd_ofAdd] at h01; exact zero_ne_one h01
    refine ⟨⟨⟨irrationalLineData.lieMapToHom X, X, rfl⟩, 0, fun h ↦ hX_ne ?_⟩⟩
    exact irrationalLineData.injective_lieMapToHom
      ((congrArg Subtype.val h).trans (map_zero _).symm)
  have hnot_ss : ¬ LieAlgebra.IsSemisimple ℝ irrationalLineData.lieMapToHom.range := fun hss ↦ by
    let _ := LieAlgebra.subsingleton_of_hasTrivialRadical_lie_abelian
      (R := ℝ) (L := irrationalLineData.lieMapToHom.range)
    exact false_of_nontrivial_of_subsingleton irrationalLineData.lieMapToHom.range
  have hnot_closed : ¬ IsClosed (irrationalLineHom.range : Set (Circle × Circle)) := by
    intro hclosed
    have hmem_cl : ((1 : Circle), (-1 : Circle)) ∈
        closure (irrationalLineHom.range : Set (Circle × Circle)) := by
      have hdense_add : DenseRange (· • Real.sqrt 2 : ℤ → AddCircle (1 : ℝ)) :=
        AddCircle.denseRange_zsmul_coe_iff.mpr (by simpa using irrational_sqrt_two)
      let e := AddCircle.homeomorphCircle one_ne_zero
      have hdense_circle : DenseRange (fun k : ℤ ↦ e (k • (Real.sqrt 2 : AddCircle (1 : ℝ)))) :=
        e.surjective.denseRange.comp hdense_add e.continuous
      rw [mem_closure_iff_nhds]; intro U hU; rw [nhds_prod_eq, Filter.mem_prod_iff] at hU
      obtain ⟨U₁, hU₁, U₂, hU₂, hsub⟩ := hU
      obtain ⟨k, hk⟩ := hdense_circle.exists_mem_open isOpen_interior
        ⟨(-1 : Circle), mem_interior_iff_mem_nhds.mpr hU₂⟩
      have heq_e : e (k • (Real.sqrt 2 : AddCircle (1 : ℝ))) =
          Circle.exp (2 * Real.pi * (Real.sqrt 2 * k)) := by
        rw [AddCircle.homeomorphCircle_apply, ← AddCircle.coe_zsmul, AddCircle.toCircle_apply_mk,
          div_one, zsmul_eq_mul, mul_comm (k : ℝ)]
      refine ⟨irrationalLineHom (Multiplicative.ofAdd (k : ℝ)), hsub (Set.mem_prod.mpr ⟨?_, ?_⟩),
        ⟨Multiplicative.ofAdd (k : ℝ), rfl⟩⟩
      · rw [irrationalLineHom_apply, Circle.exp_two_pi_mul_int]; exact mem_of_mem_nhds hU₁
      · rw [irrationalLineHom_apply, ← heq_e]; exact interior_subset hk
    rw [hclosed.closure_eq] at hmem_cl
    obtain ⟨t, ht⟩ := hmem_cl; obtain ⟨r, rfl⟩ := Multiplicative.ofAdd.surjective t
    obtain ⟨k, hk⟩ := Circle.exp_eq_one.mp (congrArg Prod.fst ht); simp only [toAdd_ofAdd] at hk
    have hr : r = k := by nlinarith [Real.pi_pos]
    have h2' : Circle.exp (2 * Real.pi * (Real.sqrt 2 * k)) = Circle.exp Real.pi := by
      have hpi : Circle.exp Real.pi = (-1 : Circle) :=
        Subtype.ext (by simp [Circle.coe_exp, Complex.exp_pi_mul_I])
      rw [hpi]; simpa [hr] using congrArg Prod.snd ht
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp h2'
    have hmul : Real.sqrt 2 * k = 1 / 2 + m := by nlinarith [Real.pi_pos]
    have hk_ne : (k : ℝ) ≠ 0 := fun hk0 ↦ by
      rw [hk0, mul_zero] at hmul
      have h2m_int : (2 * m + 1 : ℤ) = 0 := by exact_mod_cast (by linarith : (2 : ℝ) * m + 1 = 0)
      omega
    refine irrational_sqrt_two ⟨((1 / 2 : ℚ) + m) / k, ?_⟩
    push_cast; rw [div_eq_iff hk_ne]; linarith
  exact ⟨hnot_closed, hnot_ss, habel, hnontriv⟩

end IrrationalTorusWitness

end LieGroup
