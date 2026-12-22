module

public import PaperLib.NumberTheory.GeometryOfNumbers.EuclideanMinkowski
public import PaperLib.NumberTheory.GeometryOfNumbers.VoronoiCovering
public import TauCeti.Topology.MetricSpace.Lipschitz.Parametrizable

import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Algebra.Module.ZLattice.Covolume
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
import TauCeti.NumberTheory.GeometryOfNumbers.LatticePointCount
import TauCeti.NumberTheory.GeometryOfNumbers.MinkowskiSecond

/-!
# Explicit-Constant Lipschitz-Boundary Lattice-Point Counting

Let `D ≥ 2` and let `Λ` be a full discrete `ℤ`-lattice in `EuclideanSpace ℝ (Fin D)` with
shortest nonzero vector length `λ₁ = ZLattice.shortestVectorNorm hD Λ`. For any bounded subset
`S ⊆ EuclideanSpace ℝ (Fin D)` whose topological frontier `frontier S` belongs to the explicit
Lipschitz class `ZLattice.IsLipschitzClass D M L (frontier S)`, the lattice-point count
`#(S ∩ Λ)` approximates `volume.real S / covolume Λ volume` with explicit quantitative error in
terms of `D`, `M`, and `L / λ₁`.

## Main declarations

- **Unit cube and explicit Lipschitz class**: `ZLattice.unitCube`, `ZLattice.unitCube_def`,
  `ZLattice.mem_unitCube_iff`, `ZLattice.isCompact_unitCube`, `ZLattice.IsLipschitzClass`,
  `ZLattice.isLipschitzClass_def`, `ZLattice.isLipschitzClass_iff`,
  `ZLattice.IsLipschitzClass.mono_subset`, `ZLattice.IsLipschitzClass.mono_const`,
  `ZLattice.IsLipschitzClass.smul`, `ZLattice.IsLipschitzClass.union`,
  `ZLattice.IsLipschitzClass.isLipschitzParametrizable`,
  `ZLattice.IsLipschitzClass.volume_eq_zero`,
  `ZLattice.IsLipschitzClass.nullMeasurableSet_of_frontier`.
- **Shortest nonzero lattice vector length**: `ZLattice.shortestVectorNorm`,
  `ZLattice.shortestVectorNorm_def`, `ZLattice.shortestVectorNorm_pos`,
  `ZLattice.shortestVectorNorm_le_norm`, `ZLattice.exists_mem_norm_eq_shortestVectorNorm`,
  `ZLattice.shortestVectorNorm_eq_sInf`.
- **Explicit Widmer lattice-point counting bounds**:
  `ZLattice.abs_ncard_inter_sub_volume_div_covolume_le_add_one`,
  `ZLattice.abs_ncard_inter_sub_volume_div_covolume_le_of_subset_closedBall`,
  `ZLattice.abs_ncard_inter_sub_volume_div_covolume_le_of_zero_notMem`.
- **Sharpness counterexample**: `ZLattice.exists_counterexample_without_radius_L`.

## References

* Shabnam Akhtari, Jeffrey D. Vaaler, Martin Widmer, *Effective equidistribution of norm one
  elements in CM-fields*, arXiv:2507.10387 (2025) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Module Set Submodule
open scoped Matrix Pointwise Topology

namespace ZLattice

/-! ## Unit Cube and Explicit Lipschitz Class -/

/-- The unit cube `[0, 1]^d` inside `EuclideanSpace ℝ (Fin d)`. -/
def unitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ j, x j ∈ Set.Icc (0 : ℝ) 1}

theorem unitCube_def (d : ℕ) :
    unitCube d = {x : EuclideanSpace ℝ (Fin d) | ∀ j, x j ∈ Set.Icc (0 : ℝ) 1} := (rfl)

@[simp, grind =]
theorem mem_unitCube_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ unitCube d ↔ ∀ j, 0 ≤ x j ∧ x j ≤ 1 := by simp [unitCube]

/-- The unit cube `ZLattice.unitCube d` is compact in `EuclideanSpace ℝ (Fin d)`. -/
theorem isCompact_unitCube (d : ℕ) : IsCompact (unitCube d) := by
  have hpi : IsCompact (Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hpre : unitCube d = (EuclideanSpace.equiv (Fin d) ℝ) ⁻¹'
      (Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) := by
    ext x; simp [unitCube, Pi.le_def, forall_and]
  rw [hpre]; exact (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.isCompact_preimage.mpr hpi

/-- Explicit Lipschitz parametrizability class `Lip(D, M, L)` in `EuclideanSpace ℝ (Fin D)`:
`S` is covered by `M > 0` charts `φ i : EuclideanSpace ℝ (Fin (D - 1)) → EuclideanSpace ℝ (Fin D)`,
each `L`-Lipschitz (`0 ≤ L`) on `ZLattice.unitCube (D - 1)`. -/
def IsLipschitzClass (D M : ℕ) (L : ℝ) (S : Set (EuclideanSpace ℝ (Fin D))) : Prop :=
  0 < M ∧ 0 ≤ L ∧ ∃ φ : Fin M → EuclideanSpace ℝ (Fin (D - 1)) → EuclideanSpace ℝ (Fin D),
    (∀ i, ∀ x ∈ unitCube (D - 1), ∀ y ∈ unitCube (D - 1), ‖φ i x - φ i y‖ ≤ L * ‖x - y‖) ∧
    S ⊆ ⋃ i, φ i '' unitCube (D - 1)

theorem isLipschitzClass_def (D M : ℕ) (L : ℝ) (S : Set (EuclideanSpace ℝ (Fin D))) :
    IsLipschitzClass D M L S = (0 < M ∧ 0 ≤ L ∧
      ∃ φ : Fin M → EuclideanSpace ℝ (Fin (D - 1)) → EuclideanSpace ℝ (Fin D),
        (∀ i, ∀ x ∈ unitCube (D - 1), ∀ y ∈ unitCube (D - 1), ‖φ i x - φ i y‖ ≤ L * ‖x - y‖) ∧
        S ⊆ ⋃ i, φ i '' unitCube (D - 1)) := (rfl)

theorem isLipschitzClass_iff {D M : ℕ} {L : ℝ} {S : Set (EuclideanSpace ℝ (Fin D))} :
    IsLipschitzClass D M L S ↔ 0 < M ∧ 0 ≤ L ∧
      ∃ φ : Fin M → EuclideanSpace ℝ (Fin (D - 1)) → EuclideanSpace ℝ (Fin D),
        (∀ i, ∀ x ∈ unitCube (D - 1), ∀ y ∈ unitCube (D - 1), ‖φ i x - φ i y‖ ≤ L * ‖x - y‖) ∧
        S ⊆ ⋃ i, φ i '' unitCube (D - 1) := Iff.rfl

/-- Any subset of a set in `IsLipschitzClass D M L` remains in `IsLipschitzClass D M L`. -/
theorem IsLipschitzClass.mono_subset {D M : ℕ} {L : ℝ} {S T : Set (EuclideanSpace ℝ (Fin D))}
    (hT : IsLipschitzClass D M L T) (hST : S ⊆ T) : IsLipschitzClass D M L S :=
  ⟨hT.1, hT.2.1, let ⟨φ, hφ, hcov⟩ := hT.2.2; ⟨φ, hφ, hST.trans hcov⟩⟩

/-- Increasing the Lipschitz constant preserves `IsLipschitzClass`. -/
theorem IsLipschitzClass.mono_const {D M : ℕ} {L₁ L₂ : ℝ} {S : Set (EuclideanSpace ℝ (Fin D))}
    (hS : IsLipschitzClass D M L₁ S) (hL : L₁ ≤ L₂) : IsLipschitzClass D M L₂ S := by
  obtain ⟨hM, hL₁, φ, hφ, hcov⟩ := isLipschitzClass_iff.mp hS
  refine ⟨hM, hL₁.trans hL, φ, fun i x hx y hy ↦ (hφ i x hx y hy).trans ?_, hcov⟩; gcongr

/-- Scaling a set in `IsLipschitzClass D M L` by `t ≥ 0` scales the Lipschitz constant to
`t * L`. -/
theorem IsLipschitzClass.smul {D M : ℕ} {L : ℝ} {S : Set (EuclideanSpace ℝ (Fin D))}
    (hS : IsLipschitzClass D M L S) {t : ℝ} (ht : 0 ≤ t) :
    IsLipschitzClass D M (t * L) (t • S) := by
  obtain ⟨hM, hL, φ, hφ, hcov⟩ := isLipschitzClass_iff.mp hS
  refine ⟨hM, mul_nonneg ht hL, fun i x ↦ t • φ i x, fun i x hx y hy ↦ ?_, ?_⟩
  · rw [← smul_sub, norm_smul, Real.norm_of_nonneg ht, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hφ i x hx y hy) ht
  · rintro _ ⟨s, hs, rfl⟩
    obtain ⟨i, x, hx, rfl⟩ := Set.mem_iUnion.mp (hcov hs)
    exact Set.mem_iUnion.mpr ⟨i, x, hx, rfl⟩

/-- Binary union preserves `IsLipschitzClass`, adding chart counts and taking `max` of Lipschitz
constants. -/
theorem IsLipschitzClass.union {D M₁ M₂ : ℕ} {L₁ L₂ : ℝ}
    {S T : Set (EuclideanSpace ℝ (Fin D))} (hS : IsLipschitzClass D M₁ L₁ S)
    (hT : IsLipschitzClass D M₂ L₂ T) :
    IsLipschitzClass D (M₁ + M₂) (max L₁ L₂) (S ∪ T) := by
  obtain ⟨hM₁, hL₁, φ, hφ, hScov⟩ := isLipschitzClass_iff.mp hS
  obtain ⟨_, _, ψ, hψ, hTcov⟩ := isLipschitzClass_iff.mp hT
  let e : Fin M₁ ⊕ Fin M₂ ≃ Fin (M₁ + M₂) := finSumFinEquiv
  let charts : Fin (M₁ + M₂) → EuclideanSpace ℝ (Fin (D - 1)) → EuclideanSpace ℝ (Fin D) :=
    fun i ↦ Sum.elim φ ψ (e.symm i)
  refine ⟨Nat.add_pos_left hM₁ M₂, le_max_of_le_left hL₁, charts, fun i x hx y hy ↦ ?_, ?_⟩
  · rcases h : e.symm i with j | j
    · simp only [charts, h, Sum.elim_inl]
      exact (hφ j x hx y hy).trans (mul_le_mul_of_nonneg_right (le_max_left L₁ L₂) (norm_nonneg _))
    · simp only [charts, h, Sum.elim_inr]
      exact (hψ j x hx y hy).trans (mul_le_mul_of_nonneg_right (le_max_right L₁ L₂) (norm_nonneg _))
  · rintro p (hp | hp)
    · obtain ⟨i, x, hx, rfl⟩ := Set.mem_iUnion.mp (hScov hp)
      exact Set.mem_iUnion.mpr ⟨e (Sum.inl i), x, hx, by simp [charts]⟩
    · obtain ⟨i, x, hx, rfl⟩ := Set.mem_iUnion.mp (hTcov hp)
      exact Set.mem_iUnion.mpr ⟨e (Sum.inr i), x, hx, by simp [charts]⟩

private lemma norm_toLp_le_sqrt_mul_norm {d : ℕ} (z : Fin d → ℝ) :
    ‖WithLp.toLp 2 z‖ ≤ Real.sqrt d * ‖z‖ := by
  have hsq : ‖WithLp.toLp 2 z‖ ^ 2 ≤ (Real.sqrt d * ‖z‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    calc ∑ i : Fin d, ‖z i‖ ^ 2 ≤ ∑ _i : Fin d, ‖z‖ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ by gcongr; exact norm_le_pi_norm z i
      _ = (d : ℝ) * ‖z‖ ^ 2 := by simp
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Every set in `ZLattice.IsLipschitzClass D M L` is
`TauCeti.IsLipschitzParametrizable (D - 1)`. -/
theorem IsLipschitzClass.isLipschitzParametrizable {D M : ℕ} {L : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin D))} (hS : IsLipschitzClass D M L S) :
    TauCeti.IsLipschitzParametrizable (D - 1) S := by
  obtain ⟨_, hL, φ, hφ, hcov⟩ := isLipschitzClass_iff.mp hS
  let C : NNReal := ⟨L * Real.sqrt ↑(D - 1), mul_nonneg hL (Real.sqrt_nonneg _)⟩
  refine TauCeti.isLipschitzParametrizable_iff.mpr ⟨M, C, fun i x ↦ φ i (WithLp.toLp 2 x), ?_, ?_⟩
  · intro i; rw [lipschitzOnWith_iff_dist_le_mul]; intro x hx y hy; rw [dist_eq_norm, dist_eq_norm]
    calc ‖φ i (WithLp.toLp 2 x) - φ i (WithLp.toLp 2 y)‖
        ≤ L * ‖WithLp.toLp 2 x - WithLp.toLp 2 y‖ := hφ i _ (mem_unitCube_iff.mpr fun j ↦
          ⟨hx.1 j, hx.2 j⟩) _ (mem_unitCube_iff.mpr fun j ↦ ⟨hy.1 j, hy.2 j⟩)
      _ = L * ‖WithLp.toLp 2 (x - y)‖ := rfl
      _ ≤ L * (Real.sqrt ↑(D - 1) * ‖x - y‖) := by
          gcongr; exact norm_toLp_le_sqrt_mul_norm (x - y)
      _ = (C : ℝ) * ‖x - y‖ := by
          have hC : (C : ℝ) = L * Real.sqrt ↑(D - 1) := rfl; rw [hC, mul_assoc]
  · intro s hs; obtain ⟨i, u, hu, rfl⟩ := Set.mem_iUnion.mp (hcov hs)
    have hu' := mem_unitCube_iff.mp hu
    exact Set.mem_iUnion.mpr ⟨i, WithLp.ofLp u, ⟨fun j ↦ (hu' j).1, fun j ↦ (hu' j).2⟩, rfl⟩

/-- Any set in `ZLattice.IsLipschitzClass D M L` has Lebesgue measure zero when `1 ≤ D`. -/
theorem IsLipschitzClass.volume_eq_zero {D M : ℕ} {L : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin D))} (hS : IsLipschitzClass D M L S) (hD : 1 ≤ D) :
    volume S = 0 := hS.isLipschitzParametrizable.measure_zero volume (by simp; omega)

/-- Any set whose frontier lies in `ZLattice.IsLipschitzClass D M L` (`1 ≤ D`) is
Lebesgue-null-measurable. -/
theorem IsLipschitzClass.nullMeasurableSet_of_frontier {D M : ℕ} {L : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin D))} (hS : IsLipschitzClass D M L (frontier S)) (hD : 1 ≤ D) :
    NullMeasurableSet S volume := by
  have hEq : S = interior S ∪ (S ∩ frontier S) := by
    ext x; refine ⟨fun hx ↦ ?_, fun h ↦ h.elim (fun h ↦ interior_subset h) fun h ↦ h.1⟩
    by_cases hint : x ∈ interior S; · exact Or.inl hint
    · exact Or.inr ⟨hx, subset_closure hx, hint⟩
  rw [hEq]
  exact isOpen_interior.measurableSet.nullMeasurableSet.union
    (NullMeasurableSet.of_null (measure_mono_null Set.inter_subset_right (hS.volume_eq_zero hD)))

/-! ## Shortest Nonzero Lattice Vector Length -/

/-- The Euclidean norm `λ₁(Λ)` of a shortest nonzero vector in a full discrete lattice `Λ` in
`EuclideanSpace ℝ (Fin D)` (`0 < D`). -/
noncomputable def shortestVectorNorm {D : ℕ} (hD : 0 < D)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin D))) [DiscreteTopology Λ] [IsZLattice ℝ Λ] : ℝ :=
  ‖(ZLattice.exists_norm_eq_successiveMin_zero_euclideanUnitBall Λ hD).choose‖

theorem shortestVectorNorm_def {D : ℕ} (hD : 0 < D)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin D))) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    shortestVectorNorm hD Λ =
      ZLattice.successiveMin Λ (ConvexBody.euclideanUnitBall D) ⟨0, by simpa using hD⟩ :=
  (ZLattice.exists_norm_eq_successiveMin_zero_euclideanUnitBall Λ hD).choose_spec.2.2

/-- The shortest nonzero vector length of a full discrete lattice in `EuclideanSpace ℝ (Fin D)`
(`0 < D`) is strictly positive. -/
theorem shortestVectorNorm_pos {D : ℕ} (hD : 0 < D)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin D))) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    0 < shortestVectorNorm hD Λ :=
  (shortestVectorNorm_def hD Λ).symm ▸
    ZLattice.successiveMin_pos Λ (ConvexBody.zero_mem_interior_euclideanUnitBall D) _

/-- Every nonzero lattice vector has norm at least `ZLattice.shortestVectorNorm hD Λ`. -/
theorem shortestVectorNorm_le_norm {D : ℕ} (hD : 0 < D)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin D))) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {v : EuclideanSpace ℝ (Fin D)} (hvΛ : v ∈ Λ) (hv0 : v ≠ 0) :
    shortestVectorNorm hD Λ ≤ ‖v‖ :=
  (shortestVectorNorm_def hD Λ).symm ▸
    ZLattice.successiveMin_zero_euclideanUnitBall_le_norm Λ hD hvΛ hv0

/-- Attainment of `ZLattice.shortestVectorNorm hD Λ` by a nonzero lattice vector. -/
theorem exists_mem_norm_eq_shortestVectorNorm {D : ℕ} (hD : 0 < D)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin D))) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    ∃ v ∈ Λ, v ≠ 0 ∧ ‖v‖ = shortestVectorNorm hD Λ := by
  obtain ⟨v, hvΛ, hv0, hvnorm⟩ := ZLattice.exists_norm_eq_successiveMin_zero_euclideanUnitBall Λ hD
  exact ⟨v, hvΛ, hv0, hvnorm.trans (shortestVectorNorm_def hD Λ).symm⟩

/-- Characterization of `ZLattice.shortestVectorNorm` as the infimum of norms of nonzero vectors in
`Λ`. -/
theorem shortestVectorNorm_eq_sInf {D : ℕ} (hD : 0 < D)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin D))) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    shortestVectorNorm hD Λ = sInf {r : ℝ | ∃ v ∈ Λ, v ≠ 0 ∧ ‖v‖ = r} := by
  obtain ⟨v₀, hv₀Λ, hv₀ne, hv₀norm⟩ := exists_mem_norm_eq_shortestVectorNorm hD Λ
  refine le_antisymm (le_csInf ⟨‖v₀‖, v₀, hv₀Λ, hv₀ne, rfl⟩ ?_)
    (csInf_le ⟨0, fun _ ⟨_, _, _, h⟩ ↦ h ▸ norm_nonneg _⟩ ⟨v₀, hv₀Λ, hv₀ne, hv₀norm⟩)
  rintro _ ⟨v, hvΛ, hv0, rfl⟩; exact shortestVectorNorm_le_norm hD Λ hvΛ hv0

/-! ## Coordinate Bounds, Cell Counting, and Widmer's Estimates -/

private lemma prod_successiveMin_le_sqrt_pow_mul_covolume {D : ℕ} (hD : 0 < D)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin D))) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    ∏ j : Fin D, ZLattice.successiveMin Λ (ConvexBody.euclideanUnitBall D)
        ((finCongr finrank_euclideanSpace_fin).symm j) ≤
      (Real.sqrt D) ^ D * ZLattice.covolume Λ volume := by
  have hmink := ZLattice.prod_successiveMin_mul_measureReal_le_two_pow_mul_covolume Λ volume
    (K := ConvexBody.euclideanUnitBall D) (fun _ hx ↦ ConvexBody.neg_mem_euclideanUnitBall hx)
  have hprod_eq : ∏ j : Fin D, ZLattice.successiveMin Λ (ConvexBody.euclideanUnitBall D)
        ((finCongr finrank_euclideanSpace_fin).symm j) =
      ∏ i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin D))),
        ZLattice.successiveMin Λ (ConvexBody.euclideanUnitBall D) i :=
    Equiv.prod_comp (finCongr finrank_euclideanSpace_fin).symm _
  rw [← hprod_eq, show (2 : ℝ) ^ finrank ℝ (EuclideanSpace ℝ (Fin D)) = 2 ^ D by
    rw [finrank_euclideanSpace_fin]] at hmink
  have hprod_nonneg : 0 ≤ ∏ j : Fin D, ZLattice.successiveMin Λ (ConvexBody.euclideanUnitBall D)
      ((finCongr finrank_euclideanSpace_fin).symm j) :=
    Finset.prod_nonneg fun _ _ ↦ ZLattice.successiveMin_nonneg _ _ _
  have hsqrt_pos : (0 : ℝ) < Real.sqrt D := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hD)
  have hmul := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
    (ConvexBody.two_div_sqrt_pow_le_volume_real_euclideanUnitBall D) hprod_nonneg).trans hmink)
    (pow_nonneg hsqrt_pos.le D)
  rw [div_pow, show (∏ j : Fin D, ZLattice.successiveMin Λ (ConvexBody.euclideanUnitBall D)
      ((finCongr finrank_euclideanSpace_fin).symm j)) *
    ((2 : ℝ) ^ D / Real.sqrt D ^ D) * Real.sqrt D ^ D =
    (2 : ℝ) ^ D * ∏ j : Fin D, ZLattice.successiveMin Λ (ConvexBody.euclideanUnitBall D)
      ((finCongr finrank_euclideanSpace_fin).symm j) by field_simp [hsqrt_pos.ne']] at hmul
  exact le_of_mul_le_mul_left (by linarith) (by positivity : (0 : ℝ) < (2 : ℝ) ^ D)

private lemma exists_adapted_basis_repr_norm_le {D : ℕ} (hD : 2 ≤ D)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin D))) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    ∃ b : Basis (Fin D) ℤ Λ, ∀ (x : EuclideanSpace ℝ (Fin D)) (i : Fin D),
      |(b.ofZLatticeBasis ℝ Λ).repr x i| ≤
        ((D / 2 : ℝ) ^ (D - 1) * (Real.sqrt D) ^ D / shortestVectorNorm (by omega) Λ) * ‖x‖ := by
  classical
  have hDpos : 0 < D := by omega
  obtain ⟨b₀, hb₀⟩ := ZLattice.exists_basis_mem_smul_successiveMin Λ
    (ConvexBody.zero_mem_interior_euclideanUnitBall D)
    (fun _ hx ↦ ConvexBody.neg_mem_euclideanUnitBall hx)
  let e : Fin (finrank ℝ (EuclideanSpace ℝ (Fin D))) ≃ Fin D :=
    finCongr finrank_euclideanSpace_fin
  let b : Basis (Fin D) ℤ Λ := b₀.reindex e
  let B : Basis (Fin D) ℝ (EuclideanSpace ℝ (Fin D)) := b.ofZLatticeBasis ℝ Λ
  let lam : Fin D → ℝ := fun j ↦
    ZLattice.successiveMin Λ (ConvexBody.euclideanUnitBall D) (e.symm j)
  have hlam_pos : ∀ j, 0 < lam j := fun j ↦
    ZLattice.successiveMin_pos Λ (ConvexBody.zero_mem_interior_euclideanUnitBall D) _
  have hlam₀_le : ∀ j : Fin D, shortestVectorNorm hDpos Λ ≤ lam j := fun j ↦ by
    rw [show shortestVectorNorm hDpos Λ = lam ⟨0, hDpos⟩ by rw [shortestVectorNorm_def]; congr 1]
    exact ZLattice.monotone_successiveMin Λ
      (ConvexBody.zero_mem_interior_euclideanUnitBall D) (Fin.mk_le_mk.mpr (Nat.zero_le j))
  have hB_norm : ∀ j : Fin D, ‖B j‖ ≤ ((D : ℝ) / 2) * lam j := fun j ↦ by
    have hBj : B j = (b₀ (e.symm j) : EuclideanSpace ℝ (Fin D)) := by simp [B, b]
    have hcn : 0 ≤ max (1 : ℝ) ((((e.symm j : ℕ) : ℝ) + 1) / 2) * lam j :=
      mul_nonneg (le_max_of_le_left zero_le_one) (hlam_pos j).le
    obtain ⟨u, hu, hu_eq⟩ := Set.mem_smul_set.mp (hb₀ (e.symm j))
    have hnorm_le : ‖B j‖ ≤ max (1 : ℝ) ((((e.symm j : ℕ) : ℝ) + 1) / 2) * lam j := by
      rw [hBj, ← hu_eq, norm_smul, Real.norm_of_nonneg hcn]
      exact mul_le_of_le_one_right hcn (ConvexBody.mem_euclideanUnitBall.mp hu)
    have h2D : (2 : ℝ) ≤ D := by exact_mod_cast hD
    have hjR : ((e.symm j : ℕ) : ℝ) + 1 ≤ (D : ℝ) := by
      have hjlt : (e.symm j : ℕ) + 1 ≤ D := by simp [e]
      exact_mod_cast hjlt
    exact hnorm_le.trans (mul_le_mul_of_nonneg_right (max_le (by linarith) (by linarith))
      (hlam_pos j).le)
  let o := EuclideanSpace.basisFun (Fin D) ℝ
  let A : Matrix (Fin D) (Fin D) ℝ := o.toBasis.toMatrix B
  have hcov_eq : ZLattice.covolume Λ volume = |A.det| := by
    have hcov := ZLattice.covolume_eq_det_mul_measureReal Λ volume b o.toBasis
    rw [o.volume_real_fundamentalDomain, mul_one] at hcov
    rw [hcov, show ((((↑) : Λ → EuclideanSpace ℝ (Fin D)) ∘ ⇑b) : Fin D → _) = ⇑B by
      ext j; simp [B], o.toBasis.det_apply]
  have hcov_pos : 0 < ZLattice.covolume Λ volume := ZLattice.covolume_pos Λ volume
  have hAdet_ne : A.det ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hcov_eq; linarith
  refine ⟨b, fun x i ↦ ?_⟩
  have hmulvec : A *ᵥ B.repr x = o.toBasis.repr x := B.toMatrix_mulVec_repr o.toBasis x
  have hcramer := Matrix.det_smul_inv_mulVec_eq_cramer A (o.toBasis.repr x) (Ne.isUnit hAdet_ne)
  nth_rw 1 [← hmulvec] at hcramer
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A (Ne.isUnit hAdet_ne),
    Matrix.one_mulVec] at hcramer
  have hi_eq : A.det * B.repr x i = (A.updateCol i (o.toBasis.repr x)).det := by
    simpa [Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply] using congrFun hcramer i
  let v : Fin D → EuclideanSpace ℝ (Fin D) := fun j ↦ if j = i then x else B j
  have hmat : o.toBasis.toMatrix v = A.updateCol i (o.toBasis.repr x) := by
    ext r j; by_cases hj : j = i <;>
      simp [A, v, hj, Matrix.updateCol_self, Matrix.updateCol_ne, Basis.toMatrix_apply]
  have hhad : |(A.updateCol i (o.toBasis.repr x)).det| ≤ ∏ j : Fin D, ‖v j‖ := by
    rw [← hmat, ← o.toBasis.det_apply v]; simpa [Real.norm_eq_abs] using o.norm_det_le_prod_norm v
  have hprod_v : ∏ j : Fin D, ‖v j‖ = ‖x‖ * ∏ j ∈ Finset.univ.erase i, ‖B j‖ := by
    rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ ‖v j‖) (Finset.mem_univ i)]
    congr 1; · simp [v]
    · exact Finset.prod_congr rfl fun j hj ↦ by simp [v, Finset.ne_of_mem_erase hj]
  have hprod_B : ∏ j ∈ Finset.univ.erase i, ‖B j‖ ≤
      ((D : ℝ) / 2) ^ (D - 1) * ∏ j ∈ Finset.univ.erase i, lam j :=
    (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ hB_norm j).trans_eq <| by
      rw [Finset.prod_mul_distrib, Finset.prod_const]
      simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
  have hlam_prod : shortestVectorNorm hDpos Λ * ∏ j ∈ Finset.univ.erase i, lam j ≤
      (Real.sqrt D) ^ D * ZLattice.covolume Λ volume := by
    calc _ ≤ lam i * ∏ j ∈ Finset.univ.erase i, lam j :=
          mul_le_mul_of_nonneg_right (hlam₀_le i) (Finset.prod_nonneg fun j _ ↦ (hlam_pos j).le)
      _ = ∏ j : Fin D, lam j := Finset.mul_prod_erase Finset.univ lam (Finset.mem_univ i)
      _ ≤ (Real.sqrt D) ^ D * ZLattice.covolume Λ volume :=
          prod_successiveMin_le_sqrt_pow_mul_covolume hDpos Λ
  have hlam₀_pos : 0 < shortestVectorNorm hDpos Λ := shortestVectorNorm_pos hDpos Λ
  have hmain : ZLattice.covolume Λ volume * shortestVectorNorm hDpos Λ * |B.repr x i| ≤
      (D / 2 : ℝ) ^ (D - 1) * (Real.sqrt D) ^ D * ZLattice.covolume Λ volume * ‖x‖ := by
    calc _ = shortestVectorNorm hDpos Λ * (|A.det| * |B.repr x i|) := by rw [hcov_eq]; ring
      _ = shortestVectorNorm hDpos Λ * |(A.updateCol i (o.toBasis.repr x)).det| := by
          rw [← abs_mul, hi_eq]
      _ ≤ shortestVectorNorm hDpos Λ * (‖x‖ * ∏ j ∈ Finset.univ.erase i, ‖B j‖) := by
          gcongr; exact hhad.trans_eq hprod_v
      _ ≤ shortestVectorNorm hDpos Λ * (‖x‖ * (((D : ℝ) / 2) ^ (D - 1) *
            ∏ j ∈ Finset.univ.erase i, lam j)) := by gcongr
      _ = ((D : ℝ) / 2) ^ (D - 1) * ‖x‖ *
            (shortestVectorNorm hDpos Λ * ∏ j ∈ Finset.univ.erase i, lam j) := by ring
      _ ≤ ((D : ℝ) / 2) ^ (D - 1) * ‖x‖ * ((Real.sqrt D) ^ D * ZLattice.covolume Λ volume) :=
          mul_le_mul_of_nonneg_left hlam_prod (by positivity)
      _ = (D / 2 : ℝ) ^ (D - 1) * (Real.sqrt D) ^ D * ZLattice.covolume Λ volume * ‖x‖ := by ring
  refine ((le_div_iff₀' (mul_pos hcov_pos hlam₀_pos)).mpr hmain).trans_eq ?_
  field_simp [hcov_pos.ne', hlam₀_pos.ne']

private lemma exists_unitCube_subcube_cover (d : ℕ) {m : ℕ} (hm : 0 < m) :
    ∃ Q : (Fin d → Fin m) → Set (EuclideanSpace ℝ (Fin d)),
      (∀ k, Q k ⊆ unitCube d) ∧ (unitCube d ⊆ ⋃ k, Q k) ∧
      ∀ k, ∀ x ∈ Q k, ∀ y ∈ Q k, ‖x - y‖ ≤ Real.sqrt d / m := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  let Q : (Fin d → Fin m) → Set (EuclideanSpace ℝ (Fin d)) :=
    fun k ↦ {x | ∀ j, x j ∈ Set.Icc (((k j : ℕ) : ℝ) / m) ((((k j : ℕ) : ℝ) + 1) / m)}
  refine ⟨Q, fun k x hx ↦ mem_unitCube_iff.mpr fun j ↦ ?_, fun x hx ↦ ?_, fun k x hx y hy ↦ ?_⟩
  · refine ⟨le_trans (by positivity) (hx j).1, (hx j).2.trans ?_⟩
    rw [div_le_one hmR]; exact_mod_cast Nat.succ_le_of_lt (k j).isLt
  · have hx' := mem_unitCube_iff.mp hx
    refine Set.mem_iUnion.mpr ⟨fun j ↦ ⟨min ⌊x j * m⌋₊ (m - 1),
        lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hm Nat.one_pos)⟩, fun j ↦ ?_⟩
    dsimp only; have hx0 : 0 ≤ x j := (hx' j).1; have hx1 : x j ≤ 1 := (hx' j).2
    have hfloor : ((min ⌊x j * m⌋₊ (m - 1) : ℕ) : ℝ) ≤ x j * m :=
      le_trans (by exact_mod_cast min_le_left ⌊x j * m⌋₊ (m - 1)) (Nat.floor_le (by positivity))
    refine ⟨(div_le_iff₀ hmR).mpr hfloor, (le_div_iff₀ hmR).mpr ?_⟩
    rcases le_total ⌊x j * m⌋₊ (m - 1) with h | h
    · rw [min_eq_left h]; exact (Nat.lt_floor_add_one _).le
    · rw [min_eq_right h, Nat.cast_sub hm, Nat.cast_one, sub_add_cancel]; nlinarith
  · have hsq : ‖x - y‖ ^ 2 ≤ (Real.sqrt d / m) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, div_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
      calc ∑ j : Fin d, ‖(x - y) j‖ ^ 2
          ≤ ∑ _j : Fin d, (1 / (m : ℝ)) ^ 2 := Finset.sum_le_sum fun j _ ↦ ?_
        _ = (d : ℝ) / (m : ℝ) ^ 2 := by simp [inv_pow, div_eq_mul_inv]
      have hdiff : |(x - y) j| ≤ 1 / (m : ℝ) := by
        simpa [PiLp.sub_apply, Real.dist_eq, show ((((k j : ℕ) : ℝ) + 1) / m) -
          ((k j : ℕ) : ℝ) / m = 1 / (m : ℝ) by ring] using Real.dist_le_of_mem_Icc (hx j) (hy j)
      rw [Real.norm_eq_abs]; nlinarith [abs_nonneg ((x - y) j)]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

private lemma ncard_add_neg_fundamentalDomain_inter_le_two_pow {D : ℕ}
    {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin D))} [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (b : Basis (Fin D) ℤ Λ) {T : Set (EuclideanSpace ℝ (Fin D))} {δ : ℝ} (hδ : δ < 1)
    (hT : ∀ u ∈ T, ∀ v ∈ T, ∀ j : Fin D, |((b.ofZLatticeBasis ℝ Λ).repr (u - v)) j| ≤ δ) :
    ((T + -ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ Λ)) ∩ (Λ : Set _)).ncard ≤ 2 ^ D := by
  classical
  let B := b.ofZLatticeBasis ℝ Λ; let F := ZSpan.fundamentalDomain B
  rcases T.eq_empty_or_nonempty with rfl | ⟨u₀, hu₀⟩
  · simp
  let m : Fin D → ℝ := fun j ↦ sInf ((fun u ↦ B.repr u j) '' T)
  have hbdd : ∀ j, BddBelow ((fun u ↦ B.repr u j) '' T) := fun j ↦ ⟨B.repr u₀ j - δ, by
    rintro _ ⟨u, hu, rfl⟩; have h := abs_le.mp (hT u₀ hu₀ u hu j)
    rw [map_sub, FunLike.coe_sub, Pi.sub_apply] at h; linarith⟩
  have hm_le : ∀ j, ∀ u ∈ T, m j ≤ B.repr u j := fun j u hu ↦ csInf_le (hbdd j) ⟨u, hu, rfl⟩
  have h_le_m : ∀ j, ∀ u ∈ T, B.repr u j ≤ m j + δ := fun j u hu ↦ by
    have hle : B.repr u j - δ ≤ m j := le_csInf ⟨B.repr u₀ j, u₀, hu₀, rfl⟩ <| by
      rintro _ ⟨v, hv, rfl⟩; have h := abs_le.mp (hT u hu v hv j)
      rw [map_sub, FunLike.coe_sub, Pi.sub_apply] at h; linarith
    linarith
  let φ : EuclideanSpace ℝ (Fin D) → (Fin D → Bool) :=
    fun w j ↦ decide (B.repr w j = (⌊m j⌋ : ℝ) + 1)
  have hmem_range : ∀ w ∈ (T + -F) ∩ (Λ : Set _), ∀ j : Fin D,
      B.repr w j = (⌊m j⌋ : ℝ) ∨ B.repr w j = (⌊m j⌋ : ℝ) + 1 := by
    intro w ⟨hwTF, hwΛ⟩ j; obtain ⟨u, huT, z, hzF, rfl⟩ := Set.mem_add.mp hwTF
    have hF : u - (u + z) ∈ F := by simpa [sub_eq_add_neg] using hzF
    rw [ZSpan.mem_fundamentalDomain] at hF
    have hFj := hF j; rw [map_sub, FunLike.coe_sub, Pi.sub_apply] at hFj
    have hrepr : B.repr (u + z) j = (b.repr ⟨u + z, hwΛ⟩ j : ℝ) := by
      simpa [B] using b.ofZLatticeBasis_repr_apply ℝ Λ ⟨u + z, hwΛ⟩ j
    set k : ℤ := b.repr ⟨u + z, hwΛ⟩ j
    have hk_gt : (⌊m j⌋ : ℝ) - 1 < (k : ℝ) := by
      have := hm_le j u huT; have := Int.floor_le (m j); linarith [hFj.2]
    have hk_lt : (k : ℝ) < (⌊m j⌋ : ℝ) + 2 := by
      have := h_le_m j u huT; have := Int.lt_floor_add_one (m j); linarith [hFj.1]
    have hk_lo : ⌊m j⌋ ≤ k := Int.le_of_sub_one_lt (by exact_mod_cast hk_gt)
    have hk_hi : k ≤ ⌊m j⌋ + 1 := by
      have hlt : k < ⌊m j⌋ + 2 := by exact_mod_cast hk_lt
      omega
    rcases le_or_gt k ⌊m j⌋ with hk | hk
    · left; rw [hrepr]; exact_mod_cast le_antisymm hk hk_lo
    · right; rw [hrepr]; exact_mod_cast le_antisymm hk_hi (by omega)
  have hinj : Set.InjOn φ ((T + -F) ∩ (Λ : Set _)) := by
    intro w₁ hw₁ w₂ hw₂ hφ; refine B.repr.injective (Finsupp.ext fun j ↦ ?_)
    have hj := congrFun hφ j
    have hneq : (⌊m j⌋ : ℝ) ≠ (⌊m j⌋ : ℝ) + 1 := by linarith
    rcases hmem_range w₁ hw₁ j with h1 | h1 <;> rcases hmem_range w₂ hw₂ j with h2 | h2
    · exact h1.trans h2.symm
    · exfalso; simp [φ, h1, h2, hneq] at hj
    · exfalso; simp [φ, h1, h2, hneq] at hj
    · exact h1.trans h2.symm
  calc ((T + -F) ∩ (Λ : Set _)).ncard
      ≤ (Set.univ : Set (Fin D → Bool)).ncard :=
        Set.ncard_le_ncard_of_injOn φ (Set.mapsTo_univ _ _) hinj Set.finite_univ
    _ = 2 ^ D := by simp

private lemma sqrt_pow_three_sq_eq {D : ℕ} :
    (Real.sqrt D) ^ (3 * D ^ 2) = (D : ℝ) ^ ((3 * (D : ℝ) ^ 2) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg D)]
  congr 1; push_cast; ring

private lemma widmer_numeric_const_le {D : ℕ} (hD : 2 ≤ D) :
    (2 : ℝ) ^ (2 * D - 1) *
        ((D / 2 : ℝ) ^ (D - 1) * (Real.sqrt D) ^ D * Real.sqrt ↑(D - 1)) ^ (D - 1) +
      (2 : ℝ) ^ (2 * D - 1) ≤
      (D : ℝ) ^ ((3 * (D : ℝ) ^ 2) / 2) := by
  set s : ℝ := Real.sqrt D
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg D
  have hs_sq : s ^ 2 = (D : ℝ) := Real.sq_sqrt (Nat.cast_nonneg D)
  have h2_le_D : (2 : ℝ) ≤ D := by exact_mod_cast hD
  have hs_ge_one : 1 ≤ s := by nlinarith
  have h2_pow : (2 : ℝ) ^ (2 * D - 1) ≤ s ^ (4 * D - 2) :=
    (pow_le_pow_left₀ (by norm_num) h2_le_D _).trans_eq <| by
      rw [← hs_sq, ← pow_mul]; congr 1; omega
  have hDhalf_le : (D / 2 : ℝ) ^ (D - 1) ≤ s ^ (2 * D - 2) :=
    (pow_le_pow_left₀ (by positivity) (by linarith : (D : ℝ) / 2 ≤ D) _).trans_eq <| by
      rw [← hs_sq, ← pow_mul]; congr 1; omega
  have hbase_le : (D / 2 : ℝ) ^ (D - 1) * s ^ D * Real.sqrt ↑(D - 1) ≤ s ^ (3 * D - 1) := by
    have hsqrt_le : Real.sqrt ↑(D - 1) ≤ s := Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le D 1)
    calc _ ≤ s ^ (2 * D - 2) * s ^ D * s := by gcongr
      _ = s ^ (3 * D - 1) := by rw [← pow_add, ← pow_succ]; congr 1; omega
  have hterm1 : (2 : ℝ) ^ (2 * D - 1) *
      ((D / 2 : ℝ) ^ (D - 1) * s ^ D * Real.sqrt ↑(D - 1)) ^ (D - 1) ≤ s ^ (3 * D ^ 2 - 1) := by
    calc _ ≤ s ^ (4 * D - 2) * (s ^ (3 * D - 1)) ^ (D - 1) := by gcongr
      _ = s ^ (3 * D ^ 2 - 1) := by
          rw [← pow_mul, ← pow_add]; congr 1
          zify [show 1 ≤ D by omega, show 2 ≤ 4 * D by omega,
            show 1 ≤ 3 * D by omega, show 1 ≤ 3 * D ^ 2 by nlinarith]; ring
  have h3Dsq6 : 6 ≤ 3 * D ^ 2 := by nlinarith
  have hterm2 : (2 : ℝ) ^ (2 * D - 1) ≤ s ^ (3 * D ^ 2 - 6) := h2_pow.trans <|
    pow_le_pow_right₀ hs_ge_one (by zify [show 2 ≤ 4 * D by omega, h3Dsq6]; nlinarith)
  have hs5_6 : s ^ 5 + 1 ≤ s ^ 6 := by
    have h75 : (7 / 5 : ℝ) ≤ s := by nlinarith [show (7 / 5 : ℝ) ^ 2 ≤ s ^ 2 by norm_num; linarith]
    have hdiff : (1 : ℝ) ≤ s ^ 5 * (s - 1) :=
      (by norm_num : (1 : ℝ) ≤ (7 / 5 : ℝ) ^ 5 * (7 / 5 - 1)).trans (by gcongr)
    linarith
  calc _ ≤ s ^ (3 * D ^ 2 - 1) + s ^ (3 * D ^ 2 - 6) := add_le_add hterm1 hterm2
    _ = s ^ (3 * D ^ 2 - 6) * (s ^ 5 + 1) := by
        rw [mul_add, mul_one, ← pow_add, show 3 * D ^ 2 - 6 + 5 = 3 * D ^ 2 - 1 by omega]
    _ ≤ s ^ (3 * D ^ 2 - 6) * s ^ 6 := by gcongr
    _ = (D : ℝ) ^ ((3 * (D : ℝ) ^ 2) / 2) := by
        rw [← pow_add, show 3 * D ^ 2 - 6 + 6 = 3 * D ^ 2 by omega, sqrt_pow_three_sq_eq]

private lemma two_pow_le_rpow_three_sq_div_two {D : ℕ} (hD : 2 ≤ D) :
    (2 : ℝ) ^ D ≤ (D : ℝ) ^ ((3 * (D : ℝ) ^ 2) / 2) := by
  have h2_le_D : (2 : ℝ) ≤ D := by exact_mod_cast hD
  have h1_le_s : 1 ≤ Real.sqrt D := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg D), Real.sqrt_nonneg D]
  calc (2 : ℝ) ^ D ≤ (D : ℝ) ^ D := by gcongr
    _ = Real.sqrt D ^ (2 * D) := by nth_rw 1 [← Real.sq_sqrt (Nat.cast_nonneg D)]; rw [← pow_mul]
    _ ≤ Real.sqrt D ^ (3 * D ^ 2) := pow_le_pow_right₀ h1_le_s (by nlinarith)
    _ = (D : ℝ) ^ ((3 * (D : ℝ) ^ 2) / 2) := sqrt_pow_three_sq_eq

private lemma add_one_pow_le_two_pow_mul {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    (a + 1) ^ n ≤ 2 ^ n * (a ^ n + 1) := by
  have hsum : a + 1 ≤ 2 * max a 1 := by linarith [le_max_left a 1, le_max_right a 1]
  have hmax : (max a 1) ^ n ≤ a ^ n + 1 := by
    rcases le_total a 1 with h | h
    · rw [max_eq_right h, one_pow]; linarith [pow_nonneg ha n]
    · rw [max_eq_left h]; linarith
  calc (a + 1) ^ n ≤ (2 * max a 1) ^ n := by gcongr
    _ = 2 ^ n * (max a 1) ^ n := mul_pow 2 (max a 1) n
    _ ≤ 2 ^ n * (a ^ n + 1) := by gcongr

private lemma abs_ncard_inter_sub_volume_div_covolume_le_tight {D M : ℕ} {L : ℝ}
    (hD : 2 ≤ D) (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin D)))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] {S : Set (EuclideanSpace ℝ (Fin D))}
    (hSb : Bornology.IsBounded S) (hLip : IsLipschitzClass D M L (frontier S)) :
    |((S ∩ (Λ : Set (EuclideanSpace ℝ (Fin D)))).ncard : ℝ) -
        volume.real S / ZLattice.covolume Λ volume| ≤
      (2 : ℝ) ^ (2 * D - 1) *
          ((D / 2 : ℝ) ^ (D - 1) * (Real.sqrt D) ^ D * Real.sqrt ↑(D - 1)) ^ (D - 1) *
          (M : ℝ) * (L / shortestVectorNorm (by omega) Λ) ^ (D - 1) +
        (2 : ℝ) ^ (2 * D - 1) * (M : ℝ) := by
  have hDpos : 0 < D := by omega
  set lam₀ : ℝ := shortestVectorNorm hDpos Λ
  have hlam₀ : 0 < lam₀ := shortestVectorNorm_pos hDpos Λ
  obtain ⟨_, hL, φ, hφ, hcov⟩ := isLipschitzClass_iff.mp hLip
  obtain ⟨b, hb_repr⟩ := exists_adapted_basis_repr_norm_le hD Λ
  let B := b.ofZLatticeBasis ℝ Λ; let F := ZSpan.fundamentalDomain B
  have hmem : ∀ w : EuclideanSpace ℝ (Fin D),
      w ∈ (Λ : Set _) ↔ w ∈ Submodule.span ℤ (Set.range B) := fun w ↦ by
    rw [b.ofZLatticeBasis_span ℝ Λ]; exact Iff.rfl
  have hcount_mul := TauCeti.abs_ncard_inter_mul_sub_measureReal_le (μ := volume) (L := Λ)
    (by simp [ZSpan.mem_fundamentalDomain]) (ZSpan.convex_fundamentalDomain B).isPreconnected
    (ZSpan.fundamentalDomain_isBounded B) (ZSpan.fundamentalDomain_measurableSet B)
    (fun _ w₁ h₁ w₂ h₂ k₁ k₂ ↦
      ZSpan.eq_of_sub_mem_fundamentalDomain B ((hmem w₁).mp h₁) ((hmem w₂).mp h₂) k₁ k₂)
    (fun x ↦ ⟨(ZSpan.floor B x : _), (hmem _).mpr (ZSpan.floor B x).property,
      ZSpan.fract_mem_fundamentalDomain B x⟩) hSb
  have hcov_pos : 0 < ZLattice.covolume Λ volume := ZLattice.covolume_pos Λ volume
  have hcount_div : |((S ∩ (Λ : Set _)).ncard : ℝ) - volume.real S / ZLattice.covolume Λ volume| ≤
      (((frontier S + -F) ∩ (Λ : Set _)).ncard : ℝ) := by
    rw [← (ZLattice.covolume_eq_measure_fundamentalDomain Λ volume
      (ZLattice.isAddFundamentalDomain b volume))] at hcount_mul
    have hrw : ((S ∩ (Λ : Set _)).ncard : ℝ) - volume.real S / ZLattice.covolume Λ volume =
        (((S ∩ (Λ : Set _)).ncard : ℝ) * ZLattice.covolume Λ volume - volume.real S) /
          ZLattice.covolume Λ volume := by field_simp [hcov_pos.ne']
    rw [hrw, abs_div, abs_of_pos hcov_pos, div_le_iff₀ hcov_pos]; exact hcount_mul
  set Ccoord : ℝ := (D / 2 : ℝ) ^ (D - 1) * (Real.sqrt D) ^ D / lam₀
  set Klip : ℝ := Ccoord * L * Real.sqrt ↑(D - 1)
  let m : ℕ := ⌊Klip⌋₊ + 1
  have hm_pos : 0 < m := Nat.succ_pos _
  obtain ⟨Q, hQsub, hQcov, hQdist⟩ := exists_unitCube_subcube_cover (D - 1) hm_pos
  let T : Fin M × (Fin (D - 1) → Fin m) → Set (EuclideanSpace ℝ (Fin D)) := fun p ↦ φ p.1 '' Q p.2
  have hT_bound : ∀ p, ∀ u ∈ T p, ∀ v ∈ T p, ∀ j : Fin D, |B.repr (u - v) j| ≤ Klip / m := by
    rintro p _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ j
    calc |B.repr (φ p.1 x - φ p.1 y) j| ≤ Ccoord * ‖φ p.1 x - φ p.1 y‖ := hb_repr _ j
      _ ≤ Ccoord * (L * ‖x - y‖) := by gcongr; exact hφ p.1 x (hQsub p.2 hx) y (hQsub p.2 hy)
      _ ≤ Ccoord * (L * (Real.sqrt ↑(D - 1) / m)) := by gcongr; exact hQdist p.2 x hx y hy
      _ = Klip / m := by simp only [Klip]; ring
  have hPcov : frontier S + -F ⊆ ⋃ p, T p + -F := by
    rintro _ ⟨y, hy, z, hz, rfl⟩; obtain ⟨i, x, hx, rfl⟩ := Set.mem_iUnion.mp (hcov hy)
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hQcov hx)
    exact Set.mem_iUnion.mpr ⟨(i, k), Set.add_mem_add ⟨x, hk, rfl⟩ hz⟩
  have hT_fin : ∀ p, ((T p + -F) ∩ (Λ : Set _)).Finite := fun p ↦ by
    refine Λ.toAddSubgroup.finite_inter (isBounded_add ?_ (ZSpan.fundamentalDomain_isBounded B).neg)
    refine Metric.isBounded_iff.mpr ⟨L * (Real.sqrt ↑(D - 1) / m), ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩; rw [dist_eq_norm]
    exact (hφ p.1 x (hQsub p.2 hx) y (hQsub p.2 hy)).trans
      (mul_le_mul_of_nonneg_left (hQdist p.2 x hx y hy) hL)
  have hncard_le : ((frontier S + -F) ∩ (Λ : Set _)).ncard ≤ M * m ^ (D - 1) * 2 ^ D := by
    have hlt : Klip / (m : ℝ) < 1 := (div_lt_one (by exact_mod_cast hm_pos)).mpr
      (by push_cast [m]; exact Nat.lt_floor_add_one Klip)
    calc _ ≤ (⋃ p, (T p + -F) ∩ (Λ : Set _)).ncard := Set.ncard_le_ncard
          (by rw [← Set.iUnion_inter]; exact Set.inter_subset_inter_left _ hPcov)
          (Set.finite_iUnion hT_fin)
      _ ≤ ∑ p, ((T p + -F) ∩ (Λ : Set _)).ncard := Set.ncard_iUnion_le_of_fintype _
      _ ≤ ∑ _p : Fin M × (Fin (D - 1) → Fin m), 2 ^ D := Finset.sum_le_sum fun p _ ↦
          ncard_add_neg_fundamentalDomain_inter_le_two_pow b hlt (hT_bound p)
      _ = M * m ^ (D - 1) * 2 ^ D := by simp
  have hm_pow : (m : ℝ) ^ (D - 1) ≤ 2 ^ (D - 1) * (Klip ^ (D - 1) + 1) := by
    have hm_le : (m : ℝ) ≤ Klip + 1 := by
      have := Nat.floor_le (by positivity : 0 ≤ Klip); push_cast [m]; linarith
    exact (pow_le_pow_left₀ (by positivity) hm_le (D - 1)).trans
      (add_one_pow_le_two_pow_mul (by positivity) (D - 1))
  have hKlip_pow : Klip ^ (D - 1) =
      ((D / 2 : ℝ) ^ (D - 1) * (Real.sqrt D) ^ D * Real.sqrt ↑(D - 1)) ^ (D - 1) *
        (L / lam₀) ^ (D - 1) := by
    rw [show Klip = ((D / 2 : ℝ) ^ (D - 1) * (Real.sqrt D) ^ D * Real.sqrt ↑(D - 1)) *
      (L / lam₀) by simp only [Klip, Ccoord]; ring, mul_pow]
  refine hcount_div.trans ?_
  calc (((frontier S + -F) ∩ (Λ : Set _)).ncard : ℝ)
      ≤ ((M * m ^ (D - 1) * 2 ^ D : ℕ) : ℝ) := by exact_mod_cast hncard_le
    _ = (M : ℝ) * (m : ℝ) ^ (D - 1) * 2 ^ D := by push_cast; ring
    _ ≤ (M : ℝ) * (2 ^ (D - 1) * (Klip ^ (D - 1) + 1)) * 2 ^ D := by gcongr
    _ = (2 : ℝ) ^ (2 * D - 1) * (M : ℝ) * (Klip ^ (D - 1) + 1) := by
        rw [← show (2 : ℝ) ^ (D - 1) * 2 ^ D = 2 ^ (2 * D - 1) by rw [← pow_add]; congr 1; omega]
        ring
    _ = _ := by rw [hKlip_pow]; ring

/-- **Explicit Widmer lattice-point counting bound for bounded sets (`D ≥ 2`)**. -/
theorem abs_ncard_inter_sub_volume_div_covolume_le_add_one {D M : ℕ} {L : ℝ}
    (hD : 2 ≤ D) (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin D)))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] {S : Set (EuclideanSpace ℝ (Fin D))}
    (hSb : Bornology.IsBounded S) (hLip : IsLipschitzClass D M L (frontier S)) :
    |((S ∩ (Λ : Set (EuclideanSpace ℝ (Fin D)))).ncard : ℝ) -
        volume.real S / ZLattice.covolume Λ volume| ≤
      (D : ℝ) ^ ((3 * (D : ℝ) ^ 2) / 2) * (M : ℝ) *
        ((L / shortestVectorNorm (by omega) Λ) ^ (D - 1) + 1) := by
  have htight := abs_ncard_inter_sub_volume_div_covolume_le_tight hD Λ hSb hLip
  have hnum := widmer_numeric_const_le hD
  set c₁ : ℝ := (2 : ℝ) ^ (2 * D - 1) *
    ((D / 2 : ℝ) ^ (D - 1) * (Real.sqrt D) ^ D * Real.sqrt ↑(D - 1)) ^ (D - 1)
  set c₀ : ℝ := (2 : ℝ) ^ (2 * D - 1)
  have hc₁_le : c₁ ≤ (D : ℝ) ^ ((3 * (D : ℝ) ^ 2) / 2) :=
    (le_add_of_nonneg_right (by positivity : 0 ≤ c₀)).trans hnum
  have hc₀_le : c₀ ≤ (D : ℝ) ^ ((3 * (D : ℝ) ^ 2) / 2) :=
    (le_add_of_nonneg_left (by positivity : 0 ≤ c₁)).trans hnum
  have hL := hLip.2.1; have hlam₀ := shortestVectorNorm_pos (by omega : 0 < D) Λ
  refine htight.trans ?_
  calc c₁ * (M : ℝ) * (L / shortestVectorNorm (by omega) Λ) ^ (D - 1) + c₀ * (M : ℝ)
      ≤ (D : ℝ) ^ ((3 * (D : ℝ) ^ 2) / 2) * (M : ℝ) *
          (L / shortestVectorNorm (by omega) Λ) ^ (D - 1) +
        (D : ℝ) ^ ((3 * (D : ℝ) ^ 2) / 2) * (M : ℝ) := by gcongr
    _ = _ := by ring

/-- **Explicit Widmer lattice-point counting bound for sets in a radius-`L` ball (`D ≥ 2`)**.
If `S ⊆ Metric.closedBall P L` and `frontier S ∈ IsLipschitzClass D M L`, then `S` is
Lebesgue-null-measurable and the additive `+ 1` error term is required only when `S ∩ Λ` is
nonempty. -/
theorem abs_ncard_inter_sub_volume_div_covolume_le_of_subset_closedBall {D M : ℕ} {L : ℝ}
    (hD : 2 ≤ D) (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin D)))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] {S : Set (EuclideanSpace ℝ (Fin D))}
    {P : EuclideanSpace ℝ (Fin D)} (hball : S ⊆ Metric.closedBall P L)
    (hLip : IsLipschitzClass D M L (frontier S)) :
    NullMeasurableSet S volume ∧
    |((S ∩ (Λ : Set (EuclideanSpace ℝ (Fin D)))).ncard : ℝ) -
        volume.real S / ZLattice.covolume Λ volume| ≤
      (D : ℝ) ^ ((3 * (D : ℝ) ^ 2) / 2) * (M : ℝ) *
        ((L / shortestVectorNorm (by omega) Λ) ^ (D - 1) +
          @ite ℝ (S ∩ (Λ : Set (EuclideanSpace ℝ (Fin D)))).Nonempty
            (Classical.propDecidable _) 1 0) := by
  classical
  have hSb : Bornology.IsBounded S := Metric.isBounded_closedBall.subset hball
  refine ⟨hLip.nullMeasurableSet_of_frontier (by omega), ?_⟩
  by_cases hne : (S ∩ (Λ : Set (EuclideanSpace ℝ (Fin D)))).Nonempty
  · simp only [hne, ↓reduceIte]
    exact abs_ncard_inter_sub_volume_div_covolume_le_add_one hD Λ hSb hLip
  simp only [hne, ↓reduceIte, add_zero]
  have hempty : S ∩ (Λ : Set (EuclideanSpace ℝ (Fin D))) = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
  have hL : 0 ≤ L := hLip.2.1; have hM : (1 : ℝ) ≤ M := by exact_mod_cast hLip.1
  have hDpos : 0 < D := by omega
  set lam₀ : ℝ := shortestVectorNorm hDpos Λ
  have hlam₀ : 0 < lam₀ := shortestVectorNorm_pos hDpos Λ
  rcases le_or_gt lam₀ L with hlam_le | hL_lt
  · have htight := abs_ncard_inter_sub_volume_div_covolume_le_tight hD Λ hSb hLip
    have h1_le_ratio : 1 ≤ (L / lam₀) ^ (D - 1) := one_le_pow₀ ((one_le_div hlam₀).mpr hlam_le)
    have hnum := widmer_numeric_const_le hD
    set c₁ : ℝ := (2 : ℝ) ^ (2 * D - 1) *
      ((D / 2 : ℝ) ^ (D - 1) * (Real.sqrt D) ^ D * Real.sqrt ↑(D - 1)) ^ (D - 1)
    set c₀ : ℝ := (2 : ℝ) ^ (2 * D - 1)
    have h_mul : c₀ * (M : ℝ) ≤ c₀ * (M : ℝ) * (L / lam₀) ^ (D - 1) :=
      le_mul_of_one_le_right (by positivity) h1_le_ratio
    refine htight.trans ?_
    calc _ ≤ c₁ * (M : ℝ) * (L / lam₀) ^ (D - 1) + c₀ * (M : ℝ) * (L / lam₀) ^ (D - 1) :=
          add_le_add_right h_mul _
      _ = (c₁ + c₀) * (M : ℝ) * (L / lam₀) ^ (D - 1) := by ring
      _ ≤ (D : ℝ) ^ ((3 * (D : ℝ) ^ 2) / 2) * (M : ℝ) * (L / lam₀) ^ (D - 1) := by gcongr
  · rw [hempty, Set.ncard_empty, Nat.cast_zero, zero_sub, abs_neg]
    have hcov_pos : 0 < ZLattice.covolume Λ volume := ZLattice.covolume_pos Λ volume
    rw [abs_of_nonneg (div_nonneg measureReal_nonneg hcov_pos.le)]
    have hvol_S : volume.real S ≤
        L ^ D * volume.real (ConvexBody.euclideanUnitBall D : Set (EuclideanSpace ℝ (Fin D))) := by
      have : Nonempty (Fin D) := ⟨⟨0, hDpos⟩⟩
      refine (measureReal_mono hball Metric.isBounded_closedBall.measure_lt_top.ne).trans_eq ?_
      rw [ConvexBody.coe_euclideanUnitBall, measureReal_def, measureReal_def,
        EuclideanSpace.volume_closedBall, EuclideanSpace.volume_closedBall, Fintype.card_fin,
        ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_mul, ← ENNReal.ofReal_pow hL,
        ENNReal.toReal_ofReal (pow_nonneg hL D)]
    have hmink1 := ZLattice.successiveMin_pow_mul_measureReal_le_two_pow_mul_covolume Λ volume
      (K := ConvexBody.euclideanUnitBall D) (fun _ hx ↦ ConvexBody.neg_mem_euclideanUnitBall hx)
      (by simpa using hDpos)
    rw [show ZLattice.successiveMin Λ (ConvexBody.euclideanUnitBall D) ⟨0, by simpa using hDpos⟩ ^
        finrank ℝ (EuclideanSpace ℝ (Fin D)) = lam₀ ^ D by
          rw [← shortestVectorNorm_def hDpos Λ, finrank_euclideanSpace_fin],
      show (2 : ℝ) ^ finrank ℝ (EuclideanSpace ℝ (Fin D)) = 2 ^ D by
        rw [finrank_euclideanSpace_fin]] at hmink1
    have hpow_le : L ^ D ≤ (L / lam₀) ^ (D - 1) * lam₀ ^ D := by
      have hDsub : D = (D - 1) + 1 := by omega
      calc L ^ D = L ^ (D - 1) * L := by nth_rw 1 [hDsub]; rw [pow_succ]
        _ ≤ L ^ (D - 1) * lam₀ := by gcongr
        _ = (L / lam₀) ^ (D - 1) * (lam₀ ^ (D - 1) * lam₀) := by
            rw [div_pow]; field_simp [hlam₀.ne']
        _ = (L / lam₀) ^ (D - 1) * lam₀ ^ D := by rw [← pow_succ, ← hDsub]
    calc volume.real S / ZLattice.covolume Λ volume
        ≤ (L ^ D * volume.real (ConvexBody.euclideanUnitBall D : Set (EuclideanSpace ℝ (Fin D)))) /
            ZLattice.covolume Λ volume := by gcongr
      _ ≤ (((L / lam₀) ^ (D - 1) * lam₀ ^ D) * volume.real (ConvexBody.euclideanUnitBall D :
            Set (EuclideanSpace ℝ (Fin D)))) / ZLattice.covolume Λ volume := by gcongr
      _ = ((L / lam₀) ^ (D - 1) * (lam₀ ^ D * volume.real (ConvexBody.euclideanUnitBall D :
            Set (EuclideanSpace ℝ (Fin D))))) / ZLattice.covolume Λ volume := by ring
      _ ≤ ((L / lam₀) ^ (D - 1) * (2 ^ D * ZLattice.covolume Λ volume)) /
            ZLattice.covolume Λ volume := by gcongr
      _ = 2 ^ D * (L / lam₀) ^ (D - 1) := by field_simp [hcov_pos.ne']
      _ ≤ (D : ℝ) ^ ((3 * (D : ℝ) ^ 2) / 2) * (M : ℝ) * (L / lam₀) ^ (D - 1) :=
          mul_le_mul_of_nonneg_right ((two_pow_le_rpow_three_sq_div_two hD).trans
            (le_mul_of_one_le_right (by positivity) hM)) (by positivity)

/-- **Explicit Widmer lattice-point counting bound when the origin is excluded (`D ≥ 2`)**. -/
theorem abs_ncard_inter_sub_volume_div_covolume_le_of_zero_notMem {D M : ℕ} {L : ℝ}
    (hD : 2 ≤ D) (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin D)))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] {S : Set (EuclideanSpace ℝ (Fin D))}
    (hLip : IsLipschitzClass D M L (frontier S)) (hball : S ⊆ Metric.closedBall 0 L)
    (h0 : (0 : EuclideanSpace ℝ (Fin D)) ∉ S) :
    |((S ∩ (Λ : Set (EuclideanSpace ℝ (Fin D)))).ncard : ℝ) -
        volume.real S / ZLattice.covolume Λ volume| ≤
      2 * (D : ℝ) ^ ((3 * (D : ℝ) ^ 2) / 2) * (M : ℝ) *
        (L / shortestVectorNorm (by omega) Λ) ^ (D - 1) := by
  classical
  have hmain := (abs_ncard_inter_sub_volume_div_covolume_le_of_subset_closedBall hD Λ hball hLip).2
  have hDpos : 0 < D := by omega
  have hlam₀ : 0 < shortestVectorNorm hDpos Λ := shortestVectorNorm_pos hDpos Λ
  by_cases hne : (S ∩ (Λ : Set (EuclideanSpace ℝ (Fin D)))).Nonempty
  · obtain ⟨v, hvS, hvΛ⟩ := hne
    have hv0 : v ≠ 0 := fun h ↦ h0 (h ▸ hvS)
    have hvnorm : ‖v‖ ≤ L := by simpa [Metric.mem_closedBall, dist_zero_right] using hball hvS
    have h1_le : 1 ≤ (L / shortestVectorNorm hDpos Λ) ^ (D - 1) := one_le_pow₀
      ((one_le_div hlam₀).mpr ((shortestVectorNorm_le_norm hDpos Λ hvΛ hv0).trans hvnorm))
    have hne' : (S ∩ (Λ : Set (EuclideanSpace ℝ (Fin D)))).Nonempty := ⟨v, hvS, hvΛ⟩
    simp only [hne', ↓reduceIte] at hmain
    refine hmain.trans ?_
    calc (D : ℝ) ^ ((3 * (D : ℝ) ^ 2) / 2) * (M : ℝ) *
          ((L / shortestVectorNorm hDpos Λ) ^ (D - 1) + 1)
        ≤ (D : ℝ) ^ ((3 * (D : ℝ) ^ 2) / 2) * (M : ℝ) *
            ((L / shortestVectorNorm hDpos Λ) ^ (D - 1) +
              (L / shortestVectorNorm hDpos Λ) ^ (D - 1)) := by gcongr
      _ = _ := by ring
  · simp only [hne, ↓reduceIte, add_zero] at hmain
    have hL := hLip.2.1
    have hnonneg : 0 ≤ (D : ℝ) ^ ((3 * (D : ℝ) ^ 2) / 2) * (M : ℝ) *
        (L / shortestVectorNorm hDpos Λ) ^ (D - 1) := by positivity
    linarith

/-! ## Sharpness Counterexample Without the Radius-`L` Ball Hypothesis -/

private lemma covolume_stdEuclideanLattice (d : ℕ) :
    ZLattice.covolume (stdEuclideanLattice d) volume = 1 := by
  let o := EuclideanSpace.basisFun (Fin d) ℝ
  have hsq : ZLattice.covolume (stdEuclideanLattice d) volume ^ 2 = 1 := by
    rw [show stdEuclideanLattice d = Submodule.span ℤ (Set.range o.toBasis) by
      rw [stdEuclideanLattice_def, OrthonormalBasis.coe_toBasis],
      ZLattice.covolume_span_sq_eq_det_gram o.toBasis]
    have hgram : Matrix.gram ℝ ⇑o.toBasis = 1 := by
      ext i j; rw [Matrix.gram_apply, OrthonormalBasis.coe_toBasis, Matrix.one_apply]
      exact (orthonormal_iff_ite.mp o.orthonormal) i j
    rw [hgram, Matrix.det_one]
  exact (pow_eq_one_iff_of_nonneg (ZLattice.covolume_pos _ _).le two_ne_zero).mp hsq

private lemma shortestVectorNorm_stdEuclideanLattice {d : ℕ} (hd : 0 < d) :
    shortestVectorNorm hd (stdEuclideanLattice d) = 1 := by
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.basisFun (Fin d) ℝ ⟨0, hd⟩
  have he₀_mem : e₀ ∈ stdEuclideanLattice d := mem_stdEuclideanLattice_iff.mpr fun j ↦ by
    by_cases h : j = ⟨0, hd⟩ <;> [exact ⟨1, by simp [e₀, h]⟩; exact ⟨0, by simp [e₀, h]⟩]
  have he₀_norm : ‖e₀‖ = 1 := (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 _
  have he₀_ne : e₀ ≠ 0 := by intro h; rw [h, norm_zero] at he₀_norm; norm_num at he₀_norm
  refine le_antisymm ((shortestVectorNorm_le_norm hd _ he₀_mem he₀_ne).trans_eq he₀_norm) ?_
  obtain ⟨v, hvΛ, hv0, hvnorm⟩ := exists_mem_norm_eq_shortestVectorNorm hd (stdEuclideanLattice d)
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin d, v i ≠ 0 := by by_contra! h; exact hv0 (by ext i; exact h i)
  obtain ⟨m, hm⟩ := (mem_stdEuclideanLattice_iff.mp hvΛ) i₀
  have hm1 : (1 : ℝ) ≤ |v i₀| := by
    rw [hm]; exact_mod_cast Int.one_le_abs (fun h ↦ hi₀ (by simp [hm, h]))
  have hsq : 1 ≤ ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc (1 : ℝ) ≤ ‖v i₀‖ ^ 2 := by rw [Real.norm_eq_abs]; nlinarith
      _ ≤ ∑ i : Fin d, ‖v i‖ ^ 2 := Finset.single_le_sum (f := fun i ↦ ‖v i‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀)
  rw [← hvnorm]; nlinarith [norm_nonneg v]

private lemma isLipschitzClass_segment (p v : EuclideanSpace ℝ (Fin 2)) (hv : ‖v‖ ≤ 1)
    (N : ℕ) (hN : 0 < N) :
    IsLipschitzClass 2 N (1 / 1000)
      {x : EuclideanSpace ℝ (Fin 2) | ∃ t ∈ Set.Icc (0 : ℝ) ((N : ℝ) / 1000), x = p + t • v} := by
  refine ⟨hN, by norm_num, fun k u ↦ p + ((((k : ℕ) : ℝ) + u 0) / 1000) • v, ?_, ?_⟩
  · intro k u _ w _
    have hdiff : (p + ((((k : ℕ) : ℝ) + u 0) / 1000) • v) -
        (p + ((((k : ℕ) : ℝ) + w 0) / 1000) • v) = ((u 0 - w 0) / 1000) • v := by module
    have hnorm_u : |u 0 - w 0| = ‖u - w‖ := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, PiLp.sub_apply, Real.norm_eq_abs,
        Real.sqrt_sq (abs_nonneg _)]
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000),
      hnorm_u]
    calc (‖u - w‖ / 1000) * ‖v‖ ≤ (‖u - w‖ / 1000) * 1 := by gcongr
      _ = (1 / 1000 : ℝ) * ‖u - w‖ := by ring
  · rintro _ ⟨t, ht, rfl⟩
    let k : Fin N := ⟨min ⌊1000 * t⌋₊ (N - 1),
      lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hN Nat.one_pos)⟩
    let u : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ 1000 * t - ((k : ℕ) : ℝ)
    have hk_le : ((k : ℕ) : ℝ) ≤ 1000 * t := le_trans
      (by exact_mod_cast min_le_left ⌊1000 * t⌋₊ (N - 1)) (Nat.floor_le (by linarith [ht.1]))
    have hk_ge : 1000 * t ≤ ((k : ℕ) : ℝ) + 1 := by
      rcases le_total ⌊1000 * t⌋₊ (N - 1) with h | h
      · rw [show (k : ℕ) = ⌊1000 * t⌋₊ from min_eq_left h]; exact (Nat.lt_floor_add_one _).le
      · rw [show (k : ℕ) = N - 1 from min_eq_right h, Nat.cast_sub hN, Nat.cast_one, sub_add_cancel]
        linarith [ht.2]
    refine Set.mem_iUnion.mpr ⟨k, u, mem_unitCube_iff.mpr fun _ ↦
      ⟨by simp [u]; linarith, by simp [u]; linarith⟩, ?_⟩
    change p + ((((k : ℕ) : ℝ) + (1000 * t - ((k : ℕ) : ℝ))) / 1000) • v = p + t • v
    congr 1; ring_nf

/-- **Sharpness counterexample**: omitting the radius-`L` ball assumption `S ⊆ closedBall P L`
makes Widmer's lattice-point counting bound without the `+ 1` indicator term false even for
bounded `S` with `S ∩ Λ = ∅`. -/
theorem exists_counterexample_without_radius_L :
    ∃ (S : Set (EuclideanSpace ℝ (Fin 2))) (M : ℕ) (L : ℝ),
      Bornology.IsBounded S ∧ IsLipschitzClass 2 M L (frontier S) ∧
      S ∩ (stdEuclideanLattice 2 : Set (EuclideanSpace ℝ (Fin 2))) = ∅ ∧
      (2 : ℝ) ^ ((3 * (2 : ℝ) ^ 2) / 2) * (M : ℝ) *
          (L / shortestVectorNorm (by omega) (stdEuclideanLattice 2)) ^ (2 - 1) <
        |((S ∩ (stdEuclideanLattice 2 : Set (EuclideanSpace ℝ (Fin 2)))).ncard : ℝ) -
            volume.real S / ZLattice.covolume (stdEuclideanLattice 2) volume| := by
  let Q : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 < x 0 ∧ x 0 < 300 ∧ 0 < x 1 ∧ x 1 < 300}
  let S : Set (EuclideanSpace ℝ (Fin 2)) := Q \ (stdEuclideanLattice 2 : Set _)
  have hQ_open : IsOpen Q :=
    (show Q = ((fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) ⁻¹' Set.Ioo 0 300) ∩
        ((fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) ⁻¹' Set.Ioo 0 300) by
      ext x; simp [Q, and_assoc]) ▸
      (isOpen_Ioo.preimage (EuclideanSpace.proj 0).continuous).inter
        (isOpen_Ioo.preimage (EuclideanSpace.proj 1).continuous)
  have hΛ_closed : IsClosed (stdEuclideanLattice 2 : Set (EuclideanSpace ℝ (Fin 2))) := by
    have : DiscreteTopology (stdEuclideanLattice 2).toAddSubgroup :=
      inferInstanceAs (DiscreteTopology (stdEuclideanLattice 2))
    change IsClosed ((stdEuclideanLattice 2).toAddSubgroup : Set (EuclideanSpace ℝ (Fin 2)))
    exact AddSubgroup.isClosed_of_discreteTopology
  have hS_bdd : Bornology.IsBounded S := by
    refine Metric.isBounded_iff.mpr ⟨600, fun x hx y hy ↦ ?_⟩
    have hxQ := hx.1; have hyQ := hy.1
    have hcsq (a b : ℝ) (ha : 0 < a ∧ a < 300) (hb : 0 < b ∧ b < 300) : |a - b| ^ 2 ≤ 300 ^ 2 := by
      have : |a - b| ≤ 300 := abs_le.mpr ⟨by linarith, by linarith⟩; nlinarith [abs_nonneg (a - b)]
    rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have hsq : ‖(x - y) 0‖ ^ 2 + ‖(x - y) 1‖ ^ 2 ≤ 600 ^ 2 := by
      simp only [PiLp.sub_apply, Real.norm_eq_abs]
      linarith [hcsq (x 0) (y 0) ⟨hxQ.1, hxQ.2.1⟩ ⟨hyQ.1, hyQ.2.1⟩,
        hcsq (x 1) (y 1) ⟨hxQ.2.2.1, hxQ.2.2.2⟩ ⟨hyQ.2.2.1, hyQ.2.2.2⟩]
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by norm_num))
  let Qcl : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 ≤ x 0 ∧ x 0 ≤ 300 ∧ 0 ≤ x 1 ∧ x 1 ≤ 300}
  have hQcl_closed : IsClosed Qcl :=
    (show Qcl = ((fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) ⁻¹' Set.Icc 0 300) ∩
        ((fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) ⁻¹' Set.Icc 0 300) by
      ext x; simp [Qcl, and_assoc]) ▸
      (isClosed_Icc.preimage (EuclideanSpace.proj 0).continuous).inter
        (isClosed_Icc.preimage (EuclideanSpace.proj 1).continuous)
  have hS_cl : closure S ⊆ Qcl := (closure_mono Set.sdiff_subset).trans
    (hQcl_closed.closure_subset_iff.mpr fun x hx ↦ ⟨hx.1.le, hx.2.1.le, hx.2.2.1.le, hx.2.2.2.le⟩)
  have hfr_sub : frontier S ⊆ (Qcl \ Q) ∪ (Q ∩ (stdEuclideanLattice 2 : Set _)) := by
    intro x hx; have hx_nint : x ∉ interior S := hx.2
    rw [(hQ_open.sdiff hΛ_closed).interior_eq] at hx_nint
    by_cases hxQ : x ∈ Q
    · exact Or.inr ⟨hxQ, by_contra fun hnΛ ↦ hx_nint ⟨hxQ, hnΛ⟩⟩
    · exact Or.inl ⟨hS_cl hx.1, hxQ⟩
  let e₀ := EuclideanSpace.basisFun (Fin 2) ℝ 0; let e₁ := EuclideanSpace.basisFun (Fin 2) ℝ 1
  have he₀ : ‖e₀‖ ≤ 1 := ((EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 0).le
  have he₁ : ‖e₁‖ ≤ 1 := ((EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 1).le
  let seg (p v : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | ∃ t ∈ Set.Icc (0 : ℝ) ((300000 : ℕ) / 1000), x = p + t • v}
  have hbdry_cov : Qcl \ Q ⊆ (seg 0 e₀ ∪ seg (300 • e₁) e₀) ∪ (seg 0 e₁ ∪ seg (300 • e₀) e₁) := by
    intro x ⟨hxcl, hxnQ⟩; have h300 : ((300000 : ℕ) : ℝ) / 1000 = 300 := by norm_num
    have hcases : x 0 = 0 ∨ x 0 = 300 ∨ x 1 = 0 ∨ x 1 = 300 := by
      by_contra! h; exact hxnQ ⟨lt_of_le_of_ne hxcl.1 (Ne.symm h.1),
        lt_of_le_of_ne hxcl.2.1 h.2.1, lt_of_le_of_ne hxcl.2.2.1 (Ne.symm h.2.2.1),
        lt_of_le_of_ne hxcl.2.2.2 h.2.2.2⟩
    rcases hcases with hx0 | hx0 | hx1 | hx1
    · exact Or.inr <| Or.inl ⟨x 1, ⟨hxcl.2.2.1, h300 ▸ hxcl.2.2.2⟩, by
        ext i; fin_cases i <;> simp [e₁, hx0]⟩
    · exact Or.inr <| Or.inr ⟨x 1, ⟨hxcl.2.2.1, h300 ▸ hxcl.2.2.2⟩, by
        ext i; fin_cases i <;> simp [e₀, e₁, hx0]⟩
    · exact Or.inl <| Or.inl ⟨x 0, ⟨hxcl.1, h300 ▸ hxcl.2.1⟩, by
        ext i; fin_cases i <;> simp [e₀, hx1]⟩
    · exact Or.inl <| Or.inr ⟨x 0, ⟨hxcl.1, h300 ▸ hxcl.2.1⟩, by
        ext i; fin_cases i <;> simp [e₀, e₁, hx1]⟩
  have hbdry_lip : IsLipschitzClass 2 1200000 (1 / 1000) (Qcl \ Q) := by
    have hu := ((isLipschitzClass_segment 0 e₀ he₀ 300000 (by norm_num)).union
        (isLipschitzClass_segment (300 • e₁) e₀ he₀ 300000 (by norm_num))).union
      ((isLipschitzClass_segment 0 e₁ he₁ 300000 (by norm_num)).union
        (isLipschitzClass_segment (300 • e₀) e₁ he₁ 300000 (by norm_num)))
    simp only [max_self] at hu
    exact (show 300000 + 300000 + (300000 + 300000) = 1200000 from rfl) ▸ hu.mono_subset hbdry_cov
  have hpts_lip :
      IsLipschitzClass 2 (299 * 299) (1 / 1000) (Q ∩ (stdEuclideanLattice 2 : Set _)) := by
    let chart : Fin (299 * 299) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) :=
      fun k _ ↦ (((finProdFinEquiv.symm k).1 : ℕ) + 1 : ℝ) • e₀ +
        (((finProdFinEquiv.symm k).2 : ℕ) + 1 : ℝ) • e₁
    refine ⟨by norm_num, by norm_num, chart, fun _ _ _ _ _ ↦ by simp [chart],
      fun x ⟨hxQ, hxΛ⟩ ↦ ?_⟩
    obtain ⟨m₀, hm₀⟩ := (mem_stdEuclideanLattice_iff.mp hxΛ) 0
    obtain ⟨m₁, hm₁⟩ := (mem_stdEuclideanLattice_iff.mp hxΛ) 1
    have h0b : 0 < m₀ ∧ m₀ < 300 := ⟨by exact_mod_cast (hm₀ ▸ hxQ.1 : (0 : ℝ) < m₀),
      by exact_mod_cast (hm₀ ▸ hxQ.2.1 : (m₀ : ℝ) < 300)⟩
    have h1b : 0 < m₁ ∧ m₁ < 300 := ⟨by exact_mod_cast (hm₁ ▸ hxQ.2.2.1 : (0 : ℝ) < m₁),
      by exact_mod_cast (hm₁ ▸ hxQ.2.2.2 : (m₁ : ℝ) < 300)⟩
    let i₀ : Fin 299 := ⟨(m₀ - 1).toNat, by omega⟩; let i₁ : Fin 299 := ⟨(m₁ - 1).toNat, by omega⟩
    refine Set.mem_iUnion.mpr ⟨finProdFinEquiv (i₀, i₁), 0, mem_unitCube_iff.mpr (by simp), ?_⟩
    have h0 : ((i₀ : ℕ) : ℝ) + 1 = (m₀ : ℝ) := by
      exact_mod_cast (by omega : ((m₀ - 1).toNat : ℤ) + 1 = m₀)
    have h1 : ((i₁ : ℕ) : ℝ) + 1 = (m₁ : ℝ) := by
      exact_mod_cast (by omega : ((m₁ - 1).toNat : ℤ) + 1 = m₁)
    ext j; fin_cases j <;> simp [chart, e₀, e₁, hm₀, hm₁, h0, h1]
  have hfr_lip : IsLipschitzClass 2 1289401 (1 / 1000) (frontier S) :=
    (show 1200000 + 299 * 299 = 1289401 from rfl) ▸
      ((max_self (1 / 1000 : ℝ)) ▸ (hbdry_lip.union hpts_lip)).mono_subset hfr_sub
  have hvolS : volume.real S = 90000 := by
    let box : Set (Fin 2 → ℝ) := Set.pi Set.univ fun _ : Fin 2 ↦ Set.Ioo (0 : ℝ) 300
    have hpres := (PiLp.volume_preserving_toLp (Fin 2)).measure_preimage
      hQ_open.measurableSet.nullMeasurableSet
    rw [show WithLp.toLp 2 ⁻¹' Q = box by ext x; simp [Q, box, Fin.forall_fin_two, and_assoc]]
      at hpres
    have hvolQ : volume Q = ENNReal.ofReal 90000 := by
      rw [← hpres, MeasureTheory.volume_pi, Measure.pi_pi]
      simp only [Real.volume_Ioo, sub_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← ENNReal.ofReal_pow (by norm_num)]; norm_num
    rw [measureReal_def, measure_sdiff_null (Set.Countable.measure_zero (Set.countable_coe_iff.mpr
      (inferInstance : Countable (stdEuclideanLattice 2))) volume), hvolQ,
      ENNReal.toReal_ofReal (by norm_num)]
  refine ⟨S, 1289401, 1 / 1000, hS_bdd, hfr_lip, Set.sdiff_inter_self, ?_⟩
  rw [Set.sdiff_inter_self, Set.ncard_empty, Nat.cast_zero, zero_sub, abs_neg, hvolS,
    covolume_stdEuclideanLattice, shortestVectorNorm_stdEuclideanLattice (by omega),
    div_one, div_one, abs_of_nonneg (by norm_num)]
  norm_num

end ZLattice
