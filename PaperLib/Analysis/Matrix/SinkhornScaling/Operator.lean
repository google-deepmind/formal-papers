module

public import PaperLib.LinearAlgebra.Matrix.Substochastic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import TauCeti.Data.Matrix.Sinkhorn.Log

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Sinkhorn Doubly Stochastic Scaling Operator

Given a real square log-kernel `Y : Matrix ι ι ℝ` on a finite index type `ι`, the Sinkhorn
operator `Matrix.sinkhorn Y` assigns the unique doubly stochastic matrix of the form
`S i j = Real.exp (Y i j + α i + β j)`, i.e., the entropic projection (Bregman projection
under relative entropy) of `Y.map Real.exp` onto the Birkhoff polytope `doublyStochastic ℝ ι`.

## Main declarations

* `Matrix.sinkhorn`: the Sinkhorn doubly stochastic scaling operator `Y ↦ Y.sinkhorn`.
* `Matrix.sinkhorn_mem_doublyStochastic`, `Matrix.exists_add_eq_log_sinkhorn`,
  `Matrix.sinkhorn_pos`, `Matrix.sinkhorn_nonneg`, `Matrix.sinkhorn_le_one`,
  `Matrix.sum_row_sinkhorn`, `Matrix.sum_col_sinkhorn`, `Matrix.sinkhorn_mulVec_one`,
  `Matrix.one_vecMul_sinkhorn`, `Matrix.eq_sinkhorn_iff`, `Matrix.isDiagonalScaling_sinkhorn`:
  core structural properties, uniqueness characterization, and diagonal scaling interface.
* `Matrix.sinkhorn_zero`, `Matrix.sinkhorn_add_row_col`, `Matrix.sinkhorn_add_row`,
  `Matrix.sinkhorn_add_col`, `Matrix.sinkhorn_add_const`, `Matrix.sinkhorn_transpose`:
  value at zero (`completeConsensus ι`), additive row/column potential invariance, and
  transpose equivariance.
* `Matrix.tendsto_sinkhornPlan_iterate_sinkhorn`,
  `Matrix.tendsto_exp_logSinkhornPlan_iterate_sinkhorn`: global convergence of both the
  multiplicative Sinkhorn iteration and the stabilized log-domain Sinkhorn iteration to
  `Y.sinkhorn`.
* `Matrix.contDiff_sinkhorn`, `Matrix.sinkhornFDerivZeroCLM`, `Matrix.sinkhornFDerivZeroCLM_apply`,
  `Matrix.hasFDerivAt_sinkhorn_zero`: real-analyticity (`ContDiff ℝ ⊤`) of `Matrix.sinkhorn`
  via the gauge-fixed implicit function theorem, and its Fréchet derivative at `0`.

## References

* Michela Lapenna, Rita Fioresi, Bahman Gharesifard, *Sinkhorn doubly stochastic attention rank
  decay analysis*, arXiv:2604.07925 (2026) (source licensed under CC BY 4.0).
-/

namespace Matrix

@[expose] public section

open Filter Real Topology
open scoped BigOperators Matrix.Norms.L2Operator ContDiff

section CoreAPI

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma existsUnique_sinkhorn (Y : Matrix ι ι ℝ) :
    ∃! S : Matrix ι ι ℝ, S ∈ doublyStochastic ℝ ι ∧
      ∃ α β : ι → ℝ, ∀ i j, S i j = Real.exp (Y i j + α i + β j) := by
  obtain ⟨u, v, hu, hv, hrow, hcol⟩ :=
    Matrix.exists_sinkhorn_scaling (K := Y.map Real.exp) (fun _ _ ↦ Real.exp_pos _)
      (a := fun _ ↦ 1) (b := fun _ ↦ 1) (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one) rfl
  let α : ι → ℝ := fun i ↦ Real.log (u i)
  let β : ι → ℝ := fun j ↦ Real.log (v j)
  let S : Matrix ι ι ℝ := Matrix.of fun i j ↦ Real.exp (Y i j + α i + β j)
  have hS_scal : IsDiagonalScaling S (Y.map Real.exp) u v :=
    (isDiagonalScaling_def _ _ _ _).2 fun i j ↦ by
      simp only [S, α, β, of_apply, map_apply, Real.exp_add, Real.exp_log (hu i),
        Real.exp_log (hv j)]
      ring
  have hS_eq := (isDiagonalScaling_def _ _ _ _).1 hS_scal
  have hS_ds : S ∈ doublyStochastic ℝ ι :=
    mem_doublyStochastic_iff_sum.mpr
      ⟨fun _ _ ↦ (Real.exp_pos _).le,
        fun i ↦ by rw [← hrow i]; exact Finset.sum_congr rfl fun j _ ↦ hS_eq i j,
        fun j ↦ by rw [← hcol j]; exact Finset.sum_congr rfl fun i _ ↦ hS_eq i j⟩
  refine ⟨S, ⟨hS_ds, α, β, fun _ _ ↦ rfl⟩, ?_⟩
  rintro S' ⟨hS'_ds, α', β', hS'⟩
  have hS'_scal : IsDiagonalScaling S' (Y.map Real.exp)
      (fun i ↦ Real.exp (α' i)) (fun j ↦ Real.exp (β' j)) :=
    (isDiagonalScaling_def _ _ _ _).2 fun i j ↦ by
      rw [hS' i j, map_apply, Real.exp_add, Real.exp_add]; ring
  exact hS'_scal.eq_of_hasMarginals hS_scal (fun _ _ ↦ Real.exp_pos _)
    (fun _ ↦ Real.exp_pos _) (fun _ ↦ Real.exp_pos _) hu hv
    ((hasMarginals_def _ _ _).2
      ⟨sum_row_of_mem_doublyStochastic hS'_ds, sum_col_of_mem_doublyStochastic hS'_ds⟩)
    ((hasMarginals_def _ _ _).2
      ⟨sum_row_of_mem_doublyStochastic hS_ds, sum_col_of_mem_doublyStochastic hS_ds⟩)

/-- The Sinkhorn doubly stochastic scaling operator: for `Y : Matrix ι ι ℝ`, `Y.sinkhorn` is the
unique doubly stochastic matrix whose entries have the form `Real.exp (Y i j + α i + β j)`. -/
@[no_expose] noncomputable def sinkhorn (Y : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Classical.choose (existsUnique_sinkhorn Y).exists

/-- `Y.sinkhorn` is doubly stochastic. -/
theorem sinkhorn_mem_doublyStochastic (Y : Matrix ι ι ℝ) :
    Y.sinkhorn ∈ doublyStochastic ℝ ι :=
  (Classical.choose_spec (existsUnique_sinkhorn Y).exists).1

/-- Log-affine representation of `Y.sinkhorn`: there exist row and column potentials `α, β` such
that `Y.sinkhorn i j = Real.exp (Y i j + α i + β j)` for all `i, j`. -/
theorem exists_add_eq_log_sinkhorn (Y : Matrix ι ι ℝ) :
    ∃ α β : ι → ℝ, ∀ i j, Y.sinkhorn i j = Real.exp (Y i j + α i + β j) :=
  (Classical.choose_spec (existsUnique_sinkhorn Y).exists).2

/-- Every entry of `Y.sinkhorn` is strictly positive. -/
theorem sinkhorn_pos (Y : Matrix ι ι ℝ) (i j : ι) : 0 < Y.sinkhorn i j := by
  obtain ⟨α, β, h⟩ := exists_add_eq_log_sinkhorn Y
  rw [h i j]
  exact Real.exp_pos _

/-- Every entry of `Y.sinkhorn` is nonnegative. -/
theorem sinkhorn_nonneg (Y : Matrix ι ι ℝ) (i j : ι) : 0 ≤ Y.sinkhorn i j :=
  (sinkhorn_pos Y i j).le

/-- Every entry of `Y.sinkhorn` is at most `1`. -/
theorem sinkhorn_le_one (Y : Matrix ι ι ℝ) (i j : ι) : Y.sinkhorn i j ≤ 1 :=
  le_one_of_mem_doublyStochastic (sinkhorn_mem_doublyStochastic Y)

/-- Every row sum of `Y.sinkhorn` equals `1`. -/
@[simp] theorem sum_row_sinkhorn (Y : Matrix ι ι ℝ) (i : ι) : ∑ j, Y.sinkhorn i j = 1 :=
  sum_row_of_mem_doublyStochastic (sinkhorn_mem_doublyStochastic Y) i

/-- Every column sum of `Y.sinkhorn` equals `1`. -/
@[simp] theorem sum_col_sinkhorn (Y : Matrix ι ι ℝ) (j : ι) : ∑ i, Y.sinkhorn i j = 1 :=
  sum_col_of_mem_doublyStochastic (sinkhorn_mem_doublyStochastic Y) j

/-- Right multiplication of `Y.sinkhorn` by the all-ones vector equals `1`. -/
@[simp] theorem sinkhorn_mulVec_one (Y : Matrix ι ι ℝ) : Y.sinkhorn *ᵥ 1 = 1 :=
  mulVec_one_of_mem_doublyStochastic (sinkhorn_mem_doublyStochastic Y)

/-- Left multiplication of `Y.sinkhorn` by the all-ones vector equals `1`. -/
@[simp] theorem one_vecMul_sinkhorn (Y : Matrix ι ι ℝ) : 1 ᵥ* Y.sinkhorn = 1 :=
  one_vecMul_of_mem_doublyStochastic (sinkhorn_mem_doublyStochastic Y)

/-- Characterization of `Y.sinkhorn`: a matrix `S` equals `Y.sinkhorn` if and only if `S` is
doubly stochastic and `S i j = Real.exp (Y i j + α i + β j)` for some potentials `α, β`. -/
theorem eq_sinkhorn_iff {Y S : Matrix ι ι ℝ} :
    S = Y.sinkhorn ↔ S ∈ doublyStochastic ℝ ι ∧
      ∃ α β : ι → ℝ, ∀ i j, S i j = Real.exp (Y i j + α i + β j) :=
  ⟨fun h ↦ h ▸ Classical.choose_spec (existsUnique_sinkhorn Y).exists,
    fun h ↦ (existsUnique_sinkhorn Y).unique h
      (Classical.choose_spec (existsUnique_sinkhorn Y).exists)⟩

/-- `Y.sinkhorn` is a positive diagonal scaling of `Y.map Real.exp`. -/
theorem isDiagonalScaling_sinkhorn (Y : Matrix ι ι ℝ) :
    ∃ u v : ι → ℝ, (∀ i, 0 < u i) ∧ (∀ j, 0 < v j) ∧
      IsDiagonalScaling Y.sinkhorn (Y.map Real.exp) u v := by
  obtain ⟨α, β, h⟩ := exists_add_eq_log_sinkhorn Y
  refine ⟨fun i ↦ Real.exp (α i), fun j ↦ Real.exp (β j),
    fun _ ↦ Real.exp_pos _, fun _ ↦ Real.exp_pos _,
    (isDiagonalScaling_def _ _ _ _).2 fun i j ↦ ?_⟩
  rw [h i j, map_apply, Real.exp_add, Real.exp_add]
  ring

end CoreAPI

section InvarianceAndConvergence

/-- At `0`, the Sinkhorn operator evaluates to the complete consensus matrix
`completeConsensus ι` with entries `(Fintype.card ι : ℝ)⁻¹`. -/
theorem sinkhorn_zero (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (0 : Matrix ι ι ℝ).sinkhorn = completeConsensus ι := by
  refine (eq_sinkhorn_iff.mpr ⟨?_, ?_⟩).symm
  · exact mem_doublyStochastic.mpr
      ⟨fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _),
        completeConsensus_mulVec_one, one_vecMul_completeConsensus⟩
  · cases isEmpty_or_nonempty ι with
    | inl _ => exact ⟨0, 0, fun i ↦ isEmptyElim i⟩
    | inr _ =>
      refine ⟨fun _ ↦ -Real.log (Fintype.card ι : ℝ), fun _ ↦ 0, fun i j ↦ ?_⟩
      rw [completeConsensus_apply, Matrix.zero_apply, zero_add, add_zero, Real.exp_neg,
        Real.exp_log (Nat.cast_pos.mpr Fintype.card_pos)]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Adding a rank-one row-plus-column potential `r i + c j` leaves `Y.sinkhorn` invariant. -/
@[simp] theorem sinkhorn_add_row_col (Y : Matrix ι ι ℝ) (r c : ι → ℝ) :
    (Y + Matrix.of fun i j ↦ r i + c j).sinkhorn = Y.sinkhorn := by
  refine (eq_sinkhorn_iff.mpr ⟨sinkhorn_mem_doublyStochastic Y, ?_⟩).symm
  obtain ⟨α, β, h⟩ := exists_add_eq_log_sinkhorn Y
  refine ⟨fun i ↦ α i - r i, fun j ↦ β j - c j, fun i j ↦ ?_⟩
  rw [h i j]
  congr 1
  simp only [Matrix.add_apply, Matrix.of_apply]
  ring

/-- Adding a row potential `r i` leaves `Y.sinkhorn` invariant. -/
theorem sinkhorn_add_row (Y : Matrix ι ι ℝ) (r : ι → ℝ) :
    (Y + Matrix.of fun i _ ↦ r i).sinkhorn = Y.sinkhorn := by
  simpa using sinkhorn_add_row_col Y r 0

/-- Adding a column potential `c j` leaves `Y.sinkhorn` invariant. -/
theorem sinkhorn_add_col (Y : Matrix ι ι ℝ) (c : ι → ℝ) :
    (Y + Matrix.of fun _ j ↦ c j).sinkhorn = Y.sinkhorn := by
  simpa using sinkhorn_add_row_col Y 0 c

/-- Adding a constant matrix leaves `Y.sinkhorn` invariant. -/
theorem sinkhorn_add_const (Y : Matrix ι ι ℝ) (c : ℝ) :
    (Y + Matrix.of fun _ _ ↦ c).sinkhorn = Y.sinkhorn :=
  sinkhorn_add_row Y (fun _ ↦ c)

/-- The Sinkhorn operator commutes with matrix transposition. -/
@[simp] theorem sinkhorn_transpose (Y : Matrix ι ι ℝ) : Yᵀ.sinkhorn = Y.sinkhornᵀ := by
  refine (eq_sinkhorn_iff.mpr
    ⟨transpose_mem_doublyStochastic_iff.mpr (sinkhorn_mem_doublyStochastic Y), ?_⟩).symm
  obtain ⟨α, β, h⟩ := exists_add_eq_log_sinkhorn Y
  refine ⟨β, α, fun i j ↦ ?_⟩
  rw [transpose_apply, h j i, transpose_apply]
  ring_nf

/-- Multiplicative Sinkhorn–Knopp plans on `Y.map Real.exp` converge to `Y.sinkhorn` from any
strictly positive initial scaling vector `u₀`. -/
theorem tendsto_sinkhornPlan_iterate_sinkhorn (Y : Matrix ι ι ℝ)
    {u₀ : ι → ℝ} (hu₀ : ∀ i, 0 < u₀ i) :
    Tendsto (fun k ↦ (Y.map Real.exp).sinkhornPlan (fun _ ↦ 1) (fun _ ↦ 1)
      (((Y.map Real.exp).sinkhornStep (fun _ ↦ 1) (fun _ ↦ 1))^[k] u₀))
      atTop (𝓝 Y.sinkhorn) := by
  obtain ⟨_, v, _, hv, hP⟩ := isDiagonalScaling_sinkhorn Y
  exact tendsto_sinkhornPlan_iterate (fun _ _ ↦ Real.exp_pos _) (fun _ ↦ zero_lt_one) hP
    ((hasMarginals_def _ _ _).2 ⟨sum_row_sinkhorn Y, sum_col_sinkhorn Y⟩) hv hu₀

/-- Exponentiated max-shift log-domain Sinkhorn plans on `Y` converge to `Y.sinkhorn` from any
initial log-potential vector `u₀`. -/
theorem tendsto_exp_logSinkhornPlan_iterate_sinkhorn [Nonempty ι] (Y : Matrix ι ι ℝ)
    (u₀ : ι → ℝ) :
    Tendsto (fun k ↦ (Y.logSinkhornPlan (fun _ ↦ 1) (fun _ ↦ 1)
      ((Y.logSinkhornStep (fun _ ↦ 1) (fun _ ↦ 1))^[k] u₀)).map Real.exp)
      atTop (𝓝 Y.sinkhorn) := by
  obtain ⟨_, v, _, hv, hP⟩ := isDiagonalScaling_sinkhorn Y
  exact tendsto_exp_logSinkhornPlan_iterate Y (fun _ ↦ zero_lt_one) hP
    ((hasMarginals_def _ _ _).2 ⟨sum_row_sinkhorn Y, sum_col_sinkhorn Y⟩) hv u₀

end InvarianceAndConvergence

section SmoothnessAndDerivative

private noncomputable def gaugeSinkhornMap {ι : Type*} [Fintype ι] [DecidableEq ι] (i₀ : ι)
    (p : Matrix ι ι ℝ × ((ι → ℝ) × (ι → ℝ))) : (ι → ℝ) × (ι → ℝ) :=
  (fun i ↦ if i = i₀ then p.2.1 i₀
      else (∑ j, Real.exp (p.1 i j + p.2.1 i + p.2.2 j)) - 1,
    fun j ↦ (∑ i, Real.exp (p.1 i j + p.2.1 i + p.2.2 j)) - 1)

private noncomputable def expPotentialMatrix {ι : Type*}
    (p : Matrix ι ι ℝ × ((ι → ℝ) × (ι → ℝ))) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ Real.exp (p.1 i j + p.2.1 i + p.2.2 j)

private lemma expPotentialMatrix_eq_sum_single {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (expPotentialMatrix : Matrix ι ι ℝ × ((ι → ℝ) × (ι → ℝ)) → Matrix ι ι ℝ) =
      fun p ↦ ∑ i, ∑ j, Real.exp (p.1 i j + p.2.1 i + p.2.2 j) •
        Matrix.single i j (1 : ℝ) := by
  ext p a b
  simp only [expPotentialMatrix, of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.single_apply]
  rw [Finset.sum_eq_single a
    (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ by
      simp [ite_eq_right fun h : i = a ∧ j = b ↦ hi h.1])
    (fun ha ↦ absurd (Finset.mem_univ a) ha),
    Finset.sum_eq_single b
    (fun j _ hj ↦ by simp [ite_eq_right hj])
    (fun hb ↦ absurd (Finset.mem_univ b) hb)]
  simp

private lemma eq_sinkhorn_of_gaugeSinkhornMap_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i₀ : ι) {Y : Matrix ι ι ℝ} {α β : ι → ℝ}
    (hΨ : gaugeSinkhornMap i₀ (Y, (α, β)) = 0) :
    expPotentialMatrix (Y, (α, β)) = Y.sinkhorn := by
  have h1 : ∀ i, (if i = i₀ then α i₀
      else (∑ j, Real.exp (Y i j + α i + β j)) - 1) = 0 :=
    fun i ↦ congrFun (congrArg Prod.fst hΨ) i
  have h2 : ∀ j, (∑ i, Real.exp (Y i j + α i + β j)) - 1 = 0 :=
    fun j ↦ congrFun (congrArg Prod.snd hΨ) j
  have hcol : ∀ j, ∑ i, expPotentialMatrix (Y, (α, β)) i j = 1 :=
    fun j ↦ sub_eq_zero.mp (h2 j)
  have hrow_ne : ∀ i, i ≠ i₀ → ∑ j, expPotentialMatrix (Y, (α, β)) i j = 1 := by
    intro i hi
    have h1i := h1 i
    rw [ite_eq_right hi, sub_eq_zero] at h1i
    exact h1i
  have htotal : ∑ i, ∑ j, expPotentialMatrix (Y, (α, β)) i j = (Fintype.card ι : ℝ) := by
    rw [Finset.sum_comm (f := fun i j ↦ expPotentialMatrix (Y, (α, β)) i j)]
    simp [hcol]
  have hrow_i₀ : ∑ j, expPotentialMatrix (Y, (α, β)) i₀ j = 1 := by
    have hsplit : ∑ i, ∑ j, expPotentialMatrix (Y, (α, β)) i j =
        (∑ j, expPotentialMatrix (Y, (α, β)) i₀ j) +
          ∑ i ∈ Finset.univ.erase i₀, ∑ j, expPotentialMatrix (Y, (α, β)) i j :=
      (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)).symm
    have herase : ∑ i ∈ Finset.univ.erase i₀, ∑ j, expPotentialMatrix (Y, (α, β)) i j =
        (Fintype.card ι : ℝ) - 1 := by
      have hcongr : ∑ i ∈ Finset.univ.erase i₀, ∑ j, expPotentialMatrix (Y, (α, β)) i j =
          ∑ _i ∈ Finset.univ.erase i₀, (1 : ℝ) :=
        Finset.sum_congr rfl fun i hi ↦ hrow_ne i (Finset.ne_of_mem_erase hi)
      have hcard : 1 ≤ Fintype.card ι := Finset.card_pos.mpr ⟨i₀, Finset.mem_univ i₀⟩
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
        Finset.card_univ, nsmul_eq_mul, mul_one, Nat.cast_sub hcard, Nat.cast_one]
    linarith
  have hrow : ∀ i, ∑ j, expPotentialMatrix (Y, (α, β)) i j = 1 := fun i ↦ by
    by_cases hi : i = i₀
    · exact hi ▸ hrow_i₀
    · exact hrow_ne i hi
  refine eq_sinkhorn_iff.mpr ⟨mem_doublyStochastic_iff_sum.mpr
    ⟨fun _ _ ↦ (Real.exp_pos _).le, hrow, hcol⟩, α, β, fun _ _ ↦ rfl⟩

private lemma exists_gaugeSinkhornMap_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i₀ : ι) (Y : Matrix ι ι ℝ) :
    ∃ α β : ι → ℝ, gaugeSinkhornMap i₀ (Y, (α, β)) = 0 := by
  obtain ⟨α, β, h⟩ := exists_add_eq_log_sinkhorn Y
  refine ⟨fun i ↦ α i - α i₀, fun j ↦ β j + α i₀, ?_⟩
  rw [Prod.ext_iff]
  refine ⟨funext fun i ↦ ?_, funext fun j ↦ ?_⟩
  · by_cases hi : i = i₀
    · subst hi; simp [gaugeSinkhornMap]
    · simp only [gaugeSinkhornMap, ite_eq_right hi, Prod.fst_zero, Pi.zero_apply, sub_eq_zero]
      rw [← sum_row_sinkhorn Y i]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [h i j]
      ring_nf
  · simp only [gaugeSinkhornMap, Prod.snd_zero, Pi.zero_apply, sub_eq_zero]
    rw [← sum_col_sinkhorn Y j]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [h i j]
    ring_nf

private noncomputable def coordPotentialCLM {ι : Type*} [Fintype ι]
    (i j : ι) : Matrix ι ι ℝ × ((ι → ℝ) × (ι → ℝ)) →L[ℝ] ℝ :=
  let L : Matrix ι ι ℝ × ((ι → ℝ) × (ι → ℝ)) →ₗ[ℝ] ℝ :=
    { toFun := fun p ↦ p.1 i j + p.2.1 i + p.2.2 j
      map_add' := fun p q ↦ by simp; ring
      map_smul' := fun c p ↦ by simp; ring }
  L.toContinuousLinearMap

private lemma contDiff_exp_coordPotential {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    ContDiff ℝ ⊤ (fun p : Matrix ι ι ℝ × ((ι → ℝ) × (ι → ℝ)) ↦
      Real.exp (p.1 i j + p.2.1 i + p.2.2 j)) :=
  (coordPotentialCLM i j).contDiff.exp

private lemma contDiff_gaugeSinkhornMap {ι : Type*} [Fintype ι] [DecidableEq ι] (i₀ : ι) :
    ContDiff ℝ ⊤ (gaugeSinkhornMap i₀ :
      Matrix ι ι ℝ × ((ι → ℝ) × (ι → ℝ)) → (ι → ℝ) × (ι → ℝ)) := by
  refine ContDiff.prodMk (contDiff_pi.mpr fun i ↦ ?_) (contDiff_pi.mpr fun j ↦ ?_)
  · by_cases hi : i = i₀
    · subst hi
      simp only [↓reduceIte]
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).contDiff.comp
        (contDiff_fst.comp contDiff_snd)
    · simp only [ite_eq_right hi]
      exact (ContDiff.sum fun j _ ↦ contDiff_exp_coordPotential i j).sub contDiff_const
  · exact (ContDiff.sum fun i _ ↦ contDiff_exp_coordPotential i j).sub contDiff_const

private lemma contDiff_expPotentialMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ContDiff ℝ ⊤ (expPotentialMatrix :
      Matrix ι ι ℝ × ((ι → ℝ) × (ι → ℝ)) → Matrix ι ι ℝ) := by
  rw [expPotentialMatrix_eq_sum_single]
  refine ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ ?_
  exact ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
    (Matrix.single i j (1 : ℝ))).contDiff).comp (contDiff_exp_coordPotential i j)

private noncomputable def gaugeSinkhornFDeriv {ι : Type*} [Fintype ι] [DecidableEq ι] (i₀ : ι)
    (p : Matrix ι ι ℝ × ((ι → ℝ) × (ι → ℝ))) :
    Matrix ι ι ℝ × ((ι → ℝ) × (ι → ℝ)) →L[ℝ] (ι → ℝ) × (ι → ℝ) :=
  let W : ι → ι → ℝ := fun i j ↦ Real.exp (p.1 i j + p.2.1 i + p.2.2 j)
  let L : Matrix ι ι ℝ × ((ι → ℝ) × (ι → ℝ)) →ₗ[ℝ] (ι → ℝ) × (ι → ℝ) :=
    { toFun := fun dp ↦
        (fun i ↦ if i = i₀ then dp.2.1 i₀
            else ∑ j, W i j * (dp.1 i j + dp.2.1 i + dp.2.2 j),
          fun j ↦ ∑ i, W i j * (dp.1 i j + dp.2.1 i + dp.2.2 j))
      map_add' := fun dp dq ↦ Prod.ext
        (funext fun i ↦ by
          by_cases hi : i = i₀
          · simp [hi]
          · simp only [ite_eq_right hi, Pi.add_apply, Prod.fst_add, Prod.snd_add,
              Matrix.add_apply, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ by ring)
        (funext fun j ↦ by
          simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, Matrix.add_apply,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ by ring)
      map_smul' := fun c dp ↦ Prod.ext
        (funext fun i ↦ by
          by_cases hi : i = i₀
          · simp [hi]
          · simp only [ite_eq_right hi, RingHom.id_apply, Pi.smul_apply, Prod.smul_fst,
              Prod.smul_snd, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring)
        (funext fun j ↦ by
          simp only [RingHom.id_apply, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd,
            Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring) }
  L.toContinuousLinearMap

private lemma hasFDerivAt_gaugeSinkhornMap {ι : Type*} [Fintype ι] [DecidableEq ι] (i₀ : ι)
    (p : Matrix ι ι ℝ × ((ι → ℝ) × (ι → ℝ))) :
    HasFDerivAt (gaugeSinkhornMap i₀) (gaugeSinkhornFDeriv i₀ p) p := by
  have hexp : ∀ i j, HasFDerivAt
      (fun q : Matrix ι ι ℝ × ((ι → ℝ) × (ι → ℝ)) ↦
        Real.exp (q.1 i j + q.2.1 i + q.2.2 j))
      (Real.exp (p.1 i j + p.2.1 i + p.2.2 j) • coordPotentialCLM i j) p :=
    fun i j ↦ (coordPotentialCLM i j).hasFDerivAt.exp
  have hf1_comp : ∀ i : ι, HasFDerivAt (fun q ↦ (gaugeSinkhornMap i₀ q).1 i)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).comp
        (ContinuousLinearMap.fst ℝ (ι → ℝ) (ι → ℝ) ∘L gaugeSinkhornFDeriv i₀ p)) p := by
    intro i
    by_cases hi : i = i₀
    · subst hi
      let pr₀ : Matrix ι ι ℝ × ((ι → ℝ) × (ι → ℝ)) →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).comp
          ((ContinuousLinearMap.fst ℝ (ι → ℝ) (ι → ℝ)).comp
            (ContinuousLinearMap.snd ℝ (Matrix ι ι ℝ) ((ι → ℝ) × (ι → ℝ))))
      refine (pr₀.hasFDerivAt.congr_of_eventuallyEq
        (Eventually.of_forall fun q ↦ by simp [pr₀, gaugeSinkhornMap])).congr_fderiv ?_
      exact ContinuousLinearMap.ext fun dp ↦ by simp [pr₀, gaugeSinkhornFDeriv]
    · have hsum := (HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hexp i j).sub_const 1
      refine (hsum.congr_of_eventuallyEq
        (Eventually.of_forall fun q ↦ by simp [gaugeSinkhornMap, ite_eq_right hi])).congr_fderiv ?_
      exact ContinuousLinearMap.ext fun dp ↦ by
        simp [gaugeSinkhornFDeriv, ite_eq_right hi, coordPotentialCLM, smul_eq_mul]
  have hf2_comp : ∀ j : ι, HasFDerivAt (fun q ↦ (gaugeSinkhornMap i₀ q).2 j)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j).comp
        (ContinuousLinearMap.snd ℝ (ι → ℝ) (ι → ℝ) ∘L gaugeSinkhornFDeriv i₀ p)) p := by
    intro j
    have hsum := (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hexp i j).sub_const 1
    refine hsum.congr_fderiv ?_
    exact ContinuousLinearMap.ext fun dp ↦ by
      simp [gaugeSinkhornFDeriv, coordPotentialCLM, smul_eq_mul]
  have hf1 : HasFDerivAt (fun q ↦ (gaugeSinkhornMap i₀ q).1)
      (ContinuousLinearMap.fst ℝ (ι → ℝ) (ι → ℝ) ∘L gaugeSinkhornFDeriv i₀ p) p :=
    (hasFDerivAt_pi.mpr hf1_comp).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl)
  have hf2 : HasFDerivAt (fun q ↦ (gaugeSinkhornMap i₀ q).2)
      (ContinuousLinearMap.snd ℝ (ι → ℝ) (ι → ℝ) ∘L gaugeSinkhornFDeriv i₀ p) p :=
    (hasFDerivAt_pi.mpr hf2_comp).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl)
  exact (hf1.prodMk hf2).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl)

private lemma injective_snd_gaugeSinkhornFDeriv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i₀ : ι) (p : Matrix ι ι ℝ × ((ι → ℝ) × (ι → ℝ))) :
    Function.Injective (gaugeSinkhornFDeriv i₀ p ∘L
      ContinuousLinearMap.inr ℝ (Matrix ι ι ℝ) ((ι → ℝ) × (ι → ℝ))) := by
  let W : ι → ι → ℝ := fun i j ↦ Real.exp (p.1 i j + p.2.1 i + p.2.2 j)
  rw [injective_iff_map_eq_zero]
  rintro ⟨u, v⟩ huv
  have h1 : ∀ i, (if i = i₀ then u i₀ else ∑ j, W i j * (u i + v j)) = 0 := fun i ↦ by
    simpa [gaugeSinkhornFDeriv, W] using congrFun (congrArg Prod.fst huv) i
  have h2 : ∀ j, ∑ i, W i j * (u i + v j) = 0 := fun j ↦ by
    simpa [gaugeSinkhornFDeriv, W] using congrFun (congrArg Prod.snd huv) j
  have hu0 : u i₀ = 0 := by simpa using h1 i₀
  have hu_sum : ∀ i, u i * ∑ j, W i j * (u i + v j) = 0 := fun i ↦ by
    by_cases hi : i = i₀
    · subst hi; rw [hu0, zero_mul]
    · have h1i := h1 i
      rw [ite_eq_right hi] at h1i
      rw [h1i, mul_zero]
  have hv_sum : ∀ j, v j * ∑ i, W i j * (u i + v j) = 0 := fun j ↦ by
    rw [h2 j, mul_zero]
  have hquad : ∑ i, ∑ j, W i j * (u i + v j) ^ 2 = 0 := by
    have hsplit : ∑ i, ∑ j, W i j * (u i + v j) ^ 2 =
        (∑ i, u i * ∑ j, W i j * (u i + v j)) +
          ∑ j, v j * ∑ i, W i j * (u i + v j) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm (f := fun j i ↦ v j * (W i j * (u i + v j))),
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hsplit]
    simp [hu_sum, hv_sum]
  have hpair : ∀ i j, u i + v j = 0 := fun i j ↦ by
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦
      Finset.sum_nonneg fun j' _ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)).mp
      hquad i (Finset.mem_univ i)
    have hij0 := (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦
      mul_nonneg (Real.exp_pos _).le (sq_nonneg _)).mp hi0 j (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hij0).resolve_left (Real.exp_pos _).ne')
  have hv0 : ∀ j, v j = 0 := fun j ↦ by
    have h := hpair i₀ j
    rwa [hu0, zero_add] at h
  have hu_all : ∀ i, u i = 0 := fun i ↦ by
    have h := hpair i i₀
    rwa [hv0 i₀, add_zero] at h
  exact Prod.ext (funext hu_all) (funext hv0)

private lemma isInvertible_snd_fderiv_gaugeSinkhornMap {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i₀ : ι) (p : Matrix ι ι ℝ × ((ι → ℝ) × (ι → ℝ))) :
    (fderiv ℝ (gaugeSinkhornMap i₀) p ∘L
      ContinuousLinearMap.inr ℝ (Matrix ι ι ℝ) ((ι → ℝ) × (ι → ℝ))).IsInvertible := by
  have hf := hasFDerivAt_gaugeSinkhornMap i₀ p
  rw [hf.fderiv]
  set T := gaugeSinkhornFDeriv i₀ p ∘L
    ContinuousLinearMap.inr ℝ (Matrix ι ι ℝ) ((ι → ℝ) × (ι → ℝ))
  have hinj : Function.Injective T := injective_snd_gaugeSinkhornFDeriv i₀ p
  let e : ((ι → ℝ) × (ι → ℝ)) ≃ₗ[ℝ] ((ι → ℝ) × (ι → ℝ)) :=
    LinearEquiv.ofBijective T.toLinearMap ⟨hinj, T.toLinearMap.surjective_of_injective hinj⟩
  have he : (e.toContinuousLinearEquiv :
      ((ι → ℝ) × (ι → ℝ)) →L[ℝ] ((ι → ℝ) × (ι → ℝ))) = T :=
    ContinuousLinearMap.ext fun _ ↦ rfl
  rw [← he]
  exact ContinuousLinearMap.isInvertible_equiv

/-- The Sinkhorn operator `Matrix.sinkhorn` is real-analytic (`ContDiff ℝ ⊤`) on
`Matrix ι ι ℝ`. -/
theorem contDiff_sinkhorn {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ContDiff ℝ ⊤ (Matrix.sinkhorn : Matrix ι ι ℝ → Matrix ι ι ℝ) := by
  cases isEmpty_or_nonempty ι with
  | inl _ => exact contDiff_of_subsingleton
  | inr hne =>
    obtain ⟨i₀⟩ := hne
    have hcomp : CompleteSpace (Matrix ι ι ℝ) := FiniteDimensional.completeSpace ℝ _
    have hpn : (⊤ : ℕ∞ω) ≠ 0 := by simp
    refine contDiff_iff_contDiffAt.mpr fun Y₀ ↦ ?_
    obtain ⟨α₀, β₀, hΨ0⟩ := exists_gaugeSinkhornMap_eq_zero i₀ Y₀
    let u₀ : Matrix ι ι ℝ × ((ι → ℝ) × (ι → ℝ)) := (Y₀, (α₀, β₀))
    have cdf : ContDiffAt ℝ ⊤ (gaugeSinkhornMap i₀) u₀ :=
      (contDiff_gaugeSinkhornMap i₀).contDiffAt
    have if₂ := isInvertible_snd_fderiv_gaugeSinkhornMap i₀ u₀
    let g := cdf.implicitFunction hpn if₂
    have hg_cd : ContDiffAt ℝ ⊤ g Y₀ := cdf.contDiffAt_implicitFunction hpn if₂
    have hg_ev : ∀ᶠ Y in 𝓝 Y₀, gaugeSinkhornMap i₀ (Y, g Y) = gaugeSinkhornMap i₀ u₀ :=
      cdf.eventually_apply_implicitFunction hpn if₂
    have h_eq : Matrix.sinkhorn =ᶠ[𝓝 Y₀] fun Y ↦ expPotentialMatrix (Y, g Y) := by
      filter_upwards [hg_ev] with Y hY
      rw [hΨ0] at hY
      exact (eq_sinkhorn_of_gaugeSinkhornMap_eq_zero i₀ hY).symm
    have h_comp : ContDiffAt ℝ ⊤ (fun Y ↦ expPotentialMatrix (Y, g Y)) Y₀ :=
      contDiff_expPotentialMatrix.contDiffAt.comp Y₀ (contDiffAt_id.prodMk hg_cd)
    exact h_comp.congr_of_eventuallyEq h_eq

/-- The Fréchet derivative of `Matrix.sinkhorn` at `0 : Matrix ι ι ℝ` as a continuous linear
endomorphism under `Matrix.Norms.L2Operator`:
`V ↦ n⁻¹ • (V - n⁻¹ • colSums V - n⁻¹ • rowSums V + n⁻² • totalSum V)` where
`n = Fintype.card ι`. -/
noncomputable def sinkhornFDerivZeroCLM (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ :=
  let n : ℝ := Fintype.card ι
  let L : Matrix ι ι ℝ →ₗ[ℝ] Matrix ι ι ℝ :=
    { toFun := fun V ↦ n⁻¹ •
        (V - n⁻¹ • Matrix.of (fun _ j ↦ ∑ i, V i j) -
          n⁻¹ • Matrix.of (fun i _ ↦ ∑ j, V i j) +
          (n⁻¹ ^ 2) • Matrix.of (fun _ _ ↦ ∑ i, ∑ j, V i j))
      map_add' := fun V W ↦ by
        ext i j
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply,
          smul_eq_mul, Finset.sum_add_distrib]
        ring
      map_smul' := fun c V ↦ by
        ext i j
        simp only [RingHom.id_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
          Matrix.of_apply, smul_eq_mul, ← Finset.mul_sum]
        ring }
  let J : Matrix ι ι ℝ := completeConsensus ι
  have h_eq : ∀ V : Matrix ι ι ℝ, L V = n⁻¹ • (((1 : Matrix ι ι ℝ) - J) * V *
      ((1 : Matrix ι ι ℝ) - J)) := fun V ↦ by
    ext i j
    have h1 : ∀ a b, (((1 : Matrix ι ι ℝ) - J) * V) a b = V a b - n⁻¹ * ∑ k, V k b := fun a b ↦ by
      simp [Matrix.mul_apply, Matrix.one_apply, J, completeConsensus_apply, sub_mul,
        Finset.sum_sub_distrib, ← Finset.mul_sum, n]
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Matrix.smul_apply, Matrix.add_apply,
      Matrix.sub_apply, Matrix.of_apply, smul_eq_mul, Matrix.mul_apply, h1]
    simp only [Matrix.one_apply, J, completeConsensus_apply, mul_sub, mul_ite, mul_one,
      mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      sub_mul, ← Finset.mul_sum, ← Finset.sum_mul, n]
    rw [Finset.sum_comm (f := fun j' k ↦ V k j')]
    ring
  L.mkContinuous (‖n⁻¹‖ * ‖(1 : Matrix ι ι ℝ) - J‖ * ‖(1 : Matrix ι ι ℝ) - J‖) fun V ↦ by
    rw [h_eq V, norm_smul]
    calc ‖n⁻¹‖ * ‖((1 : Matrix ι ι ℝ) - J) * V * ((1 : Matrix ι ι ℝ) - J)‖
        ≤ ‖n⁻¹‖ * (‖(1 : Matrix ι ι ℝ) - J‖ * ‖V‖ * ‖(1 : Matrix ι ι ℝ) - J‖) := by
          gcongr
          exact (l2_opNorm_mul _ _).trans
            (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _))
      _ = (‖n⁻¹‖ * ‖(1 : Matrix ι ι ℝ) - J‖ * ‖(1 : Matrix ι ι ℝ) - J‖) * ‖V‖ := by ring

/-- Pointwise evaluation formula for `sinkhornFDerivZeroCLM`. -/
@[simp] theorem sinkhornFDerivZeroCLM_apply (ι : Type*) [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℝ) :
    sinkhornFDerivZeroCLM ι V = (Fintype.card ι : ℝ)⁻¹ •
      (V - (Fintype.card ι : ℝ)⁻¹ • Matrix.of (fun _ j ↦ ∑ i, V i j) -
        (Fintype.card ι : ℝ)⁻¹ • Matrix.of (fun i _ ↦ ∑ j, V i j) +
        ((Fintype.card ι : ℝ)⁻¹ ^ 2) • Matrix.of (fun _ _ ↦ ∑ i, ∑ j, V i j)) :=
  rfl

private noncomputable def expPotentialFDerivZero {ι : Type*} [Fintype ι] :
    Matrix ι ι ℝ × ((ι → ℝ) × (ι → ℝ)) →L[ℝ] Matrix ι ι ℝ :=
  let n : ℝ := Fintype.card ι
  let L : Matrix ι ι ℝ × ((ι → ℝ) × (ι → ℝ)) →ₗ[ℝ] Matrix ι ι ℝ :=
    { toFun := fun dp ↦ Matrix.of fun i j ↦ n⁻¹ * (dp.1 i j + dp.2.1 i + dp.2.2 j)
      map_add' := fun dp dq ↦ by
        ext i j
        simp only [Matrix.of_apply, Matrix.add_apply, Prod.fst_add, Prod.snd_add,
          Pi.add_apply]
        ring
      map_smul' := fun c dp ↦ by
        ext i j
        simp only [RingHom.id_apply, Matrix.of_apply, Matrix.smul_apply, Prod.smul_fst,
          Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
        ring }
  L.toContinuousLinearMap

private lemma hasFDerivAt_expPotentialMatrix_zero {ι : Type*} [Fintype ι] [Nonempty ι] :
    HasFDerivAt (expPotentialMatrix : Matrix ι ι ℝ × ((ι → ℝ) × (ι → ℝ)) → Matrix ι ι ℝ)
      expPotentialFDerivZero (0, (0, fun _ ↦ -Real.log (Fintype.card ι : ℝ))) := by
  classical
  let u₀ : Matrix ι ι ℝ × ((ι → ℝ) × (ι → ℝ)) :=
    (0, (0, fun _ ↦ -Real.log (Fintype.card ι : ℝ)))
  have hW : ∀ i j, Real.exp (u₀.1 i j + u₀.2.1 i + u₀.2.2 j) = (Fintype.card ι : ℝ)⁻¹ := by
    intro i j
    simp [u₀, Real.exp_neg, Real.exp_log (Nat.cast_pos.mpr Fintype.card_pos)]
  rw [expPotentialMatrix_eq_sum_single]
  have hterm : ∀ i j, HasFDerivAt
      (fun p : Matrix ι ι ℝ × ((ι → ℝ) × (ι → ℝ)) ↦
        Real.exp (p.1 i j + p.2.1 i + p.2.2 j) • Matrix.single i j (1 : ℝ))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Matrix.single i j (1 : ℝ))).comp
        (Real.exp (u₀.1 i j + u₀.2.1 i + u₀.2.2 j) • coordPotentialCLM i j)) u₀ :=
    fun i j ↦ (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
      (Matrix.single i j (1 : ℝ))).hasFDerivAt.comp u₀
      ((coordPotentialCLM i j).hasFDerivAt.exp)
  have hrow : ∀ i : ι, HasFDerivAt
      (fun p : Matrix ι ι ℝ × ((ι → ℝ) × (ι → ℝ)) ↦
        ∑ j, Real.exp (p.1 i j + p.2.1 i + p.2.2 j) • Matrix.single i j (1 : ℝ))
      (∑ j, (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Matrix.single i j (1 : ℝ))).comp
        (Real.exp (u₀.1 i j + u₀.2.1 i + u₀.2.2 j) • coordPotentialCLM i j)) u₀ :=
    fun i ↦ HasFDerivAt.fun_sum fun j _ ↦ hterm i j
  have hsum : HasFDerivAt
      (fun p : Matrix ι ι ℝ × ((ι → ℝ) × (ι → ℝ)) ↦
        ∑ i, ∑ j, Real.exp (p.1 i j + p.2.1 i + p.2.2 j) • Matrix.single i j (1 : ℝ))
      (∑ i, ∑ j, (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (Matrix.single i j (1 : ℝ))).comp
        (Real.exp (u₀.1 i j + u₀.2.1 i + u₀.2.2 j) • coordPotentialCLM i j)) u₀ :=
    HasFDerivAt.fun_sum fun i _ ↦ hrow i
  refine hsum.congr_fderiv (ContinuousLinearMap.ext fun dp ↦ ?_)
  ext a b
  simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
    smul_apply, ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul,
    hW, coordPotentialCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk, Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply,
    expPotentialFDerivZero, Matrix.of_apply]
  rw [Finset.sum_eq_single a
    (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ by
      simp [ite_eq_right fun h : i = a ∧ j = b ↦ hi h.1])
    (fun ha ↦ absurd (Finset.mem_univ a) ha),
    Finset.sum_eq_single b
    (fun j _ hj ↦ by simp [ite_eq_right hj])
    (fun hb ↦ absurd (Finset.mem_univ b) hb)]
  simp

/-- The Fréchet derivative of `Matrix.sinkhorn` at `0 : Matrix ι ι ℝ` equals
`sinkhornFDerivZeroCLM ι`. -/
theorem hasFDerivAt_sinkhorn_zero {ι : Type*} [Fintype ι] [DecidableEq ι] :
    HasFDerivAt (Matrix.sinkhorn : Matrix ι ι ℝ → Matrix ι ι ℝ) (sinkhornFDerivZeroCLM ι) 0 := by
  cases isEmpty_or_nonempty ι with
  | inl _ =>
    have h_eq : (Matrix.sinkhorn : Matrix ι ι ℝ → Matrix ι ι ℝ) = fun _ ↦ 0 :=
      Subsingleton.elim _ _
    have h_fderiv : sinkhornFDerivZeroCLM ι = 0 :=
      ContinuousLinearMap.ext fun _ ↦ Subsingleton.elim _ _
    rw [h_eq, h_fderiv]
    exact hasFDerivAt_const 0 0
  | inr hne =>
    have : Nonempty ι := hne
    obtain ⟨i₀⟩ := hne
    have hcomp : CompleteSpace (Matrix ι ι ℝ) := FiniteDimensional.completeSpace ℝ _
    have hpn : (⊤ : ℕ∞ω) ≠ 0 := by simp
    let n : ℝ := Fintype.card ι
    have hn_ne : n ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    let u₀ : Matrix ι ι ℝ × ((ι → ℝ) × (ι → ℝ)) :=
      (0, (0, fun _ ↦ -Real.log n))
    have hW : ∀ i j, Real.exp (u₀.1 i j + u₀.2.1 i + u₀.2.2 j) = n⁻¹ := fun i j ↦ by
      simp [u₀, Real.exp_neg, Real.exp_log (Nat.cast_pos.mpr Fintype.card_pos), n]
    have hΨ0 : gaugeSinkhornMap i₀ u₀ = 0 := by
      refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
      · by_cases hi : i = i₀
        · simp [gaugeSinkhornMap, u₀, hi]
        · simp [gaugeSinkhornMap, ite_eq_right hi, hW, Finset.sum_const, nsmul_eq_mul, n]
      · simp [gaugeSinkhornMap, hW, Finset.sum_const, nsmul_eq_mul, n]
    have cdf : ContDiffAt ℝ ⊤ (gaugeSinkhornMap i₀) u₀ :=
      (contDiff_gaugeSinkhornMap i₀).contDiffAt
    have if₂ := isInvertible_snd_fderiv_gaugeSinkhornMap i₀ u₀
    let g := cdf.implicitFunction hpn if₂
    let D₁ := fderiv ℝ (gaugeSinkhornMap i₀) u₀ ∘L
      ContinuousLinearMap.inl ℝ (Matrix ι ι ℝ) ((ι → ℝ) × (ι → ℝ))
    let D₂ := fderiv ℝ (gaugeSinkhornMap i₀) u₀ ∘L
      ContinuousLinearMap.inr ℝ (Matrix ι ι ℝ) ((ι → ℝ) × (ι → ℝ))
    let g' := -D₂.inverse ∘L D₁
    have hg_fd : HasFDerivAt g g' 0 :=
      (cdf.hasStrictFDerivAt_implicitFunction hpn if₂).hasFDerivAt
    have hg0 : g 0 = u₀.2 := cdf.implicitFunction_apply_self hpn if₂
    have hg_ev : ∀ᶠ Y in 𝓝 (0 : Matrix ι ι ℝ),
        gaugeSinkhornMap i₀ (Y, g Y) = gaugeSinkhornMap i₀ u₀ :=
      cdf.eventually_apply_implicitFunction hpn if₂
    have h_eq : Matrix.sinkhorn =ᶠ[𝓝 (0 : Matrix ι ι ℝ)]
        fun Y ↦ expPotentialMatrix (Y, g Y) := by
      filter_upwards [hg_ev] with Y hY
      rw [hΨ0] at hY
      exact (eq_sinkhorn_of_gaugeSinkhornMap_eq_zero i₀ hY).symm
    have hpair_fd : HasFDerivAt (fun Y : Matrix ι ι ℝ ↦ (Y, g Y))
        ((ContinuousLinearMap.id ℝ (Matrix ι ι ℝ)).prod g') 0 :=
      (ContinuousLinearMap.id ℝ (Matrix ι ι ℝ)).hasFDerivAt.prodMk hg_fd
    have hexp_fd : HasFDerivAt expPotentialMatrix expPotentialFDerivZero u₀ :=
      hasFDerivAt_expPotentialMatrix_zero
    have hu₀_eq : u₀ = (0, g 0) := Prod.ext rfl hg0.symm
    have hcomp_fd : HasFDerivAt (fun Y : Matrix ι ι ℝ ↦ expPotentialMatrix (Y, g Y))
        (expPotentialFDerivZero ∘L
          ((ContinuousLinearMap.id ℝ (Matrix ι ι ℝ)).prod g')) 0 := by
      rw [hu₀_eq] at hexp_fd
      exact hexp_fd.comp 0 hpair_fd
    refine (hcomp_fd.congr_of_eventuallyEq h_eq).congr_fderiv (ContinuousLinearMap.ext fun V ↦ ?_)
    ext a b
    let dα : ι → ℝ := fun i ↦ -n⁻¹ * ∑ j', V i j' + n⁻¹ * ∑ j', V i₀ j'
    let dβ : ι → ℝ := fun j ↦
      -n⁻¹ * ∑ i', V i' j + (n⁻¹ ^ 2) * ∑ i', ∑ j', V i' j' - n⁻¹ * ∑ j', V i₀ j'
    have hcomm : (∑ j, ∑ i', V i' j) = ∑ i', ∑ j, V i' j := Finset.sum_comm
    have hD_eq : D₂ (dα, dβ) = -D₁ V := by
      have hfΨ := (hasFDerivAt_gaugeSinkhornMap i₀ u₀).fderiv
      have htot : gaugeSinkhornFDeriv i₀ u₀ (V, (dα, dβ)) = 0 := by
        refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
        · by_cases hi : i = i₀
          · simp [gaugeSinkhornFDeriv, hi, dα]
          · simp only [gaugeSinkhornFDeriv, LinearMap.coe_toContinuousLinearMap',
              LinearMap.coe_mk, AddHom.coe_mk, ite_eq_right hi, hW]
            dsimp only [dα, dβ]
            simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
              Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, hcomm]
            change n⁻¹ * ∑ j, V i j + (n * (n⁻¹ * (-n⁻¹ * ∑ j', V i j')) +
              n * (n⁻¹ * (n⁻¹ * ∑ j', V i₀ j'))) + (n⁻¹ * (-n⁻¹ * ∑ i', ∑ j, V i' j) +
              n * (n⁻¹ * (n⁻¹ ^ 2 * ∑ i', ∑ j', V i' j')) -
              n * (n⁻¹ * (n⁻¹ * ∑ j', V i₀ j'))) = 0
            field_simp [hn_ne]
            ring
        · simp only [gaugeSinkhornFDeriv, LinearMap.coe_toContinuousLinearMap',
            LinearMap.coe_mk, AddHom.coe_mk, hW]
          dsimp only [dα, dβ]
          simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
          change n⁻¹ * ∑ i, V i j + (n⁻¹ * (-n⁻¹ * ∑ i, ∑ j', V i j') +
            n * (n⁻¹ * (n⁻¹ * ∑ j', V i₀ j'))) + (n * (n⁻¹ * (-n⁻¹ * ∑ i', V i' j)) +
            n * (n⁻¹ * (n⁻¹ ^ 2 * ∑ i', ∑ j', V i' j')) -
            n * (n⁻¹ * (n⁻¹ * ∑ j', V i₀ j'))) = 0
          field_simp [hn_ne]
          ring
      have hsplit : gaugeSinkhornFDeriv i₀ u₀ (V, (dα, dβ)) =
          D₁ V + D₂ (dα, dβ) := by
        simp only [D₁, D₂, hfΨ, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply,
          ← ContinuousLinearMap.map_add, Prod.mk_add_mk, add_zero, zero_add]
      rw [htot] at hsplit
      exact eq_neg_of_add_eq_zero_right hsplit.symm
    have hg'_eq : g' V = (dα, dβ) := by
      apply if₂.injective
      have hinv : D₂ (D₂.inverse (D₁ V)) = D₁ V := if₂.self_apply_inverse (D₁ V)
      calc D₂ (g' V) = D₂ (-D₂.inverse (D₁ V)) := rfl
        _ = -D₂ (D₂.inverse (D₁ V)) := map_neg D₂ _
        _ = -D₁ V := by rw [hinv]
        _ = D₂ (dα, dβ) := hD_eq.symm
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, hg'_eq, expPotentialFDerivZero,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.of_apply, sinkhornFDerivZeroCLM_apply, Matrix.smul_apply,
      Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]
    dsimp only [dα, dβ]
    ring

end SmoothnessAndDerivative

end

end Matrix
