/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.PosSemidefProjection
public import PaperLib.Optimization.Conic.HermitianSemidefinite
public import PaperLib.Optimization.TrustRegion.ProjectedGradient

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Spectral Water-Filling Projection onto Trace-Bounded Positive Semidefinite Cones

Real Hilbert-space geometry, spectral water-filling duality, and closed-form Frobenius metric
projection onto the trace-bounded complex Hermitian positive semidefinite cone
$\mathcal{C}_P = \{X \in \mathbb{H}^n : X \succeq 0,\ \mathrm{Re}\,\mathrm{tr}(X) \le P\}$
in `Matrix.HermFrobenius n`, proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Feasible-set geometry**: nonemptiness (`0 ≤ P`), convexity, closedness, completeness,
   spectral norm-trace bound `‖X‖ ≤ Re tr(X)` for PSD matrices, boundedness, and compactness.
2. **Spectral water-filling dual level**: `spectralWaterSum Y γ = ∑ i, max (σ_i(Y) - γ) 0`,
   continuity, antitonicity, Lipschitz continuity, strict antitonicity where positive, vanishing
   threshold, Intermediate Value Theorem dual root `spectralWaterLevel Y P ≥ 0`, and
   complementary slackness `γ * (P - spectralWaterSum Y γ) = 0`.
3. **Closed-form spectral projection (`traceBallProj`)**: functional-calculus realization
   `cfc (fun t ↦ max (t - spectralWaterLevel Y P) 0) Y`, reduction to `posSemidefPart` when
   `∑ max (σ_i(Y)) 0 ≤ P`, feasibility, obtuse-angle variational inequality via eigenbasis
   conjugation, exact equality with `Optimization.metricProj` and `GameTheory.hilbertProjection`,
   fixed-point characterization, idempotence, firm nonexpansiveness, `1`-Lipschitz continuity,
   Pythagorean inequality, and best-approximation uniqueness.
4. **Non-vacuity and sharpness witnesses**: explicit `Fin 2` indefinite and trace-exceeding
   witness `diag(3, -1)` at cap `P = 1`, emptiness for `P < 0`, and separation from the
   unbounded PSD projection `posSemidefPart` on `diag(2, 2)`.

## Main definitions

- `Optimization.hermTraceBallCone`: trace-bounded complex Hermitian PSD cone
  `{X | X ≽ 0 ∧ Re tr X ≤ P}`.
- `Optimization.spectralWaterSum`: spectral water-filling sum `γ ↦ ∑ i, max (σ_i(Y) - γ) 0`.
- `Optimization.spectralUpperThreshold`: nonnegative upper eigenvalue threshold
  `max 0 (max_i σ_i(Y))`.
- `Optimization.spectralWaterLevel`: dual Lagrange multiplier `γ ≥ 0` from the IVT root of
  `spectralWaterSum Y γ = P`.
- `Optimization.traceBallProj`: closed-form spectral water-filling projection onto
  `hermTraceBallCone n P`.

## Main results

- `Optimization.convex_hermTraceBallCone`, `Optimization.isClosed_hermTraceBallCone`,
  `Optimization.isBounded_hermTraceBallCone`, `Optimization.isCompact_hermTraceBallCone`,
  `Optimization.norm_hermFrobenius_le_trace_re_of_posSemidef`: compact convex geometry and spectral
  Frobenius–trace inequality on `hermTraceBallCone n P`.
- `Optimization.continuous_spectralWaterSum`, `Optimization.spectralWaterSum_antitone`,
  `Optimization.abs_spectralWaterSum_sub_le`, `Optimization.spectralWaterSum_lt_of_pos`,
  `Optimization.exists_pos_spectralWaterSum_eq`,
  `Optimization.spectralWaterSum_spectralWaterLevel_le`,
  `Optimization.spectralWaterLevel_mul_sub_spectralWaterSum_eq_zero`: regularity, IVT existence,
  uniqueness, and complementary slackness for `spectralWaterLevel`.
- `Optimization.traceBallProj_eq_posSemidefPart_of_le`, `Optimization.traceBallProj_mem`,
  `Optimization.inner_sub_traceBallProj_nonpos`, `Optimization.traceBallProj_eq_metricProj`,
  `Optimization.traceBallProj_eq_hilbertProjection`, `Optimization.traceBallProj_eq_self_iff`,
  `Optimization.traceBallProj_idem`, `Optimization.norm_traceBallProj_sub_sq_le_inner`,
  `Optimization.lipschitzWith_one_traceBallProj`, `Optimization.norm_traceBallProj_sub_sq_add_le`,
  `Optimization.norm_sub_eq_norm_sub_traceBallProj_iff`: variational inequality, Hilbert metric
  projection identification, firm non-expansiveness, and best-approximation uniqueness.

## References

- S. P. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
  doi:10.1017/cbo9780511804441.
- H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., Springer, Cham, 2017, doi:10.1007/978-3-319-48311-5.
- R. Bhatia, *Matrix Analysis*, Springer, New York, 1997, doi:10.1007/978-1-4612-0653-8.
- J. Duchi, S. Shalev-Shwartz, Y. Singer, and T. Chandra, *Efficient projections onto the l1-ball
  for learning in high dimensions*, Proc. 25th ICML (2008), 272–279,
  doi:10.1145/1390156.1390191.
* Anastasios Papazafeiropoulos, Jiancheng An, Pandelis Kourtessis, Tharmalingam Ratnarajah,
  Symeon Chatzinotas, *Achievable Rate Optimization for Stacked Intelligent Metasurface-Assisted
  Holographic MIMO Communications*, arXiv:2402.16415 (2024) (source licensed under CC BY 4.0).

## Tags

hermitian matrix, positive semidefinite cone, trace cap, spectral water-filling, metric projection
-/

public section

open scoped ComplexOrder InnerProductSpace Matrix NNReal Topology

namespace Optimization

/-! ### 1. Trace-Bounded Hermitian PSD Cone and Compact Convex Geometry -/

section TraceBallConeExplicit

variable (n : Type*) [Fintype n]

/-- The trace-bounded complex Hermitian positive semidefinite cone
`{X ∈ Matrix.HermFrobenius n | X.toMatrix.PosSemidef ∧ (X.toMatrix.trace).re ≤ P}`. -/
@[expose] def hermTraceBallCone (P : ℝ) : Set (Matrix.HermFrobenius n) :=
  {X | X.toMatrix.PosSemidef ∧ (X.toMatrix.trace).re ≤ P}

/-- Definitional unfolding of `Optimization.hermTraceBallCone`. -/
theorem hermTraceBallCone_def (P : ℝ) :
    hermTraceBallCone n P =
      {X : Matrix.HermFrobenius n | X.toMatrix.PosSemidef ∧ (X.toMatrix.trace).re ≤ P} := rfl

/-- Every element of `hermTraceBallCone n P` lies in `ProperCone.hermPsdCone n`. -/
theorem hermTraceBallCone_subset_hermPsdCone (P : ℝ) :
    hermTraceBallCone n P ⊆ (ProperCone.hermPsdCone n : Set (Matrix.HermFrobenius n)) :=
  fun _ hX ↦ hX.1

/-- Convexity of `Optimization.hermTraceBallCone n P`. -/
theorem convex_hermTraceBallCone (P : ℝ) :
    Convex ℝ (hermTraceBallCone n P) := by
  intro X hX Y hY a b ha hb hab
  refine ⟨?_, ?_⟩
  · change (a • X + b • Y).toMatrix.PosSemidef
    rw [map_add, map_smul, map_smul]
    exact (hX.1.smul ha).add (hY.1.smul hb)
  · change (((a • X + b • Y).toMatrix).trace).re ≤ P
    rw [map_add, map_smul, map_smul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      Complex.add_re, Complex.real_smul, Complex.real_smul, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul]
    calc a * (X.toMatrix.trace).re + b * (Y.toMatrix.trace).re
        ≤ a * P + b * P :=
          add_le_add (mul_le_mul_of_nonneg_left hX.2 ha) (mul_le_mul_of_nonneg_left hY.2 hb)
      _ = P := by rw [← add_mul, hab, one_mul]

/-- Closedness of `Optimization.hermTraceBallCone n P`. -/
theorem isClosed_hermTraceBallCone (P : ℝ) :
    IsClosed (hermTraceBallCone n P) := by
  have heq : hermTraceBallCone n P =
      {X : Matrix.HermFrobenius n | X.toMatrix.PosSemidef} ∩
        {X : Matrix.HermFrobenius n | (X.toMatrix.trace).re ≤ P} := rfl
  rw [heq]
  refine (isClosed_setOfPred_posSemidef.preimage Matrix.HermFrobenius.continuous_toMatrix).inter ?_
  have htr : Continuous fun X : Matrix.HermFrobenius n ↦ (X.toMatrix.trace).re :=
    Complex.continuous_re.comp Matrix.HermFrobenius.continuous_toMatrix.matrix_trace
  exact isClosed_le htr continuous_const

/-- Completeness of `Optimization.hermTraceBallCone n P`. -/
theorem isComplete_hermTraceBallCone (P : ℝ) :
    IsComplete (hermTraceBallCone n P) :=
  (isClosed_hermTraceBallCone n P).isComplete

end TraceBallConeExplicit

section TraceBallCone

variable {n : Type*} [Fintype n]

/-- Membership characterization for `Optimization.hermTraceBallCone`. -/
@[simp, grind =]
theorem mem_hermTraceBallCone_iff {P : ℝ} {X : Matrix.HermFrobenius n} :
    X ∈ hermTraceBallCone n P ↔ X.toMatrix.PosSemidef ∧ (X.toMatrix.trace).re ≤ P := Iff.rfl

/-- `0` belongs to `Optimization.hermTraceBallCone n P` whenever `0 ≤ P`. -/
theorem zero_mem_hermTraceBallCone {P : ℝ} (hP : 0 ≤ P) :
    (0 : Matrix.HermFrobenius n) ∈ hermTraceBallCone n P :=
  ⟨by rw [map_zero]; exact Matrix.PosSemidef.zero, by simp [hP]⟩

/-- Monotonicity of `hermTraceBallCone n` in the trace bound `P`. -/
theorem hermTraceBallCone_mono {P Q : ℝ} (hPQ : P ≤ Q) :
    hermTraceBallCone n P ⊆ hermTraceBallCone n Q :=
  fun _ hX ↦ ⟨hX.1, hX.2.trans hPQ⟩

/-- Squared Frobenius norm of `X : Matrix.HermFrobenius n` equals the sum of squared eigenvalues. -/
theorem norm_sq_hermFrobenius_eq_sum_eigenvalues_sq [DecidableEq n]
    (X : Matrix.HermFrobenius n) :
    ‖X‖ ^ 2 = ∑ i, (X.isHermitian_toMatrix.eigenvalues i) ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  let U := X.isHermitian_toMatrix.eigenvectorUnitary
  let D : Matrix n n ℂ := Matrix.diagonal (RCLike.ofReal ∘ X.isHermitian_toMatrix.eigenvalues)
  have hspec : X.toMatrix = (U : Matrix n n ℂ) * D * (U : Matrix n n ℂ)ᴴ := by
    simpa [U, D, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      X.isHermitian_toMatrix.spectral_theorem
  have hnorm : ‖X‖ = ‖D‖ := by
    change ‖X.toMatrix‖ = ‖D‖
    rw [hspec, Matrix.frobenius_norm_unitary_conj U D]
  rw [hnorm, Matrix.frobenius_norm_diagonal, PiLp.norm_sq_eq_of_L2]
  simp [sq]

/-- Real part of the trace of `X : Matrix.HermFrobenius n` equals the sum of its eigenvalues. -/
theorem trace_re_hermFrobenius_eq_sum_eigenvalues [DecidableEq n]
    (X : Matrix.HermFrobenius n) :
    (X.toMatrix.trace).re = ∑ i, X.isHermitian_toMatrix.eigenvalues i := by
  rw [X.isHermitian_toMatrix.trace_eq_sum_eigenvalues, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Complex.ofReal_re _

/-- For any PSD `X : Matrix.HermFrobenius n`, its Frobenius norm is at most
`(X.toMatrix.trace).re`. -/
theorem norm_hermFrobenius_le_trace_re_of_posSemidef {X : Matrix.HermFrobenius n}
    (hX : X.toMatrix.PosSemidef) : ‖X‖ ≤ (X.toMatrix.trace).re := by
  classical
  set σ := X.isHermitian_toMatrix.eigenvalues
  have hnn : ∀ i, 0 ≤ σ i := fun i ↦ hX.eigenvalues_nonneg i
  have htr_nn : 0 ≤ (X.toMatrix.trace).re := (RCLike.nonneg_iff.mp hX.trace_nonneg).1
  refine le_of_sq_le_sq ?_ htr_nn
  rw [norm_sq_hermFrobenius_eq_sum_eigenvalues_sq, trace_re_hermFrobenius_eq_sum_eigenvalues, sq]
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ ↦ hnn j) (Finset.mem_univ i))
    (hnn i)

/-- Every `X ∈ hermTraceBallCone n P` satisfies `‖X‖ ≤ P`. -/
theorem norm_le_of_mem_hermTraceBallCone {P : ℝ} {X : Matrix.HermFrobenius n}
    (hX : X ∈ hermTraceBallCone n P) : ‖X‖ ≤ P :=
  (norm_hermFrobenius_le_trace_re_of_posSemidef hX.1).trans hX.2

end TraceBallCone

section TraceBallConeExplicitProps

variable (n : Type*) [Fintype n]

/-- Nonemptiness of `Optimization.hermTraceBallCone n P` is equivalent to `0 ≤ P`. -/
theorem hermTraceBallCone_nonempty_iff (P : ℝ) :
    (hermTraceBallCone n P).Nonempty ↔ 0 ≤ P := by
  refine ⟨fun ⟨X, hX⟩ ↦ ?_, fun hP ↦ ⟨0, zero_mem_hermTraceBallCone hP⟩⟩
  exact (RCLike.nonneg_iff.mp hX.1.trace_nonneg).1.trans hX.2

/-- When `P < 0`, `Optimization.hermTraceBallCone n P` is empty for every finite index type `n`. -/
theorem hermTraceBallCone_eq_empty_of_neg {P : ℝ} (hP : P < 0) :
    hermTraceBallCone n P = ∅ :=
  Set.not_nonempty_iff_eq_empty.mp fun h ↦
    absurd ((hermTraceBallCone_nonempty_iff n P).mp h) (not_le_of_gt hP)

/-- Emptiness of `Optimization.hermTraceBallCone n P` is equivalent to `P < 0`. -/
theorem hermTraceBallCone_eq_empty_iff (P : ℝ) :
    hermTraceBallCone n P = ∅ ↔ P < 0 := by
  rw [← Set.not_nonempty_iff_eq_empty, hermTraceBallCone_nonempty_iff, not_le]

/-- At trace cap `P = 0`, `hermTraceBallCone n 0` collapses to `{0}`. -/
@[simp]
theorem hermTraceBallCone_zero :
    hermTraceBallCone n 0 = {(0 : Matrix.HermFrobenius n)} := by
  ext X; refine ⟨fun hX ↦ ?_, fun hX ↦ ?_⟩
  · have htr_re : (X.toMatrix.trace).re = 0 :=
      le_antisymm hX.2 (RCLike.nonneg_iff.mp hX.1.trace_nonneg).1
    have htr_im : (X.toMatrix.trace).im = 0 :=
      (RCLike.nonneg_iff.mp hX.1.trace_nonneg).2
    have htr : X.toMatrix.trace = 0 := Complex.ext htr_re htr_im
    exact Matrix.HermFrobenius.toMatrix_eq_zero_iff.mp (hX.1.trace_eq_zero_iff.mp htr)
  · rw [Set.mem_singleton_iff.mp hX]; exact zero_mem_hermTraceBallCone le_rfl

/-- Boundedness of `Optimization.hermTraceBallCone n P`. -/
theorem isBounded_hermTraceBallCone (P : ℝ) :
    Bornology.IsBounded (hermTraceBallCone n P) := by
  refine (Metric.isBounded_closedBall (x := (0 : Matrix.HermFrobenius n)) (r := max P 0)).subset ?_
  intro X hX
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (norm_le_of_mem_hermTraceBallCone hX).trans (le_max_left P 0)

/-- Compactness of `Optimization.hermTraceBallCone n P`. -/
theorem isCompact_hermTraceBallCone (P : ℝ) :
    IsCompact (hermTraceBallCone n P) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_hermTraceBallCone n P)
    (isBounded_hermTraceBallCone n P)

end TraceBallConeExplicitProps

/-! ### 2. Spectral Water-Filling Dual Level -/

section SpectralWaterFilling

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Spectral water-filling sum `γ ↦ ∑ i, max (σ_i(Y) - γ) 0` for `Y : Matrix.HermFrobenius n`. -/
@[expose] noncomputable def spectralWaterSum (Y : Matrix.HermFrobenius n) (γ : ℝ) : ℝ :=
  ∑ i, max (Y.isHermitian_toMatrix.eigenvalues i - γ) 0

/-- Definitional unfolding of `Optimization.spectralWaterSum`. -/
theorem spectralWaterSum_def (Y : Matrix.HermFrobenius n) (γ : ℝ) :
    spectralWaterSum Y γ = ∑ i, max (Y.isHermitian_toMatrix.eigenvalues i - γ) 0 := rfl

/-- Nonnegativity of `Optimization.spectralWaterSum Y γ`. -/
theorem spectralWaterSum_nonneg (Y : Matrix.HermFrobenius n) (γ : ℝ) :
    0 ≤ spectralWaterSum Y γ :=
  Finset.sum_nonneg fun _ _ ↦ le_max_right _ _

/-- Value of `Optimization.spectralWaterSum Y` at `γ = 0`. -/
theorem spectralWaterSum_zero (Y : Matrix.HermFrobenius n) :
    spectralWaterSum Y 0 = ∑ i, max (Y.isHermitian_toMatrix.eigenvalues i) 0 := by
  simp [spectralWaterSum_def]

/-- Antitonicity of `γ ↦ spectralWaterSum Y γ`. -/
theorem spectralWaterSum_antitone (Y : Matrix.HermFrobenius n) :
    Antitone (spectralWaterSum Y) := by
  intro γ₁ γ₂ hγ
  exact Finset.sum_le_sum fun i _ ↦ max_le_max_right 0 (sub_le_sub_left hγ _)

/-- Global `(Fintype.card n)`-Lipschitz continuity of `γ ↦ spectralWaterSum Y γ`. -/
theorem abs_spectralWaterSum_sub_le (Y : Matrix.HermFrobenius n) (γ₁ γ₂ : ℝ) :
    |spectralWaterSum Y γ₁ - spectralWaterSum Y γ₂| ≤ (Fintype.card n : ℝ) * |γ₁ - γ₂| := by
  let σ := Y.isHermitian_toMatrix.eigenvalues
  have hterm : ∀ i, |max (σ i - γ₁) 0 - max (σ i - γ₂) 0| ≤ |γ₁ - γ₂| := fun i ↦ by
    have h1 := (abs_max_sub_max_le_max (σ i - γ₁) 0 (σ i - γ₂) 0).trans_eq
      (by rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)])
    have h2 : |(σ i - γ₁) - (σ i - γ₂)| = |γ₁ - γ₂| := by
      rw [show (σ i - γ₁) - (σ i - γ₂) = -(γ₁ - γ₂) by ring, abs_neg]
    exact h1.trans_eq h2
  calc |spectralWaterSum Y γ₁ - spectralWaterSum Y γ₂|
      = |∑ i, (max (σ i - γ₁) 0 - max (σ i - γ₂) 0)| := by
          rw [spectralWaterSum_def, spectralWaterSum_def, ← Finset.sum_sub_distrib]
    _ ≤ ∑ i, |max (σ i - γ₁) 0 - max (σ i - γ₂) 0| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : n, |γ₁ - γ₂| := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (Fintype.card n : ℝ) * |γ₁ - γ₂| := by simp [Finset.sum_const, nsmul_eq_mul]

/-- Continuity of `γ ↦ spectralWaterSum Y γ`. -/
theorem continuous_spectralWaterSum (Y : Matrix.HermFrobenius n) :
    Continuous (spectralWaterSum Y) :=
  continuous_finsetSum _ fun _ _ ↦ (continuous_const.sub continuous_id).max continuous_const

/-- Strict decrease of `spectralWaterSum Y` wherever it stays strictly positive. -/
theorem spectralWaterSum_lt_of_pos {Y : Matrix.HermFrobenius n} {γ₁ γ₂ : ℝ} (hγ : γ₁ < γ₂)
    (hpos : 0 < spectralWaterSum Y γ₂) :
    spectralWaterSum Y γ₂ < spectralWaterSum Y γ₁ := by
  let σ := Y.isHermitian_toMatrix.eigenvalues
  have hsum_zero : (∑ _i : n, (0 : ℝ)) < ∑ i : n, max (σ i - γ₂) 0 := by
    simpa [spectralWaterSum_def] using hpos
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_lt_of_sum_lt hsum_zero
  have hi₀_lt : γ₂ < σ i₀ := by
    by_contra! hle
    rw [max_eq_right (sub_nonpos.mpr hle)] at hi₀
    exact lt_irrefl 0 hi₀
  refine Finset.sum_lt_sum (fun i _ ↦ max_le_max_right 0 (sub_le_sub_left hγ.le _)) ?_
  refine ⟨i₀, Finset.mem_univ i₀, ?_⟩
  change max (σ i₀ - γ₂) 0 < max (σ i₀ - γ₁) 0
  rw [max_eq_left (sub_nonneg.mpr hi₀_lt.le), max_eq_left (sub_nonneg.mpr (hγ.le.trans hi₀_lt.le))]
  linarith

/-- If `γ` dominates every eigenvalue of `Y`, then `spectralWaterSum Y γ = 0`. -/
theorem spectralWaterSum_eq_zero_of_forall_le {Y : Matrix.HermFrobenius n} {γ : ℝ}
    (hγ : ∀ i, Y.isHermitian_toMatrix.eigenvalues i ≤ γ) :
    spectralWaterSum Y γ = 0 :=
  Finset.sum_eq_zero fun i _ ↦ max_eq_right (sub_nonpos.mpr (hγ i))

/-- Nonnegative spectral upper threshold `max 0 (max_i σ_i(Y))` (`0` when `n` is empty). -/
@[expose] noncomputable def spectralUpperThreshold (Y : Matrix.HermFrobenius n) : ℝ :=
  if h : (Finset.univ : Finset n).Nonempty then
    max 0 (Finset.univ.sup' h Y.isHermitian_toMatrix.eigenvalues)
  else 0

/-- Definitional unfolding of `Optimization.spectralUpperThreshold`. -/
theorem spectralUpperThreshold_def (Y : Matrix.HermFrobenius n) :
    spectralUpperThreshold Y =
      if h : (Finset.univ : Finset n).Nonempty then
        max 0 (Finset.univ.sup' h Y.isHermitian_toMatrix.eigenvalues)
      else 0 := rfl

/-- `Optimization.spectralUpperThreshold Y` is always nonnegative. -/
theorem spectralUpperThreshold_nonneg (Y : Matrix.HermFrobenius n) :
    0 ≤ spectralUpperThreshold Y := by
  rw [spectralUpperThreshold_def]
  split_ifs with h
  · exact le_max_left _ _
  · exact le_rfl

/-- Every eigenvalue of `Y` is at most `spectralUpperThreshold Y`. -/
theorem eigenvalues_le_spectralUpperThreshold (Y : Matrix.HermFrobenius n) (i : n) :
    Y.isHermitian_toMatrix.eigenvalues i ≤ spectralUpperThreshold Y := by
  rw [spectralUpperThreshold_def]
  have hne : (Finset.univ : Finset n).Nonempty := ⟨i, Finset.mem_univ i⟩
  rw [dite_eq_left hne]
  exact (Finset.le_sup' Y.isHermitian_toMatrix.eigenvalues (Finset.mem_univ i)).trans
    (le_max_right _ _)

/-- For `γ ≥ spectralUpperThreshold Y`, `spectralWaterSum Y γ = 0`. -/
theorem spectralWaterSum_eq_zero_of_threshold_le {Y : Matrix.HermFrobenius n} {γ : ℝ}
    (hγ : spectralUpperThreshold Y ≤ γ) :
    spectralWaterSum Y γ = 0 :=
  spectralWaterSum_eq_zero_of_forall_le fun i ↦
    (eigenvalues_le_spectralUpperThreshold Y i).trans hγ

/-- IVT existence of a strictly positive dual root `γ > 0` solving `spectralWaterSum Y γ = P`
whenever `0 ≤ P < spectralWaterSum Y 0`. -/
theorem exists_pos_spectralWaterSum_eq (Y : Matrix.HermFrobenius n) {P : ℝ} (hP : 0 ≤ P)
    (hlt : P < spectralWaterSum Y 0) :
    ∃ γ : ℝ, 0 < γ ∧ spectralWaterSum Y γ = P := by
  set γHi := spectralUpperThreshold Y
  have h0 : 0 ≤ γHi := spectralUpperThreshold_nonneg Y
  have hHi : spectralWaterSum Y γHi = 0 := spectralWaterSum_eq_zero_of_threshold_le le_rfl
  obtain ⟨γ, hγmem, hγeq⟩ := intermediate_value_Icc' h0
    (continuous_spectralWaterSum Y).continuousOn ⟨hHi.symm ▸ hP, hlt.le⟩
  have hγ_ne : γ ≠ 0 := fun hzero ↦ by rw [← hγeq, hzero] at hlt; exact lt_irrefl _ hlt
  exact ⟨γ, lt_of_le_of_ne hγmem.1 hγ_ne.symm, hγeq⟩

/-- Spectral water-filling dual level `spectralWaterLevel Y P`: equals `0` if
`spectralWaterSum Y 0 ≤ P` (or `P < 0`), and selects a positive IVT root `γ > 0` with
`spectralWaterSum Y γ = P` when `0 ≤ P < spectralWaterSum Y 0`. -/
@[expose] noncomputable def spectralWaterLevel (Y : Matrix.HermFrobenius n) (P : ℝ) : ℝ :=
  if h : 0 ≤ P ∧ P < spectralWaterSum Y 0 then
    (exists_pos_spectralWaterSum_eq Y h.1 h.2).choose
  else 0

/-- Definitional unfolding of `Optimization.spectralWaterLevel`. -/
theorem spectralWaterLevel_def (Y : Matrix.HermFrobenius n) (P : ℝ) :
    spectralWaterLevel Y P =
      if h : 0 ≤ P ∧ P < spectralWaterSum Y 0 then
        (exists_pos_spectralWaterSum_eq Y h.1 h.2).choose
      else 0 := rfl

/-- `Optimization.spectralWaterLevel Y P` is always nonnegative. -/
theorem spectralWaterLevel_nonneg (Y : Matrix.HermFrobenius n) (P : ℝ) :
    0 ≤ spectralWaterLevel Y P := by
  rw [spectralWaterLevel_def]
  split_ifs with h
  · exact (exists_pos_spectralWaterSum_eq Y h.1 h.2).choose_spec.1.le
  · exact le_rfl

/-- When `spectralWaterSum Y 0 ≤ P`, `spectralWaterLevel Y P = 0`. -/
theorem spectralWaterLevel_eq_zero_of_le {Y : Matrix.HermFrobenius n} {P : ℝ}
    (hle : spectralWaterSum Y 0 ≤ P) :
    spectralWaterLevel Y P = 0 := by
  rw [spectralWaterLevel_def]
  exact dite_eq_right (fun h ↦ not_lt.mpr hle h.2)

/-- When `0 ≤ P < spectralWaterSum Y 0`, `spectralWaterLevel Y P` is strictly positive. -/
theorem spectralWaterLevel_pos_of_gt {Y : Matrix.HermFrobenius n} {P : ℝ} (hP : 0 ≤ P)
    (hlt : P < spectralWaterSum Y 0) :
    0 < spectralWaterLevel Y P := by
  rw [spectralWaterLevel_def, dite_eq_left ⟨hP, hlt⟩]
  exact (exists_pos_spectralWaterSum_eq Y hP hlt).choose_spec.1

/-- When `0 ≤ P < spectralWaterSum Y 0`, `spectralWaterSum Y (spectralWaterLevel Y P) = P`. -/
theorem spectralWaterSum_spectralWaterLevel_eq_of_gt {Y : Matrix.HermFrobenius n} {P : ℝ}
    (hP : 0 ≤ P) (hlt : P < spectralWaterSum Y 0) :
    spectralWaterSum Y (spectralWaterLevel Y P) = P := by
  rw [spectralWaterLevel_def, dite_eq_left ⟨hP, hlt⟩]
  exact (exists_pos_spectralWaterSum_eq Y hP hlt).choose_spec.2

/-- For all `0 ≤ P`, `spectralWaterSum Y (spectralWaterLevel Y P) ≤ P`. -/
theorem spectralWaterSum_spectralWaterLevel_le {Y : Matrix.HermFrobenius n} {P : ℝ}
    (hP : 0 ≤ P) :
    spectralWaterSum Y (spectralWaterLevel Y P) ≤ P := by
  rcases le_or_gt (spectralWaterSum Y 0) P with hle | hlt
  · rw [spectralWaterLevel_eq_zero_of_le hle]; exact hle
  · exact (spectralWaterSum_spectralWaterLevel_eq_of_gt hP hlt).le

/-- Complementary slackness for `spectralWaterLevel`: for `0 ≤ P`,
`spectralWaterLevel Y P * (P - spectralWaterSum Y (spectralWaterLevel Y P)) = 0`. -/
theorem spectralWaterLevel_mul_sub_spectralWaterSum_eq_zero (Y : Matrix.HermFrobenius n)
    {P : ℝ} (hP : 0 ≤ P) :
    spectralWaterLevel Y P * (P - spectralWaterSum Y (spectralWaterLevel Y P)) = 0 := by
  rcases le_or_gt (spectralWaterSum Y 0) P with hle | hlt
  · rw [spectralWaterLevel_eq_zero_of_le hle, zero_mul]
  · rw [spectralWaterSum_spectralWaterLevel_eq_of_gt hP hlt, sub_self, mul_zero]

/-- Uniqueness of the positive-cap water-filling dual level: if `0 < P`, `0 ≤ γ`, and
`spectralWaterSum Y γ = P`, then `spectralWaterLevel Y P = γ`. -/
theorem spectralWaterLevel_eq_of_spectralWaterSum_eq {Y : Matrix.HermFrobenius n} {P γ : ℝ}
    (hP : 0 < P) (hγ : 0 ≤ γ) (hsum : spectralWaterSum Y γ = P) :
    spectralWaterLevel Y P = γ := by
  rcases hγ.eq_or_lt with rfl | hγpos
  · exact spectralWaterLevel_eq_zero_of_le hsum.le
  · have hlt : P < spectralWaterSum Y 0 := by
      rw [← hsum]
      exact spectralWaterSum_lt_of_pos hγpos (hsum.symm ▸ hP)
    have hlevel : spectralWaterSum Y (spectralWaterLevel Y P) = P :=
      spectralWaterSum_spectralWaterLevel_eq_of_gt hP.le hlt
    rcases lt_trichotomy (spectralWaterLevel Y P) γ with h1 | h2 | h3
    · exfalso
      have := spectralWaterSum_lt_of_pos h1 (hsum.symm ▸ hP)
      linarith
    · exact h2
    · exfalso
      have := spectralWaterSum_lt_of_pos h3 (hlevel.symm ▸ hP)
      linarith

/-- For a real diagonal Hermitian matrix, the multiset of eigenvalues agrees with the multiset
of diagonal entries. -/
theorem eigenvalues_multiset_diagonal (d : n → ℝ)
    (hd : (Matrix.diagonal (fun i ↦ (d i : ℂ))).IsHermitian) :
    Finset.univ.val.map hd.eigenvalues = Finset.univ.val.map d := by
  have hchar : (Matrix.diagonal (fun i ↦ (d i : ℂ))).charpoly =
      ∏ i, (Polynomial.X - Polynomial.C (d i : ℂ)) :=
    Matrix.charpoly_diagonal _
  have hroots : (Matrix.diagonal (fun i ↦ (d i : ℂ))).charpoly.roots =
      Finset.univ.val.map (fun i ↦ (d i : ℂ)) := by
    rw [hchar, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have heq : Finset.univ.val.map (RCLike.ofReal ∘ hd.eigenvalues) =
      Finset.univ.val.map (fun i ↦ (d i : ℂ)) := by
    rw [← hd.roots_charpoly_eq_eigenvalues, hroots]
  have hre := congrArg (Multiset.map Complex.re) heq
  simpa [Multiset.map_map, Function.comp_def] using hre

/-- On a real diagonal Hermitian matrix `diag(d)`, `spectralWaterSum` equals
`∑ i, max (d i - γ) 0`. -/
theorem spectralWaterSum_ofIsHermitian_diagonal (d : n → ℝ)
    (hd : (Matrix.diagonal (fun i ↦ (d i : ℂ))).IsHermitian) (γ : ℝ) :
    spectralWaterSum (Matrix.HermFrobenius.ofIsHermitian
      (Matrix.diagonal (fun i ↦ (d i : ℂ))) hd) γ = ∑ i, max (d i - γ) 0 := by
  let X := Matrix.HermFrobenius.ofIsHermitian (Matrix.diagonal (fun i ↦ (d i : ℂ))) hd
  have heig : Finset.univ.val.map X.isHermitian_toMatrix.eigenvalues = Finset.univ.val.map d := by
    rw [(X.isHermitian_toMatrix.eigenvalues_eq_eigenvalues_iff hd).mpr rfl]
    exact eigenvalues_multiset_diagonal d hd
  have hm := congrArg (fun m : Multiset ℝ ↦ (m.map (fun t ↦ max (t - γ) 0)).sum) heig
  simpa [X, spectralWaterSum_def, Multiset.map_map, Function.comp_def] using hm

end SpectralWaterFilling

/-! ### 3. Closed-Form Spectral Projection and Variational Characterization -/

section TraceBallProjection

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Applying any real function via `Matrix.IsHermitian.cfc` yields a Hermitian matrix. -/
theorem isHermitian_cfc_complex {A : Matrix n n ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (hA.cfc f).IsHermitian := by
  rw [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  have hdiag : (Matrix.diagonal (RCLike.ofReal ∘ f ∘ hA.eigenvalues) :
      Matrix n n ℂ).IsHermitian :=
    Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun i ↦ by simp)
  simpa [Matrix.star_eq_conjTranspose] using
    Matrix.isHermitian_mul_mul_conjTranspose (hA.eigenvectorUnitary : Matrix n n ℂ) hdiag

private lemma toEuclideanLin_diagonal_basisFun (c : n → ℂ) (k : n) :
    Matrix.toEuclideanLin (Matrix.diagonal c) (EuclideanSpace.basisFun n ℂ k) =
      c k • EuclideanSpace.basisFun n ℂ k := by
  ext j
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal, PiLp.smul_apply,
    smul_eq_mul, EuclideanSpace.basisFun_apply, PiLp.ofLp_single, Pi.single_apply, mul_ite,
    mul_one, mul_zero]
  by_cases hjk : j = k <;> simp [hjk]

/-- On a real diagonal Hermitian matrix `diag(d)`, `hd.cfc f` equals `diag(f ∘ d)`. -/
theorem isHermitian_cfc_diagonal (d : n → ℝ)
    (hd : (Matrix.diagonal (fun i ↦ (d i : ℂ))).IsHermitian) (f : ℝ → ℝ) :
    hd.cfc f = Matrix.diagonal (fun i ↦ ((f (d i) : ℝ) : ℂ)) := by
  refine Matrix.toEuclideanLin.injective ((EuclideanSpace.basisFun n ℂ).toBasis.ext fun k ↦ ?_)
  have heig : Matrix.toEuclideanLin (Matrix.diagonal (fun i ↦ (d i : ℂ)))
      (EuclideanSpace.basisFun n ℂ k) = (d k : ℂ) • EuclideanSpace.basisFun n ℂ k :=
    toEuclideanLin_diagonal_basisFun (fun i ↦ (d i : ℂ)) k
  simp only [OrthonormalBasis.coe_toBasis]
  rw [← hd.cfc_eq f, hd.toEuclideanLin_cfc_apply_of_apply_eq_smul f heig,
    toEuclideanLin_diagonal_basisFun]
  rfl

/-- Closed-form spectral water-filling projection `traceBallProj P Y` onto `hermTraceBallCone n P`,
defined by applying `t ↦ max (t - spectralWaterLevel Y P) 0` via the Hermitian continuous
functional calculus. -/
@[expose] noncomputable def traceBallProj (P : ℝ) (Y : Matrix.HermFrobenius n) :
    Matrix.HermFrobenius n :=
  Matrix.HermFrobenius.ofIsHermitian
    (Y.isHermitian_toMatrix.cfc (fun t ↦ max (t - spectralWaterLevel Y P) 0))
    (isHermitian_cfc_complex Y.isHermitian_toMatrix _)

/-- Definitional unfolding of `Optimization.traceBallProj`. -/
theorem traceBallProj_def (P : ℝ) (Y : Matrix.HermFrobenius n) :
    traceBallProj P Y = Matrix.HermFrobenius.ofIsHermitian
      (Y.isHermitian_toMatrix.cfc (fun t ↦ max (t - spectralWaterLevel Y P) 0))
      (isHermitian_cfc_complex Y.isHermitian_toMatrix _) := rfl

/-- Underlying matrix of `Optimization.traceBallProj P Y`. -/
@[simp, grind =]
theorem toMatrix_traceBallProj (P : ℝ) (Y : Matrix.HermFrobenius n) :
    (traceBallProj P Y).toMatrix =
      Y.isHermitian_toMatrix.cfc (fun t ↦ max (t - spectralWaterLevel Y P) 0) := rfl

/-- When `∑ i, max (σ_i(Y)) 0 ≤ P`, `traceBallProj P Y` agrees with `posSemidefPart`. -/
theorem traceBallProj_eq_posSemidefPart_of_le {P : ℝ} {Y : Matrix.HermFrobenius n}
    (hle : ∑ i, max (Y.isHermitian_toMatrix.eigenvalues i) 0 ≤ P) :
    (traceBallProj P Y).toMatrix = Y.isHermitian_toMatrix.posSemidefPart := by
  have hγ : spectralWaterLevel Y P = 0 :=
    spectralWaterLevel_eq_zero_of_le ((spectralWaterSum_zero Y).symm ▸ hle)
  rw [toMatrix_traceBallProj, hγ, Y.isHermitian_toMatrix.posSemidefPart_def]
  simp only [sub_zero]

/-- Bundled `HermFrobenius` form of `traceBallProj_eq_posSemidefPart_of_le`. -/
theorem traceBallProj_eq_ofIsHermitian_posSemidefPart_of_le {P : ℝ} {Y : Matrix.HermFrobenius n}
    (hle : ∑ i, max (Y.isHermitian_toMatrix.eigenvalues i) 0 ≤ P) :
    traceBallProj P Y = Matrix.HermFrobenius.ofIsHermitian
      Y.isHermitian_toMatrix.posSemidefPart Y.isHermitian_toMatrix.isHermitian_posSemidefPart :=
  Matrix.HermFrobenius.toMatrix_injective (traceBallProj_eq_posSemidefPart_of_le hle)

/-- `Optimization.traceBallProj P Y` is always positive semidefinite. -/
theorem traceBallProj_toMatrix_posSemidef (P : ℝ) (Y : Matrix.HermFrobenius n) :
    (traceBallProj P Y).toMatrix.PosSemidef := by
  rw [toMatrix_traceBallProj, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    Matrix.star_eq_conjTranspose]
  refine Matrix.PosSemidef.mul_mul_conjTranspose_same ?_ _
  rw [Matrix.posSemidef_diagonal_iff]
  intro i
  change 0 ≤ ((max (Y.isHermitian_toMatrix.eigenvalues i - spectralWaterLevel Y P) 0 : ℝ) : ℂ)
  exact RCLike.ofReal_nonneg.mpr (le_max_right _ _)

/-- Real part of the trace of `traceBallProj P Y` equals
`spectralWaterSum Y (spectralWaterLevel Y P)`. -/
theorem trace_re_traceBallProj_eq_spectralWaterSum (P : ℝ) (Y : Matrix.HermFrobenius n) :
    ((traceBallProj P Y).toMatrix.trace).re = spectralWaterSum Y (spectralWaterLevel Y P) := by
  rw [toMatrix_traceBallProj, ← Y.isHermitian_toMatrix.cfc_eq,
    Y.isHermitian_toMatrix.trace_cfc, Complex.re_sum, spectralWaterSum_def]
  exact Finset.sum_congr rfl fun i _ ↦ Complex.ofReal_re _

/-- For `0 ≤ P`, `traceBallProj P Y` belongs to `hermTraceBallCone n P`. -/
theorem traceBallProj_mem {P : ℝ} (hP : 0 ≤ P) (Y : Matrix.HermFrobenius n) :
    traceBallProj P Y ∈ hermTraceBallCone n P :=
  ⟨traceBallProj_toMatrix_posSemidef P Y,
    (trace_re_traceBallProj_eq_spectralWaterSum P Y).symm ▸
      spectralWaterSum_spectralWaterLevel_le hP⟩

/-- The spectral water-filling projection of `0` is `0` for every `P`. -/
@[simp]
theorem traceBallProj_zero_right (P : ℝ) :
    traceBallProj P (0 : Matrix.HermFrobenius n) = 0 := by
  have heig : (0 : Matrix.HermFrobenius n).isHermitian_toMatrix.eigenvalues = 0 :=
    ((0 : Matrix.HermFrobenius n).isHermitian_toMatrix.eigenvalues_eq_zero_iff).mpr rfl
  have hsum0 : spectralWaterSum (0 : Matrix.HermFrobenius n) 0 = 0 := by
    rw [spectralWaterSum_zero, heig]
    simp
  have hsum_le : spectralWaterSum (0 : Matrix.HermFrobenius n)
      (spectralWaterLevel (0 : Matrix.HermFrobenius n) P) ≤ 0 :=
    (spectralWaterSum_antitone _ (spectralWaterLevel_nonneg _ P)).trans_eq hsum0
  have hmem : traceBallProj P (0 : Matrix.HermFrobenius n) ∈ hermTraceBallCone n 0 :=
    ⟨traceBallProj_toMatrix_posSemidef P 0,
      (trace_re_traceBallProj_eq_spectralWaterSum P (0 : Matrix.HermFrobenius n)).symm ▸ hsum_le⟩
  rwa [hermTraceBallCone_zero, Set.mem_singleton_iff] at hmem

/-- At trace cap `P = 0`, `traceBallProj 0 Y = 0` for every `Y`. -/
@[simp]
theorem traceBallProj_zero_cap (Y : Matrix.HermFrobenius n) :
    traceBallProj 0 Y = 0 := by
  have hmem := traceBallProj_mem le_rfl Y
  rw [hermTraceBallCone_zero, Set.mem_singleton_iff] at hmem
  exact hmem

/-- **Obtuse-angle variational inequality** for `Optimization.traceBallProj`: for every
`Z ∈ hermTraceBallCone n P` (which automatically entails `0 ≤ P`),
`⟪Y - traceBallProj P Y, Z - traceBallProj P Y⟫_ℝ ≤ 0`. -/
theorem inner_sub_traceBallProj_nonpos {P : ℝ} (Y : Matrix.HermFrobenius n)
    {Z : Matrix.HermFrobenius n} (hZ : Z ∈ hermTraceBallCone n P) :
    ⟪Y - traceBallProj P Y, Z - traceBallProj P Y⟫_ℝ ≤ 0 := by
  -- Step 1: Spectral factorization of `Y - X` and `Z - X` in the eigenbasis `U` of `Y`.
  have hP : 0 ≤ P := (hermTraceBallCone_nonempty_iff n P).mp ⟨Z, hZ⟩
  set X := traceBallProj P Y
  set γ := spectralWaterLevel Y P
  set σ := Y.isHermitian_toMatrix.eigenvalues
  set U := Y.isHermitian_toMatrix.eigenvectorUnitary
  let u : Matrix n n ℂ := (U : Matrix n n ℂ)
  have hu_mul : u * uᴴ = 1 := by
    simpa [u, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self U
  have hu_mul' : uᴴ * u = 1 := by
    simpa [u, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self U
  let d₁ : n → ℝ := fun i ↦ σ i - max (σ i - γ) 0
  let d₂ : n → ℝ := fun i ↦ max (σ i - γ) 0
  let D₁ : Matrix n n ℂ := Matrix.diagonal (fun i ↦ (d₁ i : ℂ))
  let D₂ : Matrix n n ℂ := Matrix.diagonal (fun i ↦ (d₂ i : ℂ))
  let Z' : Matrix n n ℂ := uᴴ * Z.toMatrix * u
  have hY_spec : Y.toMatrix = u * Matrix.diagonal (fun i ↦ (σ i : ℂ)) * uᴴ := by
    simpa [u, σ, U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def, Matrix.mul_assoc] using Y.isHermitian_toMatrix.spectral_theorem
  have hX_spec : X.toMatrix = u * D₂ * uᴴ := by
    simp [X, D₂, d₂, u, σ, γ, U, toMatrix_traceBallProj, Matrix.IsHermitian.cfc,
      Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
      Matrix.mul_assoc]
  have hYX : (Y - X).toMatrix = u * D₁ * uᴴ := by
    rw [map_sub, hY_spec, hX_spec, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 1; congr 1
    ext i j
    by_cases hij : i = j
    · subst hij; simp [D₁, D₂, d₁, d₂]
    · simp [D₁, D₂, hij]
  have hZX : (Z - X).toMatrix = u * (Z' - D₂) * uᴴ := by
    rw [map_sub, hX_spec]
    have hZ_conj : u * Z' * uᴴ = Z.toMatrix := by
      calc u * (uᴴ * Z.toMatrix * u) * uᴴ
          = (u * uᴴ) * Z.toMatrix * (u * uᴴ) := by simp only [Matrix.mul_assoc]
        _ = Z.toMatrix := by rw [hu_mul, Matrix.one_mul, Matrix.mul_one]
    conv_lhs => rw [← hZ_conj]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
  -- Step 2: Diagonalize the real Frobenius inner product `⟪Y - X, Z - X⟫_ℝ`.
  have hinner : ⟪Y - X, Z - X⟫_ℝ = ∑ i, d₁ i * ((Z' i i).re - d₂ i) := by
    rw [Matrix.HermFrobenius.inner_eq_re_trace_mul, hYX, hZX]
    have hprod : (u * D₁ * uᴴ) * (u * (Z' - D₂) * uᴴ) = u * (D₁ * (Z' - D₂)) * uᴴ := by
      calc (u * D₁ * uᴴ) * (u * (Z' - D₂) * uᴴ)
          = u * D₁ * (uᴴ * u) * (Z' - D₂) * uᴴ := by simp only [Matrix.mul_assoc]
        _ = u * (D₁ * (Z' - D₂)) * uᴴ := by
            rw [hu_mul', Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hprod, Matrix.trace_mul_cycle, hu_mul', Matrix.one_mul]
    rw [Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, D₁, Matrix.diagonal_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.sub_apply, D₂]
    rw [Complex.re_ofReal_mul, Complex.sub_re, Complex.ofReal_re]
  -- Step 3: Positivity and trace bound for `Z' = Uᴴ * Z * U`.
  have hZ'_psd : Z'.PosSemidef := hZ.1.conjTranspose_mul_mul_same u
  have hZ'_diag : ∀ i, 0 ≤ (Z' i i).re := fun i ↦ (RCLike.nonneg_iff.mp hZ'_psd.diag_nonneg).1
  have hZ'_tr : ∑ i, (Z' i i).re = (Z.toMatrix.trace).re := by
    have htr : Z'.trace = Z.toMatrix.trace := by
      rw [show Z' = uᴴ * Z.toMatrix * u from rfl, Matrix.trace_mul_cycle, hu_mul, Matrix.one_mul]
    rw [← htr, Matrix.trace, Complex.re_sum]
    rfl
  -- Step 4: Termwise water-filling bound and complementary slackness.
  have hterm : ∀ i, d₁ i * ((Z' i i).re - d₂ i) ≤ γ * ((Z' i i).re - d₂ i) := fun i ↦ by
    dsimp only [d₁, d₂]
    rcases le_or_gt (σ i) γ with hle | hgt
    · have h0 : max (σ i - γ) 0 = 0 := max_eq_right (sub_nonpos.mpr hle)
      rw [h0, sub_zero, sub_zero]
      exact mul_le_mul_of_nonneg_right hle (hZ'_diag i)
    · have hpos : max (σ i - γ) 0 = σ i - γ := max_eq_left (sub_nonneg.mpr hgt.le)
      rw [hpos, show σ i - (σ i - γ) = γ by ring]
  have hγ_nn : 0 ≤ γ := spectralWaterLevel_nonneg Y P
  have hcs : γ * (P - spectralWaterSum Y γ) = 0 :=
    spectralWaterLevel_mul_sub_spectralWaterSum_eq_zero Y hP
  calc ⟪Y - X, Z - X⟫_ℝ
      = ∑ i, d₁ i * ((Z' i i).re - d₂ i) := hinner
    _ ≤ ∑ i, γ * ((Z' i i).re - d₂ i) := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = γ * (∑ i, (Z' i i).re - ∑ i, d₂ i) := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    _ ≤ γ * (P - spectralWaterSum Y γ) := by
        refine mul_le_mul_of_nonneg_left (sub_le_sub (hZ'_tr ▸ hZ.2) le_rfl) hγ_nn
    _ = 0 := hcs

/-- Identification of `traceBallProj P Y` with `Optimization.metricProj (hermTraceBallCone n P) Y`
for `0 ≤ P`. -/
theorem traceBallProj_eq_metricProj {P : ℝ} (hP : 0 ≤ P) (Y : Matrix.HermFrobenius n) :
    traceBallProj P Y = Optimization.metricProj (hermTraceBallCone n P) Y :=
  (Optimization.eq_metricProj_iff ((hermTraceBallCone_nonempty_iff n P).mpr hP)
    (isClosed_hermTraceBallCone n P) (convex_hermTraceBallCone n P)).mpr
      ⟨traceBallProj_mem hP Y, fun _ hZ ↦ inner_sub_traceBallProj_nonpos Y hZ⟩

/-- Identification of `traceBallProj P Y` with `GameTheory.hilbertProjection` for `0 ≤ P`. -/
theorem traceBallProj_eq_hilbertProjection {P : ℝ} (hP : 0 ≤ P) (Y : Matrix.HermFrobenius n) :
    traceBallProj P Y = GameTheory.hilbertProjection (hermTraceBallCone n P)
      ((hermTraceBallCone_nonempty_iff n P).mpr hP) (isClosed_hermTraceBallCone n P).isComplete
      (convex_hermTraceBallCone n P) Y :=
  (traceBallProj_eq_metricProj hP Y).trans
    (Optimization.metricProj_eq_hilbertProjection ((hermTraceBallCone_nonempty_iff n P).mpr hP)
      (isClosed_hermTraceBallCone n P) (convex_hermTraceBallCone n P) Y)

/-- Points already in `hermTraceBallCone n P` are fixed by `traceBallProj P`. -/
theorem traceBallProj_eq_self {P : ℝ} {Y : Matrix.HermFrobenius n}
    (hY : Y ∈ hermTraceBallCone n P) :
    traceBallProj P Y = Y := by
  have hP : 0 ≤ P := (hermTraceBallCone_nonempty_iff n P).mp ⟨Y, hY⟩
  rw [traceBallProj_eq_metricProj hP Y, Optimization.metricProj_eq_self hY]

/-- Fixed-point characterization of `hermTraceBallCone n P` for `0 ≤ P`. -/
theorem traceBallProj_eq_self_iff {P : ℝ} (hP : 0 ≤ P) {Y : Matrix.HermFrobenius n} :
    traceBallProj P Y = Y ↔ Y ∈ hermTraceBallCone n P := by
  rw [traceBallProj_eq_metricProj hP Y]
  exact Optimization.metricProj_eq_self_iff ((hermTraceBallCone_nonempty_iff n P).mpr hP)
    (isClosed_hermTraceBallCone n P) (convex_hermTraceBallCone n P)

/-- Idempotence of `Optimization.traceBallProj P`, unconditionally for all `P : ℝ`. -/
@[simp, grind =]
theorem traceBallProj_idem (P : ℝ) (Y : Matrix.HermFrobenius n) :
    traceBallProj P (traceBallProj P Y) = traceBallProj P Y := by
  by_cases hP : 0 ≤ P
  · exact traceBallProj_eq_self (traceBallProj_mem hP Y)
  · apply Matrix.HermFrobenius.toMatrix_injective
    have hγ : spectralWaterLevel (traceBallProj P Y) P = 0 := by
      rw [spectralWaterLevel_def]; exact dite_eq_right fun h ↦ hP h.1
    have hsub : (fun t : ℝ ↦ max (t - 0) 0) = (fun t : ℝ ↦ max t 0) := by
      ext t; simp only [sub_zero]
    rw [toMatrix_traceBallProj, hγ, hsub, ← Matrix.IsHermitian.posSemidefPart_def]
    exact Matrix.IsHermitian.posSemidefPart_eq_self_of_posSemidef
      (traceBallProj_toMatrix_posSemidef P Y)

/-- Firm non-expansiveness of `traceBallProj P` for `0 ≤ P`. -/
theorem norm_traceBallProj_sub_sq_le_inner {P : ℝ} (hP : 0 ≤ P)
    (Y₁ Y₂ : Matrix.HermFrobenius n) :
    ‖traceBallProj P Y₁ - traceBallProj P Y₂‖ ^ 2 ≤
      ⟪Y₁ - Y₂, traceBallProj P Y₁ - traceBallProj P Y₂⟫_ℝ := by
  rw [traceBallProj_eq_metricProj hP Y₁, traceBallProj_eq_metricProj hP Y₂]
  exact Optimization.norm_metricProj_sub_sq_le_inner (hermTraceBallCone n P) Y₁ Y₂

/-- Global `1`-Lipschitz continuity of `traceBallProj P`, unconditionally for all `P : ℝ`. -/
theorem lipschitzWith_one_traceBallProj (P : ℝ) :
    LipschitzWith 1 (traceBallProj (n := n) P) := by
  by_cases hP : 0 ≤ P
  · rw [show traceBallProj (n := n) P = Optimization.metricProj (hermTraceBallCone n P) from
      funext (traceBallProj_eq_metricProj hP)]
    exact Optimization.lipschitzWith_one_metricProj (hermTraceBallCone n P)
  · open scoped Matrix.Norms.Frobenius in
    rw [lipschitzWith_iff_dist_le_mul]
    intro Y₁ Y₂
    have hproj (Y : Matrix.HermFrobenius n) :
        (traceBallProj P Y).toMatrix = Y.isHermitian_toMatrix.posSemidefPart := by
      have hγ : spectralWaterLevel Y P = 0 := by
        rw [spectralWaterLevel_def]; exact dite_eq_right fun h ↦ hP h.1
      rw [toMatrix_traceBallProj, hγ, Y.isHermitian_toMatrix.posSemidefPart_def]
      simp only [sub_zero]
    simp only [NNReal.coe_one, one_mul, dist_eq_norm]
    change ‖(traceBallProj P Y₁ - traceBallProj P Y₂).toMatrix‖ ≤ ‖(Y₁ - Y₂).toMatrix‖
    rw [map_sub, map_sub, hproj Y₁, hproj Y₂]
    exact Y₁.isHermitian_toMatrix.frobenius_norm_posSemidefPart_sub_le Y₂.isHermitian_toMatrix

/-- Continuity of `Optimization.traceBallProj P`. -/
theorem continuous_traceBallProj (P : ℝ) : Continuous (traceBallProj (n := n) P) :=
  (lipschitzWith_one_traceBallProj P).continuous

/-- Global non-expansiveness `‖traceBallProj P Y₁ - traceBallProj P Y₂‖ ≤ ‖Y₁ - Y₂‖`. -/
theorem norm_traceBallProj_sub_le (P : ℝ) (Y₁ Y₂ : Matrix.HermFrobenius n) :
    ‖traceBallProj P Y₁ - traceBallProj P Y₂‖ ≤ ‖Y₁ - Y₂‖ := by
  simpa [dist_eq_norm] using (lipschitzWith_one_traceBallProj P).dist_le_mul Y₁ Y₂

/-- Pythagorean inequality for `traceBallProj`: for every `Z ∈ hermTraceBallCone n P`,
`‖Y - traceBallProj P Y‖ ^ 2 + ‖traceBallProj P Y - Z‖ ^ 2 ≤ ‖Y - Z‖ ^ 2`. -/
theorem norm_traceBallProj_sub_sq_add_le {P : ℝ} (Y : Matrix.HermFrobenius n)
    {Z : Matrix.HermFrobenius n} (hZ : Z ∈ hermTraceBallCone n P) :
    ‖Y - traceBallProj P Y‖ ^ 2 + ‖traceBallProj P Y - Z‖ ^ 2 ≤ ‖Y - Z‖ ^ 2 := by
  set X := traceBallProj P Y
  have hexp : ‖Y - Z‖ ^ 2 =
      ‖Y - X‖ ^ 2 - 2 * ⟪Y - X, Z - X⟫_ℝ + ‖X - Z‖ ^ 2 := by
    rw [show Y - Z = (Y - X) - (Z - X) by abel, norm_sub_sq_real, norm_sub_rev Z X]
  linarith [inner_sub_traceBallProj_nonpos Y hZ]

/-- Best-approximation property: `‖Y - traceBallProj P Y‖ ≤ ‖Y - Z‖` for all
`Z ∈ hermTraceBallCone n P`. -/
theorem norm_sub_traceBallProj_le {P : ℝ} (Y : Matrix.HermFrobenius n)
    {Z : Matrix.HermFrobenius n} (hZ : Z ∈ hermTraceBallCone n P) :
    ‖Y - traceBallProj P Y‖ ≤ ‖Y - Z‖ :=
  le_of_sq_le_sq
    ((le_add_of_nonneg_right (sq_nonneg _)).trans (norm_traceBallProj_sub_sq_add_le Y hZ))
    (norm_nonneg _)

/-- Uniqueness of the best Frobenius approximation in `hermTraceBallCone n P`. -/
theorem norm_sub_eq_norm_sub_traceBallProj_iff {P : ℝ} (Y : Matrix.HermFrobenius n)
    {Z : Matrix.HermFrobenius n} (hZ : Z ∈ hermTraceBallCone n P) :
    ‖Y - Z‖ = ‖Y - traceBallProj P Y‖ ↔ Z = traceBallProj P Y := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  have hpyth := norm_traceBallProj_sub_sq_add_le Y hZ
  rw [heq] at hpyth
  have hsq0 : ‖traceBallProj P Y - Z‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))).symm

/-- Closed-form matrix expression of `traceBallProj` on any real diagonal Hermitian matrix. -/
theorem toMatrix_traceBallProj_diagonal (P : ℝ) (d : n → ℝ)
    (hd : (Matrix.diagonal (fun i ↦ (d i : ℂ))).IsHermitian) :
    (traceBallProj P (Matrix.HermFrobenius.ofIsHermitian
      (Matrix.diagonal (fun i ↦ (d i : ℂ))) hd)).toMatrix =
      Matrix.diagonal (fun i ↦ ((max (d i - spectralWaterLevel
        (Matrix.HermFrobenius.ofIsHermitian (Matrix.diagonal (fun i ↦ (d i : ℂ))) hd) P)
          0 : ℝ) : ℂ)) := by
  rw [toMatrix_traceBallProj]
  exact isHermitian_cfc_diagonal d hd _

end TraceBallProjection

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Every real diagonal complex matrix is Hermitian. -/
theorem isHermitian_real_diagonal {n : Type*} [DecidableEq n] (d : n → ℝ) :
    (Matrix.diagonal (fun i ↦ (d i : ℂ))).IsHermitian :=
  Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun i ↦ by simp)

/-- Concrete `Fin 2` indefinite and trace-exceeding non-vacuity witness:
for `Y = diag(3, -1)` and trace cap `P = 1`, `Y ∉ hermTraceBallCone (Fin 2) 1`, the dual water
level is `spectralWaterLevel Y 1 = 2`, the closed-form spectral projection is
`traceBallProj 1 Y = diag(1, 0) ∈ hermTraceBallCone (Fin 2) 1`, it agrees with
`Optimization.metricProj (hermTraceBallCone (Fin 2) 1) Y`, and it differs strictly from the
unbounded PSD projection `posSemidefPart = diag(3, 0)`. -/
theorem traceBallProj_fin_two_indefinite_witness :
    let d : Fin 2 → ℝ := ![3, -1]
    let dProj : Fin 2 → ℝ := ![1, 0]
    let Y := Matrix.HermFrobenius.ofIsHermitian
      (Matrix.diagonal (fun i ↦ (d i : ℂ))) (isHermitian_real_diagonal d)
    let X := Matrix.HermFrobenius.ofIsHermitian
      (Matrix.diagonal (fun i ↦ (dProj i : ℂ))) (isHermitian_real_diagonal dProj)
    Y ∉ hermTraceBallCone (Fin 2) 1 ∧
      spectralWaterLevel Y 1 = 2 ∧
      traceBallProj 1 Y = X ∧
      traceBallProj 1 Y = Optimization.metricProj (hermTraceBallCone (Fin 2) 1) Y ∧
      X ∈ hermTraceBallCone (Fin 2) 1 ∧
      Y.isHermitian_toMatrix.posSemidefPart ≠ (traceBallProj 1 Y).toMatrix := by
  intro d dProj Y X
  have hY_not : Y ∉ hermTraceBallCone (Fin 2) 1 := by
    intro hmem
    have h1 : (0 : ℝ) ≤ (Y.toMatrix 1 1).re :=
      (RCLike.nonneg_iff.mp (hmem.1.diag_nonneg (i := 1))).1
    norm_num [Y, Matrix.HermFrobenius.toMatrix_ofIsHermitian, d] at h1
  have hsum2 : spectralWaterSum Y 2 = 1 := by
    rw [spectralWaterSum_ofIsHermitian_diagonal d (isHermitian_real_diagonal d) 2,
      Fin.sum_univ_two]
    norm_num [d]
  have hγ : spectralWaterLevel Y 1 = 2 :=
    spectralWaterLevel_eq_of_spectralWaterSum_eq zero_lt_one (by norm_num) hsum2
  have hproj : traceBallProj 1 Y = X := by
    apply Matrix.HermFrobenius.toMatrix_injective
    rw [toMatrix_traceBallProj_diagonal 1 d (isHermitian_real_diagonal d), hγ]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [X, Matrix.HermFrobenius.toMatrix_ofIsHermitian, d, dProj] <;> norm_num
  have hmetric : traceBallProj 1 Y = Optimization.metricProj (hermTraceBallCone (Fin 2) 1) Y :=
    traceBallProj_eq_metricProj zero_le_one Y
  have hXmem : X ∈ hermTraceBallCone (Fin 2) 1 := hproj ▸ traceBallProj_mem zero_le_one Y
  have hne_psd : Y.isHermitian_toMatrix.posSemidefPart ≠ (traceBallProj 1 Y).toMatrix := by
    intro heq
    have hdiag : Y.isHermitian_toMatrix.posSemidefPart =
        Matrix.diagonal (fun i : Fin 2 ↦ ((max (d i) 0 : ℝ) : ℂ)) :=
      isHermitian_cfc_diagonal d (isHermitian_real_diagonal d) (fun t ↦ max t 0)
    have h00 := congrFun (congrFun (hproj ▸ hdiag ▸ heq) 0) 0
    simp [X, d, dProj] at h00
  exact ⟨hY_not, hγ, hproj, hmetric, hXmem, hne_psd⟩

/-- Negative feasibility witness: for any finite index type `n` and `P < 0`,
`hermTraceBallCone n P = ∅`; in particular `hermTraceBallCone (Fin 2) (-1) = ∅`. -/
theorem hermTraceBallCone_empty_of_neg_witness (n : Type*) [Fintype n] {P : ℝ} (hP : P < 0) :
    hermTraceBallCone n P = ∅ ∧ hermTraceBallCone (Fin 2) (-1) = ∅ :=
  ⟨hermTraceBallCone_eq_empty_of_neg n hP,
    hermTraceBallCone_eq_empty_of_neg (Fin 2) (by norm_num)⟩

/-- Sharpness witness separating `traceBallProj` from `posSemidefPart` on PSD inputs:
for `Y = diag(2, 2)` and `P = 1`, `Y ∈ ProperCone.hermPsdCone (Fin 2)`, `posSemidefPart Y = Y`
has trace `4 > 1`, `spectralWaterLevel Y 1 = 3 / 2`, `traceBallProj 1 Y = diag(1 / 2, 1 / 2)`
has trace `1`, and `posSemidefPart Y ≠ (traceBallProj 1 Y).toMatrix`. -/
theorem posSemidefPart_ne_traceBallProj_fin_two_witness :
    let d : Fin 2 → ℝ := ![2, 2]
    let dProj : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let Y := Matrix.HermFrobenius.ofIsHermitian
      (Matrix.diagonal (fun i ↦ (d i : ℂ))) (isHermitian_real_diagonal d)
    Y ∈ ProperCone.hermPsdCone (Fin 2) ∧
      Y ∉ hermTraceBallCone (Fin 2) 1 ∧
      Y.isHermitian_toMatrix.posSemidefPart = Y.toMatrix ∧
      (1 : ℝ) < (Y.isHermitian_toMatrix.posSemidefPart.trace).re ∧
      spectralWaterLevel Y 1 = 3 / 2 ∧
      (traceBallProj 1 Y).toMatrix = Matrix.diagonal (fun i ↦ (dProj i : ℂ)) ∧
      Y.isHermitian_toMatrix.posSemidefPart ≠ (traceBallProj 1 Y).toMatrix := by
  intro d dProj Y
  have hY_psd : Y ∈ ProperCone.hermPsdCone (Fin 2) := by
    rw [ProperCone.mem_hermPsdCone_iff]
    change (Matrix.diagonal (fun i ↦ (d i : ℂ))).PosSemidef
    rw [Matrix.posSemidef_diagonal_iff]
    intro i; fin_cases i <;> simp [d]
  have hpsd_eq : Y.isHermitian_toMatrix.posSemidefPart = Y.toMatrix :=
    Matrix.IsHermitian.posSemidefPart_eq_self_of_posSemidef hY_psd
  have htr : (1 : ℝ) < (Y.isHermitian_toMatrix.posSemidefPart.trace).re := by
    rw [hpsd_eq]
    norm_num [Y, Matrix.HermFrobenius.toMatrix_ofIsHermitian, Matrix.trace, Fin.sum_univ_two, d]
  have hY_not : Y ∉ hermTraceBallCone (Fin 2) 1 := by
    intro hmem
    have hle := hmem.2
    rw [← hpsd_eq] at hle
    linarith
  have hsum : spectralWaterSum Y (3 / 2) = 1 := by
    rw [spectralWaterSum_ofIsHermitian_diagonal d (isHermitian_real_diagonal d) (3 / 2),
      Fin.sum_univ_two]
    norm_num [d]
  have hγ : spectralWaterLevel Y 1 = 3 / 2 :=
    spectralWaterLevel_eq_of_spectralWaterSum_eq zero_lt_one (by norm_num) hsum
  have hproj : (traceBallProj 1 Y).toMatrix = Matrix.diagonal (fun i ↦ (dProj i : ℂ)) := by
    rw [toMatrix_traceBallProj_diagonal 1 d (isHermitian_real_diagonal d), hγ]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [d, dProj] <;> norm_num
  have hne : Y.isHermitian_toMatrix.posSemidefPart ≠ (traceBallProj 1 Y).toMatrix := by
    intro heq
    have h00 := congrFun (congrFun (hpsd_eq ▸ hproj ▸ heq) 0) 0
    norm_num [Y, Matrix.HermFrobenius.toMatrix_ofIsHermitian, d, dProj] at h00
  exact ⟨hY_psd, hY_not, hpsd_eq, htr, hγ, hproj, hne⟩

end Witnesses

end Optimization
