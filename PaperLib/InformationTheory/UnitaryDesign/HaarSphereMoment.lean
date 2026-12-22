module

public import PaperLib.InformationTheory.QuantumEntropy.Multipartite
public import Mathlib.Combinatorics.Enumerative.Stirling
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.GroupTheory.Perm.OrbitCount.Basic
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Power
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.Topology.Algebra.UnitaryGroup

import Mathlib.GroupTheory.Perm.Fin
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Chi.Moments
import TauCeti.Probability.Distributions.Uniform.Sphere.Circle
import TauCeti.Topology.Instances.Matrix

/-!
# Replica Permutations, Symmetric Subspace Projectors, and Complex Unit-Sphere Haar Moments

Combinatorial and analytic theory of the `k`-fold tensor-power symmetric subspace on `Fin k → d`
and exact `k`-th moments of `TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ d)`.

## Main declarations
* `Matrix.replicaPerm`, `Matrix.symSubspaceDim`, `Matrix.symSubspaceProj`,
  `Matrix.haarStateMoment`: replica permutation unitaries, symmetric-subspace dimension
  `Nat.choose (D + k - 1) k`, orthogonal symmetric projector, and normalized Haar pure-state
  `k`-th moment operator, with Kronecker intertwining and `ℓ²` operator-norm identities.
* `Matrix.trace_replicaPerm_mul_piKronecker_const`,
  `Matrix.trace_replicaPerm_mul_piKronecker_const_nonneg_of_posSemidef`,
  `Matrix.trace_replicaPerm_eq_card_pow_orbitCount`, `Matrix.card_perm_orbitCount_eq_stirlingFirst`,
  `Matrix.sum_perm_pow_orbitCount`, `Matrix.sum_perm_real_pow_orbitCount`,
  `Matrix.trace_symSubspaceProj`, `Matrix.trace_haarStateMoment`, `Matrix.card_perm_cayleyDist_le`:
  cycle-contraction traces, Stirling rising-factorial identities, and Cayley-distance bounds.
* `Matrix.integral_uniformSphereMeasure_tensorPower_pureState`,
  `Matrix.map_unitaryGroup_apply_eq_uniformSphereMeasure`,
  `Matrix.integral_unitaryGroup_apply_eq_uniformSphereMeasure`,
  `Matrix.haarStateMoment_fin_two_witness`: exact complex unit-sphere Haar `k`-th moment theorem,
  unitary-group orbit pushforward, and concrete `Fin 2` witness.

## References

* Wai-Keong Mok, Tobias Haug, Wen Wei Ho, John Preskill, *Nature is stingy: Universality of
  Scrooge ensembles in quantum many-body systems*, arXiv:2601.00266 (2026) (source licensed
  under CC BY 4.0).
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Metric
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder ENNReal

namespace Matrix

/-! ### 1. Replica permutation matrices, symmetric subspace projector, and Haar state moment -/

section ReplicaPerm
variable {d : Type*} [DecidableEq d]

/-- Replica permutation matrix on `Fin k → d` with `(I, J)` entry `1` if `I ∘ π = J`, else `0`. -/
def replicaPerm {k : ℕ} (π : Equiv.Perm (Fin k)) : Matrix (Fin k → d) (Fin k → d) ℂ :=
  Matrix.of fun I J ↦ if (fun r ↦ I (π r)) = J then 1 else 0

/-- Definitional expansion of `Matrix.replicaPerm`. -/
theorem replicaPerm_def {k : ℕ} (π : Equiv.Perm (Fin k)) :
    replicaPerm (d := d) π = Matrix.of fun I J ↦ if (fun r ↦ I (π r)) = J then 1 else 0 := by rfl

/-- Entrywise evaluation of `Matrix.replicaPerm`. -/
@[simp, grind =] theorem replicaPerm_apply {k : ℕ} (π : Equiv.Perm (Fin k)) (I J : Fin k → d) :
    replicaPerm (d := d) π I J = if (fun r ↦ I (π r)) = J then 1 else 0 := by rfl

/-- The replica permutation matrix of the identity permutation is `1`. -/
@[simp] theorem replicaPerm_one (k : ℕ) : replicaPerm (d := d) (1 : Equiv.Perm (Fin k)) = 1 := by
  ext I J; simp [Matrix.one_apply]; rfl

/-- Conjugate transposition inverts the permutation of `Matrix.replicaPerm`. -/
@[simp] theorem conjTranspose_replicaPerm {k : ℕ} (π : Equiv.Perm (Fin k)) :
    (replicaPerm (d := d) π)ᴴ = replicaPerm (d := d) π⁻¹ := by
  ext I J
  have hiff : ((fun r ↦ J (π r)) = I) ↔ ((fun r ↦ I (π⁻¹ r)) = J) :=
    ⟨fun h ↦ funext fun r ↦ by rw [← h]; simp, fun h ↦ funext fun r ↦ by rw [← h]; simp⟩
  simp [conjTranspose_apply, hiff]

variable [Fintype d]

/-- Multiplication of replica permutation matrices composes permutations. -/
theorem replicaPerm_mul {k : ℕ} (π₁ π₂ : Equiv.Perm (Fin k)) :
    replicaPerm (d := d) π₁ * replicaPerm (d := d) π₂ = replicaPerm (d := d) (π₁ * π₂) := by
  ext I J; simp only [Matrix.mul_apply, replicaPerm_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Equiv.Perm.mul_apply]; rfl

/-- Multiplying a replica permutation matrix by its inverse permutation gives `1`. -/
@[simp] theorem replicaPerm_mul_inv {k : ℕ} (π : Equiv.Perm (Fin k)) :
    replicaPerm (d := d) π * replicaPerm (d := d) π⁻¹ = 1 := by
  rw [replicaPerm_mul, mul_inv_cancel, replicaPerm_one]

/-- Multiplying the inverse replica permutation matrix by `replicaPerm π` gives `1`. -/
@[simp] theorem replicaPerm_inv_mul {k : ℕ} (π : Equiv.Perm (Fin k)) :
    replicaPerm (d := d) π⁻¹ * replicaPerm (d := d) π = 1 := by
  rw [replicaPerm_mul, inv_mul_cancel, replicaPerm_one]

/-- Every replica permutation matrix belongs to `Matrix.unitaryGroup (Fin k → d) ℂ`. -/
theorem replicaPerm_mem_unitaryGroup {k : ℕ} (π : Equiv.Perm (Fin k)) :
    replicaPerm (d := d) π ∈ Matrix.unitaryGroup (Fin k → d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_replicaPerm,
    replicaPerm_mul_inv]

/-- Entrywise evaluation of `replicaPerm π * piKronecker A`. -/
theorem replicaPerm_mul_piKronecker_apply {k : ℕ} (π : Equiv.Perm (Fin k))
    (A : Fin k → Matrix d d ℂ) (I J : Fin k → d) :
    (replicaPerm (d := d) π * piKronecker A) I J = ∏ r : Fin k, A r (I (π r)) (J r) := by
  simp [Matrix.mul_apply, piKronecker_apply]

/-- Trace formula for `replicaPerm π * piKronecker A`. -/
theorem trace_replicaPerm_mul_piKronecker {k : ℕ} (π : Equiv.Perm (Fin k))
    (A : Fin k → Matrix d d ℂ) :
    (replicaPerm (d := d) π * piKronecker A).trace =
      ∑ I : Fin k → d, ∏ r : Fin k, A r (I (π r)) (I r) := by
  simp [trace, diag_apply, replicaPerm_mul_piKronecker_apply]

/-- Rectangular intertwining of Kronecker powers with replica permutation matrices. -/
theorem kroneckerPower_mul_replicaPerm {dA dB : Type*} [Fintype dA] [DecidableEq dA]
    [Fintype dB] [DecidableEq dB] {k : ℕ} (M : Matrix dA dB ℂ) (π : Equiv.Perm (Fin k)) :
    M.kroneckerPower (Fin k) * replicaPerm (d := dB) π =
      replicaPerm (d := dA) π * M.kroneckerPower (Fin k) := by
  ext I J
  have hiff (K : Fin k → dB) : ((fun r ↦ K (π r)) = J) ↔ K = (fun r ↦ J (π⁻¹ r)) :=
    ⟨fun h ↦ funext fun r ↦ by rw [← h]; simp, fun h ↦ funext fun r ↦ by rw [h]; simp⟩
  simp only [Matrix.mul_apply, kroneckerPower_apply, replicaPerm_apply, mul_ite, mul_one, mul_zero,
    ite_mul, one_mul, zero_mul, hiff, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Finset.sum_ite_eq]
  exact (Equiv.prod_comp π (fun r ↦ M (I r) (J (π⁻¹ r)))).symm.trans <|
    Finset.prod_congr rfl fun r _ ↦ by simp

/-- Every replica permutation matrix commutes with every `k`-fold Kronecker power. -/
theorem commute_replicaPerm_kroneckerPower {k : ℕ} (π : Equiv.Perm (Fin k)) (A : Matrix d d ℂ) :
    replicaPerm (d := d) π * piKronecker (fun _ : Fin k ↦ A) =
      piKronecker (fun _ : Fin k ↦ A) * replicaPerm (d := d) π := by
  rw [show piKronecker (fun _ : Fin k ↦ A) = A.kroneckerPower (Fin k) by ext I J; simp]
  exact (kroneckerPower_mul_replicaPerm A π).symm
end ReplicaPerm

section SymSubspaceDim
/-- Dimension `Nat.choose (D + k - 1) k` of the `k`-fold symmetric subspace of `ℂ^D`. -/
def symSubspaceDim (D k : ℕ) : ℕ := Nat.choose (D + k - 1) k

/-- Definitional expansion of `Matrix.symSubspaceDim`. -/
theorem symSubspaceDim_def (D k : ℕ) : symSubspaceDim D k = Nat.choose (D + k - 1) k := by rfl

/-- The `0`-th symmetric subspace has dimension `1`. -/
@[simp, grind =] theorem symSubspaceDim_zero_right (D : ℕ) : symSubspaceDim D 0 = 1 := by
  simp [symSubspaceDim_def]

/-- The `1`-st symmetric subspace of `ℂ^D` has dimension `D`. -/
@[simp, grind =] theorem symSubspaceDim_one_right (D : ℕ) : symSubspaceDim D 1 = D := by
  simp [symSubspaceDim_def]

/-- For `1 ≤ D`, the symmetric subspace dimension is strictly positive. -/
theorem symSubspaceDim_pos {D : ℕ} (hD : 1 ≤ D) (k : ℕ) : 0 < symSubspaceDim D k :=
  Nat.choose_pos (by omega)

/-- Rising-factorial identity `k! * symSubspaceDim D k = ∏ j < k, (D + j)`. -/
theorem factorial_mul_symSubspaceDim (D k : ℕ) :
    k.factorial * symSubspaceDim D k = ∏ j ∈ Finset.range k, (D + j) := by
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · cases k with
    | zero => simp
    | succ k =>
      simp only [symSubspaceDim_def, zero_add, Nat.add_sub_cancel,
        Nat.choose_eq_zero_of_lt (Nat.lt_succ_self k), mul_zero]
      exact (Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.succ_pos k)) rfl).symm
  · induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, ← ih, symSubspaceDim_def, symSubspaceDim_def, Nat.factorial_succ,
        show D + (k + 1) - 1 = D + k by omega]
      have h := Nat.add_one_mul_choose_eq (D + k - 1) k
      rw [show D + k - 1 + 1 = D + k by omega] at h
      calc _ = k.factorial * (Nat.choose (D + k) (k + 1) * (k + 1)) := by ring
        _ = k.factorial * Nat.choose (D + k - 1) k * (D + k) := by rw [← h]; ring

/-- Elementary lower bound `D ^ k ≤ k! * symSubspaceDim D k`. -/
theorem pow_le_factorial_mul_symSubspaceDim (D k : ℕ) :
    D ^ k ≤ k.factorial * symSubspaceDim D k := by
  rw [factorial_mul_symSubspaceDim]
  calc D ^ k = ∏ _j ∈ Finset.range k, D := by simp
    _ ≤ ∏ j ∈ Finset.range k, (D + j) := Finset.prod_le_prod fun j _ ↦ Nat.le_add_right D j
end SymSubspaceDim

section SymSubspaceProj
variable (d : Type*) [DecidableEq d]

/-- Orthogonal projector onto the `k`-fold symmetric subspace of `(Fin k → d) → ℂ`. -/
def symSubspaceProj (k : ℕ) : Matrix (Fin k → d) (Fin k → d) ℂ :=
  ((Nat.factorial k : ℂ)⁻¹) • ∑ π : Equiv.Perm (Fin k), replicaPerm (d := d) π

/-- Definitional expansion of `Matrix.symSubspaceProj`. -/
theorem symSubspaceProj_def (k : ℕ) :
    symSubspaceProj d k =
      ((Nat.factorial k : ℂ)⁻¹) • ∑ π : Equiv.Perm (Fin k), replicaPerm (d := d) π := by rfl

variable {d}

/-- Entrywise evaluation of `Matrix.symSubspaceProj`. -/
theorem symSubspaceProj_apply (k : ℕ) (I J : Fin k → d) :
    symSubspaceProj d k I J = ((Nat.factorial k : ℂ)⁻¹) *
      ∑ π : Equiv.Perm (Fin k), if (fun r ↦ I (π r)) = J then (1 : ℂ) else 0 := by
  simp [symSubspaceProj_def, Matrix.sum_apply, replicaPerm_apply]

/-- The symmetric subspace projector equals its conjugate transpose. -/
@[simp] theorem conjTranspose_symSubspaceProj (k : ℕ) :
    (symSubspaceProj d k)ᴴ = symSubspaceProj d k := by
  rw [symSubspaceProj_def, conjTranspose_smul, conjTranspose_sum]
  simp only [star_inv₀, RCLike.star_def, map_natCast, conjTranspose_replicaPerm]
  congr 1; exact Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin k))) (fun π ↦ replicaPerm (d := d) π)

/-- The symmetric subspace projector is Hermitian. -/
theorem isHermitian_symSubspaceProj (k : ℕ) : (symSubspaceProj d k).IsHermitian :=
  conjTranspose_symSubspaceProj k

/-- Left multiplication by any replica permutation absorbs into `symSubspaceProj`. -/
@[simp] theorem replicaPerm_mul_symSubspaceProj [Fintype d] {k : ℕ} (π : Equiv.Perm (Fin k)) :
    replicaPerm (d := d) π * symSubspaceProj d k = symSubspaceProj d k := by
  rw [symSubspaceProj_def, mul_smul_comm, Finset.mul_sum]; congr 1; simp_rw [replicaPerm_mul]
  exact Equiv.sum_comp (Equiv.mulLeft π) (fun σ ↦ replicaPerm (d := d) σ)

/-- Right multiplication by any replica permutation absorbs into `symSubspaceProj`. -/
@[simp] theorem symSubspaceProj_mul_replicaPerm [Fintype d] {k : ℕ} (π : Equiv.Perm (Fin k)) :
    symSubspaceProj d k * replicaPerm (d := d) π = symSubspaceProj d k := by
  rw [symSubspaceProj_def, smul_mul_assoc, Finset.sum_mul]; congr 1; simp_rw [replicaPerm_mul]
  exact Equiv.sum_comp (Equiv.mulRight π) (fun σ ↦ replicaPerm (d := d) σ)

/-- The symmetric subspace projector is idempotent. -/
@[simp] theorem symSubspaceProj_mul_self [Fintype d] (k : ℕ) :
    symSubspaceProj d k * symSubspaceProj d k = symSubspaceProj d k := by
  conv_lhs => arg 1; rw [symSubspaceProj_def]
  rw [smul_mul_assoc, Finset.sum_mul]; simp_rw [replicaPerm_mul_symSubspaceProj]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), one_smul]

/-- The symmetric subspace projector is positive semidefinite. -/
theorem posSemidef_symSubspaceProj [Finite d] (k : ℕ) : (symSubspaceProj d k).PosSemidef := by
  let _ := Fintype.ofFinite d
  rw [show symSubspaceProj d k = (symSubspaceProj d k)ᴴ * symSubspaceProj d k by
    rw [conjTranspose_symSubspaceProj, symSubspaceProj_mul_self]]
  exact posSemidef_conjTranspose_mul_self _

/-- Rectangular intertwining of Kronecker powers with symmetric subspace projectors. -/
theorem kroneckerPower_mul_symSubspaceProj {dA dB : Type*} [Fintype dA] [DecidableEq dA]
    [Fintype dB] [DecidableEq dB] (M : Matrix dA dB ℂ) (k : ℕ) :
    M.kroneckerPower (Fin k) * symSubspaceProj dB k =
      symSubspaceProj dA k * M.kroneckerPower (Fin k) := by
  rw [symSubspaceProj_def, symSubspaceProj_def, Matrix.mul_smul, Matrix.smul_mul]
  congr 1; rw [Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun π _ ↦ kroneckerPower_mul_replicaPerm M π

/-- The symmetric subspace projector commutes with every `k`-fold Kronecker power. -/
theorem commute_symSubspaceProj_piKronecker [Fintype d] (k : ℕ) (A : Matrix d d ℂ) :
    symSubspaceProj d k * piKronecker (fun _ : Fin k ↦ A) =
      piKronecker (fun _ : Fin k ↦ A) * symSubspaceProj d k := by
  rw [show piKronecker (fun _ : Fin k ↦ A) = A.kroneckerPower (Fin k) by ext I J; simp]
  exact (kroneckerPower_mul_symSubspaceProj A k).symm

private lemma l2_opNorm_symSubspaceProj_sq [Fintype d] (k : ℕ) :
    ‖symSubspaceProj d k‖ * ‖symSubspaceProj d k‖ = ‖symSubspaceProj d k‖ := by
  rw [← CStarRing.norm_star_mul_self, star_eq_conjTranspose, conjTranspose_symSubspaceProj,
    symSubspaceProj_mul_self]

/-- The `ℓ²` operator norm of `symSubspaceProj d k` is at most `1`. -/
theorem l2_opNorm_symSubspaceProj_le_one [Fintype d] (k : ℕ) : ‖symSubspaceProj d k‖ ≤ 1 := by
  rcases eq_or_ne ‖symSubspaceProj d k‖ 0 with h0 | hne
  · rw [h0]; exact zero_le_one
  · exact le_of_eq (mul_left_cancel₀ hne (by simpa using l2_opNorm_symSubspaceProj_sq (d := d) k))

/-- For nonempty `d`, the symmetric subspace projector has `ℓ²` operator norm equal to `1`. -/
theorem l2_opNorm_symSubspaceProj [Fintype d] [Nonempty d] (k : ℕ) :
    ‖symSubspaceProj d k‖ = 1 := by
  have hne : symSubspaceProj d k ≠ 0 := fun h0 ↦ by
    obtain ⟨a₀⟩ := ‹Nonempty d›
    have hdiag := congrFun (congrFun h0 (fun _ ↦ a₀)) (fun _ ↦ a₀)
    simp only [symSubspaceProj_apply, Matrix.zero_apply, ↓reduceIte, Finset.sum_const,
      Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_one] at hdiag
    rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))] at hdiag
    exact one_ne_zero hdiag
  exact mul_left_cancel₀ (norm_ne_zero_iff.mpr hne)
    (by simpa using l2_opNorm_symSubspaceProj_sq (d := d) k)
end SymSubspaceProj

section HaarStateMoment
variable (d : Type*) [Fintype d] [DecidableEq d]

/-- Normalized Haar pure-state `k`-th moment operator `(symSubspaceDim |d| k)⁻¹ • P_sym`. -/
def haarStateMoment (k : ℕ) : Matrix (Fin k → d) (Fin k → d) ℂ :=
  ((symSubspaceDim (Fintype.card d) k : ℂ)⁻¹) • symSubspaceProj d k

variable {d}

/-- Definitional expansion of `Matrix.haarStateMoment`. -/
theorem haarStateMoment_def (k : ℕ) :
    haarStateMoment d k = ((symSubspaceDim (Fintype.card d) k : ℂ)⁻¹) • symSubspaceProj d k := by
  rfl

/-- Entrywise evaluation of `Matrix.haarStateMoment`. -/
theorem haarStateMoment_apply (k : ℕ) (I J : Fin k → d) :
    haarStateMoment d k I J = ((symSubspaceDim (Fintype.card d) k : ℂ)⁻¹) *
      (((Nat.factorial k : ℂ)⁻¹) *
        ∑ π : Equiv.Perm (Fin k), if (fun r ↦ I (π r)) = J then (1 : ℂ) else 0) := by
  simp [haarStateMoment_def, symSubspaceProj_apply]

/-- `Matrix.haarStateMoment` equals its conjugate transpose. -/
@[simp] theorem conjTranspose_haarStateMoment (k : ℕ) :
    (haarStateMoment d k)ᴴ = haarStateMoment d k := by
  simp [haarStateMoment_def, conjTranspose_smul, star_inv₀]

/-- `Matrix.haarStateMoment` is Hermitian. -/
theorem isHermitian_haarStateMoment (k : ℕ) : (haarStateMoment d k).IsHermitian :=
  conjTranspose_haarStateMoment k

/-- `Matrix.haarStateMoment` is positive semidefinite. -/
theorem posSemidef_haarStateMoment (k : ℕ) : (haarStateMoment d k).PosSemidef := by
  rw [haarStateMoment_def]
  exact (posSemidef_symSubspaceProj k).smul (Complex.nonneg_iff.mpr ⟨by simp, by simp⟩)

/-- Squaring `haarStateMoment d k` scales it by `(symSubspaceDim |d| k)⁻¹`. -/
theorem haarStateMoment_mul_self (k : ℕ) :
    haarStateMoment d k * haarStateMoment d k =
      ((symSubspaceDim (Fintype.card d) k : ℂ)⁻¹) • haarStateMoment d k := by
  rw [haarStateMoment_def, smul_mul_assoc, mul_smul_comm, symSubspaceProj_mul_self]

/-- Upper bound `‖haarStateMoment d k‖ ≤ (symSubspaceDim |d| k)⁻¹` in `ℓ²` operator norm. -/
theorem l2_opNorm_haarStateMoment_le (k : ℕ) :
    ‖haarStateMoment d k‖ ≤ (symSubspaceDim (Fintype.card d) k : ℝ)⁻¹ := by
  rw [haarStateMoment_def, norm_smul, norm_inv, Complex.norm_natCast]
  simpa using mul_le_mul_of_nonneg_left (l2_opNorm_symSubspaceProj_le_one (d := d) k)
    (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- Exact `ℓ²` operator norm of `haarStateMoment d k` for nonempty `d`. -/
theorem l2_opNorm_haarStateMoment [Nonempty d] (k : ℕ) :
    ‖haarStateMoment d k‖ = (symSubspaceDim (Fintype.card d) k : ℝ)⁻¹ := by
  rw [haarStateMoment_def, norm_smul, norm_inv, Complex.norm_natCast,
    l2_opNorm_symSubspaceProj k, mul_one]
end HaarStateMoment

/-! ### 2. Cycle contraction, Stirling rising-factorial identity, and Cayley-distance bound -/

section CycleContraction
variable {d : Type*} [Fintype d] [DecidableEq d]

private lemma pow_apply_eq_sum_chain (A : Matrix d d ℂ) :
    ∀ (n : ℕ) (a b : d), (A ^ (n + 1)) a b = ∑ f : Fin n → d,
      (∏ i : Fin n, A (Fin.cons (α := fun _ ↦ d) a f i.castSucc)
        (Fin.cons (α := fun _ ↦ d) a f i.succ)) *
        A (Fin.cons (α := fun _ ↦ d) a f (Fin.last n)) b
  | 0, a, b => by simp
  | n + 1, a, b => by
    rw [pow_succ', Matrix.mul_apply]; simp_rw [pow_apply_eq_sum_chain A n, Finset.mul_sum]
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) ↦ d)), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun g _ ↦ ?_
    change _ = (∏ i : Fin (n + 1), A (Fin.cons (α := fun _ ↦ d) a (Fin.cons c g) i.castSucc)
      (Fin.cons (α := fun _ ↦ d) a (Fin.cons c g) i.succ)) *
      A (Fin.cons (α := fun _ ↦ d) a (Fin.cons c g) (Fin.last (n + 1))) b
    rw [Fin.prod_univ_succ, ← Fin.succ_last, Fin.cons_succ, mul_assoc]; simp

private lemma sum_prod_finRotate (A : Matrix d d ℂ) (n : ℕ) :
    ∑ I : Fin (n + 1) → d, ∏ r : Fin (n + 1), A (I r) (I (finRotate (n + 1) r)) =
      (A ^ (n + 1)).trace := by
  rw [trace]; simp_rw [diag_apply, pow_apply_eq_sum_chain A n]; rw [← Fintype.sum_prod_type']
  refine (Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) ↦ d)) _).symm.trans <|
    Finset.sum_congr rfl fun ⟨a, f⟩ _ ↦ ?_
  rw [Fin.prod_univ_castSucc]; congr 1
  · exact Finset.prod_congr rfl fun i _ ↦ by
      rw [show finRotate (n + 1) i.castSucc = i.succ from Fin.ext (by simp)]; simp [Fin.consEquiv]
  · simp [Fin.consEquiv]

private lemma sum_prod_perm_eq_prod_fullCycleType :
    ∀ (m : ℕ) {α : Type*} [Fintype α] [DecidableEq α] (_hm : Fintype.card α = m)
      (π : Equiv.Perm α) (A : Matrix d d ℂ),
      ∑ I : α → d, ∏ r : α, A (I r) (I (π r)) =
        (π.fullCycleType.map fun l ↦ (A ^ l).trace).prod := by
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro α _ _ hm π A; rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · have : IsEmpty α := Fintype.card_eq_zero_iff.mp hm
      simp [Equiv.Perm.fullCycleType_of_isEmpty]
    · obtain ⟨x₀⟩ := Fintype.card_pos_iff.mp (hm.symm ▸ hmpos)
      let p : α → Prop := fun y ↦ π.SameCycle x₀ y
      have hp : ∀ y, p (π y) ↔ p y := fun _ ↦ Equiv.Perm.sameCycle_apply_right
      let eSplit : {y // p y} ⊕ {y // ¬ p y} ≃ α := Equiv.sumCompl p
      let σ := π.subtypePerm hp
      let σc := π.subtypePerm (p := fun y ↦ ¬ p y) fun y ↦ not_congr (hp y)
      have hfactor : ∑ I : α → d, ∏ r : α, A (I r) (I (π r)) =
          (∑ I₁ : {y // p y} → d, ∏ r : {y // p y}, A (I₁ r) (I₁ (σ r))) *
            (∑ I₂ : {y // ¬ p y} → d, ∏ r : {y // ¬ p y}, A (I₂ r) (I₂ (σc r))) := by
        rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
        let eFun := (Equiv.sumArrowEquivProdArrow {y // p y} {y // ¬ p y} d).symm.trans
          (Equiv.arrowCongr eSplit (Equiv.refl d))
        refine (Equiv.sum_comp eFun _).symm.trans <| Finset.sum_congr rfl fun ⟨I₁, I₂⟩ _ ↦ ?_
        rw [← Equiv.prod_comp eSplit, Fintype.prod_sum_type]; congr 1
        · exact Finset.prod_congr rfl fun y _ ↦ by
            have h1 : eSplit.symm (π y.val) = Sum.inl (σ y) :=
                eSplit.injective (by simp [eSplit, σ])
            simp [eFun, eSplit, h1]
        · exact Finset.prod_congr rfl fun y _ ↦ by
            have h2 : eSplit.symm (π y.val) = Sum.inr (σc y) :=
              eSplit.injective (by simp [eSplit, σc])
            simp [eFun, eSplit, h2]
      rw [hfactor, Equiv.Perm.fullCycleType_eq_add_subtypePerm π p hp,
        Multiset.map_add, Multiset.prod_add]; congr 1
      · let x₀' : {y // p y} := ⟨x₀, Equiv.Perm.SameCycle.refl π x₀⟩
        have htrans : ∀ y : {y // p y}, σ.SameCycle x₀' y := fun y ↦
          Equiv.Perm.sameCycle_subtypePerm.mpr y.property
        obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos_iff.mpr ⟨x₀'⟩).ne'
        have hper : Function.minimalPeriod (⇑σ) x₀' = q + 1 := by
          rw [Equiv.Perm.minimalPeriod_eq_natCard_of_forall_sameCycle σ htrans,
            Nat.card_eq_fintype_card, hq]
        let fOrb : Fin (q + 1) → {y // p y} := fun j ↦ (σ ^ (j : ℕ)) x₀'
        let eOrb : Fin (q + 1) ≃ {y // p y} := Equiv.ofBijective fOrb <|
          (Fintype.bijective_iff_injective_and_card fOrb).mpr ⟨fun i j hij ↦ Fin.ext <|
            Function.iterate_injOn_Iio_minimalPeriod (by rw [hper]; exact i.isLt)
              (by rw [hper]; exact j.isLt) (by simpa [fOrb, Equiv.Perm.coe_pow] using hij),
            by simp [hq]⟩
        have hconj (j : Fin (q + 1)) : σ (eOrb j) = eOrb (finRotate (q + 1) j) := by
          by_cases hj : j = Fin.last q
          · subst hj; have hpp := Function.isPeriodicPt_minimalPeriod (⇑σ) x₀'; rw [hper] at hpp
            have hfix : (σ ^ (q + 1)) x₀' = x₀' := by
              simpa [Function.IsPeriodicPt, Function.IsFixedPt, Equiv.Perm.coe_pow] using hpp
            simpa [eOrb, fOrb, pow_succ'] using hfix
          · change σ ((σ ^ (j : ℕ)) x₀') = (σ ^ (finRotate (q + 1) j : ℕ)) x₀'
            rw [coe_finRotate_of_ne_last hj, pow_succ', Equiv.Perm.mul_apply]
        have hsum_eq : ∑ I₁ : {y // p y} → d, ∏ r : {y // p y}, A (I₁ r) (I₁ (σ r)) =
            ∑ I : Fin (q + 1) → d, ∏ r : Fin (q + 1), A (I r) (I (finRotate (q + 1) r)) :=
          (Equiv.sum_comp (Equiv.arrowCongr eOrb (Equiv.refl d)) _).symm.trans <|
            Finset.sum_congr rfl fun I _ ↦ (Equiv.prod_comp eOrb _).symm.trans <|
              Finset.prod_congr rfl fun j _ ↦ by simp [hconj j]
        rw [hsum_eq, sum_prod_finRotate A q,
          (Equiv.Perm.fullCycleType_eq_singleton_iff σ).mpr ⟨⟨x₀', htrans⟩, hq⟩]; simp
      · have hlt : Fintype.card {y // ¬ p y} < m := by
          have := Fintype.card_subtype_compl p
          have : 0 < Fintype.card {y // p y} :=
            Fintype.card_pos_iff.mpr ⟨⟨x₀, Equiv.Perm.SameCycle.refl π x₀⟩⟩
          omega
        exact ih _ hlt rfl σc A

/-- **Cycle-contraction trace formula.** `Tr(replicaPerm π * A^{⊗k})` equals the product of
`Tr(A ^ l)` over all cycle lengths `l` in `π.fullCycleType`. -/
theorem trace_replicaPerm_mul_piKronecker_const {k : ℕ} (π : Equiv.Perm (Fin k))
    (A : Matrix d d ℂ) :
    (replicaPerm (d := d) π * piKronecker (fun _ : Fin k ↦ A)).trace =
      (π.fullCycleType.map fun l ↦ (A ^ l).trace).prod := by
  rw [trace_replicaPerm_mul_piKronecker]
  change (∑ I : Fin k → d, ∏ r : Fin k, Aᵀ (I r) (I (π r))) = _
  rw [sum_prod_perm_eq_prod_fullCycleType (Fintype.card (Fin k)) rfl π Aᵀ]
  exact congrArg Multiset.prod (Multiset.map_congr rfl fun l _ ↦ by
    rw [← transpose_pow, trace_transpose])

/-- For positive semidefinite `A`, `Tr(replicaPerm π * A^{⊗k})` is real and nonnegative. -/
theorem trace_replicaPerm_mul_piKronecker_const_nonneg_of_posSemidef {k : ℕ}
    (π : Equiv.Perm (Fin k)) {A : Matrix d d ℂ} (hA : A.PosSemidef) :
    0 ≤ (replicaPerm (d := d) π * piKronecker (fun _ : Fin k ↦ A)).trace.re ∧
      (replicaPerm (d := d) π * piKronecker (fun _ : Fin k ↦ A)).trace.im = 0 := by
  rw [trace_replicaPerm_mul_piKronecker_const]
  suffices h : ∀ s : Multiset ℂ, (∀ z ∈ s, 0 ≤ z.re ∧ z.im = 0) → 0 ≤ s.prod.re ∧ s.prod.im = 0 by
    refine h _ fun z hz ↦ ?_; obtain ⟨l, _, rfl⟩ := Multiset.mem_map.mp hz
    have hnn := Complex.nonneg_iff.mp (hA.pow l).trace_nonneg; exact ⟨hnn.1, hnn.2.symm⟩
  intro s; induction s using Multiset.induction_on with
  | empty => intro _; simp
  | cons a s ihs =>
    intro h; have ha := h a (Multiset.mem_cons_self a s)
    have hs := ihs fun z hz ↦ h z (Multiset.mem_cons_of_mem hz)
    simp only [Multiset.prod_cons, Complex.mul_re, Complex.mul_im, ha.2, hs.2, mul_zero,
      zero_mul, sub_zero, add_zero]; exact ⟨mul_nonneg ha.1 hs.1, trivial⟩

/-- The trace of a replica permutation matrix equals `|d| ^ (orbitCount π)`. -/
theorem trace_replicaPerm_eq_card_pow_orbitCount {k : ℕ} (π : Equiv.Perm (Fin k)) :
    (replicaPerm (d := d) π).trace = (Fintype.card d : ℂ) ^ TauCeti.orbitCount π := by
  have h := trace_replicaPerm_mul_piKronecker_const (d := d) π (1 : Matrix d d ℂ)
  rw [piKronecker_one, Matrix.mul_one] at h
  rw [h, Equiv.Perm.orbitCount_eq_card_parts_partition, ← Equiv.Perm.fullCycleType_def,
    show (π.fullCycleType.map fun l ↦ ((1 : Matrix d d ℂ) ^ l).trace) =
      Multiset.replicate π.fullCycleType.card (Fintype.card d : ℂ) by
        rw [← Multiset.map_const']; exact Multiset.map_congr rfl fun l _ ↦ by simp,
    Multiset.prod_replicate]
end CycleContraction

section StirlingCayley
private lemma orbitCount_decomposeFin_symm {k : ℕ} (p : Fin (k + 1)) (π : Equiv.Perm (Fin k)) :
    TauCeti.orbitCount (Equiv.Perm.decomposeFin.symm (p, π)) =
      if p = 0 then TauCeti.orbitCount π + 1 else TauCeti.orbitCount π := by
  have hzero : TauCeti.orbitCount (Equiv.Perm.decomposeFin.symm (0, π)) =
      TauCeti.orbitCount π + 1 :=
    (TauCeti.orbitCount_add_one_eq_of_semiconj (f := Fin.succ) (p := (0 : Fin (k + 1)))
      (Fin.succ_injective k) Fin.succ_ne_zero
      (fun y hy ↦ ⟨y.pred hy, Fin.succ_pred y hy⟩) (fun _ ↦ by simp)).symm
  by_cases hp : p = 0
  · subst hp; simpa using hzero
  · simp only [hp, ↓reduceIte]
    have hmul : Equiv.Perm.decomposeFin.symm (p, π) =
        Equiv.swap 0 p * Equiv.Perm.decomposeFin.symm (0, π) := by
      ext i; exact Fin.cases (by simp) (fun _ ↦ by simp) i
    have hstep := TauCeti.orbitCount_mul_swap_add_one
      (τ := Equiv.Perm.decomposeFin.symm (0, π)) (by simp) hp
    rw [hzero, Nat.add_right_cancel_iff] at hstep
    rw [hmul, TauCeti.orbitCount_mul_comm, Equiv.swap_comm]; exact hstep

/-- The number of permutations in `Equiv.Perm (Fin k)` with `m` cycles is `Nat.stirlingFirst k m`.
-/
theorem card_perm_orbitCount_eq_stirlingFirst (k m : ℕ) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin k) ↦ TauCeti.orbitCount π = m).card =
      Nat.stirlingFirst k m := by
  induction k generalizing m with
  | zero =>
    have h1 (π : Equiv.Perm (Fin 0)) : TauCeti.orbitCount π = 0 := by
      rw [Subsingleton.elim π 1, TauCeti.orbitCount_one]; simp
    cases m <;> simp [h1]
  | succ k ih =>
    rw [Finset.card_filter, ← Equiv.sum_comp Equiv.Perm.decomposeFin.symm, Fintype.sum_prod_type,
      Fin.sum_univ_succ]
    simp_rw [orbitCount_decomposeFin_symm]
    simp only [↓reduceIte, Fin.succ_ne_zero, ← Finset.card_filter, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    cases m with
    | zero =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, Finset.filter_false,
        Finset.card_empty, zero_add, ih 0, Nat.stirlingFirst_succ_zero]; cases k <;> simp
    | succ m =>
      rw [show (Finset.univ.filter fun π : Equiv.Perm (Fin k) ↦
          TauCeti.orbitCount π + 1 = m + 1).card = Nat.stirlingFirst k m by
        simpa only [Nat.add_right_cancel_iff] using ih m, ih (m + 1),
        Nat.stirlingFirst_succ_succ, add_comm]

/-- **Stirling rising-factorial identity** over any commutative semiring `R`. -/
theorem sum_perm_pow_orbitCount {R : Type*} [CommSemiring R] (k : ℕ) (x : R) :
    ∑ π : Equiv.Perm (Fin k), x ^ TauCeti.orbitCount π = ∏ j ∈ Finset.range k, (x + (j : R)) := by
  induction k with
  | zero =>
    have h0 (π : Equiv.Perm (Fin 0)) : TauCeti.orbitCount π = 0 := by
      rw [Subsingleton.elim π 1, TauCeti.orbitCount_one]; simp
    simp [h0]
  | succ k ih =>
    rw [← Equiv.sum_comp Equiv.Perm.decomposeFin.symm, Fintype.sum_prod_type, Fin.sum_univ_succ]
    simp only [orbitCount_decomposeFin_symm, ↓reduceIte, Fin.succ_ne_zero, pow_succ,
      ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.prod_range_succ, ih]; ring

/-- Real-valued Stirling rising-factorial identity matching `k! * symSubspaceDim D k`. -/
theorem sum_perm_real_pow_orbitCount (D k : ℕ) :
    ∑ π : Equiv.Perm (Fin k), (D : ℝ) ^ TauCeti.orbitCount π =
      ((k.factorial * symSubspaceDim D k : ℕ) : ℝ) := by
  rw [sum_perm_pow_orbitCount, factorial_mul_symSubspaceDim, Nat.cast_prod]
  exact Finset.prod_congr rfl fun j _ ↦ by push_cast; rfl

/-- The trace of `symSubspaceProj d k` equals `symSubspaceDim |d| k`. -/
theorem trace_symSubspaceProj {d : Type*} [Fintype d] [DecidableEq d] (k : ℕ) :
    (symSubspaceProj d k).trace = (symSubspaceDim (Fintype.card d) k : ℂ) := by
  rw [symSubspaceProj_def, trace_smul, trace_sum]
  simp_rw [trace_replicaPerm_eq_card_pow_orbitCount]; rw [sum_perm_pow_orbitCount]
  rw [show ∏ j ∈ Finset.range k, ((Fintype.card d : ℂ) + (j : ℂ)) =
      ((k.factorial * symSubspaceDim (Fintype.card d) k : ℕ) : ℂ) by
    rw [factorial_mul_symSubspaceDim, Nat.cast_prod]
    exact Finset.prod_congr rfl fun j _ ↦ by push_cast; rfl, smul_eq_mul, Nat.cast_mul,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]

/-- For nonempty `d`, the Haar pure-state `k`-th moment operator has unit trace. -/
theorem trace_haarStateMoment {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d] (k : ℕ) :
    (haarStateMoment d k).trace = 1 := by
  rw [haarStateMoment_def, trace_smul, trace_symSubspaceProj, smul_eq_mul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (symSubspaceDim_pos Fintype.card_pos k).ne')]

/-- **Cayley-distance counting bound:**
`#{π : Perm (Fin k) | k - orbitCount π = l} ≤ (k.choose 2)^l`. -/
theorem card_perm_cayleyDist_le (k l : ℕ) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin k) ↦ k - TauCeti.orbitCount π = l).card ≤
      (Nat.choose k 2) ^ l := by
  have hst : ∀ n r : ℕ, r ≤ n → Nat.stirlingFirst n (n - r) ≤ (Nat.choose n 2) ^ r := by
    intro n; induction n with
    | zero => intro r hr; simp [Nat.le_zero.mp hr]
    | succ n ih =>
      intro r hr; cases r with
      | zero => simp [Nat.stirlingFirst_self]
      | succ r =>
        rcases eq_or_lt_of_le (Nat.le_of_succ_le_succ hr) with rfl | hlt
        · simp
        · have hpas : Nat.choose n 2 + n = Nat.choose (n + 1) 2 := by
            rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
          rw [show n + 1 - (r + 1) = (n - (r + 1)) + 1 by omega, Nat.stirlingFirst_succ_succ,
            show n - (r + 1) + 1 = n - r by omega]
          calc _ ≤ n * (Nat.choose n 2) ^ r + (Nat.choose n 2) ^ (r + 1) :=
                Nat.add_le_add (Nat.mul_le_mul_left n (ih r (by omega))) (ih (r + 1) (by omega))
            _ = (Nat.choose n 2) ^ r * Nat.choose (n + 1) 2 := by rw [← hpas, pow_succ]; ring
            _ ≤ (Nat.choose (n + 1) 2) ^ r * Nat.choose (n + 1) 2 := Nat.mul_le_mul_right _
                (Nat.pow_le_pow_left (Nat.choose_le_choose 2 (Nat.le_succ n)) r)
            _ = (Nat.choose (n + 1) 2) ^ (r + 1) := by rw [pow_succ]
  by_cases hlk : l ≤ k
  · have hfilt : (Finset.univ.filter fun π : Equiv.Perm (Fin k) ↦ k - TauCeti.orbitCount π = l) =
        Finset.univ.filter fun π : Equiv.Perm (Fin k) ↦ TauCeti.orbitCount π = k - l := by
      ext π; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have : TauCeti.orbitCount π ≤ k := by
        simpa [Nat.card_eq_fintype_card] using π.orbitCount_le_card
      omega
    rw [hfilt, card_perm_orbitCount_eq_stirlingFirst]; exact hst k l hlk
  · rw [Finset.filter_eq_empty_iff.mpr (fun π _ ↦ by omega), Finset.card_empty]; exact Nat.zero_le _
end StirlingCayley

/-! ### 3. Exact complex unit-sphere Haar `k`-th moment theorem and unitary-group pushforward -/

section HaarSphereMoment

private lemma integral_stdGaussian_of_posHomog_pow {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] {m : ℕ} {f : E → ℂ} (hf_meas : AEStronglyMeasurable
      (fun u : sphere (0 : E) 1 ↦ f u) (TauCeti.Probability.uniformSphereMeasure E))
    (hf_homog : ∀ (r : ℝ), 0 < r → ∀ x : E, f (r • x) = (r ^ m) • f x) :
    ∫ x, f x ∂stdGaussian E =
      (∫ r, r ^ m ∂TauCeti.Probability.chiMeasure (Module.finrank ℝ E) 1) •
        ∫ u : sphere (0 : E) 1, f u ∂TauCeti.Probability.uniformSphereMeasure E := by
  have : IsProbabilityMeasure (TauCeti.Probability.chiMeasure (Module.finrank ℝ E) 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiMeasure (Nat.cast_nonneg _) one_pos
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let e : sphere (0 : E) 1 :=
    ⟨NormedSpace.normalize v, mem_sphere_zero_iff_norm.2 (NormedSpace.norm_normalize hv)⟩
  have hnorm_pos : ∀ᵐ x ∂stdGaussian E, 0 < ‖x‖ := ae_of_ae_map measurable_norm.aemeasurable <| by
    rw [TauCeti.Probability.stdGaussian_map_norm]
    exact TauCeti.Probability.ae_pos_chiMeasure (Nat.cast_pos.2 Module.finrank_pos)
  have hdecomp : f =ᵐ[stdGaussian E] fun x ↦ (‖x‖ ^ m) • f (TauCeti.sphereDirection e x) := by
    filter_upwards [hnorm_pos] with x hx
    conv_lhs => rw [← TauCeti.norm_smul_sphereDirection e x]
    exact hf_homog ‖x‖ hx _
  set Φ : E → sphere (0 : E) 1 × ℝ := fun x ↦ (TauCeti.sphereDirection e x, ‖x‖)
  have hmap : ∫ x, (‖x‖ ^ m) • f (TauCeti.sphereDirection e x) ∂stdGaussian E =
      ∫ z, (z.2 ^ m) • f z.1 ∂(stdGaussian E).map Φ :=
    (integral_map ((TauCeti.measurable_sphereDirection e).prodMk measurable_norm).aemeasurable <| by
      rw [TauCeti.Probability.stdGaussian_map_sphereDirection_prod_norm e]
      exact (measurable_snd.pow_const m).aestronglyMeasurable.smul hf_meas.comp_fst).symm
  rw [integral_congr_ae hdecomp, hmap,
    TauCeti.Probability.stdGaussian_map_sphereDirection_prod_norm e, ← integral_prod_swap]
  exact integral_prod_smul (fun r : ℝ ↦ r ^ m) (fun u : sphere (0 : E) 1 ↦ f u)

private lemma integral_pow_two_mul_chiMeasure {D : ℕ} (hD : 0 < D) (k : ℕ) :
    ∫ r : ℝ, r ^ (2 * k) ∂TauCeti.Probability.chiMeasure (2 * D : ℕ) 1 =
      (2 : ℝ) ^ k * ((k.factorial * symSubspaceDim D k : ℕ) : ℝ) := by
  have hDsub : (D : ℝ) = ((D - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (Nat.sub_add_cancel hD).symm
  rw [TauCeti.Probability.integral_pow_chiMeasure (Nat.cast_pos.2 (by omega)) one_pos (2 * k),
    one_pow, one_mul, show (((2 * k : ℕ) : ℝ) / 2) = (k : ℝ) by push_cast; ring, Real.rpow_natCast,
    show ((((2 * D : ℕ) : ℝ) + ((2 * k : ℕ) : ℝ)) / 2) = ((D - 1 + k : ℕ) : ℝ) + 1 by
      push_cast; linarith,
    show (((2 * D : ℕ) : ℝ) / 2) = ((D - 1 : ℕ) : ℝ) + 1 by push_cast; linarith,
    Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial]
  have hfac : ∀ n : ℕ, (D - 1 + n).factorial = (D - 1).factorial * ∏ j ∈ Finset.range n, (D + j) :=
    fun n ↦ Nat.rec (by simp) (fun n ihn ↦ by
      rw [Finset.prod_range_succ, ← mul_assoc, ← ihn, Nat.add_succ, Nat.factorial_succ,
        show D - 1 + n + 1 = D + n by omega, mul_comm]) n
  rw [hfac k, Nat.cast_mul, ← factorial_mul_symSubspaceDim D k]
  have hne : ((D - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hne]

private lemma integral_stdGaussian_complex_pow_mul_star (m n : ℕ) :
    ∫ w : ℂ, w ^ m * (star w) ^ n ∂stdGaussian ℂ =
      if m = n then (2 : ℂ) ^ m * (m.factorial : ℂ) else 0 := by
  have hhomog : ∀ (r : ℝ), 0 < r → ∀ w : ℂ,
      (r • w) ^ m * (star (r • w)) ^ n = (r ^ (m + n)) • (w ^ m * (star w) ^ n) := fun r _ w ↦ by
    simp only [Complex.real_smul, mul_pow, star_mul', Complex.star_def, Complex.conj_ofReal]
    push_cast; rw [pow_add]; ring
  have hmeas : AEStronglyMeasurable (fun u : sphere (0 : ℂ) 1 ↦ (u : ℂ) ^ m * (star (u : ℂ)) ^ n)
      (TauCeti.Probability.uniformSphereMeasure ℂ) :=
    ((continuous_subtypeVal.pow m).mul
      ((continuous_star.comp continuous_subtypeVal).pow n)).aestronglyMeasurable
  rw [integral_stdGaussian_of_posHomog_pow hmeas hhomog, Complex.finrank_real_complex]
  by_cases hmn : m = n
  · subst hmn; simp only [↓reduceIte, ← two_mul]
    have h1 (u : sphere (0 : ℂ) 1) : (u : ℂ) ^ m * (star (u : ℂ)) ^ m = 1 := by
      rw [← mul_pow, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        norm_eq_of_mem_sphere u]; simp
    rw [show ∫ u : sphere (0 : ℂ) 1, (u : ℂ) ^ m * (star (u : ℂ)) ^ m
        ∂TauCeti.Probability.uniformSphereMeasure ℂ = 1 by simp_rw [h1]; simp,
      show (2 : ℕ) = 2 * 1 from rfl, integral_pow_two_mul_chiMeasure one_pos m,
      Complex.real_smul, mul_one]; simp [symSubspaceDim_def]
  · simp only [hmn, ↓reduceIte]
    suffices hcirc : ∫ u : sphere (0 : ℂ) 1, (u : ℂ) ^ m * (star (u : ℂ)) ^ n
        ∂TauCeti.Probability.uniformSphereMeasure ℂ = 0 by rw [hcirc, smul_zero]
    let θ : ℝ := Real.pi / ((m : ℝ) - (n : ℝ))
    let ζ : sphere (0 : ℂ) 1 := ⟨Complex.exp ((θ : ℂ) * Complex.I), by
      rw [mem_sphere_zero_iff_norm, Complex.norm_exp_ofReal_mul_I]⟩
    have hrot : (ζ : ℂ) ^ m * (star (ζ : ℂ)) ^ n = -1 := by
      have hdC : ((m : ℂ) - (n : ℂ)) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hmn)
      rw [show star (ζ : ℂ) = Complex.exp (-(θ : ℂ) * Complex.I) by
          simp [ζ, ← Complex.exp_conj, Complex.conj_ofReal],
        ← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, ← Complex.exp_add,
        show (m : ℂ) * ((θ : ℂ) * Complex.I) + (n : ℂ) * (-(θ : ℂ) * Complex.I) =
          (Real.pi : ℂ) * Complex.I by
            simp only [θ, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_natCast]
            field_simp [hdC]; ring, Complex.exp_pi_mul_I]
    have hinv := integral_mul_left_eq_self (μ := TauCeti.Probability.uniformSphereMeasure ℂ)
      (fun u : sphere (0 : ℂ) 1 ↦ (u : ℂ) ^ m * (star (u : ℂ)) ^ n) ζ
    rw [show (fun u : sphere (0 : ℂ) 1 ↦ ((ζ * u : sphere (0 : ℂ) 1) : ℂ) ^ m *
        (star ((ζ * u : sphere (0 : ℂ) 1) : ℂ)) ^ n) =
        fun u : sphere (0 : ℂ) 1 ↦ (-1 : ℂ) * ((u : ℂ) ^ m * (star (u : ℂ)) ^ n) from
      funext fun u ↦ by
        change ((ζ : ℂ) * (u : ℂ)) ^ m * (star ((ζ : ℂ) * (u : ℂ))) ^ n = _
        rw [mul_pow, star_mul', mul_pow, ← hrot]; ring, integral_const_mul] at hinv
    exact (mul_eq_zero.mp (by linear_combination -hinv : (2 : ℂ) * _ = 0)).resolve_left two_ne_zero

private lemma map_pi_stdGaussian_complex (d : Type*) [Fintype d] :
    (Measure.pi fun _ : d ↦ stdGaussian ℂ).map (WithLp.toLp 2) =
      stdGaussian (EuclideanSpace ℂ d) := by
  apply Measure.ext_of_charFun (E := EuclideanSpace ℂ d); ext t
  rw [charFun_stdGaussian, charFun_apply, integral_map (by fun_prop) (by fun_prop)]
  simp_rw [show ∀ x : d → ℂ, inner ℝ (WithLp.toLp 2 x : EuclideanSpace ℂ d) t =
      ∑ a : d, inner ℝ (x a) (t a) from fun x ↦ by simp [PiLp.inner_apply, Complex.inner],
    Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  rw [integral_fintype_prod_eq_prod
    (f := fun a w ↦ Complex.exp ((inner ℝ w (t a) : ℂ) * Complex.I))]
  simp_rw [show ∀ a : d, (∫ w : ℂ, Complex.exp ((inner ℝ w (t a) : ℂ) * Complex.I)
      ∂stdGaussian ℂ) = Complex.exp (-((‖t a‖ : ℂ) ^ 2) / 2) from fun a ↦ by
      simpa [charFun_apply] using charFun_stdGaussian (E := ℂ) (t a),
    ← Complex.exp_sum, ← Finset.sum_div, Finset.sum_neg_distrib,
    ← Complex.ofReal_pow, ← Complex.ofReal_sum, PiLp.norm_sq_eq_of_L2]

private lemma card_perm_comp_eq {d : Type*} [Fintype d] [DecidableEq d] {k : ℕ} (I J : Fin k → d) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin k) ↦ (fun r ↦ I (π r)) = J).card =
      if ∀ a : d, (Finset.univ.filter fun r : Fin k ↦ I r = a).card =
          (Finset.univ.filter fun r : Fin k ↦ J r = a).card then
        ∏ a : d, (Finset.univ.filter fun r : Fin k ↦ I r = a).card.factorial
      else 0 := by
  by_cases hbal : ∀ a : d, (Finset.univ.filter fun r : Fin k ↦ I r = a).card =
      (Finset.univ.filter fun r : Fin k ↦ J r = a).card
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hbal h]
    have hsymm (f : ∀ a : d, {r : Fin k // J r = a} ≃ {r : Fin k // I r = a})
        {a b : d} (hab : a = b) (x : {s // I s = a}) :
        ((f a).symm x).val = ((f b).symm ⟨x.val, hab ▸ x.property⟩).val := by subst hab; rfl
    have hfwd (f : ∀ a : d, {r : Fin k // J r = a} ≃ {r : Fin k // I r = a})
        {a b : d} (hab : a = b) (x : {r // J r = a}) :
        (f a x).val = (f b ⟨x.val, hab ▸ x.property⟩).val := by subst hab; rfl
    let eFib : {π : Equiv.Perm (Fin k) // (fun r ↦ I (π r)) = J} ≃
        (∀ a : d, {r : Fin k // J r = a} ≃ {r : Fin k // I r = a}) :=
      { toFun := fun ⟨π, hπ⟩ a ↦
          { toFun := fun ⟨r, hr⟩ ↦ ⟨π r, by rw [← hr]; exact congrFun hπ r⟩
            invFun := fun ⟨s, hs⟩ ↦ ⟨π⁻¹ s, by simpa [hs] using (congrFun hπ (π⁻¹ s)).symm⟩
            left_inv := fun ⟨r, _⟩ ↦ Subtype.ext (π.symm_apply_apply r)
            right_inv := fun ⟨s, _⟩ ↦ Subtype.ext (π.apply_symm_apply s) }
        invFun := fun f ↦
          ⟨⟨fun r ↦ (f (J r) ⟨r, rfl⟩).val, fun s ↦ ((f (I s)).symm ⟨s, rfl⟩).val,
            fun r ↦ by
              dsimp only
              rw [hsymm f (f (J r) ⟨r, rfl⟩).property]
              exact congrArg Subtype.val ((f (J r)).symm_apply_apply ⟨r, rfl⟩),
            fun s ↦ by
              dsimp only
              rw [hfwd f ((f (I s)).symm ⟨s, rfl⟩).property]
              exact congrArg Subtype.val ((f (I s)).apply_symm_apply ⟨s, rfl⟩)⟩,
            funext fun r ↦ (f (J r) ⟨r, rfl⟩).property⟩
        left_inv := fun ⟨_, _⟩ ↦ by ext r; rfl
        right_inv := fun f ↦ funext fun a ↦ Equiv.ext fun ⟨r, hr⟩ ↦ by cases hr; rfl }
    rw [← Fintype.card_subtype, Fintype.card_congr eFib, Fintype.card_pi]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    have hcI : Fintype.card {r : Fin k // I r = a} =
        (Finset.univ.filter fun r : Fin k ↦ I r = a).card := Fintype.card_subtype _
    have heq : Fintype.card {r : Fin k // J r = a} = Fintype.card {r : Fin k // I r = a} := by
      rw [hcI, Fintype.card_subtype, hbal a]
    rw [← hcI, Fintype.card_congr (Equiv.equivCongr (Fintype.equivOfCardEq heq) (Equiv.refl _)),
      Fintype.card_perm]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hbal]
    refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun π _ hπ ↦ hbal fun a ↦ ?_)
    refine Finset.card_bij (fun r _ ↦ π⁻¹ r) (fun r hr ↦ ?_) (fun _ _ _ _ h ↦ π⁻¹.injective h)
      (fun s hs ↦ ⟨π s, by simp [congrFun hπ s, (Finset.mem_filter.mp hs).2], π.symm_apply_apply s⟩)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    simpa [hr] using (congrFun hπ (π⁻¹ r)).symm

/-- **Exact Complex Unit-Sphere Haar `k`-th Moment Theorem.** Averaging the `k`-fold tensor power
of pure-state projectors against `uniformSphereMeasure (EuclideanSpace ℂ d)` equals
`Matrix.haarStateMoment d k`. -/
theorem integral_uniformSphereMeasure_tensorPower_pureState {d : Type*} [Fintype d] [DecidableEq d]
    [Nonempty d] (k : ℕ) :
    Matrix.of (fun I J : Fin k → d ↦
      ∫ φ : sphere (0 : EuclideanSpace ℂ d) 1,
        (∏ r : Fin k, φ.val (I r) * star (φ.val (J r)))
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ d)) =
      haarStateMoment d k := by
  ext I J; simp only [Matrix.of_apply]
  let m : d → ℕ := fun a ↦ (Finset.univ.filter fun r : Fin k ↦ I r = a).card
  let n : d → ℕ := fun a ↦ (Finset.univ.filter fun r : Fin k ↦ J r = a).card
  have hfib (K : Fin k → d) (g : d → ℂ) : ∏ r : Fin k, g (K r) =
      ∏ a : d, (g a) ^ (Finset.univ.filter fun r : Fin k ↦ K r = a).card := by
    rw [← Finset.prod_fiberwise_of_maps_to (g := K) (f := fun r ↦ g (K r)) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    exact Finset.prod_congr rfl fun a _ ↦
      (Finset.prod_congr rfl fun r hr ↦ by rw [(Finset.mem_filter.mp hr).2]).trans
        (Finset.prod_const _)
  have hgauss : ∫ z : EuclideanSpace ℂ d, (∏ r : Fin k, z (I r) * star (z (J r)))
      ∂stdGaussian (EuclideanSpace ℂ d) = (2 : ℂ) ^ k *
        ((Finset.univ.filter fun π : Equiv.Perm (Fin k) ↦ (fun r ↦ I (π r)) = J).card : ℂ) := by
    rw [← map_pi_stdGaussian_complex d, integral_map (by fun_prop) (by fun_prop),
      show (fun x : d → ℂ ↦ ∏ r : Fin k, (WithLp.toLp 2 x) (I r) *
        star ((WithLp.toLp 2 x) (J r))) = fun x ↦ ∏ a : d, (x a) ^ (m a) * (star (x a)) ^ (n a) by
        ext x; rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, hfib I x,
          hfib J (fun a ↦ star (x a))],
      integral_fintype_prod_eq_prod (f := fun a w ↦ w ^ (m a) * (star w) ^ (n a))]
    simp_rw [integral_stdGaussian_complex_pow_mul_star, card_perm_comp_eq I J]
    change (∏ a : d, if m a = n a then (2 : ℂ) ^ (m a) * ((m a).factorial : ℂ) else 0) =
      (2 : ℂ) ^ k * ((if ∀ a : d, m a = n a then ∏ a : d, (m a).factorial else 0 : ℕ) : ℂ)
    by_cases hbal : ∀ a : d, m a = n a
    · have hsum_m : ∑ a : d, m a = k := by
        simpa [m] using (Finset.card_eq_sum_card_fiberwise (f := I) (s := Finset.univ)
          (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)).symm
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hbal h, Nat.cast_prod, ← hsum_m,
        ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun a _ ↦ by simp [hbal a]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hbal, Nat.cast_zero, mul_zero]
      push Not at hbal; obtain ⟨a, ha⟩ := hbal
      exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp [ha])
  have : Nontrivial (EuclideanSpace ℂ d) := by
    obtain ⟨a₀⟩ := ‹Nonempty d›; exact ⟨⟨EuclideanSpace.single a₀ 1, 0, by simp⟩⟩
  have hhomog : ∀ (r : ℝ), 0 < r → ∀ z : EuclideanSpace ℂ d,
      (∏ s : Fin k, (r • z) (I s) * star ((r • z) (J s))) =
        (r ^ (2 * k)) • (∏ s : Fin k, z (I s) * star (z (J s))) := fun r _ z ↦ by
    have hterm (s : Fin k) : (r • z) (I s) * star ((r • z) (J s)) =
        ((r : ℂ) ^ 2) * (z (I s) * star (z (J s))) := by
      simp only [PiLp.smul_apply, Complex.real_smul, star_mul', Complex.star_def,
        Complex.conj_ofReal]; ring
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← pow_mul, Complex.real_smul, Complex.ofReal_pow]
  have hmeas : AEStronglyMeasurable
      (fun φ : sphere (0 : EuclideanSpace ℂ d) 1 ↦ ∏ r : Fin k, φ.val (I r) * star (φ.val (J r)))
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ d)) :=
    (continuous_finsetProd _ fun r _ ↦
      ((EuclideanSpace.proj (I r)).continuous.comp continuous_subtypeVal).mul
        (continuous_star.comp ((EuclideanSpace.proj (J r)).continuous.comp
          continuous_subtypeVal))).aestronglyMeasurable
  have hpolar := integral_stdGaussian_of_posHomog_pow
    (f := fun z : EuclideanSpace ℂ d ↦ ∏ r : Fin k, z (I r) * star (z (J r))) hmeas hhomog
  rw [show Module.finrank ℝ (EuclideanSpace ℂ d) = 2 * Fintype.card d by
      rw [← Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ d), Complex.finrank_real_complex,
        finrank_euclideanSpace],
    integral_pow_two_mul_chiMeasure Fintype.card_pos k, Complex.real_smul, hgauss] at hpolar
  push_cast at hpolar
  rw [haarStateMoment_apply, show (∑ π : Equiv.Perm (Fin k),
      if (fun r ↦ I (π r)) = J then (1 : ℂ) else 0) =
      ((Finset.univ.filter fun π : Equiv.Perm (Fin k) ↦ (fun r ↦ I (π r)) = J).card : ℂ) by
      simp [Finset.sum_boole]]
  have hfacne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hdimne : (symSubspaceDim (Fintype.card d) k : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (symSubspaceDim_pos Fintype.card_pos k).ne'
  field_simp [hfacne, hdimne]
  exact mul_left_cancel₀ (pow_ne_zero k (two_ne_zero : (2 : ℂ) ≠ 0)) (by linear_combination -hpolar)

/-- **Unitary-group orbit pushforward to `uniformSphereMeasure`.** Pushing normalized Haar measure
on `Matrix.unitaryGroup d ℂ` along `U ↦ U e₀` yields `uniformSphereMeasure (EuclideanSpace ℂ d)`.
-/
theorem map_unitaryGroup_apply_eq_uniformSphereMeasure {d : Type*} [Fintype d] [DecidableEq d]
    (e₀ : sphere (0 : EuclideanSpace ℂ d) 1) :
    (TauCeti.haarProb (Matrix.unitaryGroup d ℂ)).map
        (fun U : Matrix.unitaryGroup d ℂ ↦ UnitaryGroup.toLinearIsometryEquiv U • e₀) =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ d) := by
  have : Nontrivial (EuclideanSpace ℂ d) := ⟨⟨e₀.val, 0, ne_zero_of_mem_sphere one_ne_zero e₀⟩⟩
  let μU := TauCeti.haarProb (Matrix.unitaryGroup d ℂ)
  let μS := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ d)
  let act : Matrix.unitaryGroup d ℂ × sphere (0 : EuclideanSpace ℂ d) 1 →
      sphere (0 : EuclideanSpace ℂ d) 1 := fun p ↦ UnitaryGroup.toLinearIsometryEquiv p.1 • p.2
  have hact : Measurable act :=
    UnitaryGroup.continuous_toLinearIsometryEquiv_smul_unitSphere.measurable
  have horb : Measurable (fun U : Matrix.unitaryGroup d ℂ ↦ act (U, e₀)) :=
    hact.comp (measurable_id.prodMk measurable_const)
  ext s hs
  let ind : sphere (0 : EuclideanSpace ℂ d) 1 → ℝ≥0∞ := s.indicator fun _ ↦ 1
  have hind : Measurable (fun p ↦ ind (act p)) := (measurable_const.indicator hs).comp hact
  have hleft : ∫⁻ p, ind (act p) ∂(μU.prod μS) = μS s := by
    rw [lintegral_prod _ hind.aemeasurable]
    have hinner (U : Matrix.unitaryGroup d ℂ) : ∫⁻ φ, ind (act (U, φ)) ∂μS = μS s := by
      let fR : EuclideanSpace ℂ d ≃ₗᵢ[ℝ] EuclideanSpace ℂ d :=
        { toLinearEquiv := (UnitaryGroup.toLinearIsometryEquiv U).toLinearEquiv.restrictScalars ℝ
          norm_map' := (UnitaryGroup.toLinearIsometryEquiv U).norm_map }
      have hfun (φ : sphere (0 : EuclideanSpace ℂ d) 1) : act (U, φ) =
          Subtype.map fR (fun x hx ↦ mem_sphere_zero_iff_norm.mpr
            ((fR.norm_map x).trans (mem_sphere_zero_iff_norm.mp hx))) φ := Subtype.ext (by
        change ((UnitaryGroup.toLinearIsometryEquiv U • φ : sphere (0 : EuclideanSpace ℂ d) 1) :
          EuclideanSpace ℂ d) = UnitaryGroup.toLinearIsometryEquiv U φ.val; simp)
      simp_rw [ind, hfun]
      rw [← lintegral_map (measurable_const.indicator hs)
        (fR.continuous.measurable.subtype_map _), fR.map_uniformSphereMeasure,
        lintegral_indicator_const hs, one_mul]
    simp_rw [hinner, lintegral_const, measure_univ, mul_one]
  have hright : ∫⁻ p, ind (act p) ∂(μU.prod μS) = (μU.map (fun U ↦ act (U, e₀))) s := by
    rw [lintegral_prod_symm _ hind.aemeasurable]
    have hinner (φ : sphere (0 : EuclideanSpace ℂ d) 1) :
        ∫⁻ U, ind (act (U, φ)) ∂μU = (μU.map (fun U ↦ act (U, e₀))) s := by
      obtain ⟨g, hg⟩ := MulAction.exists_smul_eq
        (EuclideanSpace ℂ d ≃ₗᵢ[ℂ] EuclideanSpace ℂ d) e₀ φ
      obtain ⟨V, rfl⟩ := UnitaryGroup.toLinearIsometryEquiv.surjective g
      rw [show (fun U : Matrix.unitaryGroup d ℂ ↦ ind (act (U, φ))) =
          fun U ↦ ind (act (U * V, e₀)) from funext fun U ↦ by
            simp only [act, ← hg, map_mul, mul_smul],
        lintegral_mul_right_eq_self (fun U ↦ ind (act (U, e₀))) V]
      simp only [ind]
      rw [← lintegral_map (measurable_const.indicator hs) horb, lintegral_indicator_const hs,
        one_mul]
    simp_rw [hinner, lintegral_const, measure_univ, mul_one]
  exact hright.symm.trans hleft

/-- Integrating a continuous function along the unitary-group orbit of a unit vector `e₀` agrees
with integrating against `TauCeti.Probability.uniformSphereMeasure`. -/
theorem integral_unitaryGroup_apply_eq_uniformSphereMeasure {d E : Type*} [Fintype d]
    [DecidableEq d] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e₀ : sphere (0 : EuclideanSpace ℂ d) 1) {f : sphere (0 : EuclideanSpace ℂ d) 1 → E}
    (hf : Continuous f) :
    ∫ U : Matrix.unitaryGroup d ℂ, f (UnitaryGroup.toLinearIsometryEquiv U • e₀)
        ∂TauCeti.haarProb (Matrix.unitaryGroup d ℂ) =
      ∫ φ : sphere (0 : EuclideanSpace ℂ d) 1, f φ
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ d) := by
  have horb : Measurable (fun U : Matrix.unitaryGroup d ℂ ↦
      UnitaryGroup.toLinearIsometryEquiv U • e₀) :=
    UnitaryGroup.continuous_toLinearIsometryEquiv_smul_unitSphere.measurable.comp
      (measurable_id.prodMk measurable_const)
  rw [← map_unitaryGroup_apply_eq_uniformSphereMeasure e₀,
    integral_map horb.aemeasurable hf.aestronglyMeasurable]

/-- Concrete two-level (`d = Fin 2`, `k = 2`) non-vacuity witness for `Matrix.haarStateMoment`. -/
theorem haarStateMoment_fin_two_witness :
    symSubspaceDim 2 2 = 3 ∧ (haarStateMoment (Fin 2) 2).trace = 1 ∧
      ‖haarStateMoment (Fin 2) 2‖ = (3 : ℝ)⁻¹ := by
  have hdim : symSubspaceDim 2 2 = 3 := by rw [symSubspaceDim_def]; decide
  refine ⟨hdim, trace_haarStateMoment 2, ?_⟩
  rw [l2_opNorm_haarStateMoment 2, Fintype.card_fin, hdim]; norm_num

end HaarSphereMoment

end Matrix
