module

public import PaperLib.Optimization.Control.Controllability.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.LinearAlgebra.Matrix.Basis
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Kalman Controllability, Observability, and Observable Canonical Decomposition

This module builds on the commutative-ring Kalman reachability and unobservable submodules of
`PaperLib.Optimization.Control.Controllability.Basic`, together with
`Mathlib.LinearAlgebra.Matrix.Rank` and `TauCeti.LinearAlgebra.Matrix.Rank`, to develop:

* explicit finite-horizon Kalman controllability and observability matrices
  (`Matrix.controllabilityMatrix`, `Matrix.controllabilityVectorMatrix`,
  `Matrix.observabilityMatrix`), their subspaces, and ranks over arbitrary commutative rings;
* exact matrix-to-submodule bridges identifying `Matrix.controllabilitySubspace A B` with
  `Matrix.reachableSubmodule A B` and `Matrix.unobservableSubmodule M G` with the kernel of
  `Matrix.observabilityMatrix M G` via Cayley--Hamilton truncation;
* rank-nullity identities and full-rank controllability/observability criteria over fields;
* the Kalman observable canonical block decomposition and surjective observable quotient projection
  over fields; and
* `Fin 2` separation witnesses over `ℚ`.

## Main declarations

* `Matrix.controllabilityMatrix`, `Matrix.controllabilityVectorMatrix`,
  `Matrix.controllabilitySubspace`, `Matrix.controllabilityRank`: Kalman controllability matrices,
  column-space controllability subspace, and controllability rank over any commutative ring,
  together with the single-input bridge `Matrix.controllabilityMatrix_replicateCol_apply`,
  `Matrix.controllabilitySubspace_replicateCol_eq_range_controllabilityVectorMatrix`, and
  `Matrix.controllabilityRank_replicateCol_eq_rank_controllabilityVectorMatrix`.
* `Matrix.observabilityMatrix`, `Matrix.observabilitySubspace`, `Matrix.observabilityRank`: Kalman
  observability matrix, row-space observability subspace, and observability rank over any
  commutative ring.
* `Matrix.controllabilitySubspace_eq_reachableSubmodule`,
  `Matrix.unobservableSubmodule_eq_ker_observabilityMatrix`: Cayley--Hamilton matrix-to-submodule
  bridges over any commutative ring.
* `Matrix.controllabilityRank_le`, `Matrix.controllabilityRank_eq_card_iff_subspace_eq_top`,
  `Matrix.controllabilityRank_eq_card_iff_isControllable`, `Matrix.observabilityRank_eq_rank`,
  `Matrix.observabilityRank_le`, `Matrix.finrank_unobservableSubmodule_add_observabilityRank`,
  `Matrix.finrank_unobservableSubmodule_eq_sub`,
  `Matrix.observabilityRank_eq_card_iff_mulVec_injective`,
  `Matrix.observabilityRank_eq_card_iff_unobservableSubmodule_eq_bot`,
  `Matrix.observabilityRank_eq_card_iff_isObservable`: rank-nullity and full-rank
  characterizations over fields.
* `Matrix.kalmanBlockEquiv`, `Matrix.exists_kalman_observable_decomposition`,
  `Matrix.exists_kalman_observable_projection`: the Kalman observable canonical block decomposition
  and the induced surjective observable quotient projection over any field.
* `Matrix.exists_observable_fin_two_rat_witness`,
  `Matrix.exists_partially_unobservable_fin_two_rat_witness`,
  `Matrix.exists_controllable_fin_two_rat_witness`,
  `Matrix.exists_uncontrollable_fin_two_rat_witness`: nontrivial separation witnesses on `Fin 2`
  over `ℚ`.

## References

* Alexander Zuyev, Julia Kalosha, *Observer Design for a Flexible Structure with Distributed and
  Point Sensors*, arXiv:2112.08737 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

section KalmanDefinitions

variable {m n k R : Type*} [Fintype m] [DecidableEq m] [CommRing R]

/-- The Kalman controllability matrix `[B, A B, …, A^(|m| - 1) B]` of a matrix pair `(A, B)` over
a commutative ring `R`, with columns indexed by `Fin (Fintype.card m) × k`. -/
def controllabilityMatrix (A : Matrix m m R) (B : Matrix m k R) :
    Matrix m (Fin (Fintype.card m) × k) R :=
  Matrix.of fun i p ↦ (A ^ (p.1 : ℕ) * B) i p.2

/-- Definitional unfolding of `Matrix.controllabilityMatrix`. -/
theorem controllabilityMatrix_def (A : Matrix m m R) (B : Matrix m k R) :
    controllabilityMatrix A B = Matrix.of fun i p ↦ (A ^ (p.1 : ℕ) * B) i p.2 :=
  rfl

/-- Entrywise evaluation of `Matrix.controllabilityMatrix`. -/
@[simp, grind =]
theorem controllabilityMatrix_apply (A : Matrix m m R) (B : Matrix m k R) (i : m)
    (p : Fin (Fintype.card m) × k) :
    controllabilityMatrix A B i p = (A ^ (p.1 : ℕ) * B) i p.2 :=
  rfl

/-- The single-input Kalman controllability matrix `[b, A b, …, A^(|m| - 1) b]` of a pair `(A, b)`
over a commutative ring `R`. -/
def controllabilityVectorMatrix (A : Matrix m m R) (b : m → R) :
    Matrix m (Fin (Fintype.card m)) R :=
  Matrix.of fun i t ↦ (A ^ (t : ℕ) *ᵥ b) i

/-- Definitional unfolding of `Matrix.controllabilityVectorMatrix`. -/
theorem controllabilityVectorMatrix_def (A : Matrix m m R) (b : m → R) :
    controllabilityVectorMatrix A b = Matrix.of fun i (t : Fin (Fintype.card m)) ↦
      (A ^ (t : ℕ) *ᵥ b) i :=
  rfl

/-- Entrywise evaluation of `Matrix.controllabilityVectorMatrix`. -/
@[simp, grind =]
theorem controllabilityVectorMatrix_apply (A : Matrix m m R) (b : m → R) (i : m)
    (t : Fin (Fintype.card m)) :
    controllabilityVectorMatrix A b i t = (A ^ (t : ℕ) *ᵥ b) i :=
  rfl

/-- The Kalman controllability subspace of `(A, B)` over a commutative ring `R`, defined as the
column space of `Matrix.controllabilityMatrix A B`. -/
noncomputable def controllabilitySubspace [Fintype k] (A : Matrix m m R) (B : Matrix m k R) :
    Submodule R (m → R) :=
  LinearMap.range (controllabilityMatrix A B).mulVecLin

/-- Definitional unfolding of `Matrix.controllabilitySubspace`. -/
theorem controllabilitySubspace_def [Fintype k] (A : Matrix m m R) (B : Matrix m k R) :
    controllabilitySubspace A B = LinearMap.range (controllabilityMatrix A B).mulVecLin :=
  rfl

/-- Membership characterization for `Matrix.controllabilitySubspace`. -/
@[simp]
theorem mem_controllabilitySubspace_iff [Fintype k] {A : Matrix m m R} {B : Matrix m k R}
    {v : m → R} :
    v ∈ controllabilitySubspace A B ↔ ∃ u, controllabilityMatrix A B *ᵥ u = v :=
  Iff.rfl

/-- The Kalman controllability rank of `(A, B)` over a commutative ring `R`, defined as the
`Module.finrank` of `Matrix.controllabilitySubspace A B`. -/
noncomputable def controllabilityRank [Fintype k] (A : Matrix m m R) (B : Matrix m k R) : ℕ :=
  Module.finrank R (controllabilitySubspace A B)

/-- Definitional unfolding of `Matrix.controllabilityRank`. -/
theorem controllabilityRank_def [Fintype k] (A : Matrix m m R) (B : Matrix m k R) :
    controllabilityRank A B = Module.finrank R (controllabilitySubspace A B) :=
  rfl

/-- Over any commutative ring `R`, `Matrix.controllabilityRank A B` equals the matrix rank of
`Matrix.controllabilityMatrix A B`. -/
theorem controllabilityRank_eq_rank [Fintype k] (A : Matrix m m R) (B : Matrix m k R) :
    controllabilityRank A B = (controllabilityMatrix A B).rank :=
  Matrix.finrank_range_mulVecLin (controllabilityMatrix A B)

/-- The Kalman observability matrix stacking `G, G M, …, G M^(|m| - 1)` for a pair `(M, G)` over
a commutative ring `R`, with rows indexed by `Fin (Fintype.card m) × n`. -/
def observabilityMatrix (M : Matrix m m R) (G : Matrix n m R) :
    Matrix (Fin (Fintype.card m) × n) m R :=
  Matrix.of fun p j ↦ (G * M ^ (p.1 : ℕ)) p.2 j

/-- Definitional unfolding of `Matrix.observabilityMatrix`. -/
theorem observabilityMatrix_def (M : Matrix m m R) (G : Matrix n m R) :
    observabilityMatrix M G = Matrix.of fun p j ↦ (G * M ^ (p.1 : ℕ)) p.2 j :=
  rfl

/-- Entrywise evaluation of `Matrix.observabilityMatrix`. -/
@[simp, grind =]
theorem observabilityMatrix_apply (M : Matrix m m R) (G : Matrix n m R)
    (p : Fin (Fintype.card m) × n) (j : m) :
    observabilityMatrix M G p j = (G * M ^ (p.1 : ℕ)) p.2 j :=
  rfl

/-- Action of `Matrix.observabilityMatrix M G` on a state vector `v`. -/
theorem observabilityMatrix_mulVec_apply (M : Matrix m m R) (G : Matrix n m R) (v : m → R)
    (p : Fin (Fintype.card m) × n) :
    (observabilityMatrix M G *ᵥ v) p = ((G * M ^ (p.1 : ℕ)) *ᵥ v) p.2 := by
  simp [Matrix.mulVec, dotProduct]

/-- The Kalman observability subspace of `(M, G)` over a commutative ring `R`, defined as the
row space of `Matrix.observabilityMatrix M G` (the column space of its transpose). -/
noncomputable def observabilitySubspace [Fintype n] (M : Matrix m m R) (G : Matrix n m R) :
    Submodule R (m → R) :=
  LinearMap.range (observabilityMatrix M G)ᵀ.mulVecLin

/-- Definitional unfolding of `Matrix.observabilitySubspace`. -/
theorem observabilitySubspace_def [Fintype n] (M : Matrix m m R) (G : Matrix n m R) :
    observabilitySubspace M G = LinearMap.range (observabilityMatrix M G)ᵀ.mulVecLin :=
  rfl

/-- Membership characterization for `Matrix.observabilitySubspace`. -/
@[simp]
theorem mem_observabilitySubspace_iff [Fintype n] {M : Matrix m m R} {G : Matrix n m R}
    {v : m → R} :
    v ∈ observabilitySubspace M G ↔ ∃ u, (observabilityMatrix M G)ᵀ *ᵥ u = v :=
  Iff.rfl

/-- The Kalman observability rank of `(M, G)` over a commutative ring `R`, defined as the
`Module.finrank` of `Matrix.observabilitySubspace M G`. -/
noncomputable def observabilityRank [Fintype n] (M : Matrix m m R) (G : Matrix n m R) : ℕ :=
  Module.finrank R (observabilitySubspace M G)

/-- Definitional unfolding of `Matrix.observabilityRank`. -/
theorem observabilityRank_def [Fintype n] (M : Matrix m m R) (G : Matrix n m R) :
    observabilityRank M G = Module.finrank R (observabilitySubspace M G) :=
  rfl

/-- Entrywise bridge identifying the controllability matrix of a replicated column
`replicateCol k b` with the single-input controllability vector matrix
`controllabilityVectorMatrix A b`. -/
theorem controllabilityMatrix_replicateCol_apply (A : Matrix m m R) (b : m → R) (i : m)
    (p : Fin (Fintype.card m) × k) :
    controllabilityMatrix A (replicateCol k b) i p = controllabilityVectorMatrix A b i p.1 := by
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- For a single-column input matrix `replicateCol (Fin 1) b`, the controllability subspace agrees
with the column space of `controllabilityVectorMatrix A b`. -/
theorem controllabilitySubspace_replicateCol_eq_range_controllabilityVectorMatrix
    (A : Matrix m m R) (b : m → R) :
    controllabilitySubspace A (replicateCol (Fin 1) b) =
      LinearMap.range (controllabilityVectorMatrix A b).mulVecLin := by
  ext v
  simp only [mem_controllabilitySubspace_iff, LinearMap.mem_range, mulVecLin_apply]
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨fun t ↦ u (t, 0), ?_⟩
    ext i
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_one,
      controllabilityMatrix_replicateCol_apply]
  · rintro ⟨u, rfl⟩
    refine ⟨fun p ↦ u p.1, ?_⟩
    ext i
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_one,
      controllabilityMatrix_replicateCol_apply]

/-- For a single-column input matrix `replicateCol (Fin 1) b`, the controllability rank equals
the matrix rank of `controllabilityVectorMatrix A b`. -/
theorem controllabilityRank_replicateCol_eq_rank_controllabilityVectorMatrix
    (A : Matrix m m R) (b : m → R) :
    controllabilityRank A (replicateCol (Fin 1) b) = (controllabilityVectorMatrix A b).rank := by
  rw [controllabilityRank_def,
    controllabilitySubspace_replicateCol_eq_range_controllabilityVectorMatrix,
    Matrix.finrank_range_mulVecLin]

end KalmanDefinitions

section CayleyHamiltonBridges

variable {m n k R : Type*} [Fintype m] [DecidableEq m] [CommRing R]

/-- Over any commutative ring `R`, the column space `Matrix.controllabilitySubspace A B` of the
finite Kalman controllability matrix equals the infinite-horizon reachable submodule
`Matrix.reachableSubmodule A B`. -/
theorem controllabilitySubspace_eq_reachableSubmodule [Fintype k] (A : Matrix m m R)
    (B : Matrix m k R) :
    controllabilitySubspace A B = reachableSubmodule A B := by
  rw [← reachableSubmoduleUpTo_card A B]
  refine le_antisymm ?_ (iSup₂_le fun j hj ↦ ?_)
  · rintro y ⟨u, rfl⟩
    have hsum : controllabilityMatrix A B *ᵥ u =
        ∑ t : Fin (Fintype.card m), (A ^ (t : ℕ) * B) *ᵥ fun c ↦ u (t, c) := by
      ext i
      simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_apply]
    rw [mulVecLin_apply, hsum]
    exact Submodule.sum_mem _ fun t _ ↦
      pow_mul_mulVec_mem_reachableSubmoduleUpTo t.isLt (fun c ↦ u (t, c))
  · rintro y ⟨v, rfl⟩
    have hjlt : j < Fintype.card m := Finset.mem_range.mp hj
    refine ⟨fun p ↦ if p.1 = ⟨j, hjlt⟩ then v p.2 else 0, ?_⟩
    ext i
    simp only [mulVecLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      controllabilityMatrix_apply]
    rw [Finset.sum_eq_single ⟨j, hjlt⟩
      (fun t _ hne ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hne])
      (fun h ↦ False.elim (h (Finset.mem_univ _)))]
    simp

/-- Over any commutative ring `R`, the Kalman unobservable submodule
`Matrix.unobservableSubmodule M G` coincides with the kernel of the finite Kalman observability
matrix `Matrix.observabilityMatrix M G`. -/
theorem unobservableSubmodule_eq_ker_observabilityMatrix (M : Matrix m m R) (G : Matrix n m R) :
    unobservableSubmodule M G = LinearMap.ker (observabilityMatrix M G).mulVecLin := by
  rw [← unobservableSubmoduleUpTo_card M G]
  ext v
  rw [mem_unobservableSubmoduleUpTo_iff, LinearMap.mem_ker, mulVecLin_apply]
  constructor
  · intro hv
    ext p
    rw [observabilityMatrix_mulVec_apply, hv p.1 p.1.isLt]
    rfl
  · intro hv t ht
    ext i
    have hp := congrFun hv (⟨t, ht⟩, i)
    rwa [observabilityMatrix_mulVec_apply] at hp

end CayleyHamiltonBridges

section ObservableDecomposition

variable {K : Type*} [Field K]

section RankNullity

variable {m n k : Type*} [Fintype m] [DecidableEq m]

/-- Over a field, the controllability rank of `(A, B)` is at most the state dimension
`Fintype.card m`. -/
theorem controllabilityRank_le [Fintype k] (A : Matrix m m K) (B : Matrix m k K) :
    controllabilityRank A B ≤ Fintype.card m := by
  rw [controllabilityRank_eq_rank]
  exact (controllabilityMatrix A B).rank_le_card_height

/-- Over a field, `(A, B)` has full controllability rank `Fintype.card m` if and only if its
controllability subspace is the entire state space `⊤`. -/
theorem controllabilityRank_eq_card_iff_subspace_eq_top [Fintype k] (A : Matrix m m K)
    (B : Matrix m k K) :
    controllabilityRank A B = Fintype.card m ↔ controllabilitySubspace A B = ⊤ := by
  rw [controllabilityRank_def, ← Module.finrank_fintype_fun_eq_card K]
  exact ⟨Submodule.eq_top_of_finrank_eq, fun h ↦ by rw [h, finrank_top]⟩

/-- Over a field, `(A, B)` has full controllability rank `Fintype.card m` if and only if
`Matrix.IsControllable A B`. -/
theorem controllabilityRank_eq_card_iff_isControllable [Fintype k] (A : Matrix m m K)
    (B : Matrix m k K) :
    controllabilityRank A B = Fintype.card m ↔ IsControllable A B := by
  rw [controllabilityRank_eq_card_iff_subspace_eq_top,
    controllabilitySubspace_eq_reachableSubmodule, isControllable_iff]

/-- Over a field, the observability rank of `(M, G)` equals the matrix rank of
`Matrix.observabilityMatrix M G`. -/
theorem observabilityRank_eq_rank [Fintype n] (M : Matrix m m K) (G : Matrix n m K) :
    observabilityRank M G = (observabilityMatrix M G).rank := by
  rw [observabilityRank_def, observabilitySubspace_def, Matrix.finrank_range_mulVecLin,
    Matrix.rank_transpose]

/-- Over a field, the observability rank of `(M, G)` is at most the state dimension
`Fintype.card m`. -/
theorem observabilityRank_le [Fintype n] (M : Matrix m m K) (G : Matrix n m K) :
    observabilityRank M G ≤ Fintype.card m := by
  rw [observabilityRank_eq_rank]
  exact (observabilityMatrix M G).rank_le_card_width

/-- **Observability rank-nullity identity.** Over a field, the dimension of the unobservable
submodule and the observability rank sum to the state dimension `Fintype.card m`. -/
theorem finrank_unobservableSubmodule_add_observabilityRank [Fintype n] (M : Matrix m m K)
    (G : Matrix n m K) :
    Module.finrank K (unobservableSubmodule M G) + observabilityRank M G = Fintype.card m := by
  rw [unobservableSubmodule_eq_ker_observabilityMatrix, observabilityRank_eq_rank,
    ← Matrix.finrank_range_mulVecLin, add_comm]
  simpa [Module.finrank_fintype_fun_eq_card] using
    (observabilityMatrix M G).mulVecLin.finrank_range_add_finrank_ker

/-- Over a field, the dimension of the unobservable submodule equals
`Fintype.card m - observabilityRank M G`. -/
theorem finrank_unobservableSubmodule_eq_sub [Fintype n] (M : Matrix m m K) (G : Matrix n m K) :
    Module.finrank K (unobservableSubmodule M G) = Fintype.card m - observabilityRank M G := by
  have h := finrank_unobservableSubmodule_add_observabilityRank M G
  omega

/-- Over a field, `(M, G)` has full observability rank `Fintype.card m` if and only if
multiplication by `Matrix.observabilityMatrix M G` is injective. -/
theorem observabilityRank_eq_card_iff_mulVec_injective [Fintype n] (M : Matrix m m K)
    (G : Matrix n m K) :
    observabilityRank M G = Fintype.card m ↔
      Function.Injective (observabilityMatrix M G).mulVec := by
  rw [observabilityRank_eq_rank, Matrix.rank_eq_card_iff_mulVec_injective]

/-- Over a field, `(M, G)` has full observability rank `Fintype.card m` if and only if its
unobservable submodule is trivial (`⊥`). -/
theorem observabilityRank_eq_card_iff_unobservableSubmodule_eq_bot [Fintype n] (M : Matrix m m K)
    (G : Matrix n m K) :
    observabilityRank M G = Fintype.card m ↔ unobservableSubmodule M G = ⊥ := by
  rw [observabilityRank_eq_card_iff_mulVec_injective,
    unobservableSubmodule_eq_ker_observabilityMatrix, LinearMap.ker_eq_bot, ← Matrix.coe_mulVecLin]

/-- Over a field, `(M, G)` has full observability rank `Fintype.card m` if and only if
`Matrix.IsObservable M G`. -/
theorem observabilityRank_eq_card_iff_isObservable [Fintype n] (M : Matrix m m K)
    (G : Matrix n m K) :
    observabilityRank M G = Fintype.card m ↔ IsObservable M G :=
  observabilityRank_eq_card_iff_unobservableSubmodule_eq_bot M G

end RankNullity

/-- Block-partition equivalence `Fin (m - r) ⊕ Fin r ≃ Fin m` placing the `m - r` unobservable
coordinates before the `r` observable coordinates. -/
def kalmanBlockEquiv {m r : ℕ} (hr : r ≤ m) : Fin (m - r) ⊕ Fin r ≃ Fin m :=
  finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hr))

/-- Left-summand evaluation of `Matrix.kalmanBlockEquiv`. -/
@[simp]
theorem kalmanBlockEquiv_inl {m r : ℕ} (hr : r ≤ m) (i : Fin (m - r)) :
    kalmanBlockEquiv hr (Sum.inl i) = Fin.cast (Nat.sub_add_cancel hr) (Fin.castAdd r i) :=
  rfl

/-- Right-summand evaluation of `Matrix.kalmanBlockEquiv`. -/
@[simp]
theorem kalmanBlockEquiv_inr {m r : ℕ} (hr : r ≤ m) (j : Fin r) :
    kalmanBlockEquiv hr (Sum.inr j) = Fin.cast (Nat.sub_add_cancel hr) (Fin.natAdd (m - r) j) :=
  rfl

/-- **Kalman observable canonical decomposition.** Over any field `K`, for any state-space pair
`(M, G)` with `M : Matrix (Fin m) (Fin m) K`, `G : Matrix (Fin n) (Fin m) K`, and observability
rank `r = observabilityRank M G`, there exists an invertible change-of-basis matrix `P` putting
`P * M * P⁻¹` into block upper-triangular form `fromBlocks M₁ M₂ 0 M₃` and `G * P⁻¹` into
`fromCols 0 G₁` with respect to `kalmanBlockEquiv`. -/
theorem exists_kalman_observable_decomposition {m n : ℕ} (M : Matrix (Fin m) (Fin m) K)
    (G : Matrix (Fin n) (Fin m) K) :
    let r := observabilityRank M G
    let e := kalmanBlockEquiv (by simpa using observabilityRank_le M G)
    ∃ (P : Matrix (Fin m) (Fin m) K)
      (M₁ : Matrix (Fin (m - r)) (Fin (m - r)) K)
      (M₂ : Matrix (Fin (m - r)) (Fin r) K)
      (M₃ : Matrix (Fin r) (Fin r) K)
      (G₁ : Matrix (Fin n) (Fin r) K),
      IsUnit P.det ∧
      (P * M * P⁻¹).submatrix e e = Matrix.fromBlocks M₁ M₂ 0 M₃ ∧
      (G * P⁻¹).submatrix id e = Matrix.fromCols 0 G₁ := by
  intro r e
  let U : Submodule K (Fin m → K) := unobservableSubmodule M G
  have hUdim : Module.finrank K U = m - r := by
    simpa [U, r] using finrank_unobservableSubmodule_eq_sub M G
  have hr : r ≤ m := by simpa [r] using observabilityRank_le M G
  obtain ⟨W, hUW⟩ := Submodule.exists_isCompl U
  have hWdim : Module.finrank K W = r := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hUW
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hUdim] at hsum
    omega
  let bU : Module.Basis (Fin (m - r)) K U := (Module.finBasis K U).reindex (finCongr hUdim)
  let bW : Module.Basis (Fin r) K W := (Module.finBasis K W).reindex (finCongr hWdim)
  let eUW : (U × W) ≃ₗ[K] (Fin m → K) := Submodule.prodEquivOfIsCompl U W hUW
  let bSum : Module.Basis (Fin (m - r) ⊕ Fin r) K (Fin m → K) := (bU.prod bW).map eUW
  let b : Module.Basis (Fin m) K (Fin m → K) := bSum.reindex e
  let bStd : Module.Basis (Fin m) K (Fin m → K) := Pi.basisFun K (Fin m)
  let P : Matrix (Fin m) (Fin m) K := b.toMatrix bStd
  let Q : Matrix (Fin m) (Fin m) K := bStd.toMatrix b
  have hPQ : P * Q = 1 := b.toMatrix_mul_toMatrix_flip bStd
  have hPdet : IsUnit P.det := isUnit_det_of_right_inverse hPQ
  have hPinv : P⁻¹ = Q := inv_eq_right_inv hPQ
  have hPMP : P * M * P⁻¹ = LinearMap.toMatrix b b M.mulVecLin := by
    have hMstd : LinearMap.toMatrix bStd bStd M.mulVecLin = M := by
      ext i j
      simp [bStd]
    calc
      P * M * P⁻¹ =
          b.toMatrix bStd * LinearMap.toMatrix bStd bStd M.mulVecLin * bStd.toMatrix b := by
        rw [hPinv, hMstd]
      _ = LinearMap.toMatrix b b M.mulVecLin :=
        basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix b bStd b bStd M.mulVecLin
  have hGP : G * P⁻¹ = LinearMap.toMatrix b (Pi.basisFun K (Fin n)) G.mulVecLin := by
    have hGstd : LinearMap.toMatrix bStd (Pi.basisFun K (Fin n)) G.mulVecLin = G := by
      ext i j
      simp [bStd]
    calc
      G * P⁻¹ = LinearMap.toMatrix bStd (Pi.basisFun K (Fin n)) G.mulVecLin * bStd.toMatrix b := by
        rw [hPinv, hGstd]
      _ = LinearMap.toMatrix b (Pi.basisFun K (Fin n)) G.mulVecLin :=
        linearMap_toMatrix_mul_basis_toMatrix b bStd (Pi.basisFun K (Fin n)) G.mulVecLin
  have hbSum_inl (i : Fin (m - r)) : bSum (Sum.inl i) ∈ U := by
    change eUW ((bU.prod bW) (Sum.inl i)) ∈ U
    simp [eUW, Module.Basis.prod, Submodule.coe_prodEquivOfIsCompl']
  have hbSum_repr_inr_of_mem {v : Fin m → K} (hv : v ∈ U) (j : Fin r) :
      bSum.repr v (Sum.inr j) = 0 := by
    change (bU.prod bW).repr (eUW.symm v) (Sum.inr j) = 0
    have heq : eUW.symm v = ((⟨v, hv⟩ : U), (0 : W)) :=
      Submodule.prodEquivOfIsCompl_symm_apply_left U W hUW (⟨v, hv⟩ : U)
    rw [heq]
    simp [Module.Basis.prod_repr_inr]
  have hb_inl (i : Fin (m - r)) : b (e (Sum.inl i)) = bSum (Sum.inl i) := by
    simp [b]
  have hb_repr_inr (v : Fin m → K) (j : Fin r) :
      b.repr v (e (Sum.inr j)) = bSum.repr v (Sum.inr j) := by
    simp [b]
  let A : Matrix (Fin (m - r) ⊕ Fin r) (Fin (m - r) ⊕ Fin r) K := (P * M * P⁻¹).submatrix e e
  let C : Matrix (Fin n) (Fin (m - r) ⊕ Fin r) K := (G * P⁻¹).submatrix id e
  refine ⟨P, A.toBlocks₁₁, A.toBlocks₁₂, A.toBlocks₂₂, C.toCols₂, hPdet, ?_, ?_⟩
  · ext (i | j) (i' | j')
    · rfl
    · rfl
    · simp only [A, Matrix.submatrix_apply, hPMP, LinearMap.toMatrix_apply, mulVecLin_apply,
        Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      rw [hb_inl, hb_repr_inr]
      exact hbSum_repr_inr_of_mem
        (map_mulVecLin_unobservableSubmodule_le M G ⟨bSum (Sum.inl i'), hbSum_inl i', rfl⟩) j
    · rfl
  · ext l (i | j)
    · simp only [C, Matrix.submatrix_apply, id_eq, hGP, LinearMap.toMatrix_apply, mulVecLin_apply,
        Pi.basisFun_repr, Matrix.fromCols_apply_inl, Matrix.zero_apply]
      have h0 : G *ᵥ bSum (Sum.inl i) = 0 := by
        simpa using (mem_unobservableSubmodule_iff.mp (hbSum_inl i)) 0
      rw [hb_inl]
      exact congrFun h0 l
    · rfl

/-- **Kalman observable quotient projection.** Over any field `K`, for any state-space pair `(M, G)`
with `M : Matrix (Fin m) (Fin m) K`, `G : Matrix (Fin n) (Fin m) K`, and observability rank
`r = observabilityRank M G`, there exists a full-row-rank projection matrix
`P₂ : Matrix (Fin r) (Fin m) K` and reduced observable dynamics `(M₃, G₁)` on `Fin r` satisfying
`P₂ * M = M₃ * P₂` and `G = G₁ * P₂`. -/
theorem exists_kalman_observable_projection {m n : ℕ} (M : Matrix (Fin m) (Fin m) K)
    (G : Matrix (Fin n) (Fin m) K) :
    let r := observabilityRank M G
    ∃ (P₂ : Matrix (Fin r) (Fin m) K)
      (M₃ : Matrix (Fin r) (Fin r) K)
      (G₁ : Matrix (Fin n) (Fin r) K),
      P₂.rank = r ∧ Function.Surjective P₂.mulVec ∧ P₂ * M = M₃ * P₂ ∧ G = G₁ * P₂ := by
  intro r
  let e := kalmanBlockEquiv (by simpa [r] using observabilityRank_le M G)
  obtain ⟨P, M₁, M₂, M₃, G₁, hPdet, hM, hG⟩ := exists_kalman_observable_decomposition M G
  have hPinvP : P⁻¹ * P = 1 := nonsing_inv_mul P hPdet
  have hPPinv : P * P⁻¹ = 1 := mul_nonsing_inv P hPdet
  let P₁ : Matrix (Fin (m - r)) (Fin m) K := (P.submatrix e id).toRows₁
  let P₂ : Matrix (Fin r) (Fin m) K := (P.submatrix e id).toRows₂
  let Q₁ : Matrix (Fin m) (Fin (m - r)) K := (P⁻¹.submatrix id e).toCols₁
  let Q₂ : Matrix (Fin m) (Fin r) K := (P⁻¹.submatrix id e).toCols₂
  have hP_rows : P.submatrix e id = Matrix.fromRows P₁ P₂ := (fromRows_toRows _).symm
  have hQ_cols : P⁻¹.submatrix id e = Matrix.fromCols Q₁ Q₂ := (fromCols_toCols _).symm
  have hP₂Q₂ : P₂ * Q₂ = 1 := by
    have hprod : Matrix.fromRows P₁ P₂ * Matrix.fromCols Q₁ Q₂ = (1 : Matrix _ _ K) := by
      rw [← hP_rows, ← hQ_cols]
      calc
        P.submatrix e id * P⁻¹.submatrix id e = (P * P⁻¹).submatrix e e := by
          ext i j
          simp [Matrix.mul_apply]
        _ = (1 : Matrix (Fin m) (Fin m) K).submatrix e e := by rw [hPPinv]
        _ = 1 := submatrix_one_equiv e
    rw [fromRows_mul_fromCols] at hprod
    ext i j
    have hij := congrFun (congrFun hprod (Sum.inr i)) (Sum.inr j)
    simpa [Matrix.one_apply] using hij
  have hsurj : Function.Surjective P₂.mulVec := by
    intro y
    refine ⟨Q₂ *ᵥ y, ?_⟩
    rw [Matrix.mulVec_mulVec, hP₂Q₂, Matrix.one_mulVec]
  have hrank : P₂.rank = r := by
    have hrange : LinearMap.range P₂.mulVecLin = ⊤ :=
      LinearMap.range_eq_top.mpr hsurj
    rw [← Matrix.finrank_range_mulVecLin, hrange, finrank_top,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hP₂M : P₂ * M = M₃ * P₂ := by
    have hmul :
        Matrix.fromRows P₁ P₂ * M =
          Matrix.fromBlocks M₁ M₂ 0 M₃ * Matrix.fromRows P₁ P₂ := by
      rw [← hP_rows, ← hM]
      calc
        P.submatrix e id * M = (P * M).submatrix e id := by
          ext i j
          simp [Matrix.mul_apply]
        _ = (P * M * P⁻¹ * P).submatrix e id := by
          rw [Matrix.mul_assoc (P * M), hPinvP, Matrix.mul_one]
        _ = (P * M * P⁻¹).submatrix e e * P.submatrix e id := by
          rw [submatrix_mul_equiv _ _ _ e]
    rw [fromRows_mul, fromBlocks_mul_fromRows, Matrix.zero_mul, zero_add] at hmul
    exact congrArg Matrix.toRows₂ hmul
  have hG_eq : G = G₁ * P₂ := by
    have hmul : G = Matrix.fromCols 0 G₁ * Matrix.fromRows P₁ P₂ := by
      rw [← hG, ← hP_rows, submatrix_mul_equiv _ _ _ e, Matrix.mul_assoc, hPinvP, Matrix.mul_one,
        submatrix_id_id]
    simpa [fromCols_mul_fromRows] using hmul
  exact ⟨P₂, M₃, G₁, hrank, hsurj, hP₂M, hG_eq⟩

end ObservableDecomposition

section Witnesses

/-- Concrete observable pair on `Fin 2` over `ℚ` with full observability rank `2` and trivial
unobservable submodule `⊥`. -/
theorem exists_observable_fin_two_rat_witness :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℚ) (G : Matrix (Fin 1) (Fin 2) ℚ),
      observabilityRank M G = 2 ∧ unobservableSubmodule M G = ⊥ := by
  let M : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let G : Matrix (Fin 1) (Fin 2) ℚ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  have hbot : unobservableSubmodule M G = ⊥ := by
    refine eq_bot_iff.mpr fun v hv ↦ ?_
    rw [Submodule.mem_bot]
    have h0 := congrFun ((mem_unobservableSubmodule_iff.mp hv) 0) 0
    have h1 := congrFun ((mem_unobservableSubmodule_iff.mp hv) 1) 0
    have hv0 : v 0 = 0 := by
      simpa [M, G, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
    have hv1 : v 1 = 0 := by
      simpa [M, G, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h1
    ext i
    fin_cases i
    · exact hv0
    · exact hv1
  refine ⟨M, G, ?_, hbot⟩
  have hfull := (observabilityRank_eq_card_iff_unobservableSubmodule_eq_bot M G).mpr hbot
  simpa using hfull

/-- Concrete partially unobservable pair on `Fin 2` over `ℚ` with observability rank `1` and
nontrivial unobservable submodule. -/
theorem exists_partially_unobservable_fin_two_rat_witness :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℚ) (G : Matrix (Fin 1) (Fin 2) ℚ),
      observabilityRank M G = 1 ∧ unobservableSubmodule M G ≠ ⊥ := by
  let M : Matrix (Fin 2) (Fin 2) ℚ :=
    Matrix.of fun i j ↦ if i = j then (i : ℚ) + 1 else 0
  let G : Matrix (Fin 1) (Fin 2) ℚ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  let e₁ : Fin 2 → ℚ := Pi.single 1 1
  have hmem_iff (v : Fin 2 → ℚ) : v ∈ unobservableSubmodule M G ↔ v 0 = 0 := by
    rw [← unobservableSubmoduleUpTo_card M G, mem_unobservableSubmoduleUpTo_iff]
    constructor
    · intro h
      have h0 := congrFun (h 0 (by decide)) 0
      simpa [M, G, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
    · intro hv0 t ht
      have ht2 : t < 2 := by simpa using ht
      have hcases : t = 0 ∨ t = 1 := by omega
      rcases hcases with rfl | rfl
      · ext l
        fin_cases l
        simpa [M, G, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hv0
      · ext l
        fin_cases l
        simpa [M, G, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hv0
  have hspan : unobservableSubmodule M G = Submodule.span ℚ ({e₁} : Set (Fin 2 → ℚ)) := by
    ext v
    rw [hmem_iff, Submodule.mem_span_singleton]
    constructor
    · intro hv0
      refine ⟨v 1, ?_⟩
      ext i
      fin_cases i
      · simpa [e₁] using hv0.symm
      · simp [e₁]
    · rintro ⟨a, rfl⟩
      simp [e₁]
  have he₁_ne : e₁ ≠ 0 := by
    intro h
    have h1 := congrFun h 1
    simp [e₁] at h1
  have hdim : Module.finrank ℚ (unobservableSubmodule M G) = 1 := by
    rw [hspan, finrank_span_singleton he₁_ne]
  have hrank : observabilityRank M G = 1 := by
    have hsum := finrank_unobservableSubmodule_add_observabilityRank M G
    rw [hdim, Fintype.card_fin] at hsum
    omega
  have hne : unobservableSubmodule M G ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hdim
    omega
  exact ⟨M, G, hrank, hne⟩

/-- Concrete controllable pair on `Fin 2` over `ℚ` with full controllability rank `2` and
controllability subspace equal to `⊤`. -/
theorem exists_controllable_fin_two_rat_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℚ) (B : Matrix (Fin 2) (Fin 1) ℚ),
      controllabilityRank A B = 2 ∧ controllabilitySubspace A B = ⊤ := by
  let A : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let b : Fin 2 → ℚ := Pi.single 1 1
  let B : Matrix (Fin 2) (Fin 1) ℚ := replicateCol (Fin 1) b
  have htop : controllabilitySubspace A B = ⊤ := by
    rw [controllabilitySubspace_replicateCol_eq_range_controllabilityVectorMatrix,
      Submodule.eq_top_iff']
    intro v
    rw [LinearMap.mem_range]
    refine ⟨fun t ↦ if (t : ℕ) = 0 then v 1 else v 0, ?_⟩
    ext i
    rw [mulVecLin_apply, Matrix.mulVec, dotProduct,
      ← Equiv.sum_comp (finCongr (Fintype.card_fin 2)).symm]
    fin_cases i <;>
      simp [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hrank : controllabilityRank A B = 2 := by
    simpa using (controllabilityRank_eq_card_iff_subspace_eq_top A B).mpr htop
  exact ⟨A, B, hrank, htop⟩

/-- Concrete uncontrollable pair on `Fin 2` over `ℚ` with controllability rank `1` and proper
controllability subspace. -/
theorem exists_uncontrollable_fin_two_rat_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℚ) (B : Matrix (Fin 2) (Fin 1) ℚ),
      controllabilityRank A B = 1 ∧ controllabilitySubspace A B ≠ ⊤ := by
  let A : Matrix (Fin 2) (Fin 2) ℚ :=
    Matrix.of fun i j ↦ if i = j then (i : ℚ) + 1 else 0
  let b : Fin 2 → ℚ := Pi.single 0 1
  let B : Matrix (Fin 2) (Fin 1) ℚ := replicateCol (Fin 1) b
  let e2 : Fin 2 ≃ Fin (Fintype.card (Fin 2)) := (finCongr (Fintype.card_fin 2)).symm
  have hspan : controllabilitySubspace A B = Submodule.span ℚ ({b} : Set (Fin 2 → ℚ)) := by
    rw [controllabilitySubspace_replicateCol_eq_range_controllabilityVectorMatrix]
    ext v
    rw [LinearMap.mem_range, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨u, rfl⟩
      refine ⟨u (e2 0) + u (e2 1), ?_⟩
      ext i
      rw [mulVecLin_apply, Matrix.mulVec, dotProduct, ← Equiv.sum_comp e2]
      fin_cases i <;>
        simp [A, b, e2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · rintro ⟨a, rfl⟩
      refine ⟨fun t ↦ if (t : ℕ) = 0 then a else 0, ?_⟩
      ext i
      rw [mulVecLin_apply, Matrix.mulVec, dotProduct, ← Equiv.sum_comp e2]
      fin_cases i <;>
        simp [A, b, e2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hb_ne : b ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    simp [b] at h0
  have hrank : controllabilityRank A B = 1 := by
    rw [controllabilityRank_def, hspan, finrank_span_singleton hb_ne]
  have hne : controllabilitySubspace A B ≠ ⊤ := by
    intro htop
    have h2 : controllabilityRank A B = 2 := by
      simpa using (controllabilityRank_eq_card_iff_subspace_eq_top A B).mpr htop
    omega
  exact ⟨A, B, hrank, hne⟩

end Witnesses

end Matrix
