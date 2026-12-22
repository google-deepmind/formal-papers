module

public import PaperLib.Analysis.Matrix.NumericalRange
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Topology.Algebra.Star.Unitary
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Unitary Orbits, the $C$-Numerical Range, and Equal-Diagonal Reduction

For square matrices over a commutative star-ring (and specialized over $\mathbb{R}$ or $\mathbb{C}$
via `[RCLike 𝕜]`), this module develops the unitary orbit
$\mathcal{U}(A) = \{U^{\mathrm{H}} A U : U \in U(n, \mathbb{K})\}$, the Goldberg--Straus
$C$-numerical range $W_C(A) = \{\mathrm{tr}(C X) : X \in \mathcal{U}(A)\}$, Horn--Johnson's
equal-diagonal unitary reduction theorem, and unitary row reduction of rank-at-most-one matrices.

## Main declarations

- `Matrix.unitaryOrbit`, `Matrix.unitaryOrbit_def`, `Matrix.mem_unitaryOrbit_iff`,
  `Matrix.mem_unitaryOrbit_iff_conj`, `Matrix.self_mem_unitaryOrbit`,
  `Matrix.unitaryOrbit_nonempty`, `Matrix.mem_unitaryOrbit_symm`,
  `Matrix.mem_unitaryOrbit_trans`, `Matrix.unitaryOrbit_eq_iff`: unitary orbit definition and
  equivalence-relation API.
- `Matrix.trace_eq_of_mem_unitaryOrbit`, `Matrix.det_eq_of_mem_unitaryOrbit`,
  `Matrix.charpoly_eq_of_mem_unitaryOrbit`, `Matrix.frobenius_norm_eq_of_mem_unitaryOrbit`,
  `Matrix.numericalRange_eq_of_mem_unitaryOrbit`, `Matrix.isCompact_unitaryGroup`,
  `Matrix.isCompact_unitaryOrbit`: algebraic, spectral, Frobenius, and compactness invariants on
  unitary orbits.
- `Matrix.cNumericalRange`, `Matrix.cNumericalRange_def`, `Matrix.mem_cNumericalRange_iff`,
  `Matrix.mem_cNumericalRange_iff_exists_unitary`, `Matrix.cNumericalRange_nonempty`,
  `Matrix.isCompact_cNumericalRange`, `Matrix.cNumericalRange_comm`,
  `Matrix.cNumericalRange_of_mem_unitaryOrbit_left`,
  `Matrix.cNumericalRange_of_mem_unitaryOrbit_right`,
  `Matrix.cNumericalRange_conjTranspose_mul_mul_left`,
  `Matrix.cNumericalRange_conjTranspose_mul_mul_right`,
  `Matrix.cNumericalRange_conjTranspose_mul_mul`, `Matrix.cNumericalRange_zero_left`,
  `Matrix.cNumericalRange_zero_right`, `Matrix.cNumericalRange_smul_left`,
  `Matrix.cNumericalRange_smul_right`, `Matrix.cNumericalRange_add_smul_one_right`,
  `Matrix.cNumericalRange_add_smul_one_left`, `Matrix.cNumericalRange_smul_add_smul_one_right`,
  `Matrix.cNumericalRange_smul_add_smul_one_left`: $C$-numerical range API, symmetry,
  bi-unitary invariance, and affine covariance.
- `Matrix.mem_numericalRange_iff_exists_unitaryOrbit_diag`,
  `Matrix.cNumericalRange_single_diag_eq_numericalRange`: recovery of the classical numerical
  range as diagonal entries on the unitary orbit and as $W_{E_{k,k}}(A)$.
- `Matrix.exists_mem_unitaryOrbit_diag_eq_trace_div`,
  `Matrix.exists_mem_unitaryOrbit_diag_eq_zero_iff_trace_eq_zero`: Horn--Johnson equal-diagonal
  unitary reduction and zero-diagonal trace characterization.
- `Matrix.exists_mem_unitaryOrbit_eq_zero_of_ne_of_rank_le_one`: unitary row reduction for
  complex square matrices of rank at most $1$.
- `Matrix.cNumericalRange_single_zero_one_single_one_zero_fin_two`,
  `Matrix.exists_noncommuting_cNumericalRange_ne_numericalRange_fin_two`,
  `Matrix.exists_zero_diag_unitaryOrbit_non_diagonal_fin_three`,
  `Matrix.exists_zero_diag_separation_fin_three`,
  `Matrix.exists_rank_one_row_reduction_witness_fin_two`,
  `Matrix.not_exists_row_reduction_one_fin_two`: standard Lean axioms `Fin 2` and `Fin 3` witnesses.

## References

* Ryan O'Loughlin, *Describing the Numerical Range and $C$-Numerical Range of Matrices via Their
  Unitary Orbits and the Joukowsky Transform*, arXiv:2504.05481 (2025) (source licensed under CC
  BY 4.0).
-/

public section

noncomputable section

open Set
open scoped Matrix.Norms.Frobenius InnerProductSpace

namespace Matrix

/-! ### Unitary Orbits and Basic Invariants -/

section UnitaryOrbit

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [CommRing 𝕜] [StarRing 𝕜]

private lemma unitary_mul_conjTranspose {U : Matrix n n 𝕜} (hU : U ∈ unitaryGroup n 𝕜) :
    U * Uᴴ = 1 := by
  simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hU

private lemma unitary_conjTranspose_mul {U : Matrix n n 𝕜} (hU : U ∈ unitaryGroup n 𝕜) :
    Uᴴ * U = 1 := by
  simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU

private lemma conjTranspose_mem_unitaryGroup {U : Matrix n n 𝕜} (hU : U ∈ unitaryGroup n 𝕜) :
    Uᴴ ∈ unitaryGroup n 𝕜 := by
  simpa only [star_eq_conjTranspose] using Unitary.star_mem hU

/-- The unitary orbit `{Uᴴ * A * U | U ∈ unitaryGroup n 𝕜}` of a square matrix `A`. -/
def unitaryOrbit (A : Matrix n n 𝕜) : Set (Matrix n n 𝕜) :=
  {X | ∃ U ∈ unitaryGroup n 𝕜, Uᴴ * A * U = X}

/-- Definitional expansion of `Matrix.unitaryOrbit`. -/
theorem unitaryOrbit_def (A : Matrix n n 𝕜) :
    A.unitaryOrbit = {X | ∃ U ∈ unitaryGroup n 𝕜, Uᴴ * A * U = X} := by rfl

/-- Membership characterization for `Matrix.unitaryOrbit`. -/
@[simp, grind =]
theorem mem_unitaryOrbit_iff {A X : Matrix n n 𝕜} :
    X ∈ A.unitaryOrbit ↔ ∃ U ∈ unitaryGroup n 𝕜, Uᴴ * A * U = X := by rfl

/-- Equivalent characterization of `Matrix.unitaryOrbit` using left conjugation `U * A * Uᴴ`. -/
theorem mem_unitaryOrbit_iff_conj {A X : Matrix n n 𝕜} :
    X ∈ A.unitaryOrbit ↔ ∃ U ∈ unitaryGroup n 𝕜, U * A * Uᴴ = X := by
  refine ⟨fun ⟨U, hU, hUX⟩ ↦ ⟨Uᴴ, conjTranspose_mem_unitaryGroup hU, by simpa using hUX⟩,
    fun ⟨U, hU, hUX⟩ ↦ ⟨Uᴴ, conjTranspose_mem_unitaryGroup hU, by simpa using hUX⟩⟩

/-- Every matrix belongs to its own unitary orbit. -/
theorem self_mem_unitaryOrbit (A : Matrix n n 𝕜) : A ∈ A.unitaryOrbit :=
  ⟨1, Submonoid.one_mem _, by simp⟩

/-- The unitary orbit of any matrix is nonempty. -/
theorem unitaryOrbit_nonempty (A : Matrix n n 𝕜) : A.unitaryOrbit.Nonempty :=
  ⟨A, self_mem_unitaryOrbit A⟩

/-- Membership in unitary orbits is symmetric. -/
theorem mem_unitaryOrbit_symm {A X : Matrix n n 𝕜} (hX : X ∈ A.unitaryOrbit) :
    A ∈ X.unitaryOrbit := by
  rcases hX with ⟨U, hU, rfl⟩
  refine ⟨Uᴴ, conjTranspose_mem_unitaryGroup hU, ?_⟩
  have h1 : U * Uᴴ = 1 := unitary_mul_conjTranspose hU
  calc (Uᴴ)ᴴ * (Uᴴ * A * U) * Uᴴ = (U * Uᴴ) * A * (U * Uᴴ) := by
        simp only [conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = A := by rw [h1, Matrix.one_mul, Matrix.mul_one]

/-- Membership in unitary orbits is transitive. -/
theorem mem_unitaryOrbit_trans {A X Y : Matrix n n 𝕜} (hX : X ∈ A.unitaryOrbit)
    (hY : Y ∈ X.unitaryOrbit) : Y ∈ A.unitaryOrbit := by
  rcases hX with ⟨U, hU, rfl⟩
  rcases hY with ⟨V, hV, rfl⟩
  refine ⟨U * V, Submonoid.mul_mem _ hU hV, ?_⟩
  simp only [conjTranspose_mul, Matrix.mul_assoc]

/-- Two matrices have the same unitary orbit if and only if one lies in the orbit of the other. -/
theorem unitaryOrbit_eq_iff {A X : Matrix n n 𝕜} :
    X.unitaryOrbit = A.unitaryOrbit ↔ X ∈ A.unitaryOrbit := by
  refine ⟨fun h ↦ h ▸ self_mem_unitaryOrbit X, fun h ↦ Subset.antisymm ?_ ?_⟩
  · exact fun _ hY ↦ mem_unitaryOrbit_trans h hY
  · exact fun _ hY ↦ mem_unitaryOrbit_trans (mem_unitaryOrbit_symm h) hY

/-- All matrices in the unitary orbit of `A` have the same trace as `A`. -/
theorem trace_eq_of_mem_unitaryOrbit {A X : Matrix n n 𝕜} (hX : X ∈ A.unitaryOrbit) :
    X.trace = A.trace := by
  rcases hX with ⟨U, hU, rfl⟩
  rw [trace_mul_cycle, unitary_mul_conjTranspose hU, Matrix.one_mul]

/-- All matrices in the unitary orbit of `A` have the same determinant as `A`. -/
theorem det_eq_of_mem_unitaryOrbit {A X : Matrix n n 𝕜} (hX : X ∈ A.unitaryOrbit) :
    X.det = A.det := by
  rcases hX with ⟨U, hU, rfl⟩
  calc (Uᴴ * A * U).det = Uᴴ.det * A.det * U.det := by simp only [det_mul]
    _ = A.det * (Uᴴ * U).det := by rw [det_mul]; ring
    _ = A.det := by rw [unitary_conjTranspose_mul hU, det_one, mul_one]

/-- All matrices in the unitary orbit of `A` have the same characteristic polynomial as `A`. -/
theorem charpoly_eq_of_mem_unitaryOrbit {A X : Matrix n n 𝕜} (hX : X ∈ A.unitaryOrbit) :
    X.charpoly = A.charpoly := by
  rcases hX with ⟨U, hU, rfl⟩
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, unitary_mul_conjTranspose hU, Matrix.one_mul]

end UnitaryOrbit

section UnitaryOrbitRCLike

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- All matrices in the unitary orbit of `A` over `ℝ` or `ℂ` have the same Frobenius norm. -/
theorem frobenius_norm_eq_of_mem_unitaryOrbit {A X : Matrix n n 𝕜} (hX : X ∈ A.unitaryOrbit) :
    ‖X‖ = ‖A‖ := by
  rcases hX with ⟨U, hU, rfl⟩
  have hU_mul : U * Uᴴ = 1 := unitary_mul_conjTranspose hU
  have hnorm (B : Matrix n n 𝕜) : ((‖B‖ ^ 2 : ℝ) : 𝕜) = (Bᴴ * B).trace := by
    rw [← frobenius_inner_eq_trace_conjTranspose_mul, inner_self_eq_norm_sq_to_K, RCLike.ofReal_pow]
  have hsq_eq : ((‖Uᴴ * A * U‖ ^ 2 : ℝ) : 𝕜) = ((‖A‖ ^ 2 : ℝ) : 𝕜) := by
    rw [hnorm, hnorm]
    have hmul : (Uᴴ * A * U)ᴴ * (Uᴴ * A * U) = Uᴴ * (Aᴴ * A) * U := by
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U Uᴴ, hU_mul, Matrix.one_mul]
    rw [hmul, trace_mul_cycle, hU_mul, Matrix.one_mul]
  have hsq : ‖Uᴴ * A * U‖ ^ 2 = ‖A‖ ^ 2 := RCLike.ofReal_injective hsq_eq
  nlinarith [norm_nonneg (Uᴴ * A * U), norm_nonneg A]

/-- All matrices in the unitary orbit of `A` over `ℝ` or `ℂ` share the same numerical range. -/
theorem numericalRange_eq_of_mem_unitaryOrbit {A X : Matrix n n 𝕜} (hX : X ∈ A.unitaryOrbit) :
    X.numericalRange = A.numericalRange := by
  rcases hX with ⟨U, hU, rfl⟩
  exact numericalRange_conjTranspose_mul_mul_unitary hU A

/-- The unitary group `unitaryGroup n 𝕜` over `ℝ` or `ℂ` is a compact subset of `Matrix n n 𝕜`. -/
theorem isCompact_unitaryGroup : IsCompact (unitaryGroup n 𝕜 : Set (Matrix n n 𝕜)) := by
  have hprop : ProperSpace 𝕜 := FiniteDimensional.proper_rclike 𝕜 𝕜
  exact (isCompact_closedBall (0 : 𝕜) 1).matrix.of_isClosed_subset isClosed_unitary
    fun _ hU _ _ ↦ Metric.mem_closedBall.mpr
      (by simpa [dist_zero_right] using entry_norm_bound_of_unitary hU _ _)

/-- The unitary orbit `A.unitaryOrbit` of any matrix over `ℝ` or `ℂ` is compact. -/
theorem isCompact_unitaryOrbit (A : Matrix n n 𝕜) : IsCompact A.unitaryOrbit := by
  have himg : A.unitaryOrbit =
      (fun U : Matrix n n 𝕜 ↦ Uᴴ * A * U) '' (unitaryGroup n 𝕜 : Set (Matrix n n 𝕜)) := by
    ext X
    simp [mem_unitaryOrbit_iff, SetLike.mem_coe]
  rw [himg]
  exact isCompact_unitaryGroup.image
    ((continuous_id.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul continuous_id)

end UnitaryOrbitRCLike

/-! ### The $C$-Numerical Range and Classical Recovery -/

section CNumericalRange

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [CommRing 𝕜] [StarRing 𝕜]

/-- The Goldberg--Straus $C$-numerical range `{(C * X).trace | X ∈ A.unitaryOrbit}` of `A`
relative to `C`. -/
def cNumericalRange (C A : Matrix n n 𝕜) : Set 𝕜 :=
  {z | ∃ X ∈ A.unitaryOrbit, (C * X).trace = z}

/-- Definitional expansion of `Matrix.cNumericalRange`. -/
theorem cNumericalRange_def (C A : Matrix n n 𝕜) :
    C.cNumericalRange A = {z | ∃ X ∈ A.unitaryOrbit, (C * X).trace = z} := by rfl

/-- Membership characterization for `Matrix.cNumericalRange`. -/
@[simp, grind =]
theorem mem_cNumericalRange_iff {C A : Matrix n n 𝕜} {z : 𝕜} :
    z ∈ C.cNumericalRange A ↔ ∃ X ∈ A.unitaryOrbit, (C * X).trace = z := by rfl

/-- Membership in `C.cNumericalRange A` expressed directly over `unitaryGroup n 𝕜`. -/
theorem mem_cNumericalRange_iff_exists_unitary {C A : Matrix n n 𝕜} {z : 𝕜} :
    z ∈ C.cNumericalRange A ↔ ∃ U ∈ unitaryGroup n 𝕜, (C * (Uᴴ * A * U)).trace = z := by
  simp only [mem_cNumericalRange_iff, mem_unitaryOrbit_iff]
  exact ⟨fun ⟨_, ⟨U, hU, rfl⟩, hz⟩ ↦ ⟨U, hU, hz⟩,
    fun ⟨U, hU, hz⟩ ↦ ⟨_, ⟨U, hU, rfl⟩, hz⟩⟩

/-- The $C$-numerical range of any pair of square matrices is nonempty. -/
theorem cNumericalRange_nonempty (C A : Matrix n n 𝕜) : (C.cNumericalRange A).Nonempty :=
  ⟨(C * A).trace, A, self_mem_unitaryOrbit A, rfl⟩

/-- Symmetry of the $C$-numerical range: `C.cNumericalRange A = A.cNumericalRange C`. -/
theorem cNumericalRange_comm (C A : Matrix n n 𝕜) :
    C.cNumericalRange A = A.cNumericalRange C := by
  have hcyc : ∀ (P Q : Matrix n n 𝕜),
      (∀ z, (∃ U ∈ unitaryGroup n 𝕜, (P * (Uᴴ * Q * U)).trace = z) →
        ∃ V ∈ unitaryGroup n 𝕜, (Q * (Vᴴ * P * V)).trace = z) := by
    intro P Q z ⟨U, hU, hz⟩
    refine ⟨Uᴴ, conjTranspose_mem_unitaryGroup hU, ?_⟩
    rw [conjTranspose_conjTranspose, ← hz]
    calc (Q * (U * P * Uᴴ)).trace = ((U * P * Uᴴ) * Q).trace := trace_mul_comm _ _
      _ = (U * (P * Uᴴ * Q)).trace := by simp only [Matrix.mul_assoc]
      _ = ((P * Uᴴ * Q) * U).trace := trace_mul_comm _ _
      _ = (P * (Uᴴ * Q * U)).trace := by simp only [Matrix.mul_assoc]
  ext z
  rw [mem_cNumericalRange_iff_exists_unitary, mem_cNumericalRange_iff_exists_unitary]
  exact ⟨hcyc C A z, hcyc A C z⟩

/-- Replacing `A` by a matrix in `A.unitaryOrbit` preserves `C.cNumericalRange A`. -/
theorem cNumericalRange_of_mem_unitaryOrbit_right {C A A' : Matrix n n 𝕜}
    (hA : A' ∈ A.unitaryOrbit) : C.cNumericalRange A' = C.cNumericalRange A := by
  ext z
  simp only [mem_cNumericalRange_iff, unitaryOrbit_eq_iff.mpr hA]

/-- Replacing `C` by a matrix in `C.unitaryOrbit` preserves `C.cNumericalRange A`. -/
theorem cNumericalRange_of_mem_unitaryOrbit_left {C C' A : Matrix n n 𝕜}
    (hC : C' ∈ C.unitaryOrbit) : C'.cNumericalRange A = C.cNumericalRange A := by
  rw [cNumericalRange_comm, cNumericalRange_of_mem_unitaryOrbit_right hC, cNumericalRange_comm]

/-- Right unitary invariance: `C.cNumericalRange (Uᴴ * A * U) = C.cNumericalRange A`. -/
theorem cNumericalRange_conjTranspose_mul_mul_right {U : Matrix n n 𝕜}
    (hU : U ∈ unitaryGroup n 𝕜) (C A : Matrix n n 𝕜) :
    C.cNumericalRange (Uᴴ * A * U) = C.cNumericalRange A :=
  cNumericalRange_of_mem_unitaryOrbit_right ⟨U, hU, rfl⟩

/-- Left unitary invariance: `(Uᴴ * C * U).cNumericalRange A = C.cNumericalRange A`. -/
theorem cNumericalRange_conjTranspose_mul_mul_left {U : Matrix n n 𝕜}
    (hU : U ∈ unitaryGroup n 𝕜) (C A : Matrix n n 𝕜) :
    (Uᴴ * C * U).cNumericalRange A = C.cNumericalRange A :=
  cNumericalRange_of_mem_unitaryOrbit_left ⟨U, hU, rfl⟩

/-- Bi-unitary invariance: `(Vᴴ * C * V).cNumericalRange (Uᴴ * A * U) = C.cNumericalRange A`. -/
theorem cNumericalRange_conjTranspose_mul_mul {U V : Matrix n n 𝕜}
    (hU : U ∈ unitaryGroup n 𝕜) (hV : V ∈ unitaryGroup n 𝕜) (C A : Matrix n n 𝕜) :
    (Vᴴ * C * V).cNumericalRange (Uᴴ * A * U) = C.cNumericalRange A := by
  rw [cNumericalRange_conjTranspose_mul_mul_left hV, cNumericalRange_conjTranspose_mul_mul_right hU]

/-- The $0$-numerical range of any matrix is `{0}`. -/
@[simp]
theorem cNumericalRange_zero_left (A : Matrix n n 𝕜) :
    (0 : Matrix n n 𝕜).cNumericalRange A = {0} := by
  ext z
  simp only [mem_cNumericalRange_iff, Matrix.zero_mul, trace_zero, mem_singleton_iff]
  exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨A, self_mem_unitaryOrbit A, h.symm⟩⟩

/-- The $C$-numerical range of the zero matrix is `{0}`. -/
@[simp]
theorem cNumericalRange_zero_right (C : Matrix n n 𝕜) :
    C.cNumericalRange 0 = {0} := by
  rw [cNumericalRange_comm, cNumericalRange_zero_left]

/-- Scaling invariance in the left argument: `(α • C).cNumericalRange A = (α * ·) '' W_C(A)`. -/
theorem cNumericalRange_smul_left (α : 𝕜) (C A : Matrix n n 𝕜) :
    (α • C).cNumericalRange A = (α * ·) '' C.cNumericalRange A := by
  ext z
  simp only [mem_cNumericalRange_iff, Matrix.smul_mul, trace_smul, smul_eq_mul, mem_image]
  exact ⟨fun ⟨X, hX, hz⟩ ↦ ⟨(C * X).trace, ⟨X, hX, rfl⟩, hz⟩,
    fun ⟨_, ⟨X, hX, rfl⟩, hz⟩ ↦ ⟨X, hX, hz⟩⟩

/-- Scaling invariance in the right argument: `C.cNumericalRange (α • A) = (α * ·) '' W_C(A)`. -/
theorem cNumericalRange_smul_right (α : 𝕜) (C A : Matrix n n 𝕜) :
    C.cNumericalRange (α • A) = (α * ·) '' C.cNumericalRange A := by
  rw [cNumericalRange_comm, cNumericalRange_smul_left, cNumericalRange_comm]

/-- Scalar-shift invariance in the right argument:
`C.cNumericalRange (A + β • 1) = (fun z ↦ z + β * C.trace) '' C.cNumericalRange A`. -/
theorem cNumericalRange_add_smul_one_right (β : 𝕜) (C A : Matrix n n 𝕜) :
    C.cNumericalRange (A + β • (1 : Matrix n n 𝕜)) =
      (fun z ↦ z + β * C.trace) '' C.cNumericalRange A := by
  have hshift (U : Matrix n n 𝕜) (hU : U ∈ unitaryGroup n 𝕜) :
      (C * (Uᴴ * (A + β • (1 : Matrix n n 𝕜)) * U)).trace =
        (C * (Uᴴ * A * U)).trace + β * C.trace := by
    have h1 : Uᴴ * (β • (1 : Matrix n n 𝕜)) * U = β • (1 : Matrix n n 𝕜) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, unitary_conjTranspose_mul hU]
    rw [Matrix.mul_add, Matrix.add_mul, h1, Matrix.mul_add, trace_add, Matrix.mul_smul,
      Matrix.mul_one, trace_smul, smul_eq_mul]
  ext z
  simp only [mem_cNumericalRange_iff_exists_unitary, mem_image]
  exact ⟨fun ⟨U, hU, hz⟩ ↦ ⟨_, ⟨U, hU, rfl⟩, (hshift U hU).symm.trans hz⟩,
    fun ⟨_, ⟨U, hU, rfl⟩, hz⟩ ↦ ⟨U, hU, (hshift U hU).trans hz⟩⟩

/-- Scalar-shift invariance in the left argument:
`(C + β • 1).cNumericalRange A = (fun z ↦ z + β * A.trace) '' C.cNumericalRange A`. -/
theorem cNumericalRange_add_smul_one_left (β : 𝕜) (C A : Matrix n n 𝕜) :
    (C + β • (1 : Matrix n n 𝕜)).cNumericalRange A =
      (fun z ↦ z + β * A.trace) '' C.cNumericalRange A := by
  rw [cNumericalRange_comm, cNumericalRange_add_smul_one_right, cNumericalRange_comm]

/-- Affine covariance in the right argument:
`C.cNumericalRange (α • A + β • 1) = (fun z ↦ α * z + β * C.trace) '' C.cNumericalRange A`. -/
theorem cNumericalRange_smul_add_smul_one_right (α β : 𝕜) (C A : Matrix n n 𝕜) :
    C.cNumericalRange (α • A + β • (1 : Matrix n n 𝕜)) =
      (fun z ↦ α * z + β * C.trace) '' C.cNumericalRange A := by
  rw [cNumericalRange_add_smul_one_right, cNumericalRange_smul_right, Set.image_image]

/-- Affine covariance in the left argument:
`(α • C + β • 1).cNumericalRange A = (fun z ↦ α * z + β * A.trace) '' C.cNumericalRange A`. -/
theorem cNumericalRange_smul_add_smul_one_left (α β : 𝕜) (C A : Matrix n n 𝕜) :
    (α • C + β • (1 : Matrix n n 𝕜)).cNumericalRange A =
      (fun z ↦ α * z + β * A.trace) '' C.cNumericalRange A := by
  rw [cNumericalRange_add_smul_one_left, cNumericalRange_smul_left, Set.image_image]

end CNumericalRange

section CNumericalRangeRCLike

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- The $C$-numerical range of any pair of matrices over `ℝ` or `ℂ` is compact. -/
theorem isCompact_cNumericalRange (C A : Matrix n n 𝕜) : IsCompact (C.cNumericalRange A) := by
  have himg : C.cNumericalRange A = (fun X : Matrix n n 𝕜 ↦ (C * X).trace) '' A.unitaryOrbit := by
    ext z
    simp [mem_cNumericalRange_iff]
  rw [himg]
  exact (isCompact_unitaryOrbit A).image
    (Continuous.matrix_trace (continuous_const.matrix_mul continuous_id))

/-- A scalar `p` belongs to `A.numericalRange` if and only if it appears as the `k`-th diagonal
entry of some matrix in `A.unitaryOrbit`. -/
theorem mem_numericalRange_iff_exists_unitaryOrbit_diag (A : Matrix n n 𝕜) (k : n) (p : 𝕜) :
    p ∈ A.numericalRange ↔ ∃ X ∈ A.unitaryOrbit, X k k = p := by
  refine ⟨fun hp ↦ ?_, fun ⟨X, hX, hXkk⟩ ↦ ?_⟩
  · rw [mem_numericalRange_iff] at hp
    rcases hp with ⟨x, hx, rfl⟩
    have horth : Orthonormal 𝕜 (({k} : Set n).domRestrict fun _ ↦ x) := by
      rw [orthonormal_iff_ite]
      rintro ⟨i, hi⟩ ⟨j, hj⟩
      subst hi hj
      simp [inner_self_eq_norm_sq_to_K, hx]
    obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq
      (by simp [finrank_euclideanSpace])
    obtain ⟨U, hU, hU_diag⟩ := exists_mem_unitaryGroup_mul_mul_star_apply_self_eq_inner A b
    refine ⟨U * A * Uᴴ, mem_unitaryOrbit_iff_conj.mpr ⟨U, hU, rfl⟩, ?_⟩
    simpa [star_eq_conjTranspose, hb k (Set.mem_singleton k)] using hU_diag k
  · rw [← numericalRange_eq_of_mem_unitaryOrbit hX, ← hXkk]
    exact diag_mem_numericalRange X k

/-- For every standard diagonal rank-one projection `Matrix.single k k 1`, the $C$-numerical
range `(Matrix.single k k 1).cNumericalRange A` recovers `A.numericalRange`. -/
theorem cNumericalRange_single_diag_eq_numericalRange (A : Matrix n n 𝕜) (k : n) :
    (Matrix.single k k (1 : 𝕜)).cNumericalRange A = A.numericalRange := by
  ext z
  rw [mem_cNumericalRange_iff, mem_numericalRange_iff_exists_unitaryOrbit_diag A k z]
  refine ⟨fun ⟨X, hX, hz⟩ ↦ ⟨X, hX, ?_⟩, fun ⟨X, hX, hz⟩ ↦ ⟨X, hX, ?_⟩⟩
  · simpa [trace_single_mul] using hz
  · simpa [trace_single_mul] using hz

end CNumericalRangeRCLike

/-! ### Equal-Diagonal Unitary Reduction (Horn--Johnson) -/

section EqualDiagonalReduction

private lemma exists_mem_unitaryOrbit_diag_eq_trace_div_fin :
    ∀ (d : ℕ) (A : Matrix (Fin d) (Fin d) ℂ),
      ∃ X ∈ A.unitaryOrbit, ∀ i : Fin d, X i i = A.trace / (d : ℂ) := by
  intro d
  induction d with
  | zero =>
    intro A
    exact ⟨A, self_mem_unitaryOrbit A, fun i ↦ Fin.elim0 i⟩
  | succ d ih =>
    intro A
    set μ : ℂ := A.trace / ((d + 1 : ℕ) : ℂ)
    have hμ_mem : μ ∈ A.numericalRange := by
      have hconv := convex_numericalRange A
      let w : Fin (d + 1) → ℝ := fun _ ↦ (1 : ℝ) / ((d + 1 : ℕ) : ℝ)
      have hw_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin (d + 1))), 0 ≤ w i := fun _ _ ↦ by
        positivity
      have hw_sum : ∑ i : Fin (d + 1), w i = 1 := by
        simp only [w, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_one_div_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d))
      have hcomb := hconv.sum_mem hw_nonneg hw_sum fun i _ ↦ A.diag_mem_numericalRange i
      have heq : ∑ i : Fin (d + 1), w i • A i i = μ := by
        simp only [w, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one,
          Complex.ofReal_natCast, ← Finset.mul_sum]
        change (1 / ((d + 1 : ℕ) : ℂ)) * A.trace = A.trace / ((d + 1 : ℕ) : ℂ)
        rw [one_div_mul_eq_div]
      rwa [heq] at hcomb
    obtain ⟨X₁, hX₁, hX₁0⟩ := (mem_numericalRange_iff_exists_unitaryOrbit_diag A 0 μ).mp hμ_mem
    let B : Matrix (Fin d) (Fin d) ℂ := X₁.submatrix Fin.succ Fin.succ
    have htrX₁ : X₁.trace = A.trace := trace_eq_of_mem_unitaryOrbit hX₁
    have htrB : B.trace = (d : ℂ) * μ := by
      have hsplit : X₁.trace = X₁ 0 0 + B.trace := by
        rw [trace, Fin.sum_univ_succ]
        rfl
      have htrA : A.trace = ((d + 1 : ℕ) : ℂ) * μ := by
        dsimp only [μ]
        have hd1 : ((d + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
        field_simp [hd1]
      rw [hsplit, hX₁0, htrA, Nat.cast_add, Nat.cast_one] at htrX₁
      linear_combination htrX₁
    obtain ⟨Y, hY_orb, hY_diag⟩ := ih B
    obtain ⟨V, hV_unit, rfl⟩ := mem_unitaryOrbit_iff.mp hY_orb
    have hV_diag : ∀ j : Fin d, (Vᴴ * B * V) j j = B.trace / (d : ℂ) := hY_diag
    let W : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
      Matrix.of fun i j ↦ Fin.cases (Fin.cases 1 (fun _ ↦ 0) j)
        (fun i' ↦ Fin.cases 0 (fun j' ↦ V i' j') j) i
    have hW_mem : W ∈ unitaryGroup (Fin (d + 1)) ℂ := by
      rw [mem_unitaryGroup_iff]
      have hVV : V * Vᴴ = 1 := unitary_mul_conjTranspose hV_unit
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      induction i using Fin.cases <;> induction j using Fin.cases
      · simp [W]
      · simp [W, (Fin.succ_ne_zero _).symm]
      · simp [W, Fin.succ_ne_zero]
      · rename_i i' j'
        have hij := congrFun (congrFun hVV i') j'
        rw [Matrix.mul_apply] at hij
        simpa [W, Matrix.one_apply, Fin.succ_inj] using hij
    refine ⟨Wᴴ * X₁ * W, mem_unitaryOrbit_trans hX₁ ⟨W, hW_mem, rfl⟩, fun i ↦ ?_⟩
    induction i using Fin.cases with
    | zero =>
      have hrow0 : (Wᴴ * X₁) 0 0 = X₁ 0 0 := by
        rw [Matrix.mul_apply, Fin.sum_univ_succ]
        simp [W]
      have hcol0 : (Wᴴ * X₁ * W) 0 0 = (Wᴴ * X₁) 0 0 := by
        rw [Matrix.mul_apply, Fin.sum_univ_succ]
        simp [W]
      rw [hcol0, hrow0, hX₁0]
    | succ j =>
      have hrowj : ∀ l : Fin d, (Wᴴ * X₁) j.succ l.succ = (Vᴴ * B) j l := fun l ↦ by
        rw [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.mul_apply]
        simp [W, B]
      have hcolj : (Wᴴ * X₁ * W) j.succ j.succ = (Vᴴ * B * V) j j := by
        rw [Matrix.mul_apply, Fin.sum_univ_succ]
        have h0 : (Wᴴ * X₁) j.succ 0 * W 0 j.succ = 0 := by simp [W]
        rw [h0, zero_add]
        symm
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        simp [W, hrowj l]
      have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos j).ne'
      rw [hcolj, hV_diag j, htrB, mul_div_cancel_left₀ _ hd_ne]

/-- **Equal-diagonal unitary reduction (Horn--Johnson)**: every complex square matrix is unitarily
similar to a matrix whose diagonal entries all equal `(1 / card n) * trace A`. -/
theorem exists_mem_unitaryOrbit_diag_eq_trace_div {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) :
    ∃ X ∈ A.unitaryOrbit, ∀ i : n, X i i = A.trace / (Fintype.card n : ℂ) := by
  let e : Fin (Fintype.card n) ≃ n := (Fintype.equivFin n).symm
  let A_fin : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℂ := A.submatrix e e
  obtain ⟨X_fin, hX_fin, hdiag_spec⟩ :=
    exists_mem_unitaryOrbit_diag_eq_trace_div_fin (Fintype.card n) A_fin
  obtain ⟨U_fin, hU_fin, rfl⟩ := mem_unitaryOrbit_iff.mp hX_fin
  let U : Matrix n n ℂ := U_fin.submatrix e.symm e.symm
  have hU : U ∈ unitaryGroup n ℂ := submatrix_equiv_mem_unitary.mpr hU_fin
  have hU_sub : U.submatrix e e = U_fin := by ext i j; simp [U]
  have hUh_sub : Uᴴ.submatrix e e = U_finᴴ := by
    rw [← Matrix.conjTranspose_submatrix, hU_sub]
  have hconj : (Uᴴ * A * U).submatrix e e = U_finᴴ * A_fin * U_fin := by
    rw [← Matrix.submatrix_mul_equiv _ _ _ e e, ← Matrix.submatrix_mul_equiv _ _ _ e e,
      hUh_sub, hU_sub]
  have htr : A_fin.trace = A.trace := by
    rw [trace, trace]
    simpa [A_fin] using e.sum_comp fun i : n ↦ A i i
  refine ⟨Uᴴ * A * U, ⟨U, hU, rfl⟩, fun i ↦ ?_⟩
  have hentry := congrFun (congrFun hconj (e.symm i)) (e.symm i)
  simp only [submatrix_apply, e.apply_symm_apply] at hentry
  rw [hentry, hdiag_spec (e.symm i), htr]

/-- A complex square matrix on a finite index type is unitarily similar to a matrix with zero
diagonal if and only if its trace is zero. -/
theorem exists_mem_unitaryOrbit_diag_eq_zero_iff_trace_eq_zero {n : Type*} [Fintype n]
    [DecidableEq n] (A : Matrix n n ℂ) :
    (∃ X ∈ A.unitaryOrbit, ∀ i : n, X i i = 0) ↔ A.trace = 0 := by
  refine ⟨fun ⟨X, hX, hdiag⟩ ↦ ?_, fun htr ↦ ?_⟩
  · rw [← trace_eq_of_mem_unitaryOrbit hX, trace]
    exact Finset.sum_eq_zero fun i _ ↦ hdiag i
  · obtain ⟨X, hX, hdiag⟩ := exists_mem_unitaryOrbit_diag_eq_trace_div A
    refine ⟨X, hX, fun i ↦ ?_⟩
    rw [hdiag i, htr, zero_div]

end EqualDiagonalReduction

/-! ### Rank-At-Most-One Unitary Row Reduction -/

section RankOneRowReduction

/-- Every complex square matrix `C` of rank at most `1` is unitarily similar to a matrix `C'`
whose entries vanish outside row `i₀`. -/
theorem exists_mem_unitaryOrbit_eq_zero_of_ne_of_rank_le_one {n : Type*} [Fintype n]
    [DecidableEq n] (C : Matrix n n ℂ) (hC : C.rank ≤ 1) (i₀ : n) :
    ∃ C' ∈ C.unitaryOrbit, ∀ i j : n, i ≠ i₀ → C' i j = 0 := by
  let W : Submodule ℂ (EuclideanSpace ℂ n) := LinearMap.range C.toEuclideanLin
  have hfin : Module.finrank ℂ W ≤ 1 := by
    rwa [← rank_eq_finrank_range_toEuclideanLin]
  by_cases hbot : W = ⊥
  · refine ⟨C, self_mem_unitaryOrbit C, fun i j _ ↦ ?_⟩
    have h0 : C.toEuclideanLin (EuclideanSpace.single j 1) = 0 := by
      have hmem : C.toEuclideanLin (EuclideanSpace.single j 1) ∈ W :=
        ⟨EuclideanSpace.single j 1, rfl⟩
      rwa [hbot, Submodule.mem_bot] at hmem
    have hi := congrArg (fun v : EuclideanSpace ℂ n ↦ v.ofLp i) h0
    simpa [toLpLin_apply, mulVec_single] using hi
  · obtain ⟨w₀, hw₀_mem, hw₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    have hpos : 0 < ‖w₀‖ := norm_pos_iff.mpr hw₀_ne
    let w : EuclideanSpace ℂ n := (‖w₀‖ : ℂ)⁻¹ • w₀
    have hw_mem : w ∈ W := W.smul_mem _ hw₀_mem
    have hw_norm : ‖w‖ = 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le,
        inv_mul_cancel₀ hpos.ne']
    have hw_ne : w ≠ 0 := fun h ↦ by simp [h] at hw_norm
    have hfin_span : Module.finrank ℂ (Submodule.span ℂ ({w} : Set (EuclideanSpace ℂ n))) = 1 :=
      finrank_span_singleton hw_ne
    have hfin_W : Module.finrank ℂ W = 1 := by
      have hle :=
        Submodule.finrank_mono (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw_mem))
      omega
    have hspan_eq : Submodule.span ℂ ({w} : Set (EuclideanSpace ℂ n)) = W :=
      Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw_mem))
        (hfin_span.trans hfin_W.symm)
    have horth : Orthonormal ℂ (({i₀} : Set n).domRestrict fun _ ↦ w) := by
      rw [orthonormal_iff_ite]
      rintro ⟨i, hi⟩ ⟨j, hj⟩
      subst hi hj
      simp [inner_self_eq_norm_sq_to_K, hw_norm]
    obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq
      (by simp [finrank_euclideanSpace])
    let Q : Matrix n n ℂ := (EuclideanSpace.basisFun n ℂ).toBasis.toMatrix b.toBasis
    have hQ : Q ∈ unitaryGroup n ℂ :=
      (EuclideanSpace.basisFun n ℂ).toMatrix_orthonormalBasis_mem_unitary b
    have hQ_apply (k j : n) : Q k j = (b j).ofLp k := by
      simp [Q, Module.Basis.toMatrix_apply]
    refine ⟨Qᴴ * C * Q, ⟨Q, hQ, rfl⟩, fun i j hi ↦ ?_⟩
    have hQCQ : (Qᴴ * C * Q) i j = ⟪b i, C.toEuclideanLin (b j)⟫_ℂ := by
      rw [Matrix.mul_apply]
      simp only [Matrix.mul_apply, conjTranspose_apply, hQ_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      simp only [PiLp.inner_apply, RCLike.inner_apply, toLpLin_apply, mulVec, dotProduct]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [RCLike.star_def]
      ring
    have hrange : C.toEuclideanLin (b j) ∈ Submodule.span ℂ ({w} : Set (EuclideanSpace ℂ n)) := by
      rw [hspan_eq]
      exact ⟨b j, rfl⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hrange
    have hbi₀ : ⟪b i, w⟫_ℂ = 0 := by
      rw [← hb i₀ (Set.mem_singleton i₀)]
      exact b.orthonormal.2 hi
    rw [hQCQ, ← hc, inner_smul_right, hbi₀, mul_zero]

end RankOneRowReduction

/-! ### `Fin 2` and `Fin 3` Witnesses (under standard Lean axioms) -/

section Witnesses

private lemma cNumericalRange_single_zero_one_fin_two_aux (U : Matrix (Fin 2) (Fin 2) ℂ) :
    (Matrix.single (0 : Fin 2) 1 (1 : ℂ) * (Uᴴ * Matrix.single 1 0 1 * U)).trace =
      star (U 1 1) * U 0 0 := by
  rw [trace_single_mul, smul_eq_mul, one_mul, Matrix.mul_apply, Fin.sum_univ_two]
  simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- For the non-commuting rank-one shifts `E₀₁` and `E₁₀` on `Fin 2`,
`(Matrix.single 0 1 1).cNumericalRange (Matrix.single 1 0 1) = Metric.closedBall 0 1`. -/
theorem cNumericalRange_single_zero_one_single_one_zero_fin_two :
    (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ)).cNumericalRange
      (Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℂ)) = Metric.closedBall 0 1 := by
  ext z
  rw [mem_cNumericalRange_iff_exists_unitary, Metric.mem_closedBall, dist_zero_right]
  refine ⟨?_, fun hz ↦ ?_⟩
  · rintro ⟨U, hU, rfl⟩
    rw [cNumericalRange_single_zero_one_fin_two_aux, norm_mul, norm_star]
    calc ‖U 1 1‖ * ‖U 0 0‖ ≤ 1 * 1 :=
          mul_le_mul (entry_norm_bound_of_unitary hU 1 1) (entry_norm_bound_of_unitary hU 0 0)
            (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  · set r : ℝ := Real.sqrt ‖z‖
    set s : ℝ := Real.sqrt (1 - ‖z‖)
    let ω : ℂ := if z = 0 then 1 else z / (‖z‖ : ℂ)
    have hω_norm : ‖ω‖ = 1 := by
      by_cases h0 : z = 0
      · simp [ω, h0]
      · simp [ω, h0]
    have hω_mul : ω * star ω = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hω_norm]
      norm_num
    have hω_conj : ω * (starRingEnd ℂ) ω = 1 := by
      simpa only [Complex.star_def] using hω_mul
    have hr_sq : r ^ 2 = ‖z‖ := Real.sq_sqrt (norm_nonneg z)
    have hs_sq : s ^ 2 = 1 - ‖z‖ := Real.sq_sqrt (sub_nonneg.mpr hz)
    have hrs : (r : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add, hr_sq, hs_sq]
      norm_num
    let U : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then (r : ℂ) * ω else (s : ℂ))
        else (if j = 0 then -(s : ℂ) * ω else (r : ℂ))
    have hU : U ∈ unitaryGroup (Fin 2) ℂ := by
      rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [U, Matrix.mul_apply, Fin.sum_univ_two]
      · linear_combination (r : ℂ) ^ 2 * hω_conj + hrs
      · linear_combination -((r : ℂ) * (s : ℂ)) * hω_conj
      · linear_combination -((s : ℂ) * (r : ℂ)) * hω_conj
      · linear_combination (s : ℂ) ^ 2 * hω_conj + hrs
    refine ⟨U, hU, ?_⟩
    rw [cNumericalRange_single_zero_one_fin_two_aux]
    change star (r : ℂ) * ((r : ℂ) * ω) = z
    rw [Complex.star_def, Complex.conj_ofReal, ← mul_assoc, ← sq, ← Complex.ofReal_pow, hr_sq]
    by_cases h0 : z = 0
    · simp [h0]
    · simp only [ω, h0, ↓reduceIte]
      exact mul_div_cancel₀ z (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0))

/-- Non-commuting `Fin 2` witness separating `cNumericalRange` from `numericalRange`. -/
theorem exists_noncommuting_cNumericalRange_ne_numericalRange_fin_two :
    ∃ C A : Matrix (Fin 2) (Fin 2) ℂ,
      C * A ≠ A * C ∧ (1 : ℂ) ∈ C.cNumericalRange A ∧
        (1 : ℂ) ∉ A.numericalRange ∧ C.cNumericalRange A ≠ A.numericalRange := by
  let C : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 1 1
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 1 0 1
  have hcomm : C * A ≠ A * C := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0
    simp [C, A] at h00
  have h1_mem : (1 : ℂ) ∈ C.cNumericalRange A := by
    rw [cNumericalRange_single_zero_one_single_one_zero_fin_two, Metric.mem_closedBall,
      dist_zero_right]
    norm_num
  have hA_range : A.numericalRange = Metric.closedBall 0 (1 / 2) := by
    have hAC : A = Cᴴ := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [A, C]
    rw [hAC, numericalRange_conjTranspose, numericalRange_single_zero_one_fin_two]
    ext w
    simp only [RCLike.star_def, one_div, mem_image, Metric.mem_closedBall, dist_zero_right]
    exact ⟨fun ⟨u, hu, hw⟩ ↦ by subst hw; simpa using hu,
      fun hw ↦ ⟨star w, by simpa using hw, by simp⟩⟩
  have h1_not_mem : (1 : ℂ) ∉ A.numericalRange := by
    rw [hA_range, Metric.mem_closedBall, dist_zero_right]
    norm_num
  exact ⟨C, A, hcomm, h1_mem, h1_not_mem, fun h ↦ h1_not_mem (h ▸ h1_mem)⟩

private def dft3Omega : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩

private lemma dft3Omega_sq : dft3Omega ^ 2 = star dft3Omega := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext <;> simp only [dft3Omega, sq, Complex.mul_re, Complex.mul_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  · nlinarith [h3]
  · ring

private lemma dft3Omega_cube : dft3Omega ^ 3 = 1 := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext <;> simp only [dft3Omega, pow_three, Complex.mul_re, Complex.mul_im,
    Complex.one_re, Complex.one_im]
  · nlinarith [h3]
  · calc (-1 / 2 : ℝ) * (-1 / 2 * (Real.sqrt 3 / 2) + Real.sqrt 3 / 2 * (-1 / 2)) +
          Real.sqrt 3 / 2 * (-1 / 2 * (-1 / 2) - Real.sqrt 3 / 2 * (Real.sqrt 3 / 2))
        = (3 - Real.sqrt 3 * Real.sqrt 3) / 8 * Real.sqrt 3 := by ring
      _ = 0 := by rw [h3]; norm_num

private lemma dft3Omega_sum : 1 + dft3Omega + dft3Omega ^ 2 = 0 := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext <;> simp only [dft3Omega, sq, Complex.add_re, Complex.add_im,
    Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.zero_re,
    Complex.zero_im]
  · nlinarith [h3]
  · ring

private lemma dft3Omega_pow_mod (m : ℕ) : dft3Omega ^ m = dft3Omega ^ (m % 3) := by
  conv_lhs => rw [← Nat.div_add_mod m 3]
  rw [pow_add, pow_mul, dft3Omega_cube, one_pow, one_mul]

private lemma dft3Omega_star_pow (m : ℕ) : star (dft3Omega ^ m) = dft3Omega ^ ((2 * m) % 3) := by
  rw [star_pow, ← dft3Omega_sq, ← pow_mul, dft3Omega_pow_mod]

private def dft3Unitary : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦ ((1 / Real.sqrt 3 : ℝ) : ℂ) * dft3Omega ^ (i.val * j.val)

private lemma dft3Unitary_mem_unitaryGroup : dft3Unitary ∈ unitaryGroup (Fin 3) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hinv3 : ((1 / Real.sqrt 3 : ℝ) : ℂ) * ((1 / Real.sqrt 3 : ℝ) : ℂ) = (1 / 3 : ℂ) := by
    rw [← Complex.ofReal_mul, one_div_mul_one_div, ← sq, h3]
    push_cast
    rfl
  have hentry (i j : Fin 3) : (dft3Unitary * dft3Unitaryᴴ) i j =
      (1 / 3 : ℂ) * ∑ k : Fin 3, dft3Omega ^ ((i.val * k.val + 2 * (j.val * k.val)) % 3) := by
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [dft3Unitary, conjTranspose_apply, of_apply, star_mul', dft3Omega_star_pow,
      Complex.star_def, Complex.conj_ofReal]
    trans (((1 / Real.sqrt 3 : ℝ) : ℂ) * ((1 / Real.sqrt 3 : ℝ) : ℂ)) *
        (dft3Omega ^ (i.val * k.val) * dft3Omega ^ ((2 * (j.val * k.val)) % 3))
    · ring
    · rw [hinv3, ← pow_add, dft3Omega_pow_mod, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hsum' : 1 + dft3Omega ^ 2 + dft3Omega = 0 := by
    rw [add_right_comm]
    exact dft3Omega_sum
  ext i j
  rw [hentry, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j
  · simp; norm_num
  · simp [show (2 : ℕ) % 3 = 2 by rfl, show (4 : ℕ) % 3 = 1 by rfl, hsum']
  · simp [show (4 : ℕ) % 3 = 1 by rfl, show (8 : ℕ) % 3 = 2 by rfl, dft3Omega_sum]
  · simp [show (2 : ℕ) % 3 = 2 by rfl, dft3Omega_sum]
  · simp [show (3 : ℕ) % 3 = 0 by rfl]; norm_num
  · simp [show (5 : ℕ) % 3 = 2 by rfl, show (10 : ℕ) % 3 = 1 by rfl, hsum']
  · simp [show (4 : ℕ) % 3 = 1 by rfl, hsum']
  · simp [show (4 : ℕ) % 3 = 1 by rfl, show (8 : ℕ) % 3 = 2 by rfl, dft3Omega_sum]
  · simp [show (6 : ℕ) % 3 = 0 by rfl]; norm_num

private def dft3Diag : Fin 3 → ℂ := fun i ↦ if i = 0 then 1 else if i = 1 then 2 else -3

private def dft3WitnessMat : Matrix (Fin 3) (Fin 3) ℂ :=
  diagonal dft3Diag + Matrix.single 0 1 1 + Matrix.single 1 2 1 - (2 : ℂ) • Matrix.single 2 0 1

private lemma dft3Unitary_conj_diag_eq_zero_fin_three :
    ∀ i : Fin 3, (dft3Unitaryᴴ * dft3WitnessMat * dft3Unitary) i i = 0 := by
  intro i
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hinv3 : ((1 / Real.sqrt 3 : ℝ) : ℂ) * ((1 / Real.sqrt 3 : ℝ) : ℂ) = (1 / 3 : ℂ) := by
    rw [← Complex.ofReal_mul, one_div_mul_one_div, ← sq, h3]
    push_cast
    rfl
  have hdiag_entry (k a b : Fin 3) :
      dft3Unitaryᴴ k a * dft3Unitary b k =
        (1 / 3 : ℂ) * dft3Omega ^ ((2 * (a.val * k.val) + b.val * k.val) % 3) := by
    simp only [dft3Unitary, conjTranspose_apply, of_apply, star_mul', dft3Omega_star_pow,
      Complex.star_def, Complex.conj_ofReal]
    trans (((1 / Real.sqrt 3 : ℝ) : ℂ) * ((1 / Real.sqrt 3 : ℝ) : ℂ)) *
        (dft3Omega ^ ((2 * (a.val * k.val)) % 3) * dft3Omega ^ (b.val * k.val))
    · ring
    · rw [hinv3, ← pow_add, dft3Omega_pow_mod, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hA00 : dft3WitnessMat 0 0 = 1 := by simp [dft3WitnessMat, dft3Diag]
  have hA01 : dft3WitnessMat 0 1 = 1 := by simp [dft3WitnessMat]
  have hA02 : dft3WitnessMat 0 2 = 0 := by simp [dft3WitnessMat]
  have hA10 : dft3WitnessMat 1 0 = 0 := by simp [dft3WitnessMat]
  have hA11 : dft3WitnessMat 1 1 = 2 := by simp [dft3WitnessMat, dft3Diag]
  have hA12 : dft3WitnessMat 1 2 = 1 := by simp [dft3WitnessMat]
  have hA20 : dft3WitnessMat 2 0 = -2 := by simp [dft3WitnessMat]
  have hA21 : dft3WitnessMat 2 1 = 0 := by simp [dft3WitnessMat]
  have hA22 : dft3WitnessMat 2 2 = -3 := by simp [dft3WitnessMat, dft3Diag]
  have hmat : (dft3Unitaryᴴ * dft3WitnessMat * dft3Unitary) i i =
      (dft3Unitaryᴴ i 0 * dft3Unitary 0 i) * 1 +
      (dft3Unitaryᴴ i 1 * dft3Unitary 1 i) * 2 +
      (dft3Unitaryᴴ i 2 * dft3Unitary 2 i) * (-3) +
      (dft3Unitaryᴴ i 0 * dft3Unitary 1 i) +
      (dft3Unitaryᴴ i 1 * dft3Unitary 2 i) -
      2 * (dft3Unitaryᴴ i 2 * dft3Unitary 0 i) := by
    simp only [Matrix.mul_apply, Fin.sum_univ_three, hA00, hA01, hA02, hA10, hA11, hA12,
      hA20, hA21, hA22]
    ring
  rw [hmat, hdiag_entry i 0 0, hdiag_entry i 1 1, hdiag_entry i 2 2,
    hdiag_entry i 0 1, hdiag_entry i 1 2, hdiag_entry i 2 0]
  fin_cases i <;> simp <;> ring

/-- Concrete zero-diagonal unitary reduction witness on `Fin 3` for a non-diagonal, non-normal
traceless matrix with nonzero diagonal entries `(1, 2, -3)` via the explicit `3 × 3` DFT
unitary matrix. -/
theorem exists_zero_diag_unitaryOrbit_non_diagonal_fin_three :
    ∃ A : Matrix (Fin 3) (Fin 3) ℂ,
      A 0 0 ≠ 0 ∧ A 0 1 ≠ 0 ∧ A.trace = 0 ∧
        ∃ X ∈ A.unitaryOrbit, ∀ i : Fin 3, X i i = 0 := by
  have htr : dft3WitnessMat.trace = 0 := by
    simp [dft3WitnessMat, dft3Diag, Fin.sum_univ_three]
    norm_num
  have h00 : dft3WitnessMat 0 0 ≠ 0 := by simp [dft3WitnessMat, dft3Diag]
  have h01 : dft3WitnessMat 0 1 ≠ 0 := by simp [dft3WitnessMat]
  exact ⟨dft3WitnessMat, h00, h01, htr, dft3Unitaryᴴ * dft3WitnessMat * dft3Unitary,
    ⟨dft3Unitary, dft3Unitary_mem_unitaryGroup, rfl⟩, dft3Unitary_conj_diag_eq_zero_fin_three⟩

/-- Separation witness on `Fin 3`: a traceless matrix lies in the orbit of a zero-diagonal
matrix, whereas shifting by `1` gives a matrix whose unitary orbit avoids zero diagonal. -/
theorem exists_zero_diag_separation_fin_three :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℂ,
      (∃ X ∈ A.unitaryOrbit, ∀ i : Fin 3, X i i = 0) ∧
        ¬ ∃ X ∈ B.unitaryOrbit, ∀ i : Fin 3, X i i = 0 := by
  obtain ⟨A, -, -, -, hA⟩ := exists_zero_diag_unitaryOrbit_non_diagonal_fin_three
  refine ⟨A, 1, hA, ?_⟩
  rw [exists_mem_unitaryOrbit_diag_eq_zero_iff_trace_eq_zero]
  simp

/-- Positive `Fin 2` witness for rank-one unitary row reduction on a matrix with nonzero entries in
both rows. -/
theorem exists_rank_one_row_reduction_witness_fin_two :
    ∃ C : Matrix (Fin 2) (Fin 2) ℂ,
      C.rank = 1 ∧ C 1 0 ≠ 0 ∧
        ∃ C' ∈ C.unitaryOrbit, ∀ i j : Fin 2, i ≠ 0 → C' i j = 0 := by
  let C : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun _ _ ↦ 1
  have hC_vec : C = vecMulVec (fun _ ↦ 1) (fun _ ↦ 1) := by ext i j; simp [C, vecMulVec_apply]
  have hC_le : C.rank ≤ 1 := by
    rw [hC_vec]
    exact rank_vecMulVec_le _ _
  have hC_pos : 0 < C.rank := by
    by_contra h0
    have hr0 : C.rank = 0 := by omega
    rw [rank_eq_finrank_range_toEuclideanLin] at hr0
    have hbot : LinearMap.range C.toEuclideanLin = ⊥ :=
      Submodule.finrank_eq_zero.mp hr0
    have h01 : C.toEuclideanLin (EuclideanSpace.single 0 1) = 0 := by
      have hm : C.toEuclideanLin (EuclideanSpace.single 0 1) ∈ LinearMap.range C.toEuclideanLin :=
        ⟨EuclideanSpace.single 0 1, rfl⟩
      rwa [hbot, Submodule.mem_bot] at hm
    have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v.ofLp 1) h01
    simp [C, toLpLin_apply, mulVec_single] at h1
  have hr1 : C.rank = 1 := by omega
  refine ⟨C, hr1, by simp [C],
    exists_mem_unitaryOrbit_eq_zero_of_ne_of_rank_le_one C hC_le 0⟩

/-- Negative separation witness on `Fin 2`: the rank-`2` identity matrix admits no unitary
conjugate vanishing outside row `0`, showing sharpness of `C.rank ≤ 1`. -/
theorem not_exists_row_reduction_one_fin_two :
    ¬ ∃ C' ∈ (1 : Matrix (Fin 2) (Fin 2) ℂ).unitaryOrbit,
      ∀ i j : Fin 2, i ≠ (0 : Fin 2) → C' i j = 0 := by
  rintro ⟨C', ⟨U, hU, rfl⟩, hzero⟩
  have h1 : Uᴴ * (1 : Matrix (Fin 2) (Fin 2) ℂ) * U = 1 := by
    rw [Matrix.mul_one, unitary_conjTranspose_mul hU]
  have h11 := hzero 1 1 one_ne_zero
  rw [h1] at h11
  simp at h11

end Witnesses

end Matrix
