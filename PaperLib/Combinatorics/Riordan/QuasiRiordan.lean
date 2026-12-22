module

public import PaperLib.Combinatorics.Riordan.Basic
public import PaperLib.Combinatorics.Riordan.Sequence
public import PaperLib.Combinatorics.Riordan.Subgroups

/-!
# Quasi-Riordan Arrays and Production Matrices

This module develops the algebraic theory of quasi-Riordan matrices `[g, f]` and proper
quasi-Riordan arrays over commutative rings, their recursive block factorization of proper Riordan
arrays, their upper-Hessenberg production matrices and row-shift characterizations, and the
rational generating-series solution associated with two-term production sequences. All results are
proved under standard Lean axioms.

## Main declarations

- **Quasi-Riordan matrices (`Combinatorics`)**: `Combinatorics.quasiRiordanMatrix`,
  `Combinatorics.quasiRiordanMatrix_def`, `Combinatorics.quasiRiordanMatrix_apply_zero`,
  `Combinatorics.quasiRiordanMatrix_apply_succ`, `Combinatorics.quasiRiordanMatrix_eq_zero_of_lt`,
  `Combinatorics.isLowerTriangular_quasiRiordanMatrix`,
  `Combinatorics.quasiRiordanMatrix_zero_zero`, `Combinatorics.quasiRiordanMatrix_zero_succ`,
  `Combinatorics.quasiRiordanMatrix_succ_zero`, `Combinatorics.quasiRiordanMatrix_succ_diag`,
  `Combinatorics.quasiRiordanMatrix_succ_succ`,
  `Combinatorics.quasiRiordanMatrix_succ_succ_appellOf`,
  `Combinatorics.quasiRiordanMatrix_self_X_mul`.
- **Proper quasi-Riordan arrays (`Combinatorics`)**: `Combinatorics.QuasiRiordanArray`,
  `Combinatorics.QuasiRiordanArray.IsNormalized`, `Combinatorics.QuasiRiordanArray.toMatrix`,
  `Combinatorics.QuasiRiordanArray.leadPrincipal`,
  `Combinatorics.QuasiRiordanArray.toRiordanArray`,
  `Combinatorics.QuasiRiordanArray.ofRiordanArray`,
  `Combinatorics.QuasiRiordanArray.toMatrix_injective`.
- **Block direct-sum matrices and Riordan factorization (`Combinatorics`)**:
  `Combinatorics.blockOneMatrix`, `Combinatorics.finBlockOneMatrix`,
  `Combinatorics.leadPrincipal_blockOneMatrix_succ`,
  `Combinatorics.RiordanArray.toMatrix_eq_quasiRiordanMatrix_ltMul_blockOne`,
  `Combinatorics.RiordanArray.leadPrincipal_succ_eq_quasiRiordan_mul_finBlockOne`.
- **Quasi-Riordan production matrices and rational generating series (`Combinatorics`)**:
  `Combinatorics.quasiRiordanProductionMatrix`, `Combinatorics.shiftRowMatrix`,
  `Combinatorics.quasiRiordanMatrix_ltMul_productionMatrix_eq_shiftRow_iff`,
  `Combinatorics.quasiRiordanMatrix_ltMul_productionMatrix_eq_shiftRow`,
  `Combinatorics.leadPrincipal_quasiRiordanMatrix_mul_productionMatrix_eq_shiftRow`,
  `Combinatorics.twoTermSeq`, `Combinatorics.twoTermQuasiDenom`,
  `Combinatorics.twoTermQuasiDenomInv`, `Combinatorics.twoTermQuasiG`,
  `Combinatorics.twoTermQuasiF`, `Combinatorics.twoTermQuasiRiordanArray`,
  `Combinatorics.quasiRiordanMatrix_twoTermQuasi_ltMul_productionMatrix`,
  `Combinatorics.leadPrincipal_quasiRiordanMatrix_twoTermQuasi_mul_productionMatrix`.

## References

* Tian-Xiao He, Roksana Słowik, *Total Positivity of Quasi-Riordan Arrays*, arXiv:2406.07120
  (2024) (source licensed under CC BY 4.0).
-/

public section

namespace Combinatorics

open scoped PowerSeries

/-! ### 1. Quasi-Riordan Matrices -/

section QuasiRiordanMatrix

section Semiring

variable {R : Type*} [Semiring R]

/-- The infinite quasi-Riordan matrix `[g, f]` associated with formal power series `g, f ∈ R⟦X⟧`,
whose column `0` has generating series `g` and whose column `k + 1` has generating series
`X ^ k * f`. -/
noncomputable def quasiRiordanMatrix (g f : R⟦X⟧) : Matrix ℕ ℕ R :=
  Matrix.of fun n k ↦
    match k with
    | 0 => PowerSeries.coeff n g
    | k + 1 => PowerSeries.coeff n (PowerSeries.X ^ k * f)

/-- Unfolding formula for `Combinatorics.quasiRiordanMatrix`. -/
theorem quasiRiordanMatrix_def (g f : R⟦X⟧) :
    quasiRiordanMatrix g f = Matrix.of fun n k ↦
      match k with
      | 0 => PowerSeries.coeff n g
      | k + 1 => PowerSeries.coeff n (PowerSeries.X ^ k * f) := by
  rfl

/-- Column-`0` entry evaluation for `Combinatorics.quasiRiordanMatrix`. -/
@[simp, grind =]
theorem quasiRiordanMatrix_apply_zero (g f : R⟦X⟧) (n : ℕ) :
    quasiRiordanMatrix g f n 0 = PowerSeries.coeff n g := by
  rfl

/-- Successor-column entry evaluation for `Combinatorics.quasiRiordanMatrix`. -/
@[simp, grind =]
theorem quasiRiordanMatrix_apply_succ (g f : R⟦X⟧) (n k : ℕ) :
    quasiRiordanMatrix g f n (k + 1) = PowerSeries.coeff n (PowerSeries.X ^ k * f) := by
  rfl

/-- When `constantCoeff f = 0`, entries strictly above the main diagonal of
`quasiRiordanMatrix g f` vanish. -/
theorem quasiRiordanMatrix_eq_zero_of_lt {g f : R⟦X⟧}
    (hf : PowerSeries.constantCoeff f = 0) {n k : ℕ} (h : n < k) :
    quasiRiordanMatrix g f n k = 0 := by
  cases k with
  | zero => exact absurd h (Nat.not_lt_zero n)
  | succ k =>
    rw [quasiRiordanMatrix_apply_succ, PowerSeries.coeff_X_pow_mul']
    split_ifs with hkn
    · have hnk : n - k = 0 := by omega
      rw [hnk, PowerSeries.coeff_zero_eq_constantCoeff_apply, hf]
    · rfl

/-- When `constantCoeff f = 0`, `quasiRiordanMatrix g f` is lower triangular. -/
theorem isLowerTriangular_quasiRiordanMatrix (g : R⟦X⟧) {f : R⟦X⟧}
    (hf : PowerSeries.constantCoeff f = 0) :
    (quasiRiordanMatrix g f).IsLowerTriangular :=
  fun _ _ hij ↦ quasiRiordanMatrix_eq_zero_of_lt hf (OrderDual.toDual_lt_toDual.mp hij)

/-- The `(0, 0)`-entry of `quasiRiordanMatrix g f` equals `constantCoeff g`. -/
theorem quasiRiordanMatrix_zero_zero (g f : R⟦X⟧) :
    quasiRiordanMatrix g f 0 0 = PowerSeries.constantCoeff g := by
  rw [quasiRiordanMatrix_apply_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply]

/-- When `constantCoeff f = 0`, all entries `(0, k + 1)` in row `0` strictly right of column `0`
vanish. -/
theorem quasiRiordanMatrix_zero_succ (g : R⟦X⟧) {f : R⟦X⟧}
    (hf : PowerSeries.constantCoeff f = 0) (k : ℕ) :
    quasiRiordanMatrix g f 0 (k + 1) = 0 :=
  quasiRiordanMatrix_eq_zero_of_lt hf (Nat.zero_lt_succ k)

/-- Entries `(n + 1, 0)` in column `0` of `quasiRiordanMatrix g f` are the coefficients of
`PowerSeries.shift g`. -/
theorem quasiRiordanMatrix_succ_zero (g : R⟦X⟧) (f : R⟦X⟧) (n : ℕ) :
    quasiRiordanMatrix g f (n + 1) 0 = PowerSeries.coeff n (PowerSeries.shift g) := by
  rw [quasiRiordanMatrix_apply_zero, PowerSeries.coeff_shift]

/-- Every positive diagonal entry `(k + 1, k + 1)` of `quasiRiordanMatrix g f` equals `[X¹] f`. -/
theorem quasiRiordanMatrix_succ_diag (g f : R⟦X⟧) (k : ℕ) :
    quasiRiordanMatrix g f (k + 1) (k + 1) = PowerSeries.coeff 1 f := by
  rw [quasiRiordanMatrix_apply_succ, PowerSeries.coeff_X_pow_mul']
  have hk : k ≤ k + 1 := Nat.le_succ k
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h), Nat.add_sub_cancel_left]

/-- The quasi-Riordan matrix `[1, X]` is the infinite identity matrix `1`. -/
@[simp]
theorem quasiRiordanMatrix_one_X :
    quasiRiordanMatrix (1 : R⟦X⟧) PowerSeries.X = 1 := by
  ext n k
  cases k with
  | zero => simp [Matrix.one_apply]
  | succ k =>
    rw [quasiRiordanMatrix_apply_succ, ← pow_succ, PowerSeries.coeff_X_pow, Matrix.one_apply]

/-- A quasi-Riordan matrix `[g, f]` uniquely determines both generating series `g` and `f`. -/
theorem quasiRiordanMatrix_eq_iff {g₁ f₁ g₂ f₂ : R⟦X⟧} :
    quasiRiordanMatrix g₁ f₁ = quasiRiordanMatrix g₂ f₂ ↔ g₁ = g₂ ∧ f₁ = f₂ := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · ext n
      have h0 := congrArg (fun M : Matrix ℕ ℕ R ↦ M n 0) h
      simpa only [quasiRiordanMatrix_apply_zero] using h0
    · ext n
      have h1 := congrArg (fun M : Matrix ℕ ℕ R ↦ M n 1) h
      simpa only [quasiRiordanMatrix_apply_succ, pow_zero, one_mul] using h1
  · rintro ⟨rfl, rfl⟩
    rfl

end Semiring

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- When `constantCoeff f = 0`, deleting row `0` and column `0` of `quasiRiordanMatrix g f` leaves
the Appell-type block `(i, j) ↦ coeff i (shift f * X ^ j)`. -/
theorem quasiRiordanMatrix_succ_succ (g : R⟦X⟧) {f : R⟦X⟧}
    (hf : PowerSeries.constantCoeff f = 0) (i j : ℕ) :
    quasiRiordanMatrix g f (i + 1) (j + 1) =
      PowerSeries.coeff i (PowerSeries.shift f * PowerSeries.X ^ j) := by
  rw [quasiRiordanMatrix_apply_succ]
  conv_lhs => rw [← PowerSeries.X_mul_shift_of_constantCoeff_zero hf]
  have hmul : PowerSeries.X ^ j * (PowerSeries.X * PowerSeries.shift f) =
      PowerSeries.X * (PowerSeries.shift f * PowerSeries.X ^ j) := by
    ring
  rw [hmul, PowerSeries.coeff_succ_X_mul]

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R]

/-- When `constantCoeff f = 0` and `shift f` has unit constant term, the `(i + 1, j + 1)`-subblock
of `quasiRiordanMatrix g f` agrees entrywise with `RiordanArray.appellOf (shift f) hg`. -/
theorem quasiRiordanMatrix_succ_succ_appellOf (g : R⟦X⟧) {f : R⟦X⟧}
    (hf : PowerSeries.constantCoeff f = 0)
    (hg : IsUnit (PowerSeries.constantCoeff (PowerSeries.shift f))) (i j : ℕ) :
    quasiRiordanMatrix g f (i + 1) (j + 1) =
      (RiordanArray.appellOf (PowerSeries.shift f) hg).entry i j := by
  rw [quasiRiordanMatrix_succ_succ g hf i j, RiordanArray.entry_def, RiordanArray.appellOf_g,
    RiordanArray.appellOf_f]

/-- Appell specialization: for any `g ∈ R⟦X⟧` with unit constant term, the quasi-Riordan matrix
`[g, X * g]` coincides with the matrix of the Appell Riordan array `(g, X)`. -/
theorem quasiRiordanMatrix_self_X_mul (g : R⟦X⟧)
    (hg : IsUnit (PowerSeries.constantCoeff g)) :
    quasiRiordanMatrix g (PowerSeries.X * g) = (RiordanArray.appellOf g hg).toMatrix := by
  ext n k
  rw [RiordanArray.toMatrix_apply, RiordanArray.entry_def, RiordanArray.appellOf_g,
    RiordanArray.appellOf_f]
  cases k with
  | zero =>
    rw [quasiRiordanMatrix_apply_zero, pow_zero, mul_one]
  | succ k =>
    rw [quasiRiordanMatrix_apply_succ]
    have hmul : PowerSeries.X ^ k * (PowerSeries.X * g) = g * PowerSeries.X ^ (k + 1) := by
      rw [pow_succ']
      ring
    rw [hmul]

end CommRing

end QuasiRiordanMatrix

/-! ### 2. Proper Quasi-Riordan Arrays -/

/-- A proper quasi-Riordan array `[g, f]` over a commutative ring `R`, consisting of formal power
series `g, f ∈ R⟦X⟧` with `g(0) ∈ Rˣ`, `f(0) = 0`, and `[X¹] f ∈ Rˣ`. -/
@[ext]
structure QuasiRiordanArray (R : Type*) [CommRing R] where
  /-- Column-`0` generating series `g`. -/
  g : R⟦X⟧
  /-- Column-`1` generating series `f` with `f(0) = 0`, whose shifted powers `X ^ k * f` generate
  columns `k + 1`. -/
  f : R⟦X⟧
  /-- Invertibility of the constant coefficient `g(0)` in `R`. -/
  isUnit_constantCoeff_g : IsUnit (PowerSeries.constantCoeff g)
  /-- Vanishing of the constant coefficient `f(0)`. -/
  constantCoeff_f : PowerSeries.constantCoeff f = 0
  /-- Invertibility of the linear coefficient `[X¹] f` in `R`. -/
  isUnit_coeff_one_f : IsUnit (PowerSeries.coeff 1 f)

namespace QuasiRiordanArray

variable {R : Type*} [CommRing R]

/-- A proper quasi-Riordan array `Q = [g, f]` is normalized when `g(0) = 1`. -/
def IsNormalized (Q : QuasiRiordanArray R) : Prop :=
  PowerSeries.constantCoeff Q.g = 1

/-- Definitional unfolding of `Combinatorics.QuasiRiordanArray.IsNormalized`. -/
theorem isNormalized_def (Q : QuasiRiordanArray R) :
    Q.IsNormalized = (PowerSeries.constantCoeff Q.g = 1) := by
  rfl

/-- Characterization of `Combinatorics.QuasiRiordanArray.IsNormalized`. -/
@[simp, grind =]
theorem isNormalized_iff {Q : QuasiRiordanArray R} :
    Q.IsNormalized ↔ PowerSeries.constantCoeff Q.g = 1 := by
  rfl

/-- The column-`0` series `Q.g` of a proper quasi-Riordan array is a unit in `R⟦X⟧`. -/
theorem isUnit_g (Q : QuasiRiordanArray R) : IsUnit Q.g :=
  PowerSeries.isUnit_iff_constantCoeff.mpr Q.isUnit_constantCoeff_g

/-- The shifted series `PowerSeries.shift Q.f` of a proper quasi-Riordan array is a unit in
`R⟦X⟧`. -/
theorem isUnit_shift_f (Q : QuasiRiordanArray R) : IsUnit (PowerSeries.shift Q.f) :=
  (PowerSeries.isUnit_shift_iff Q.f).mpr Q.isUnit_coeff_one_f

/-- The infinite `ℕ × ℕ` lower-triangular matrix `quasiRiordanMatrix Q.g Q.f` representing a
quasi-Riordan array `Q`. -/
noncomputable def toMatrix (Q : QuasiRiordanArray R) : Matrix ℕ ℕ R :=
  quasiRiordanMatrix Q.g Q.f

/-- Unfolding formula for `Combinatorics.QuasiRiordanArray.toMatrix`. -/
theorem toMatrix_def (Q : QuasiRiordanArray R) :
    Q.toMatrix = quasiRiordanMatrix Q.g Q.f := by
  rfl

/-- Entry evaluation for `Combinatorics.QuasiRiordanArray.toMatrix`. -/
@[simp, grind =]
theorem toMatrix_apply (Q : QuasiRiordanArray R) (n k : ℕ) :
    Q.toMatrix n k = quasiRiordanMatrix Q.g Q.f n k := by
  rfl

/-- Entries strictly above the main diagonal of `Q.toMatrix` vanish. -/
theorem toMatrix_eq_zero_of_lt (Q : QuasiRiordanArray R) {n k : ℕ} (h : n < k) :
    Q.toMatrix n k = 0 :=
  quasiRiordanMatrix_eq_zero_of_lt Q.constantCoeff_f h

/-- The infinite matrix `Q.toMatrix` of a proper quasi-Riordan array is lower triangular. -/
theorem isLowerTriangular_toMatrix (Q : QuasiRiordanArray R) :
    Q.toMatrix.IsLowerTriangular :=
  isLowerTriangular_quasiRiordanMatrix Q.g Q.constantCoeff_f

/-- Every diagonal entry `Q.toMatrix n n` of a proper quasi-Riordan array is a unit in `R`. -/
theorem isUnit_toMatrix_diag (Q : QuasiRiordanArray R) (n : ℕ) :
    IsUnit (Q.toMatrix n n) := by
  cases n with
  | zero =>
    rw [toMatrix_apply, quasiRiordanMatrix_zero_zero]
    exact Q.isUnit_constantCoeff_g
  | succ k =>
    rw [toMatrix_apply, quasiRiordanMatrix_succ_diag]
    exact Q.isUnit_coeff_one_f

/-- The `(n + 1) × (n + 1)` leading principal submatrix of a quasi-Riordan array `Q`. -/
noncomputable def leadPrincipal (Q : QuasiRiordanArray R) (n : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Q.toMatrix.leadPrincipal n

/-- Unfolding formula for `Combinatorics.QuasiRiordanArray.leadPrincipal`. -/
theorem leadPrincipal_def (Q : QuasiRiordanArray R) (n : ℕ) :
    Q.leadPrincipal n = Q.toMatrix.leadPrincipal n := by
  rfl

/-- Entry evaluation for `Combinatorics.QuasiRiordanArray.leadPrincipal`. -/
@[simp, grind =]
theorem leadPrincipal_apply (Q : QuasiRiordanArray R) (n : ℕ) (i j : Fin (n + 1)) :
    Q.leadPrincipal n i j = quasiRiordanMatrix Q.g Q.f i.val j.val := by
  rfl

/-- Every leading principal submatrix of a proper quasi-Riordan array is lower triangular. -/
theorem leadPrincipal_isLowerTriangular (Q : QuasiRiordanArray R) (n : ℕ) :
    (Q.leadPrincipal n).IsLowerTriangular :=
  Q.isLowerTriangular_toMatrix.leadPrincipal_isLowerTriangular n

/-- The proper Riordan array `(Q.g, Q.f)` sharing the generating pair of `Q`. -/
def toRiordanArray (Q : QuasiRiordanArray R) : RiordanArray R where
  g := Q.g
  f := Q.f
  isUnit_constantCoeff_g := Q.isUnit_constantCoeff_g
  constantCoeff_f := Q.constantCoeff_f
  isUnit_coeff_one_f := Q.isUnit_coeff_one_f

/-- Unfolding formula for `Combinatorics.QuasiRiordanArray.toRiordanArray`. -/
theorem toRiordanArray_def (Q : QuasiRiordanArray R) :
    Q.toRiordanArray =
      ⟨Q.g, Q.f, Q.isUnit_constantCoeff_g, Q.constantCoeff_f, Q.isUnit_coeff_one_f⟩ := by
  rfl

/-- First generating series of `Q.toRiordanArray`. -/
@[simp, grind =]
theorem toRiordanArray_g (Q : QuasiRiordanArray R) : Q.toRiordanArray.g = Q.g := by
  rfl

/-- Second generating series of `Q.toRiordanArray`. -/
@[simp, grind =]
theorem toRiordanArray_f (Q : QuasiRiordanArray R) : Q.toRiordanArray.f = Q.f := by
  rfl

/-- `Q.toRiordanArray` is normalized if and only if `Q` is normalized. -/
theorem isNormalized_toRiordanArray (Q : QuasiRiordanArray R) :
    Q.toRiordanArray.IsNormalized ↔ Q.IsNormalized := by
  rw [RiordanArray.isNormalized_iff, isNormalized_iff, toRiordanArray_g]

/-- The proper quasi-Riordan array `[D.g, D.f]` associated with a proper Riordan array `D`. -/
def ofRiordanArray (D : RiordanArray R) : QuasiRiordanArray R where
  g := D.g
  f := D.f
  isUnit_constantCoeff_g := D.isUnit_constantCoeff_g
  constantCoeff_f := D.constantCoeff_f
  isUnit_coeff_one_f := D.isUnit_coeff_one_f

/-- Unfolding formula for `Combinatorics.QuasiRiordanArray.ofRiordanArray`. -/
theorem ofRiordanArray_def (D : RiordanArray R) :
    ofRiordanArray D =
      ⟨D.g, D.f, D.isUnit_constantCoeff_g, D.constantCoeff_f, D.isUnit_coeff_one_f⟩ := by
  rfl

/-- First generating series of `ofRiordanArray D`. -/
@[simp, grind =]
theorem ofRiordanArray_g (D : RiordanArray R) : (ofRiordanArray D).g = D.g := by
  rfl

/-- Second generating series of `ofRiordanArray D`. -/
@[simp, grind =]
theorem ofRiordanArray_f (D : RiordanArray R) : (ofRiordanArray D).f = D.f := by
  rfl

/-- `ofRiordanArray D` is normalized if and only if `D` is normalized. -/
theorem isNormalized_ofRiordanArray (D : RiordanArray R) :
    (ofRiordanArray D).IsNormalized ↔ D.IsNormalized := by
  rw [isNormalized_iff, RiordanArray.isNormalized_iff, ofRiordanArray_g]

/-- Round-trip identity `(ofRiordanArray D).toRiordanArray = D`. -/
@[simp]
theorem toRiordanArray_ofRiordanArray (D : RiordanArray R) :
    (ofRiordanArray D).toRiordanArray = D := by
  ext <;> rfl

/-- Round-trip identity `ofRiordanArray Q.toRiordanArray = Q`. -/
@[simp]
theorem ofRiordanArray_toRiordanArray (Q : QuasiRiordanArray R) :
    ofRiordanArray Q.toRiordanArray = Q := by
  ext <;> rfl

/-- The matrix of `ofRiordanArray D` is `quasiRiordanMatrix D.g D.f`. -/
theorem toMatrix_ofRiordanArray (D : RiordanArray R) :
    (ofRiordanArray D).toMatrix = quasiRiordanMatrix D.g D.f := by
  rfl

/-- Identity quasi-Riordan array `[1, X]`. -/
noncomputable instance instOne : One (QuasiRiordanArray R) where
  one := ofRiordanArray 1

/-- Inhabited instance on `Combinatorics.QuasiRiordanArray R`, given by `[1, X]`. -/
noncomputable instance instInhabited : Inhabited (QuasiRiordanArray R) := ⟨1⟩

/-- First generating series of `1 : QuasiRiordanArray R`. -/
@[simp]
theorem one_g : (1 : QuasiRiordanArray R).g = 1 := by
  rfl

/-- Second generating series of `1 : QuasiRiordanArray R`. -/
@[simp]
theorem one_f : (1 : QuasiRiordanArray R).f = PowerSeries.X := by
  rfl

/-- The matrix representation of `1 : QuasiRiordanArray R` is the identity matrix `1`. -/
@[simp]
theorem toMatrix_one : (1 : QuasiRiordanArray R).toMatrix = 1 := by
  rw [toMatrix_def, one_g, one_f, quasiRiordanMatrix_one_X]

/-- The identity quasi-Riordan array `[1, X]` is normalized. -/
theorem isNormalized_one : (1 : QuasiRiordanArray R).IsNormalized := by
  rw [isNormalized_iff, one_g, PowerSeries.constantCoeff_one]

/-- A proper quasi-Riordan array is uniquely determined by its infinite matrix representation. -/
theorem toMatrix_injective : Function.Injective (QuasiRiordanArray.toMatrix (R := R)) := by
  intro Q₁ Q₂ h
  rw [toMatrix_def, toMatrix_def] at h
  obtain ⟨hg, hf⟩ := quasiRiordanMatrix_eq_iff.mp h
  exact QuasiRiordanArray.ext hg hf

end QuasiRiordanArray

/-! ### 3. Block Direct-Sum Matrices `[1] ⊕ M` -/

section BlockOne

/-- Infinite block direct-sum matrix `[1] ⊕ M` on `ℕ × ℕ`, placing `1` at `(0, 0)`, `0` along the
rest of row `0` and column `0`, and `M n k` at `(n + 1, k + 1)`. -/
def blockOneMatrix {R : Type*} [Zero R] [One R] (M : Matrix ℕ ℕ R) : Matrix ℕ ℕ R :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 0, _ + 1 => 0
    | _ + 1, 0 => 0
    | i + 1, j + 1 => M i j

/-- Unfolding formula for `Combinatorics.blockOneMatrix`. -/
theorem blockOneMatrix_def {R : Type*} [Zero R] [One R] (M : Matrix ℕ ℕ R) :
    blockOneMatrix M = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => 1
      | 0, _ + 1 => 0
      | _ + 1, 0 => 0
      | i + 1, j + 1 => M i j := by
  rfl

/-- `(0, 0)`-entry of `Combinatorics.blockOneMatrix`. -/
@[simp, grind =]
theorem blockOneMatrix_zero_zero {R : Type*} [Zero R] [One R] (M : Matrix ℕ ℕ R) :
    blockOneMatrix M 0 0 = 1 := by
  rfl

/-- `(0, j + 1)`-entry of `Combinatorics.blockOneMatrix`. -/
@[simp, grind =]
theorem blockOneMatrix_zero_succ {R : Type*} [Zero R] [One R] (M : Matrix ℕ ℕ R) (j : ℕ) :
    blockOneMatrix M 0 (j + 1) = 0 := by
  rfl

/-- `(i + 1, 0)`-entry of `Combinatorics.blockOneMatrix`. -/
@[simp, grind =]
theorem blockOneMatrix_succ_zero {R : Type*} [Zero R] [One R] (M : Matrix ℕ ℕ R) (i : ℕ) :
    blockOneMatrix M (i + 1) 0 = 0 := by
  rfl

/-- `(i + 1, j + 1)`-entry of `Combinatorics.blockOneMatrix`. -/
@[simp, grind =]
theorem blockOneMatrix_succ_succ {R : Type*} [Zero R] [One R] (M : Matrix ℕ ℕ R) (i j : ℕ) :
    blockOneMatrix M (i + 1) (j + 1) = M i j := by
  rfl

/-- `[1] ⊕ 1` is the infinite identity matrix `1`. -/
@[simp]
theorem blockOneMatrix_one {R : Type*} [Zero R] [One R] :
    blockOneMatrix (1 : Matrix ℕ ℕ R) = 1 := by
  ext i j
  cases i <;> cases j <;> simp [Matrix.one_apply]

/-- `blockOneMatrix M` is lower triangular whenever `M` is lower triangular. -/
theorem isLowerTriangular_blockOneMatrix {R : Type*} [Zero R] [One R] {M : Matrix ℕ ℕ R}
    (hM : M.IsLowerTriangular) : (blockOneMatrix M).IsLowerTriangular := by
  intro i j hij
  have hlt : i < j := OrderDual.toDual_lt_toDual.mp hij
  cases i with
  | zero =>
    cases j with
    | zero => exact absurd hlt (Nat.lt_irrefl 0)
    | succ j => exact blockOneMatrix_zero_succ M j
  | succ i =>
    cases j with
    | zero => exact absurd hlt (Nat.not_lt_zero (i + 1))
    | succ j =>
      rw [blockOneMatrix_succ_succ]
      exact hM (OrderDual.toDual_lt_toDual.mpr (Nat.lt_of_succ_lt_succ hlt))

/-- `blockOneMatrix` respects truncated lower-triangular multiplication `Matrix.ltMul`. -/
theorem blockOneMatrix_ltMul {R : Type*} [NonAssocSemiring R] (M N : Matrix ℕ ℕ R) :
    (blockOneMatrix M).ltMul (blockOneMatrix N) = blockOneMatrix (M.ltMul N) := by
  ext i k
  cases i with
  | zero =>
    rw [Matrix.ltMul_apply, Finset.sum_range_one]
    cases k <;> simp
  | succ i =>
    rw [Matrix.ltMul_apply, Finset.sum_range_succ']
    cases k with
    | zero => simp
    | succ k => simp [Matrix.ltMul_apply]

/-- Finite `(m + 1) × (n + 1)` block direct-sum matrix `[1] ⊕ M` associated with an `m × n`
matrix `M`. -/
def finBlockOneMatrix {R : Type*} [Zero R] [One R] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) R) : Matrix (Fin (m + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i j ↦
    Fin.cases
      (Fin.cases 1 (fun _ ↦ 0) j)
      (fun i' ↦ Fin.cases 0 (fun j' ↦ M i' j') j)
      i

/-- Unfolding formula for `Combinatorics.finBlockOneMatrix`. -/
theorem finBlockOneMatrix_def {R : Type*} [Zero R] [One R] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) R) :
    finBlockOneMatrix M = Matrix.of fun i j ↦
      Fin.cases
        (Fin.cases 1 (fun _ ↦ 0) j)
        (fun i' ↦ Fin.cases 0 (fun j' ↦ M i' j') j)
        i := by
  rfl

/-- `(0, 0)`-entry of `Combinatorics.finBlockOneMatrix`. -/
@[simp, grind =]
theorem finBlockOneMatrix_zero_zero {R : Type*} [Zero R] [One R] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) R) :
    finBlockOneMatrix M 0 0 = 1 := by
  rfl

/-- `(0, j.succ)`-entry of `Combinatorics.finBlockOneMatrix`. -/
@[simp, grind =]
theorem finBlockOneMatrix_zero_succ {R : Type*} [Zero R] [One R] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) R) (j : Fin n) :
    finBlockOneMatrix M 0 j.succ = 0 := by
  rfl

/-- `(i.succ, 0)`-entry of `Combinatorics.finBlockOneMatrix`. -/
@[simp, grind =]
theorem finBlockOneMatrix_succ_zero {R : Type*} [Zero R] [One R] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) R) (i : Fin m) :
    finBlockOneMatrix M i.succ 0 = 0 := by
  rfl

/-- `(i.succ, j.succ)`-entry of `Combinatorics.finBlockOneMatrix`. -/
@[simp, grind =]
theorem finBlockOneMatrix_succ_succ {R : Type*} [Zero R] [One R] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) R) (i : Fin m) (j : Fin n) :
    finBlockOneMatrix M i.succ j.succ = M i j := by
  rfl

/-- `[1] ⊕ 1` on `Fin (n + 1)` is the `(n + 1) × (n + 1)` identity matrix `1`. -/
@[simp]
theorem finBlockOneMatrix_one {R : Type*} [Zero R] [One R] (n : ℕ) :
    finBlockOneMatrix (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;>
    simp [Matrix.one_apply, Fin.ext_iff]

/-- The `(n + 2) × (n + 2)` leading principal submatrix of `blockOneMatrix M` equals
`finBlockOneMatrix (M.leadPrincipal n)`. -/
theorem leadPrincipal_blockOneMatrix_succ {R : Type*} [Zero R] [One R]
    (M : Matrix ℕ ℕ R) (n : ℕ) :
    (blockOneMatrix M).leadPrincipal (n + 1) = finBlockOneMatrix (M.leadPrincipal n) := by
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;> simp

end BlockOne

/-! ### 4. Factorization of Riordan Arrays via Quasi-Riordan Arrays -/

section Factorization

private theorem sum_range_coeff_X_pow_mul {R : Type*} [CommSemiring R]
    (φ f : R⟦X⟧) (hf : PowerSeries.constantCoeff f = 0) (n : ℕ) :
    ∑ m ∈ Finset.range n, PowerSeries.coeff n (PowerSeries.X ^ m * f) * PowerSeries.coeff m φ =
      PowerSeries.coeff n (φ * f) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ]
  simp only [Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply, hf, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmn : m ≤ n := Nat.le_of_lt (Finset.mem_range.mp hm)
  rw [PowerSeries.coeff_X_pow_mul', ite_eq_left_iff.mpr (fun h ↦ absurd hmn h), mul_comm]

namespace RiordanArray

variable {R : Type*} [CommRing R]

/-- **Quasi-Riordan factorization of a Riordan array.** Every proper Riordan array `D = (g, f)`
satisfies `D.toMatrix = (quasiRiordanMatrix D.g D.f).ltMul (blockOneMatrix D.toMatrix)`. -/
theorem toMatrix_eq_quasiRiordanMatrix_ltMul_blockOne (D : RiordanArray R) :
    D.toMatrix = (quasiRiordanMatrix D.g D.f).ltMul (blockOneMatrix D.toMatrix) := by
  ext n k
  rw [Matrix.ltMul_apply, Finset.sum_range_succ', toMatrix_apply]
  cases k with
  | zero =>
    simp [entry_def]
  | succ k =>
    simp only [blockOneMatrix_succ_succ, toMatrix_apply, entry_def, quasiRiordanMatrix_apply_succ,
      blockOneMatrix_zero_succ, mul_zero, add_zero]
    rw [pow_succ, ← mul_assoc]
    exact (sum_range_coeff_X_pow_mul (D.g * D.f ^ k) D.f D.constantCoeff_f n).symm

/-- **Finite leading-principal factorization of a Riordan array.** For every proper Riordan array
`D` and `n : ℕ`, the `(n + 2) × (n + 2)` leading principal submatrix factors as
`D.leadPrincipal (n + 1) = (quasiRiordanMatrix D.g D.f).leadPrincipal (n + 1) *
finBlockOneMatrix (D.leadPrincipal n)`. -/
theorem leadPrincipal_succ_eq_quasiRiordan_mul_finBlockOne (D : RiordanArray R) (n : ℕ) :
    D.leadPrincipal (n + 1) =
      (quasiRiordanMatrix D.g D.f).leadPrincipal (n + 1) *
        finBlockOneMatrix (D.leadPrincipal n) := by
  rw [leadPrincipal_def]
  conv_lhs => rw [D.toMatrix_eq_quasiRiordanMatrix_ltMul_blockOne]
  rw [(isLowerTriangular_quasiRiordanMatrix D.g D.constantCoeff_f).leadPrincipal_ltMul (n + 1),
    leadPrincipal_blockOneMatrix_succ, ← leadPrincipal_def]

end RiordanArray

namespace QuasiRiordanArray

variable {R : Type*} [CommRing R]

/-- Recursive factorization of `Q.toRiordanArray.toMatrix` via `Q.toMatrix`. -/
theorem toMatrix_toRiordanArray (Q : QuasiRiordanArray R) :
    Q.toRiordanArray.toMatrix = Q.toMatrix.ltMul (blockOneMatrix Q.toRiordanArray.toMatrix) :=
  Q.toRiordanArray.toMatrix_eq_quasiRiordanMatrix_ltMul_blockOne

/-- Finite leading-principal factorization of `Q.toRiordanArray` via `Q.leadPrincipal`. -/
theorem leadPrincipal_toRiordanArray_succ (Q : QuasiRiordanArray R) (n : ℕ) :
    Q.toRiordanArray.leadPrincipal (n + 1) =
      Q.leadPrincipal (n + 1) * finBlockOneMatrix (Q.toRiordanArray.leadPrincipal n) :=
  Q.toRiordanArray.leadPrincipal_succ_eq_quasiRiordan_mul_finBlockOne n

end QuasiRiordanArray

end Factorization

/-! ### 5. Production Matrices of Quasi-Riordan Arrays and Rational Generating Series -/

section ProductionMatrix

/-- The upper-Hessenberg quasi-Riordan production matrix associated with column sequences
`w, z, a : ℕ → R`: column `0` is `w`, column `1` is `z`, and column `k + 2` has `a (i - (k + 1))`
for `k + 1 ≤ i` and `0` for `i < k + 1`. -/
def quasiRiordanProductionMatrix {R : Type*} [Zero R] (w z a : ℕ → R) : Matrix ℕ ℕ R :=
  Matrix.of fun i j ↦
    match j with
    | 0 => w i
    | 1 => z i
    | k + 2 => if k + 1 ≤ i then a (i - (k + 1)) else 0

/-- Unfolding formula for `Combinatorics.quasiRiordanProductionMatrix`. -/
theorem quasiRiordanProductionMatrix_def {R : Type*} [Zero R] (w z a : ℕ → R) :
    quasiRiordanProductionMatrix w z a = Matrix.of fun i j ↦
      match j with
      | 0 => w i
      | 1 => z i
      | k + 2 => if k + 1 ≤ i then a (i - (k + 1)) else 0 := by
  rfl

/-- Column-`0` entry evaluation for `Combinatorics.quasiRiordanProductionMatrix`. -/
@[simp, grind =]
theorem quasiRiordanProductionMatrix_apply_zero {R : Type*} [Zero R] (w z a : ℕ → R) (i : ℕ) :
    quasiRiordanProductionMatrix w z a i 0 = w i := by
  rfl

/-- Column-`1` entry evaluation for `Combinatorics.quasiRiordanProductionMatrix`. -/
@[simp, grind =]
theorem quasiRiordanProductionMatrix_apply_one {R : Type*} [Zero R] (w z a : ℕ → R) (i : ℕ) :
    quasiRiordanProductionMatrix w z a i 1 = z i := by
  rfl

/-- Column-`(k + 2)` entry evaluation for `Combinatorics.quasiRiordanProductionMatrix`. -/
@[simp, grind =]
theorem quasiRiordanProductionMatrix_apply_add_two {R : Type*} [Zero R]
    (w z a : ℕ → R) (i k : ℕ) :
    quasiRiordanProductionMatrix w z a i (k + 2) =
      if k + 1 ≤ i then a (i - (k + 1)) else 0 := by
  rfl

/-- Row-shifted infinite matrix `Ū` deleting row `0` of `M`, with `(i, j)`-entry `M (i + 1) j`. -/
def shiftRowMatrix {R : Type*} (M : Matrix ℕ ℕ R) : Matrix ℕ ℕ R :=
  Matrix.of fun i j ↦ M (i + 1) j

/-- Unfolding formula for `Combinatorics.shiftRowMatrix`. -/
theorem shiftRowMatrix_def {R : Type*} (M : Matrix ℕ ℕ R) :
    shiftRowMatrix M = Matrix.of fun i j ↦ M (i + 1) j := by
  rfl

/-- Entry evaluation for `Combinatorics.shiftRowMatrix`. -/
@[simp, grind =]
theorem shiftRowMatrix_apply {R : Type*} (M : Matrix ℕ ℕ R) (i j : ℕ) :
    shiftRowMatrix M i j = M (i + 1) j := by
  rfl

section ShiftIdentities

variable {R : Type*} [CommRing R]

private theorem ltMulVec_quasiRiordanMatrix_apply (g : R⟦X⟧) {f : R⟦X⟧}
    (hf : PowerSeries.constantCoeff f = 0) (u : ℕ → R) (i : ℕ) :
    ∑ j ∈ Finset.range (i + 1), quasiRiordanMatrix g f i j * u j =
      PowerSeries.coeff i (u 0 • g + PowerSeries.shift (PowerSeries.mk u) * f) := by
  rw [Finset.sum_range_succ', quasiRiordanMatrix_apply_zero, map_add, PowerSeries.coeff_smul,
    smul_eq_mul, add_comm]
  congr 1
  · rw [mul_comm]
  · have hsum :
        ∑ m ∈ Finset.range i, quasiRiordanMatrix g f i (m + 1) * u (m + 1) =
          ∑ m ∈ Finset.range i,
            PowerSeries.coeff i (PowerSeries.X ^ m * f) *
              PowerSeries.coeff m (PowerSeries.shift (PowerSeries.mk u)) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [quasiRiordanMatrix_apply_succ, PowerSeries.coeff_shift, PowerSeries.coeff_mk]
    rw [hsum, sum_range_coeff_X_pow_mul _ f hf i]

/-- Column-`0` generating-series formula for
`(quasiRiordanMatrix g f).ltMul (quasiRiordanProductionMatrix w z a)`. -/
theorem quasiRiordanMatrix_ltMul_productionMatrix_zero (g : R⟦X⟧) {f : R⟦X⟧}
    (hf : PowerSeries.constantCoeff f = 0) (w z a : ℕ → R) (i : ℕ) :
    ((quasiRiordanMatrix g f).ltMul (quasiRiordanProductionMatrix w z a)) i 0 =
      PowerSeries.coeff i (w 0 • g + PowerSeries.shift (PowerSeries.mk w) * f) := by
  rw [Matrix.ltMul_apply]
  exact ltMulVec_quasiRiordanMatrix_apply g hf w i

/-- Column-`1` generating-series formula for
`(quasiRiordanMatrix g f).ltMul (quasiRiordanProductionMatrix w z a)`. -/
theorem quasiRiordanMatrix_ltMul_productionMatrix_one (g : R⟦X⟧) {f : R⟦X⟧}
    (hf : PowerSeries.constantCoeff f = 0) (w z a : ℕ → R) (i : ℕ) :
    ((quasiRiordanMatrix g f).ltMul (quasiRiordanProductionMatrix w z a)) i 1 =
      PowerSeries.coeff i (z 0 • g + PowerSeries.shift (PowerSeries.mk z) * f) := by
  rw [Matrix.ltMul_apply]
  exact ltMulVec_quasiRiordanMatrix_apply g hf z i

/-- Column-`(k + 2)` generating-series formula for
`(quasiRiordanMatrix g f).ltMul (quasiRiordanProductionMatrix w z a)`. -/
theorem quasiRiordanMatrix_ltMul_productionMatrix_add_two (g : R⟦X⟧) {f : R⟦X⟧}
    (hf : PowerSeries.constantCoeff f = 0) (w z a : ℕ → R) (i k : ℕ) :
    ((quasiRiordanMatrix g f).ltMul (quasiRiordanProductionMatrix w z a)) i (k + 2) =
      PowerSeries.coeff i (PowerSeries.X ^ k * (PowerSeries.mk a * f)) := by
  rw [Matrix.ltMul_apply, Finset.sum_range_succ']
  simp only [quasiRiordanProductionMatrix_apply_add_two, Nat.succ_le_succ_iff,
    Nat.succ_sub_succ_eq_sub, quasiRiordanMatrix_apply_succ]
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.not_succ_le_zero k)), mul_zero, add_zero]
  have hsum :
      ∑ m ∈ Finset.range i,
        PowerSeries.coeff i (PowerSeries.X ^ m * f) * (if k ≤ m then a (m - k) else 0) =
      ∑ m ∈ Finset.range i,
        PowerSeries.coeff i (PowerSeries.X ^ m * f) *
          PowerSeries.coeff m (PowerSeries.X ^ k * PowerSeries.mk a) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    congr 1
    rw [PowerSeries.coeff_X_pow_mul']
    split_ifs
    · rw [PowerSeries.coeff_mk]
    · rfl
  rw [hsum, sum_range_coeff_X_pow_mul _ f hf i, mul_assoc]

private theorem mk_ite_zero_one :
    (PowerSeries.mk (fun k ↦ if k = 0 then (1 : R) else 0) : R⟦X⟧) = 1 := by
  ext k
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_one]

/-- **Shift-series characterization of the quasi-Riordan production identity.** When
`constantCoeff f = 0`, multiplying `quasiRiordanMatrix g f` on the right by
`quasiRiordanProductionMatrix w z (fun k ↦ if k = 0 then 1 else 0)` produces
`shiftRowMatrix (quasiRiordanMatrix g f)` if and only if
`w 0 • g + shift (mk w) * f = shift g` and `z 0 • g + shift (mk z) * f = shift f`. -/
theorem quasiRiordanMatrix_ltMul_productionMatrix_eq_shiftRow_iff (g : R⟦X⟧) {f : R⟦X⟧}
    (hf : PowerSeries.constantCoeff f = 0) (w z : ℕ → R) :
    (quasiRiordanMatrix g f).ltMul
        (quasiRiordanProductionMatrix w z (fun k ↦ if k = 0 then 1 else 0)) =
      shiftRowMatrix (quasiRiordanMatrix g f) ↔
      w 0 • g + PowerSeries.shift (PowerSeries.mk w) * f = PowerSeries.shift g ∧
        z 0 • g + PowerSeries.shift (PowerSeries.mk z) * f = PowerSeries.shift f := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · ext i
      have h0 := congrArg (fun M : Matrix ℕ ℕ R ↦ M i 0) h
      rwa [quasiRiordanMatrix_ltMul_productionMatrix_zero g hf, shiftRowMatrix_apply,
        quasiRiordanMatrix_succ_zero] at h0
    · ext i
      have h1 := congrArg (fun M : Matrix ℕ ℕ R ↦ M i 1) h
      rwa [quasiRiordanMatrix_ltMul_productionMatrix_one g hf, shiftRowMatrix_apply,
        quasiRiordanMatrix_apply_succ, pow_zero, one_mul, ← PowerSeries.coeff_shift] at h1
  · rintro ⟨hw, hz⟩
    ext i j
    rcases j with _ | _ | k
    · rw [quasiRiordanMatrix_ltMul_productionMatrix_zero g hf, hw, shiftRowMatrix_apply,
        quasiRiordanMatrix_succ_zero]
    · rw [quasiRiordanMatrix_ltMul_productionMatrix_one g hf, hz, shiftRowMatrix_apply,
        quasiRiordanMatrix_apply_succ, pow_zero, one_mul, PowerSeries.coeff_shift]
    · rw [quasiRiordanMatrix_ltMul_productionMatrix_add_two g hf, mk_ite_zero_one, one_mul,
        shiftRowMatrix_apply, quasiRiordanMatrix_apply_succ, pow_succ', mul_assoc,
        PowerSeries.coeff_succ_X_mul]

/-- **Shift-row production identity for quasi-Riordan matrices.** Suppose `constantCoeff f = 0`
and `w, z : ℕ → R` satisfy `X * (shift (mk w) * f) = (1 - w 0 • X) * g - 1` and
`X * (shift (mk z) * f) = f - z 0 • (X * g)`. Then
`(quasiRiordanMatrix g f).ltMul (quasiRiordanProductionMatrix w z δ₀) =
shiftRowMatrix (quasiRiordanMatrix g f)`. -/
theorem quasiRiordanMatrix_ltMul_productionMatrix_eq_shiftRow {g f : R⟦X⟧}
    (hf : PowerSeries.constantCoeff f = 0) {w z : ℕ → R}
    (hw : PowerSeries.X * (PowerSeries.shift (PowerSeries.mk w) * f) =
      (1 - w 0 • PowerSeries.X) * g - 1)
    (hz : PowerSeries.X * (PowerSeries.shift (PowerSeries.mk z) * f) =
      f - z 0 • (PowerSeries.X * g)) :
    (quasiRiordanMatrix g f).ltMul
        (quasiRiordanProductionMatrix w z (fun k ↦ if k = 0 then 1 else 0)) =
      shiftRowMatrix (quasiRiordanMatrix g f) := by
  refine (quasiRiordanMatrix_ltMul_productionMatrix_eq_shiftRow_iff g hf w z).mpr ⟨?_, ?_⟩
  · have hsw := congrArg PowerSeries.shift hw
    have hrhs : (1 - w 0 • PowerSeries.X) * g - 1 = g - w 0 • (PowerSeries.X * g) - 1 := by
      rw [sub_mul, one_mul, smul_mul_assoc]
    rw [PowerSeries.shift_X_mul, hrhs, PowerSeries.shift_sub, PowerSeries.shift_sub,
      PowerSeries.shift_smul, PowerSeries.shift_X_mul, PowerSeries.shift_one, sub_zero] at hsw
    linear_combination hsw
  · have hsz := congrArg PowerSeries.shift hz
    rw [PowerSeries.shift_X_mul, PowerSeries.shift_sub, PowerSeries.shift_smul,
      PowerSeries.shift_X_mul] at hsz
    linear_combination hsz

/-- **Finite leading-principal shift-row production identity.** Under the hypotheses of
`quasiRiordanMatrix_ltMul_productionMatrix_eq_shiftRow`, for every `n : ℕ`,
`(quasiRiordanMatrix g f).leadPrincipal n * (quasiRiordanProductionMatrix w z δ₀).leadPrincipal n
= (shiftRowMatrix (quasiRiordanMatrix g f)).leadPrincipal n`. -/
theorem leadPrincipal_quasiRiordanMatrix_mul_productionMatrix_eq_shiftRow {g f : R⟦X⟧}
    (hf : PowerSeries.constantCoeff f = 0) {w z : ℕ → R}
    (hw : PowerSeries.X * (PowerSeries.shift (PowerSeries.mk w) * f) =
      (1 - w 0 • PowerSeries.X) * g - 1)
    (hz : PowerSeries.X * (PowerSeries.shift (PowerSeries.mk z) * f) =
      f - z 0 • (PowerSeries.X * g))
    (n : ℕ) :
    (quasiRiordanMatrix g f).leadPrincipal n *
        (quasiRiordanProductionMatrix w z (fun k ↦ if k = 0 then 1 else 0)).leadPrincipal n =
      (shiftRowMatrix (quasiRiordanMatrix g f)).leadPrincipal n := by
  rw [← (isLowerTriangular_quasiRiordanMatrix g hf).leadPrincipal_ltMul n,
    quasiRiordanMatrix_ltMul_productionMatrix_eq_shiftRow hf hw hz]

/-- Unshifted `PowerSeries.mk` form of the shift-row production identity: when
`constantCoeff f = 0`, `w 0 = coeff 1 g`, `z 0 = coeff 1 f`,
`mk w * f = (1 - coeff 1 g • X) * g - 1 + coeff 1 g • f`, and
`mk z * f = f - coeff 1 f • (X * g) + coeff 1 f • f`, the production matrix identity holds. -/
theorem quasiRiordanMatrix_ltMul_productionMatrix_of_mk_mul {g f : R⟦X⟧}
    (hf : PowerSeries.constantCoeff f = 0)
    {w z : ℕ → R} (hw₀ : w 0 = PowerSeries.coeff 1 g) (hz₀ : z 0 = PowerSeries.coeff 1 f)
    (hw : PowerSeries.mk w * f =
      (1 - PowerSeries.coeff 1 g • PowerSeries.X) * g - 1 + PowerSeries.coeff 1 g • f)
    (hz : PowerSeries.mk z * f =
      f - PowerSeries.coeff 1 f • (PowerSeries.X * g) + PowerSeries.coeff 1 f • f) :
    (quasiRiordanMatrix g f).ltMul
        (quasiRiordanProductionMatrix w z (fun k ↦ if k = 0 then 1 else 0)) =
      shiftRowMatrix (quasiRiordanMatrix g f) := by
  have hsplit : ∀ u : ℕ → R,
      PowerSeries.X * (PowerSeries.shift (PowerSeries.mk u) * f) =
        PowerSeries.mk u * f - u 0 • f := by
    intro u
    have hu := PowerSeries.X_mul_shift_add_C (PowerSeries.mk u)
    rw [PowerSeries.constantCoeff_mk] at hu
    have hu' : PowerSeries.X * PowerSeries.shift (PowerSeries.mk u) =
        PowerSeries.mk u - PowerSeries.C (u 0) := by
      linear_combination hu
    rw [← mul_assoc, hu', sub_mul, Algebra.smul_def]
    rfl
  refine quasiRiordanMatrix_ltMul_productionMatrix_eq_shiftRow hf ?_ ?_
  · rw [hsplit w, hw₀, hw, add_sub_cancel_right]
  · rw [hsplit z, hz₀, hz, add_sub_cancel_right]

/-- Finite leading-principal form of `quasiRiordanMatrix_ltMul_productionMatrix_of_mk_mul`. -/
theorem leadPrincipal_quasiRiordanMatrix_mul_productionMatrix_of_mk_mul {g f : R⟦X⟧}
    (hf : PowerSeries.constantCoeff f = 0)
    {w z : ℕ → R} (hw₀ : w 0 = PowerSeries.coeff 1 g) (hz₀ : z 0 = PowerSeries.coeff 1 f)
    (hw : PowerSeries.mk w * f =
      (1 - PowerSeries.coeff 1 g • PowerSeries.X) * g - 1 + PowerSeries.coeff 1 g • f)
    (hz : PowerSeries.mk z * f =
      f - PowerSeries.coeff 1 f • (PowerSeries.X * g) + PowerSeries.coeff 1 f • f)
    (n : ℕ) :
    (quasiRiordanMatrix g f).leadPrincipal n *
        (quasiRiordanProductionMatrix w z (fun k ↦ if k = 0 then 1 else 0)).leadPrincipal n =
      (shiftRowMatrix (quasiRiordanMatrix g f)).leadPrincipal n := by
  rw [← (isLowerTriangular_quasiRiordanMatrix g hf).leadPrincipal_ltMul n,
    quasiRiordanMatrix_ltMul_productionMatrix_of_mk_mul hf hw₀ hz₀ hw hz]

end ShiftIdentities

/-! ### 6. Rational Generating Series for Two-Term Production Sequences -/

section TwoTermRational

/-- Sequence `(c₀, c₁, 0, 0, …) : ℕ → R` supported in indices `0` and `1`. -/
def twoTermSeq {R : Type*} [Zero R] (c₀ c₁ : R) : ℕ → R
  | 0 => c₀
  | 1 => c₁
  | _ + 2 => 0

/-- Unfolding formula for `Combinatorics.twoTermSeq`. -/
theorem twoTermSeq_def {R : Type*} [Zero R] (c₀ c₁ : R) :
    twoTermSeq c₀ c₁ = fun n ↦
      match n with
      | 0 => c₀
      | 1 => c₁
      | _ + 2 => 0 := by
  rfl

/-- Index-`0` evaluation of `Combinatorics.twoTermSeq`. -/
@[simp, grind =]
theorem twoTermSeq_zero {R : Type*} [Zero R] (c₀ c₁ : R) :
    twoTermSeq c₀ c₁ 0 = c₀ := by
  rfl

/-- Index-`1` evaluation of `Combinatorics.twoTermSeq`. -/
@[simp, grind =]
theorem twoTermSeq_one {R : Type*} [Zero R] (c₀ c₁ : R) :
    twoTermSeq c₀ c₁ 1 = c₁ := by
  rfl

/-- Vanishing of `Combinatorics.twoTermSeq` at indices `k + 2`. -/
@[simp, grind =]
theorem twoTermSeq_add_two {R : Type*} [Zero R] (c₀ c₁ : R) (k : ℕ) :
    twoTermSeq c₀ c₁ (k + 2) = 0 := by
  rfl

/-- Characterization of sequences equal to `twoTermSeq c₀ c₁`. -/
theorem eq_twoTermSeq_iff {R : Type*} [Zero R] {u : ℕ → R} {c₀ c₁ : R} :
    u = twoTermSeq c₀ c₁ ↔ u 0 = c₀ ∧ u 1 = c₁ ∧ ∀ k, u (k + 2) = 0 := by
  constructor
  · rintro rfl
    exact ⟨by simp, by simp, fun _ ↦ by simp⟩
  · rintro ⟨h0, h1, h2⟩
    funext n
    rcases n with _ | _ | k
    · exact h0.trans (twoTermSeq_zero c₀ c₁).symm
    · exact h1.trans (twoTermSeq_one c₀ c₁).symm
    · exact (h2 k).trans (twoTermSeq_add_two c₀ c₁ k).symm

variable {R : Type*} [CommRing R]

/-- Generating series `C c₀ + c₁ • X` of `twoTermSeq c₀ c₁`. -/
@[simp]
theorem mk_twoTermSeq (c₀ c₁ : R) :
    PowerSeries.mk (twoTermSeq c₀ c₁) = PowerSeries.C c₀ + c₁ • PowerSeries.X := by
  ext n
  rcases n with _ | _ | k <;> simp [PowerSeries.coeff_X]

/-- Shifted generating series `C c₁` of `twoTermSeq c₀ c₁`. -/
theorem shift_mk_twoTermSeq (c₀ c₁ : R) :
    PowerSeries.shift (PowerSeries.mk (twoTermSeq c₀ c₁)) = PowerSeries.C c₁ := by
  ext n
  cases n <;> simp

/-- Quadratic denominator series `1 - (w₀ + z₁) • X + (w₀ * z₁ - w₁ * z₀) • X ^ 2` governing
two-term quasi-Riordan production sequences `w = (w₀, w₁, 0, …)` and `z = (z₀, z₁, 0, …)`. -/
noncomputable def twoTermQuasiDenom (w₀ w₁ z₀ z₁ : R) : R⟦X⟧ :=
  1 - (w₀ + z₁) • PowerSeries.X + (w₀ * z₁ - w₁ * z₀) • PowerSeries.X ^ 2

/-- Unfolding formula for `Combinatorics.twoTermQuasiDenom`. -/
theorem twoTermQuasiDenom_def (w₀ w₁ z₀ z₁ : R) :
    twoTermQuasiDenom w₀ w₁ z₀ z₁ =
      1 - (w₀ + z₁) • PowerSeries.X + (w₀ * z₁ - w₁ * z₀) • PowerSeries.X ^ 2 := by
  rfl

/-- Constant coefficient of `Combinatorics.twoTermQuasiDenom`. -/
@[simp, grind =]
theorem constantCoeff_twoTermQuasiDenom (w₀ w₁ z₀ z₁ : R) :
    PowerSeries.constantCoeff (twoTermQuasiDenom w₀ w₁ z₀ z₁) = 1 := by
  simp [twoTermQuasiDenom_def]

/-- Multiplicative inverse of `twoTermQuasiDenom w₀ w₁ z₀ z₁` in `R⟦X⟧`. -/
noncomputable def twoTermQuasiDenomInv (w₀ w₁ z₀ z₁ : R) : R⟦X⟧ :=
  PowerSeries.invOfUnit (twoTermQuasiDenom w₀ w₁ z₀ z₁) 1

/-- Unfolding formula for `Combinatorics.twoTermQuasiDenomInv`. -/
theorem twoTermQuasiDenomInv_def (w₀ w₁ z₀ z₁ : R) :
    twoTermQuasiDenomInv w₀ w₁ z₀ z₁ =
      PowerSeries.invOfUnit (twoTermQuasiDenom w₀ w₁ z₀ z₁) 1 := by
  rfl

/-- Constant coefficient of `Combinatorics.twoTermQuasiDenomInv`. -/
@[simp, grind =]
theorem constantCoeff_twoTermQuasiDenomInv (w₀ w₁ z₀ z₁ : R) :
    PowerSeries.constantCoeff (twoTermQuasiDenomInv w₀ w₁ z₀ z₁) = 1 := by
  simp [twoTermQuasiDenomInv_def]

/-- Right inverse identity for `Combinatorics.twoTermQuasiDenom`. -/
@[simp]
theorem twoTermQuasiDenom_mul_inv (w₀ w₁ z₀ z₁ : R) :
    twoTermQuasiDenom w₀ w₁ z₀ z₁ * twoTermQuasiDenomInv w₀ w₁ z₀ z₁ = 1 := by
  rw [twoTermQuasiDenomInv_def]
  exact PowerSeries.mul_invOfUnit _ 1 (by simp)

/-- Left inverse identity for `Combinatorics.twoTermQuasiDenom`. -/
@[simp]
theorem twoTermQuasiDenomInv_mul (w₀ w₁ z₀ z₁ : R) :
    twoTermQuasiDenomInv w₀ w₁ z₀ z₁ * twoTermQuasiDenom w₀ w₁ z₀ z₁ = 1 := by
  rw [twoTermQuasiDenomInv_def]
  exact PowerSeries.invOfUnit_mul _ 1 (by simp)

/-- Rational column-`0` generating series `(1 - z₁ • X) * (twoTermQuasiDenom w₀ w₁ z₀ z₁)⁻¹`
for two-term quasi-Riordan production parameters. -/
noncomputable def twoTermQuasiG (w₀ w₁ z₀ z₁ : R) : R⟦X⟧ :=
  (1 - z₁ • PowerSeries.X) * twoTermQuasiDenomInv w₀ w₁ z₀ z₁

/-- Unfolding formula for `Combinatorics.twoTermQuasiG`. -/
theorem twoTermQuasiG_def (w₀ w₁ z₀ z₁ : R) :
    twoTermQuasiG w₀ w₁ z₀ z₁ =
      (1 - z₁ • PowerSeries.X) * twoTermQuasiDenomInv w₀ w₁ z₀ z₁ := by
  rfl

/-- Rational column-`1` generating series `(z₀ • X) * (twoTermQuasiDenom w₀ w₁ z₀ z₁)⁻¹` for
two-term quasi-Riordan production parameters. -/
noncomputable def twoTermQuasiF (w₀ w₁ z₀ z₁ : R) : R⟦X⟧ :=
  (z₀ • PowerSeries.X) * twoTermQuasiDenomInv w₀ w₁ z₀ z₁

/-- Unfolding formula for `Combinatorics.twoTermQuasiF`. -/
theorem twoTermQuasiF_def (w₀ w₁ z₀ z₁ : R) :
    twoTermQuasiF w₀ w₁ z₀ z₁ =
      (z₀ • PowerSeries.X) * twoTermQuasiDenomInv w₀ w₁ z₀ z₁ := by
  rfl

/-- Constant coefficient of `Combinatorics.twoTermQuasiG`. -/
@[simp, grind =]
theorem constantCoeff_twoTermQuasiG (w₀ w₁ z₀ z₁ : R) :
    PowerSeries.constantCoeff (twoTermQuasiG w₀ w₁ z₀ z₁) = 1 := by
  simp [twoTermQuasiG_def]

/-- Constant coefficient of `Combinatorics.twoTermQuasiF`. -/
@[simp, grind =]
theorem constantCoeff_twoTermQuasiF (w₀ w₁ z₀ z₁ : R) :
    PowerSeries.constantCoeff (twoTermQuasiF w₀ w₁ z₀ z₁) = 0 := by
  simp [twoTermQuasiF_def]

/-- First coupled rational identity:
`(1 - w₀ • X) * twoTermQuasiG w₀ w₁ z₀ z₁ - 1 = (w₁ • X) * twoTermQuasiF w₀ w₁ z₀ z₁`. -/
theorem one_sub_smul_X_mul_twoTermQuasiG_sub_one (w₀ w₁ z₀ z₁ : R) :
    (1 - w₀ • PowerSeries.X) * twoTermQuasiG w₀ w₁ z₀ z₁ - 1 =
      (w₁ • PowerSeries.X) * twoTermQuasiF w₀ w₁ z₀ z₁ := by
  rw [twoTermQuasiG_def, twoTermQuasiF_def]
  conv_lhs =>
    rhs
    rw [← twoTermQuasiDenom_mul_inv w₀ w₁ z₀ z₁]
  rw [← mul_assoc, ← sub_mul, ← mul_assoc, twoTermQuasiDenom_def]
  congr 1
  simp only [Algebra.smul_def]
  change (1 - PowerSeries.C w₀ * PowerSeries.X) * (1 - PowerSeries.C z₁ * PowerSeries.X) -
      (1 - PowerSeries.C (w₀ + z₁) * PowerSeries.X +
        PowerSeries.C (w₀ * z₁ - w₁ * z₀) * PowerSeries.X ^ 2) =
    PowerSeries.C w₁ * PowerSeries.X * (PowerSeries.C z₀ * PowerSeries.X)
  simp only [map_add, map_sub, map_mul]
  ring

/-- Second coupled rational identity:
`twoTermQuasiF w₀ w₁ z₀ z₁ - (z₀ • X) * twoTermQuasiG w₀ w₁ z₀ z₁ =
(z₁ • X) * twoTermQuasiF w₀ w₁ z₀ z₁`. -/
theorem twoTermQuasiF_sub_smul_X_mul_twoTermQuasiG (w₀ w₁ z₀ z₁ : R) :
    twoTermQuasiF w₀ w₁ z₀ z₁ - (z₀ • PowerSeries.X) * twoTermQuasiG w₀ w₁ z₀ z₁ =
      (z₁ • PowerSeries.X) * twoTermQuasiF w₀ w₁ z₀ z₁ := by
  rw [twoTermQuasiG_def, twoTermQuasiF_def, ← mul_assoc, ← sub_mul, ← mul_assoc]
  congr 1
  simp only [Algebra.smul_def]
  change PowerSeries.C z₀ * PowerSeries.X -
      PowerSeries.C z₀ * PowerSeries.X * (1 - PowerSeries.C z₁ * PowerSeries.X) =
    PowerSeries.C z₁ * PowerSeries.X * (PowerSeries.C z₀ * PowerSeries.X)
  ring

/-- The linear coefficient `[X¹] (twoTermQuasiF w₀ w₁ z₀ z₁)` equals `z₀`. -/
@[simp, grind =]
theorem coeff_one_twoTermQuasiF (w₀ w₁ z₀ z₁ : R) :
    PowerSeries.coeff 1 (twoTermQuasiF w₀ w₁ z₀ z₁) = z₀ := by
  rw [twoTermQuasiF_def, smul_mul_assoc, PowerSeries.coeff_smul,
    PowerSeries.coeff_succ_X_mul 0, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    constantCoeff_twoTermQuasiDenomInv, smul_eq_mul, mul_one]

/-- The linear coefficient `[X¹] (twoTermQuasiG w₀ w₁ z₀ z₁)` equals `w₀`. -/
@[simp, grind =]
theorem coeff_one_twoTermQuasiG (w₀ w₁ z₀ z₁ : R) :
    PowerSeries.coeff 1 (twoTermQuasiG w₀ w₁ z₀ z₁) = w₀ := by
  have hid := congrArg (PowerSeries.coeff 1)
    (one_sub_smul_X_mul_twoTermQuasiG_sub_one w₀ w₁ z₀ z₁)
  have hlhs :
      PowerSeries.coeff 1 ((1 - w₀ • PowerSeries.X) * twoTermQuasiG w₀ w₁ z₀ z₁ - 1) =
        PowerSeries.coeff 1 (twoTermQuasiG w₀ w₁ z₀ z₁) - w₀ := by
    rw [sub_mul, one_mul, smul_mul_assoc, map_sub, map_sub, PowerSeries.coeff_smul,
      PowerSeries.coeff_succ_X_mul 0, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      constantCoeff_twoTermQuasiG, PowerSeries.coeff_one]
    simp
  have hrhs :
      PowerSeries.coeff 1 ((w₁ • PowerSeries.X) * twoTermQuasiF w₀ w₁ z₀ z₁) = 0 := by
    rw [smul_mul_assoc, PowerSeries.coeff_smul, PowerSeries.coeff_succ_X_mul 0,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_twoTermQuasiF, smul_zero]
  rw [hlhs, hrhs] at hid
  exact sub_eq_zero.mp hid

/-- **Rational two-term production matrix theorem.** For any `w₀, w₁, z₀, z₁ : R`, the rational
series `twoTermQuasiG w₀ w₁ z₀ z₁` and `twoTermQuasiF w₀ w₁ z₀ z₁` satisfy the quasi-Riordan
production equation with `w = twoTermSeq w₀ w₁` and `z = twoTermSeq z₀ z₁`. -/
theorem quasiRiordanMatrix_twoTermQuasi_ltMul_productionMatrix (w₀ w₁ z₀ z₁ : R) :
    (quasiRiordanMatrix (twoTermQuasiG w₀ w₁ z₀ z₁) (twoTermQuasiF w₀ w₁ z₀ z₁)).ltMul
        (quasiRiordanProductionMatrix (twoTermSeq w₀ w₁) (twoTermSeq z₀ z₁)
          (fun k ↦ if k = 0 then 1 else 0)) =
      shiftRowMatrix
        (quasiRiordanMatrix (twoTermQuasiG w₀ w₁ z₀ z₁) (twoTermQuasiF w₀ w₁ z₀ z₁)) := by
  refine quasiRiordanMatrix_ltMul_productionMatrix_eq_shiftRow
    (constantCoeff_twoTermQuasiF w₀ w₁ z₀ z₁) ?_ ?_
  · rw [shift_mk_twoTermSeq, twoTermSeq_zero, ← mul_assoc, mul_comm PowerSeries.X _,
      show PowerSeries.C w₁ * PowerSeries.X = w₁ • PowerSeries.X from
        (Algebra.smul_def w₁ PowerSeries.X).symm]
    exact (one_sub_smul_X_mul_twoTermQuasiG_sub_one w₀ w₁ z₀ z₁).symm
  · rw [shift_mk_twoTermSeq, twoTermSeq_zero, ← mul_assoc, mul_comm PowerSeries.X _,
      show PowerSeries.C z₁ * PowerSeries.X = z₁ • PowerSeries.X from
        (Algebra.smul_def z₁ PowerSeries.X).symm, ← smul_mul_assoc]
    exact (twoTermQuasiF_sub_smul_X_mul_twoTermQuasiG w₀ w₁ z₀ z₁).symm

/-- Finite leading-principal form of `quasiRiordanMatrix_twoTermQuasi_ltMul_productionMatrix`. -/
theorem leadPrincipal_quasiRiordanMatrix_twoTermQuasi_mul_productionMatrix
    (w₀ w₁ z₀ z₁ : R) (n : ℕ) :
    (quasiRiordanMatrix (twoTermQuasiG w₀ w₁ z₀ z₁)
        (twoTermQuasiF w₀ w₁ z₀ z₁)).leadPrincipal n *
      (quasiRiordanProductionMatrix (twoTermSeq w₀ w₁) (twoTermSeq z₀ z₁)
        (fun k ↦ if k = 0 then 1 else 0)).leadPrincipal n =
    (shiftRowMatrix
      (quasiRiordanMatrix (twoTermQuasiG w₀ w₁ z₀ z₁)
        (twoTermQuasiF w₀ w₁ z₀ z₁))).leadPrincipal n := by
  rw [← (isLowerTriangular_quasiRiordanMatrix _
      (constantCoeff_twoTermQuasiF w₀ w₁ z₀ z₁)).leadPrincipal_ltMul n,
    quasiRiordanMatrix_twoTermQuasi_ltMul_productionMatrix]

/-- Normalized proper quasi-Riordan array constructed from two-term production parameters
`(w₀, w₁, z₀, z₁)` whenever `IsUnit z₀`. -/
noncomputable def twoTermQuasiRiordanArray (w₀ w₁ z₀ z₁ : R) (hz₀ : IsUnit z₀) :
    QuasiRiordanArray R where
  g := twoTermQuasiG w₀ w₁ z₀ z₁
  f := twoTermQuasiF w₀ w₁ z₀ z₁
  isUnit_constantCoeff_g := by
    rw [constantCoeff_twoTermQuasiG]
    exact isUnit_one
  constantCoeff_f := constantCoeff_twoTermQuasiF w₀ w₁ z₀ z₁
  isUnit_coeff_one_f := by
    rw [coeff_one_twoTermQuasiF]
    exact hz₀

/-- Unfolding formula for `Combinatorics.twoTermQuasiRiordanArray`. -/
theorem twoTermQuasiRiordanArray_def (w₀ w₁ z₀ z₁ : R) (hz₀ : IsUnit z₀) :
    (twoTermQuasiRiordanArray w₀ w₁ z₀ z₁ hz₀).g = twoTermQuasiG w₀ w₁ z₀ z₁ ∧
      (twoTermQuasiRiordanArray w₀ w₁ z₀ z₁ hz₀).f = twoTermQuasiF w₀ w₁ z₀ z₁ := by
  exact ⟨rfl, rfl⟩

/-- First generating series of `Combinatorics.twoTermQuasiRiordanArray`. -/
@[simp, grind =]
theorem twoTermQuasiRiordanArray_g (w₀ w₁ z₀ z₁ : R) (hz₀ : IsUnit z₀) :
    (twoTermQuasiRiordanArray w₀ w₁ z₀ z₁ hz₀).g = twoTermQuasiG w₀ w₁ z₀ z₁ := by
  rfl

/-- Second generating series of `Combinatorics.twoTermQuasiRiordanArray`. -/
@[simp, grind =]
theorem twoTermQuasiRiordanArray_f (w₀ w₁ z₀ z₁ : R) (hz₀ : IsUnit z₀) :
    (twoTermQuasiRiordanArray w₀ w₁ z₀ z₁ hz₀).f = twoTermQuasiF w₀ w₁ z₀ z₁ := by
  rfl

/-- Every `twoTermQuasiRiordanArray` is normalized. -/
theorem isNormalized_twoTermQuasiRiordanArray (w₀ w₁ z₀ z₁ : R) (hz₀ : IsUnit z₀) :
    (twoTermQuasiRiordanArray w₀ w₁ z₀ z₁ hz₀).IsNormalized := by
  rw [QuasiRiordanArray.isNormalized_iff, twoTermQuasiRiordanArray_g]
  exact constantCoeff_twoTermQuasiG w₀ w₁ z₀ z₁

/-- Concrete Fibonacci witness over `ℤ` (`w₀ = 1, w₁ = 1, z₀ = 1, z₁ = 0`): the `(2, 0)`-entry
of `[1 / (1 - X - X²), X / (1 - X - X²)]` recovered by its production matrix at `(1, 0)` equals
`2`. -/
theorem twoTermQuasiG_fibonacci_coeff_two :
    PowerSeries.coeff 2 (twoTermQuasiG (1 : ℤ) 1 1 0) = 2 := by
  have hrow := congrArg (fun M : Matrix ℕ ℕ ℤ ↦ M 1 0)
    (quasiRiordanMatrix_twoTermQuasi_ltMul_productionMatrix (1 : ℤ) 1 1 0)
  rw [shiftRowMatrix_apply, quasiRiordanMatrix_apply_zero] at hrow
  rw [← hrow, Matrix.ltMul_apply, Finset.sum_range_succ, Finset.sum_range_one]
  simp

end TwoTermRational

end ProductionMatrix

end Combinatorics
