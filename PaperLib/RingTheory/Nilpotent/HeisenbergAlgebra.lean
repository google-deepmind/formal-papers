/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.Nilpotent.UpperTriangular
public import TauCeti.LinearAlgebra.Matrix.Antitranspose
public import TauCeti.Algebra.Lie.Heisenberg.Basic

/-!
# Strictly Upper-Triangular Subalgebras and the Associative Heisenberg Matrix Algebra

This module constructs the non-unital subring and subalgebra of strictly upper-triangular
`n × n` matrices and develops the structure theory of the associative `n × n` Heisenberg matrix
algebra: strictly upper-triangular matrices supported in the first row and last column. All results
are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Matrix.strictlyUpperSubring`, `Matrix.strictlyUpperSubalgebra`,
  `Matrix.strictlyUpperMatrixAlgebra`, `Matrix.strictlyUpperUnit`, `Matrix.strictlyUpperPairs`:
  strictly upper-triangular matrix subrings and subalgebras, elementary matrix units, and upper
  index pairs.
* `Matrix.IsHeisenbergMatrix`, `Matrix.heisenbergSubring`, `Matrix.heisenbergSubalgebra`,
  `Matrix.heisenbergToStrictlyUpper`: the associative `n × n` Heisenberg matrix predicate,
  non-unital subring, non-unital subalgebra, and canonical embedding.
* `Matrix.heisenbergInteriorFinset`, `Matrix.heisenbergElem`, `Matrix.heisenbergRowUnit`,
  `Matrix.heisenbergColUnit`, `Matrix.heisenbergCornerUnit`: interior index set, coordinate
  parametrization, and first-row, last-column, and corner basis units.
* `Matrix.heisenbergCornerHom`, `Matrix.centerHeisenbergLinearEquiv`,
  `Matrix.heisenbergAntiTranspose`, `Matrix.heisenbergSubalgebraThreeEquivTauCeti`: the corner
  embedding into the center, center linear isomorphism, antitranspose involution, and canonical
  linear isomorphism at `n = 3` with `TauCeti.heisenberg`.

## Main results

* `Matrix.eq_sum_strictlyUpperUnit`, `Matrix.strictlyUpper_corner_mul_eq_zero`,
  `Matrix.mem_center_strictlyUpperSubring_iff`: matrix-unit decomposition and the corner center
  characterization of `Matrix.strictlyUpperSubring`.
* `Matrix.IsHeisenbergMatrix.mul_apply_eq_zero_of_not_corner`,
  `Matrix.IsHeisenbergMatrix.mul_mul_eq_zero`, `Matrix.IsHeisenbergMatrix.antitranspose`:
  closure, two-step nilpotency (`X * Y * Z = 0`), and antitranspose symmetry.
* `Matrix.heisenbergSubalgebra_mul_apply_corner`, `Matrix.heisenbergSubalgebra_mul_eq_smul_corner`,
  `Matrix.heisenbergRowUnit_mul_eq_smul_corner`, `Matrix.mul_heisenbergColUnit_eq_smul_corner`:
  bilinear corner multiplication formula and basis-unit multiplication laws.
* `Matrix.mem_center_heisenbergSubalgebra_iff`, `Matrix.coe_center_heisenbergSubalgebra_eq_range`,
  `Matrix.mul_mem_center_heisenbergSubalgebra`, `Matrix.coe_heisenbergSubalgebraThreeEquivTauCeti`:
  center characterization, centrality of products, and preservation of underlying matrices under the
  `n = 3` isomorphism.

## References

* T. Y. Lam, *A First Course in Noncommutative Rings*, 2nd ed., Graduate Texts in Mathematics,
  Vol. 131, Springer-Verlag, New York, 2001, `doi:10.1007/978-1-4419-8616-0`.
* N. Bourbaki, *Algebra I. Chapters 1–3*, Springer-Verlag, Berlin, 1998, ISBN `3-540-64243-9`.
* S. Lang, *Algebra*, 3rd ed., Graduate Texts in Mathematics, Vol. 211, Springer-Verlag,
  New York, 2002, `doi:10.1007/978-1-4613-0041-0`, ISBN `978-0-387-95385-4`.
* Jordan Bounds, Ellis Edinkrah, *Commuting maps on the Heisenberg algebra*, arXiv:2511.16638
  (2025) (source licensed under CC BY 4.0).

## Tags

strictly upper triangular matrix, Heisenberg algebra, nilpotent algebra, center, antitranspose
-/

public section

namespace Matrix

/-! ### Strictly upper-triangular matrix subring and subalgebra -/

/-- The non-unital subring of strictly upper-triangular `n × n` matrices over a non-unital
ring `R`. -/
def strictlyUpperSubring (n : ℕ) (R : Type*) [NonUnitalRing R] :
    NonUnitalSubring (Matrix (Fin n) (Fin n) R) where
  carrier := {X | X.IsStrictlyUpperTriangular}
  zero_mem' := StrictBlockTriangular.zero
  add_mem' hX hY := hX.add hY
  neg_mem' hX := hX.neg
  mul_mem' hX hY := hX.mul hY

/-- Membership in `Matrix.strictlyUpperSubring n R` is equivalent to `IsStrictlyUpperTriangular`. -/
@[simp, grind =]
theorem mem_strictlyUpperSubring_iff {n : ℕ} {R : Type*} [NonUnitalRing R]
    {X : Matrix (Fin n) (Fin n) R} :
    X ∈ strictlyUpperSubring n R ↔ X.IsStrictlyUpperTriangular :=
  Iff.rfl

/-- The non-unital `R`-subalgebra of strictly upper-triangular `n × n` matrices over an
`R`-algebra `A`. -/
def strictlyUpperSubalgebra (n : ℕ) (R A : Type*) [CommSemiring R] [NonUnitalSemiring A]
    [Module R A] : NonUnitalSubalgebra R (Matrix (Fin n) (Fin n) A) where
  carrier := {X | X.IsStrictlyUpperTriangular}
  zero_mem' := StrictBlockTriangular.zero
  add_mem' hX hY := hX.add hY
  mul_mem' hX hY := hX.mul hY
  smul_mem' := fun c {_} hX ↦ hX.smul c

/-- Membership in `Matrix.strictlyUpperSubalgebra n R A` is equivalent to
`IsStrictlyUpperTriangular`. -/
@[simp, grind =]
theorem mem_strictlyUpperSubalgebra_iff {n : ℕ} {R A : Type*} [CommSemiring R]
    [NonUnitalSemiring A] [Module R A] {X : Matrix (Fin n) (Fin n) A} :
    X ∈ strictlyUpperSubalgebra n R A ↔ X.IsStrictlyUpperTriangular :=
  Iff.rfl

/-- The non-unital `R`-algebra of strictly upper-triangular `n × n` matrices over a commutative
ring `R`. -/
@[expose]
def strictlyUpperMatrixAlgebra (n : ℕ) (R : Type*) [CommRing R] :
    NonUnitalSubalgebra R (Matrix (Fin n) (Fin n) R) :=
  strictlyUpperSubalgebra n R R

/-- The strictly upper-triangular elementary matrix `E_{i, j}(a)` for `i < j`. -/
def strictlyUpperUnit {n : ℕ} {R : Type*} [NonUnitalRing R] {i j : Fin n} (hij : i < j)
    (a : R) : strictlyUpperSubring n R :=
  ⟨single i j a, strictBlockTriangular_single hij a⟩

/-- The underlying matrix of `Matrix.strictlyUpperUnit hij a` is `Matrix.single i j a`. -/
@[simp, grind =]
theorem coe_strictlyUpperUnit {n : ℕ} {R : Type*} [NonUnitalRing R] {i j : Fin n} (hij : i < j)
    (a : R) : (strictlyUpperUnit hij a : Matrix (Fin n) (Fin n) R) = single i j a := by
  unfold strictlyUpperUnit
  rfl

/-- The `(i, j)`-entry of `Matrix.strictlyUpperUnit hij a` is `a`. -/
@[simp]
theorem strictlyUpperUnit_apply_same {n : ℕ} {R : Type*} [NonUnitalRing R] {i j : Fin n}
    (hij : i < j) (a : R) : (strictlyUpperUnit hij a : Matrix (Fin n) (Fin n) R) i j = a := by
  simp

/-- The elementary strictly upper-triangular unit with scalar `0` is `0`. -/
@[simp]
theorem strictlyUpperUnit_zero {n : ℕ} {R : Type*} [NonUnitalRing R] {i j : Fin n}
    (hij : i < j) : strictlyUpperUnit hij (0 : R) = 0 :=
  Subtype.ext (single_zero i j)

/-- Elementary strictly upper-triangular units are additive in the scalar entry. -/
theorem strictlyUpperUnit_add {n : ℕ} {R : Type*} [NonUnitalRing R] {i j : Fin n} (hij : i < j)
    (a b : R) :
    strictlyUpperUnit hij (a + b) = strictlyUpperUnit hij a + strictlyUpperUnit hij b :=
  Subtype.ext (single_add i j a b)

/-- Multiplying matching strictly upper-triangular units `E_{i, j}(a) * E_{j, k}(b)` yields
`E_{i, k}(a * b)`. -/
theorem strictlyUpperUnit_mul_same {n : ℕ} {R : Type*} [NonUnitalRing R] {i j k : Fin n}
    (hij : i < j) (hjk : j < k) (a b : R) :
    strictlyUpperUnit hij a * strictlyUpperUnit hjk b =
      strictlyUpperUnit (hij.trans hjk) (a * b) :=
  Subtype.ext (single_mul_single_same a i j k b)

/-- Multiplying non-matching strictly upper-triangular units `E_{i, j}(a) * E_{k, l}(b)` with
`j ≠ k` yields `0`. -/
theorem strictlyUpperUnit_mul_of_ne {n : ℕ} {R : Type*} [NonUnitalRing R] {i j k l : Fin n}
    (hij : i < j) (hkl : k < l) (hjk : j ≠ k) (a b : R) :
    strictlyUpperUnit hij a * strictlyUpperUnit hkl b = 0 :=
  Subtype.ext (single_mul_single_of_ne a i j k hjk b)

/-- The finite set of strictly upper-triangular index pairs `(i, j)` in `Fin n × Fin n`. -/
def strictlyUpperPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p ↦ p.1 < p.2

/-- A pair `p : Fin n × Fin n` belongs to `Matrix.strictlyUpperPairs n` iff `p.1 < p.2`. -/
@[simp, grind =]
theorem mem_strictlyUpperPairs_iff {n : ℕ} {p : Fin n × Fin n} :
    p ∈ strictlyUpperPairs n ↔ p.1 < p.2 := by
  simp [strictlyUpperPairs]

/-- Every strictly upper-triangular matrix decomposes as the sum of its strictly upper-triangular
matrix units. -/
theorem eq_sum_strictlyUpperUnit {n : ℕ} {R : Type*} [NonUnitalRing R]
    (X : strictlyUpperSubring n R) :
    X = ∑ p ∈ (strictlyUpperPairs n).attach,
      strictlyUpperUnit (mem_strictlyUpperPairs_iff.mp p.property)
        ((X : Matrix (Fin n) (Fin n) R) p.val.1 p.val.2) := by
  classical
  apply Subtype.ext
  rw [AddSubmonoidClass.coe_finsetSum]
  ext i j
  rw [Matrix.sum_apply]
  by_cases hij : i < j
  · have hmem : (i, j) ∈ strictlyUpperPairs n := mem_strictlyUpperPairs_iff.mpr hij
    rw [Finset.sum_eq_single ⟨(i, j), hmem⟩]
    · simp
    · intro p _ hp
      have hpne : p.val ≠ (i, j) := fun h ↦ hp (Subtype.ext h)
      simp only [coe_strictlyUpperUnit, single_apply]
      split_ifs with h
      · exact absurd (Prod.ext h.1 h.2) hpne
      · rfl
    · exact fun hnot ↦ absurd (Finset.mem_attach _ _) hnot
  · rw [X.property (le_of_not_gt hij), Finset.sum_eq_zero]
    intro p _
    simp only [coe_strictlyUpperUnit, single_apply]
    split_ifs with h
    · exact absurd (h.1 ▸ h.2 ▸ (mem_strictlyUpperPairs_iff.mp p.property)) hij
    · rfl

/-- Any multiple of the top-right corner matrix unit `E_{0, n-1}` annihilates `strictlyUpperSubring`
on both sides. -/
theorem strictlyUpper_corner_mul_eq_zero {n : ℕ} {R : Type*} [NonUnitalRing R] (hn : 2 ≤ n)
    (c : R) (Y : strictlyUpperSubring n R) :
    strictlyUpperUnit (show (⟨0, by omega⟩ : Fin n) < ⟨n - 1, by omega⟩ by simp; omega) c * Y = 0 ∧
      Y * strictlyUpperUnit (show (⟨0, by omega⟩ : Fin n) < ⟨n - 1, by omega⟩ by simp; omega) c =
        0 := by
  have hlt : (⟨0, by omega⟩ : Fin n) < ⟨n - 1, by omega⟩ := by simp; omega
  constructor
  · ext i j
    change ((strictlyUpperUnit hlt c : Matrix (Fin n) (Fin n) R) * Y.val) i j = 0
    by_cases hi : i = ⟨0, by omega⟩
    · subst hi
      rw [coe_strictlyUpperUnit, single_mul_apply_same,
        Y.property (show j ≤ ⟨n - 1, by omega⟩ from Nat.le_sub_one_of_lt j.isLt), mul_zero]
    · rw [coe_strictlyUpperUnit, single_mul_apply_of_ne c _ _ _ _ hi]
  · ext i j
    change (Y.val * (strictlyUpperUnit hlt c : Matrix (Fin n) (Fin n) R)) i j = 0
    by_cases hj : j = ⟨n - 1, by omega⟩
    · subst hj
      rw [coe_strictlyUpperUnit, mul_single_apply_same,
        Y.property (show (⟨0, by omega⟩ : Fin n) ≤ i from Nat.zero_le i.val), zero_mul]
    · rw [coe_strictlyUpperUnit, mul_single_apply_of_ne c _ _ _ _ hj]

/-- Over a unital ring `R`, the center of `strictlyUpperSubring n R` consists precisely of the
matrices supported at the top-right corner `(0, n - 1)`. -/
theorem mem_center_strictlyUpperSubring_iff {n : ℕ} {R : Type*} [Ring R]
    {X : strictlyUpperSubring n R} :
    X ∈ NonUnitalSubring.center (strictlyUpperSubring n R) ↔
      ∀ i j : Fin n, (i.val, j.val) ≠ (0, n - 1) →
        (X : Matrix (Fin n) (Fin n) R) i j = 0 := by
  rw [NonUnitalSubring.mem_center_iff]
  constructor
  · intro hcent i j hij
    by_cases hlt : i < j
    · have h0n : 2 ≤ n := by
        have := i.isLt; have := j.isLt; simp only [Fin.lt_def] at hlt; omega
      by_cases hi0 : i.val = 0
      · have hjne : j.val ≠ n - 1 := fun h ↦ hij (Prod.ext hi0 h)
        have hjlast : j.val < n - 1 := by have := j.isLt; omega
        let last : Fin n := ⟨n - 1, by omega⟩
        let u := strictlyUpperUnit (show j < last by simp [Fin.lt_def, last]; omega) (1 : R)
        have hcomm := congrArg (fun M : strictlyUpperSubring n R ↦
          (M : Matrix (Fin n) (Fin n) R) i last) (hcent u)
        change (u.val * X.val) i last = (X.val * u.val) i last at hcomm
        rw [coe_strictlyUpperUnit, single_mul_apply_of_ne (1 : R) _ _ _ _ (ne_of_lt hlt),
          mul_single_apply_same, mul_one] at hcomm
        exact hcomm.symm
      · let zeroIdx : Fin n := ⟨0, by omega⟩
        let u := strictlyUpperUnit (show zeroIdx < i by simp [Fin.lt_def, zeroIdx]; omega) (1 : R)
        have hcomm := congrArg (fun M : strictlyUpperSubring n R ↦
          (M : Matrix (Fin n) (Fin n) R) zeroIdx j) (hcent u)
        change (u.val * X.val) zeroIdx j = (X.val * u.val) zeroIdx j at hcomm
        rw [coe_strictlyUpperUnit, single_mul_apply_same, one_mul,
          mul_single_apply_of_ne (1 : R) _ _ _ _ (ne_of_gt hlt)] at hcomm
        exact hcomm
    · exact X.property (le_of_not_gt hlt)
  · intro hsupp Y
    by_cases hn : 2 ≤ n
    · have hXeq : X = strictlyUpperUnit (show (⟨0, by omega⟩ : Fin n) < ⟨n - 1, by omega⟩ by
          simp; omega) ((X : Matrix (Fin n) (Fin n) R) ⟨0, by omega⟩ ⟨n - 1, by omega⟩) := by
        ext i j
        simp only [coe_strictlyUpperUnit, single_apply]
        split_ifs with h
        · obtain ⟨hi, hj⟩ := h; rw [← hi, ← hj]
        · apply hsupp
          intro hp
          exact h ⟨Fin.ext (congrArg Prod.fst hp).symm, Fin.ext (congrArg Prod.snd hp).symm⟩
      rw [hXeq]
      obtain ⟨h1, h2⟩ := strictlyUpper_corner_mul_eq_zero hn
        ((X : Matrix (Fin n) (Fin n) R) ⟨0, by omega⟩ ⟨n - 1, by omega⟩) Y
      rw [h1, h2]
    · have hX0 : X = 0 := by
        ext i j
        have := i.isLt; have := j.isLt
        by_cases h0 : (i.val, j.val) = (0, n - 1)
        · have hle : j ≤ i := by
            have := congrArg Prod.fst h0; have := congrArg Prod.snd h0
            simp only [Fin.le_def]; omega
          simp [X.property hle]
        · simp [hsupp i j h0]
      rw [hX0, zero_mul, mul_zero]

/-! ### Associative `n × n` Heisenberg matrices -/

/-- A square matrix `X : Matrix (Fin n) (Fin n) R` is an *associative Heisenberg matrix* if it is
strictly upper triangular and every entry outside the first row and last column vanishes. -/
@[expose]
def IsHeisenbergMatrix {n : ℕ} {R : Type*} [Zero R] (X : Matrix (Fin n) (Fin n) R) : Prop :=
  X.IsStrictlyUpperTriangular ∧ ∀ i j : Fin n, i.val ≠ 0 → j.val + 1 ≠ n → X i j = 0

/-- Definitional expansion of `Matrix.IsHeisenbergMatrix`. -/
theorem isHeisenbergMatrix_def {n : ℕ} {R : Type*} [Zero R] (X : Matrix (Fin n) (Fin n) R) :
    X.IsHeisenbergMatrix =
      (X.IsStrictlyUpperTriangular ∧ ∀ i j : Fin n, i.val ≠ 0 → j.val + 1 ≠ n → X i j = 0) :=
  rfl

/-- Characterization of `Matrix.IsHeisenbergMatrix`: `X` is strictly upper triangular and vanishes
outside row `0` and column `n - 1`. -/
@[simp, grind =]
theorem isHeisenbergMatrix_iff {n : ℕ} {R : Type*} [Zero R] {X : Matrix (Fin n) (Fin n) R} :
    X.IsHeisenbergMatrix ↔
      X.IsStrictlyUpperTriangular ∧ ∀ i j : Fin n, i.val ≠ 0 → j.val + 1 ≠ n → X i j = 0 :=
  Iff.rfl

/-- Characterization of `Matrix.IsHeisenbergMatrix` for `n ≠ 0` using `Fin n` indices `0` and
`⟨n - 1, _⟩`. -/
theorem isHeisenbergMatrix_iff_of_ne_zero {n : ℕ} (hn : n ≠ 0) {R : Type*} [Zero R]
    {X : Matrix (Fin n) (Fin n) R} :
    X.IsHeisenbergMatrix ↔
      X.IsStrictlyUpperTriangular ∧
        ∀ i j : Fin n,
          i ≠ ⟨0, Nat.pos_of_ne_zero hn⟩ →
            j ≠ ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero hn) Nat.one_pos⟩ → X i j = 0 := by
  rw [isHeisenbergMatrix_iff]
  refine and_congr_right fun _ ↦ ⟨fun h i j hi hj ↦ h i j ?_ ?_, fun h i j hi hj ↦ h i j ?_ ?_⟩
  · exact fun h0 ↦ hi (Fin.ext h0)
  · intro h1; apply hj; ext; dsimp; omega
  · exact fun h0 ↦ hi (congrArg Fin.val h0)
  · intro h1; have := congrArg Fin.val h1; dsimp at this; omega

/-- Every associative Heisenberg matrix is strictly upper triangular. -/
theorem IsHeisenbergMatrix.isStrictlyUpperTriangular {n : ℕ} {R : Type*} [Zero R]
    {X : Matrix (Fin n) (Fin n) R} (hX : X.IsHeisenbergMatrix) : X.IsStrictlyUpperTriangular :=
  hX.1

/-- Entries on or below the main diagonal of an associative Heisenberg matrix vanish. -/
theorem IsHeisenbergMatrix.apply_of_le {n : ℕ} {R : Type*} [Zero R]
    {X : Matrix (Fin n) (Fin n) R} (hX : X.IsHeisenbergMatrix) {i j : Fin n} (hij : j ≤ i) :
    X i j = 0 :=
  hX.1 hij

/-- Every diagonal entry of an associative Heisenberg matrix vanishes. -/
theorem IsHeisenbergMatrix.apply_diag_eq_zero {n : ℕ} {R : Type*} [Zero R]
    {X : Matrix (Fin n) (Fin n) R} (hX : X.IsHeisenbergMatrix) (i : Fin n) : X i i = 0 :=
  hX.1 le_rfl

/-- Every entry in the first column (`j = 0`) of an associative Heisenberg matrix vanishes. -/
theorem IsHeisenbergMatrix.apply_first_col {n : ℕ} (hn : n ≠ 0) {R : Type*} [Zero R]
    {X : Matrix (Fin n) (Fin n) R} (hX : X.IsHeisenbergMatrix) (i : Fin n) :
    X i ⟨0, Nat.pos_of_ne_zero hn⟩ = 0 :=
  hX.apply_of_le (Fin.le_def.mpr (Nat.zero_le i.val))

/-- Every entry in the last row (`i = n - 1`) of an associative Heisenberg matrix vanishes. -/
theorem IsHeisenbergMatrix.apply_last_row {n : ℕ} (hn : n ≠ 0) {R : Type*} [Zero R]
    {X : Matrix (Fin n) (Fin n) R} (hX : X.IsHeisenbergMatrix) (j : Fin n) :
    X ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero hn) Nat.one_pos⟩ j = 0 := by
  apply hX.apply_of_le
  simp only [Fin.le_def]
  have := j.isLt
  omega

/-- Every interior entry (not in the first row and not in the last column) of an associative
Heisenberg matrix vanishes. -/
theorem IsHeisenbergMatrix.apply_interior_eq_zero {n : ℕ} {R : Type*} [Zero R]
    {X : Matrix (Fin n) (Fin n) R} (hX : X.IsHeisenbergMatrix) {i j : Fin n}
    (hi : i.val ≠ 0) (hj : j.val + 1 ≠ n) : X i j = 0 :=
  hX.2 i j hi hj

/-- The zero matrix is an associative Heisenberg matrix. -/
theorem isHeisenbergMatrix_zero {n : ℕ} {R : Type*} [Zero R] :
    (0 : Matrix (Fin n) (Fin n) R).IsHeisenbergMatrix :=
  ⟨StrictBlockTriangular.zero, fun _ _ _ _ ↦ rfl⟩

/-- The sum of two associative Heisenberg matrices is an associative Heisenberg matrix. -/
theorem IsHeisenbergMatrix.add {n : ℕ} {R : Type*} [AddZeroClass R]
    {X Y : Matrix (Fin n) (Fin n) R} (hX : X.IsHeisenbergMatrix) (hY : Y.IsHeisenbergMatrix) :
    (X + Y).IsHeisenbergMatrix :=
  ⟨hX.1.add hY.1, fun i j hi hj ↦ by simp [hX.2 i j hi hj, hY.2 i j hi hj]⟩

/-- The negation of an associative Heisenberg matrix is an associative Heisenberg matrix. -/
theorem IsHeisenbergMatrix.neg {n : ℕ} {R : Type*} [NegZeroClass R]
    {X : Matrix (Fin n) (Fin n) R} (hX : X.IsHeisenbergMatrix) : (-X).IsHeisenbergMatrix :=
  ⟨hX.1.neg, fun i j hi hj ↦ by simp [hX.2 i j hi hj]⟩

/-- The difference of two associative Heisenberg matrices is an associative Heisenberg matrix. -/
theorem IsHeisenbergMatrix.sub {n : ℕ} {R : Type*} [SubNegZeroMonoid R]
    {X Y : Matrix (Fin n) (Fin n) R} (hX : X.IsHeisenbergMatrix) (hY : Y.IsHeisenbergMatrix) :
    (X - Y).IsHeisenbergMatrix :=
  ⟨hX.1.sub hY.1, fun i j hi hj ↦ by simp [hX.2 i j hi hj, hY.2 i j hi hj]⟩

/-- Scalar multiplication preserves the associative Heisenberg matrix property. -/
theorem IsHeisenbergMatrix.smul {n : ℕ} {R S : Type*} [Zero R] [SMulZeroClass S R] (c : S)
    {X : Matrix (Fin n) (Fin n) R} (hX : X.IsHeisenbergMatrix) : (c • X).IsHeisenbergMatrix :=
  ⟨hX.1.smul c, fun i j hi hj ↦ by simp [hX.2 i j hi hj]⟩

/-- Every entry of the product `X * Y` of two associative Heisenberg matrices vanishes outside the
top-right corner `(0, n - 1)`. -/
theorem IsHeisenbergMatrix.mul_apply_eq_zero_of_not_corner {n : ℕ} {R : Type*}
    [NonUnitalNonAssocSemiring R] {X Y : Matrix (Fin n) (Fin n) R}
    (hX : X.IsHeisenbergMatrix) (hY : Y.IsHeisenbergMatrix) {i j : Fin n}
    (hij : i.val ≠ 0 ∨ j.val + 1 ≠ n) : (X * Y) i j = 0 := by
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hik : i < k
  · by_cases hkj : k < j
    · have hk0 : k.val ≠ 0 := by simp only [Fin.lt_def] at hik; omega
      have hkn : k.val + 1 ≠ n := by have := j.isLt; simp only [Fin.lt_def] at hkj; omega
      rcases hij with hi | hj
      · rw [hX.2 i k hi hkn, zero_mul]
      · rw [hY.2 k j hk0 hj, mul_zero]
    · rw [hY.1 (le_of_not_gt hkj), mul_zero]
  · rw [hX.1 (le_of_not_gt hik), zero_mul]

/-- The product of two associative Heisenberg matrices is an associative Heisenberg matrix. -/
theorem IsHeisenbergMatrix.mul {n : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    {X Y : Matrix (Fin n) (Fin n) R} (hX : X.IsHeisenbergMatrix) (hY : Y.IsHeisenbergMatrix) :
    (X * Y).IsHeisenbergMatrix :=
  ⟨hX.1.mul hY.1, fun _ _ hi _ ↦ hX.mul_apply_eq_zero_of_not_corner hY (Or.inl hi)⟩

/-- Any triple product `(X * Y) * Z` of associative Heisenberg matrices vanishes. -/
theorem IsHeisenbergMatrix.mul_mul_eq_zero {n : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    {X Y Z : Matrix (Fin n) (Fin n) R} (hX : X.IsHeisenbergMatrix)
    (hY : Y.IsHeisenbergMatrix) (hZ : Z.IsHeisenbergMatrix) : X * Y * Z = 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hkn : k.val + 1 = n
  · have hkj : j ≤ k := by have := j.isLt; simp only [Fin.le_def]; omega
    rw [hZ.apply_of_le hkj, mul_zero]
  · rw [hX.mul_apply_eq_zero_of_not_corner hY (Or.inr hkn), zero_mul]

/-- An elementary matrix `Matrix.single i j a` with `i < j` and `i = 0` or `j + 1 = n` is an
associative Heisenberg matrix. -/
theorem isHeisenbergMatrix_single {n : ℕ} {R : Type*} [Zero R] {i j : Fin n} (hij : i < j)
    (hrowcol : i.val = 0 ∨ j.val + 1 = n) (a : R) : (single i j a).IsHeisenbergMatrix := by
  refine ⟨strictBlockTriangular_single hij a, fun r c hr hc ↦ ?_⟩
  rw [single_apply]
  split_ifs with h
  · rcases hrowcol with hi0 | hjn
    · exact absurd (h.1.symm ▸ hi0) hr
    · exact absurd (h.2.symm ▸ hjn) hc
  · rfl

/-- Antitransposition preserves the associative Heisenberg matrix property. -/
theorem IsHeisenbergMatrix.antitranspose {n : ℕ} {R : Type*} [Zero R]
    {X : Matrix (Fin n) (Fin n) R} (hX : X.IsHeisenbergMatrix) :
    X.antitranspose.IsHeisenbergMatrix := by
  refine ⟨?_, fun i j hi hj ↦ ?_⟩
  · intro i j hij
    rw [antitranspose_apply]
    apply hX.1
    simp only [id_eq, Fin.le_def, Fin.val_rev] at hij ⊢
    have := i.isLt; have := j.isLt; omega
  · rw [antitranspose_apply]
    apply hX.2
    · simp only [Fin.val_rev]; have := j.isLt; omega
    · simp only [Fin.val_rev]; have := i.isLt; omega

/-! ### Associative Heisenberg subring and subalgebra -/

/-- The non-unital subring of associative `n × n` Heisenberg matrices over `R`. -/
def heisenbergSubring (n : ℕ) (R : Type*) [NonUnitalRing R] :
    NonUnitalSubring (Matrix (Fin n) (Fin n) R) where
  carrier := {X | X.IsHeisenbergMatrix}
  zero_mem' := isHeisenbergMatrix_zero
  add_mem' hX hY := hX.add hY
  neg_mem' hX := hX.neg
  mul_mem' hX hY := hX.mul hY

/-- Membership in `Matrix.heisenbergSubring n R` is equivalent to `IsHeisenbergMatrix`. -/
@[simp, grind =]
theorem mem_heisenbergSubring_iff {n : ℕ} {R : Type*} [NonUnitalRing R]
    {X : Matrix (Fin n) (Fin n) R} :
    X ∈ heisenbergSubring n R ↔ X.IsHeisenbergMatrix :=
  Iff.rfl

/-- The non-unital `R`-subalgebra of associative `n × n` Heisenberg matrices over a commutative
semiring `R`. -/
def heisenbergSubalgebra (n : ℕ) (R : Type*) [CommSemiring R] :
    NonUnitalSubalgebra R (Matrix (Fin n) (Fin n) R) where
  carrier := {X | X.IsHeisenbergMatrix}
  zero_mem' := isHeisenbergMatrix_zero
  add_mem' hX hY := hX.add hY
  mul_mem' hX hY := hX.mul hY
  smul_mem' := fun c {_} hX ↦ hX.smul c

/-- Membership in `Matrix.heisenbergSubalgebra n R` is equivalent to `IsHeisenbergMatrix`. -/
@[simp, grind =]
theorem mem_heisenbergSubalgebra_iff {n : ℕ} {R : Type*} [CommSemiring R]
    {X : Matrix (Fin n) (Fin n) R} :
    X ∈ heisenbergSubalgebra n R ↔ X.IsHeisenbergMatrix :=
  Iff.rfl

/-- The canonical embedding of the associative Heisenberg algebra into the strictly
upper-triangular matrix algebra. -/
def heisenbergToStrictlyUpper (n : ℕ) (R : Type*) [CommRing R] :
    heisenbergSubalgebra n R →ₙₐ[R] strictlyUpperMatrixAlgebra n R where
  toFun X := ⟨X.val, X.property.isStrictlyUpperTriangular⟩
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl

/-- `Matrix.heisenbergToStrictlyUpper n R` preserves the underlying `n × n` matrix. -/
@[simp, grind =]
theorem coe_heisenbergToStrictlyUpper {n : ℕ} {R : Type*} [CommRing R]
    (X : heisenbergSubalgebra n R) :
    ((heisenbergToStrictlyUpper n R X : strictlyUpperMatrixAlgebra n R) :
      Matrix (Fin n) (Fin n) R) = (X : Matrix (Fin n) (Fin n) R) := by
  unfold heisenbergToStrictlyUpper
  rfl

/-- The canonical embedding `Matrix.heisenbergToStrictlyUpper n R` is injective. -/
theorem heisenbergToStrictlyUpper_injective (n : ℕ) (R : Type*) [CommRing R] :
    Function.Injective (heisenbergToStrictlyUpper n R) := by
  intro X Y h
  apply Subtype.ext
  have h' := congrArg
    (fun M : strictlyUpperMatrixAlgebra n R ↦ (M : Matrix (Fin n) (Fin n) R)) h
  simpa only [coe_heisenbergToStrictlyUpper] using h'

/-- Every diagonal entry of an element of `Matrix.heisenbergSubalgebra n R` vanishes. -/
theorem heisenbergSubalgebra_apply_diag {n : ℕ} {R : Type*} [CommSemiring R]
    (X : heisenbergSubalgebra n R) (i : Fin n) : (X : Matrix (Fin n) (Fin n) R) i i = 0 :=
  X.property.apply_diag_eq_zero i

/-- The `(0, 0)`-entry of an element of `Matrix.heisenbergSubalgebra n R` vanishes when `n ≠ 0`. -/
theorem heisenbergSubalgebra_apply_zero_zero {n : ℕ} [NeZero n] {R : Type*} [CommSemiring R]
    (X : heisenbergSubalgebra n R) : (X : Matrix (Fin n) (Fin n) R) 0 0 = 0 :=
  heisenbergSubalgebra_apply_diag X 0

/-- Every first-column entry of an element of `Matrix.heisenbergSubalgebra n R` vanishes when
`n ≠ 0`. -/
theorem heisenbergSubalgebra_apply_col_zero {n : ℕ} [NeZero n] {R : Type*} [CommSemiring R]
    (X : heisenbergSubalgebra n R) (i : Fin n) : (X : Matrix (Fin n) (Fin n) R) i 0 = 0 :=
  X.property.apply_of_le (Fin.zero_le i)

/-- Every left-associated triple product `X * Y * Z` in `Matrix.heisenbergSubalgebra n R` is
`0`. -/
theorem heisenbergSubalgebra_mul_mul_eq_zero {n : ℕ} {R : Type*} [CommSemiring R]
    (X Y Z : heisenbergSubalgebra n R) : X * Y * Z = 0 :=
  Subtype.ext (X.property.mul_mul_eq_zero Y.property Z.property)

/-- Every right-associated triple product `X * (Y * Z)` in `Matrix.heisenbergSubalgebra n R` is
`0`. -/
theorem heisenbergSubalgebra_mul_mul_right_eq_zero {n : ℕ} {R : Type*} [CommSemiring R]
    (X Y Z : heisenbergSubalgebra n R) : X * (Y * Z) = 0 := by
  rw [← mul_assoc]
  exact heisenbergSubalgebra_mul_mul_eq_zero X Y Z

/-! ### Interior indices, coordinates, and bilinear corner multiplication -/

/-- The finite set of interior indices `0 < k < n - 1` in `Fin n`. -/
def heisenbergInteriorFinset (n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun k ↦ 0 < k.val ∧ k.val + 1 < n

/-- An index `k : Fin n` belongs to `Matrix.heisenbergInteriorFinset n` iff `0 < k.val` and
`k.val + 1 < n`. -/
@[simp, grind =]
theorem mem_heisenbergInteriorFinset_iff {n : ℕ} {k : Fin n} :
    k ∈ heisenbergInteriorFinset n ↔ 0 < k.val ∧ k.val + 1 < n := by
  simp [heisenbergInteriorFinset]

/-- For `n ≠ 0`, `Matrix.heisenbergInteriorFinset n` equals the open interval `Finset.Ioo` between
`0` and `n - 1`. -/
theorem heisenbergInteriorFinset_eq_Ioo {n : ℕ} (hn : n ≠ 0) :
    heisenbergInteriorFinset n =
      Finset.Ioo ⟨0, Nat.pos_of_ne_zero hn⟩
        ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero hn) Nat.one_pos⟩ := by
  ext k
  simp only [mem_heisenbergInteriorFinset_iff, Finset.mem_Ioo, Fin.lt_def]
  omega

/-- Index reversal `Fin.rev` preserves membership in `Matrix.heisenbergInteriorFinset n`. -/
theorem rev_mem_heisenbergInteriorFinset_iff {n : ℕ} {k : Fin n} :
    k.rev ∈ heisenbergInteriorFinset n ↔ k ∈ heisenbergInteriorFinset n := by
  simp only [mem_heisenbergInteriorFinset_iff, Fin.val_rev]
  have := k.isLt
  omega

private lemma heisenbergInteriorFinset_two_le {n : ℕ} {k : Fin n}
    (hk : k ∈ heisenbergInteriorFinset n) : 2 ≤ n := by
  rw [mem_heisenbergInteriorFinset_iff] at hk
  omega

private lemma heisenbergInteriorFinset_ne_zero {n : ℕ} {k : Fin n}
    (hk : k ∈ heisenbergInteriorFinset n) (hn : 0 < n) : k ≠ ⟨0, hn⟩ := by
  rw [mem_heisenbergInteriorFinset_iff] at hk
  intro h
  have := congrArg Fin.val h
  simp only at this
  omega

private lemma heisenbergInteriorFinset_ne_last {n : ℕ} {k : Fin n}
    (hk : k ∈ heisenbergInteriorFinset n) (hn : n - 1 < n) : k ≠ ⟨n - 1, hn⟩ := by
  rw [mem_heisenbergInteriorFinset_iff] at hk
  intro h
  have := congrArg Fin.val h
  simp only at this
  omega

/-- The top-right corner entry of a product `X * Y` in `heisenbergSubalgebra n R` is the bilinear
pairing of the first row of `X` and the last column of `Y` over `heisenbergInteriorFinset n`. -/
theorem heisenbergSubalgebra_mul_apply_corner {n : ℕ} [NeZero n] {R : Type*} [CommSemiring R]
    (X Y : heisenbergSubalgebra n R) :
    ((X * Y : heisenbergSubalgebra n R) : Matrix (Fin n) (Fin n) R) 0
        ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ =
      ∑ k ∈ heisenbergInteriorFinset n,
        (X : Matrix (Fin n) (Fin n) R) 0 k *
          (Y : Matrix (Fin n) (Fin n) R) k ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ := by
  rw [NonUnitalSubalgebra.coe_mul, Matrix.mul_apply]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro k _ hk
  rw [mem_heisenbergInteriorFinset_iff] at hk
  by_cases hk0 : 0 < k.val
  · have hklast : k = ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ := by
      ext; dsimp; have := k.isLt; omega
    rw [hklast, heisenbergSubalgebra_apply_diag Y, mul_zero]
  · have hkz : k = 0 := by ext; dsimp; omega
    rw [hkz, heisenbergSubalgebra_apply_zero_zero X, zero_mul]

/-- Construct an associative `n × n` Heisenberg matrix (`2 ≤ n`) from first-row entries `a`,
last-column entries `b`, and top-right corner entry `c`. -/
def heisenbergElem {n : ℕ} {R : Type*} [CommSemiring R] (hn : 2 ≤ n)
    (a b : Fin n → R) (c : R) : heisenbergSubalgebra n R where
  val := Matrix.of fun i j ↦
    if i.val = 0 ∧ j.val + 1 = n then c
    else if i.val = 0 ∧ 0 < j.val then a j
    else if j.val + 1 = n ∧ i.val + 1 < n then b i
    else 0
  property := by
    refine ⟨?_, fun i j hi hj ↦ ?_⟩
    · intro i j hij
      simp only [id_eq, of_apply, Fin.le_def] at hij ⊢
      split_ifs with h1 h2 h3
      · obtain ⟨_, _⟩ := h1; omega
      · obtain ⟨_, _⟩ := h2; omega
      · obtain ⟨_, _⟩ := h3; omega
      · rfl
    · simp only [of_apply]
      split_ifs with h1 h2 h3
      · exact absurd h1.1 hi
      · exact absurd h2.1 hi
      · exact absurd h3.1 hj
      · rfl

/-- Underlying matrix formula for `Matrix.heisenbergElem hn a b c`. -/
theorem coe_heisenbergElem {n : ℕ} {R : Type*} [CommSemiring R] (hn : 2 ≤ n)
    (a b : Fin n → R) (c : R) :
    ((heisenbergElem hn a b c : heisenbergSubalgebra n R) : Matrix (Fin n) (Fin n) R) =
      Matrix.of fun i j ↦
        if i.val = 0 ∧ j.val + 1 = n then c
        else if i.val = 0 ∧ 0 < j.val then a j
        else if j.val + 1 = n ∧ i.val + 1 < n then b i
        else 0 := by
  unfold heisenbergElem
  rfl

/-- The first-row basis unit `E_{0, k}` in `heisenbergSubalgebra n R` for an interior index `k`. -/
def heisenbergRowUnit {n : ℕ} {R : Type*} [CommSemiring R] {k : Fin n}
    (hk : k ∈ heisenbergInteriorFinset n) : heisenbergSubalgebra n R :=
  ⟨single ⟨0, Nat.lt_trans (mem_heisenbergInteriorFinset_iff.mp hk).1 k.isLt⟩ k 1,
    isHeisenbergMatrix_single (by
      simp only [Fin.lt_def]
      exact (mem_heisenbergInteriorFinset_iff.mp hk).1) (Or.inl rfl) 1⟩

/-- The last-column basis unit `E_{k, n-1}` in `heisenbergSubalgebra n R` for an interior index
`k`. -/
def heisenbergColUnit {n : ℕ} {R : Type*} [CommSemiring R] {k : Fin n}
    (hk : k ∈ heisenbergInteriorFinset n) : heisenbergSubalgebra n R :=
  ⟨single k ⟨n - 1, by have := (mem_heisenbergInteriorFinset_iff.mp hk).2; omega⟩ 1,
    isHeisenbergMatrix_single (by
      simp only [Fin.lt_def]
      have := (mem_heisenbergInteriorFinset_iff.mp hk).2
      omega) (Or.inr (by simp only; have := (mem_heisenbergInteriorFinset_iff.mp hk).2; omega)) 1⟩

/-- The top-right corner basis unit `E_{0, n-1}` in `heisenbergSubalgebra n R` for `2 ≤ n`. -/
def heisenbergCornerUnit {n : ℕ} {R : Type*} [CommSemiring R] (hn : 2 ≤ n) :
    heisenbergSubalgebra n R :=
  ⟨single ⟨0, by omega⟩ ⟨n - 1, by omega⟩ 1,
    isHeisenbergMatrix_single (by simp only [Fin.lt_def]; omega) (Or.inl rfl) 1⟩

/-- The underlying matrix of `Matrix.heisenbergRowUnit hk` is `Matrix.single ⟨0, _⟩ k 1`. -/
@[simp, grind =]
theorem coe_heisenbergRowUnit {n : ℕ} {R : Type*} [CommSemiring R] {k : Fin n}
    (hk : k ∈ heisenbergInteriorFinset n) :
    ((heisenbergRowUnit hk : heisenbergSubalgebra n R) : Matrix (Fin n) (Fin n) R) =
      single ⟨0, Nat.lt_trans (mem_heisenbergInteriorFinset_iff.mp hk).1 k.isLt⟩ k 1 := by
  unfold heisenbergRowUnit
  rfl

/-- The underlying matrix of `Matrix.heisenbergColUnit hk` is `Matrix.single k ⟨n - 1, _⟩ 1`. -/
@[simp, grind =]
theorem coe_heisenbergColUnit {n : ℕ} {R : Type*} [CommSemiring R] {k : Fin n}
    (hk : k ∈ heisenbergInteriorFinset n) :
    ((heisenbergColUnit hk : heisenbergSubalgebra n R) : Matrix (Fin n) (Fin n) R) =
      single k ⟨n - 1, by have := (mem_heisenbergInteriorFinset_iff.mp hk).2; omega⟩ 1 := by
  unfold heisenbergColUnit
  rfl

/-- The underlying matrix of `Matrix.heisenbergCornerUnit hn` is
`Matrix.single ⟨0, _⟩ ⟨n - 1, _⟩ 1`. -/
@[simp, grind =]
theorem coe_heisenbergCornerUnit {n : ℕ} {R : Type*} [CommSemiring R] (hn : 2 ≤ n) :
    ((heisenbergCornerUnit hn : heisenbergSubalgebra n R) : Matrix (Fin n) (Fin n) R) =
      single ⟨0, by omega⟩ ⟨n - 1, by omega⟩ 1 := by
  unfold heisenbergCornerUnit
  rfl

/-- The top-right corner entry of `c • Matrix.heisenbergCornerUnit hn` equals `c`. -/
@[simp]
theorem smul_heisenbergCornerUnit_apply_corner {n : ℕ} {R : Type*} [CommSemiring R]
    (hn : 2 ≤ n) (c : R) :
    ((c • heisenbergCornerUnit hn : heisenbergSubalgebra n R) : Matrix (Fin n) (Fin n) R)
      ⟨0, by omega⟩ ⟨n - 1, by omega⟩ = c := by
  simp [coe_heisenbergCornerUnit]

/-- Scalar multiples of `Matrix.heisenbergCornerUnit hn` are injective in the scalar. -/
theorem smul_heisenbergCornerUnit_injective {n : ℕ} {R : Type*} [CommSemiring R] (hn : 2 ≤ n) :
    Function.Injective fun c : R ↦ c • heisenbergCornerUnit (R := R) hn := by
  intro c₁ c₂ h
  have h' := congrArg (fun X : heisenbergSubalgebra n R ↦
    (X : Matrix (Fin n) (Fin n) R) ⟨0, by omega⟩ ⟨n - 1, by omega⟩) h
  simpa using h'

/-- Every product `X * Y` in `heisenbergSubalgebra n R` (`2 ≤ n`) is a scalar multiple of the
corner generator `heisenbergCornerUnit hn`. -/
theorem heisenbergSubalgebra_mul_eq_smul_corner {n : ℕ} {R : Type*} [CommSemiring R]
    (hn : 2 ≤ n) (X Y : heisenbergSubalgebra n R) :
    X * Y =
      (∑ k ∈ heisenbergInteriorFinset n,
        (X : Matrix (Fin n) (Fin n) R) ⟨0, by omega⟩ k *
          (Y : Matrix (Fin n) (Fin n) R) k ⟨n - 1, by omega⟩) •
        heisenbergCornerUnit hn := by
  have : NeZero n := ⟨by omega⟩
  apply Subtype.ext
  ext i j
  by_cases hij : i.val = 0 ∧ j.val + 1 = n
  · have hi : i = (0 : Fin n) := Fin.ext hij.1
    have hj : j = ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ := by
      ext; simp only; omega
    rw [hi, hj, heisenbergSubalgebra_mul_apply_corner]
    have hidx0 : (0 : Fin n) = ⟨0, by omega⟩ := rfl
    have hidxn :
        (⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ : Fin n) = ⟨n - 1, by omega⟩ := rfl
    rw [hidx0, hidxn, smul_heisenbergCornerUnit_apply_corner]
  · have hij' : i.val ≠ 0 ∨ j.val + 1 ≠ n := by omega
    rw [NonUnitalSubalgebra.coe_mul, X.property.mul_apply_eq_zero_of_not_corner Y.property hij',
      SetLike.val_smul, Matrix.smul_apply, coe_heisenbergCornerUnit, single_apply, smul_eq_mul]
    split_ifs with h
    · have := congrArg Fin.val h.1; have := congrArg Fin.val h.2; simp only at *; omega
    · simp

/-- Left multiplication by `Matrix.heisenbergCornerUnit hn` annihilates
`Matrix.heisenbergSubalgebra n R`. -/
theorem heisenbergCornerUnit_mul_eq_zero {n : ℕ} {R : Type*} [CommSemiring R] (hn : 2 ≤ n)
    (Y : heisenbergSubalgebra n R) : heisenbergCornerUnit hn * Y = 0 := by
  rw [heisenbergSubalgebra_mul_eq_smul_corner hn]
  have hsum :
      ∑ k ∈ heisenbergInteriorFinset n,
        ((heisenbergCornerUnit hn : heisenbergSubalgebra n R) : Matrix (Fin n) (Fin n) R)
          ⟨0, by omega⟩ k * (Y : Matrix (Fin n) (Fin n) R) k ⟨n - 1, by omega⟩ = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      simp [coe_heisenbergCornerUnit, (heisenbergInteriorFinset_ne_last hk (by omega)).symm]
  rw [hsum, zero_smul]

/-- Right multiplication by `Matrix.heisenbergCornerUnit hn` annihilates
`Matrix.heisenbergSubalgebra n R`. -/
theorem mul_heisenbergCornerUnit_eq_zero {n : ℕ} {R : Type*} [CommSemiring R] (hn : 2 ≤ n)
    (X : heisenbergSubalgebra n R) : X * heisenbergCornerUnit hn = 0 := by
  rw [heisenbergSubalgebra_mul_eq_smul_corner hn]
  have hsum :
      ∑ k ∈ heisenbergInteriorFinset n,
        (X : Matrix (Fin n) (Fin n) R) ⟨0, by omega⟩ k *
          ((heisenbergCornerUnit hn : heisenbergSubalgebra n R) : Matrix (Fin n) (Fin n) R)
            k ⟨n - 1, by omega⟩ = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      simp [coe_heisenbergCornerUnit, (heisenbergInteriorFinset_ne_zero hk (by omega)).symm]
  rw [hsum, zero_smul]

/-- Every element of `Matrix.heisenbergSubalgebra n R` right-annihilates
`Matrix.heisenbergRowUnit hk`. -/
theorem mul_heisenbergRowUnit_eq_zero {n : ℕ} {R : Type*} [CommSemiring R] {k : Fin n}
    (hk : k ∈ heisenbergInteriorFinset n) (X : heisenbergSubalgebra n R) :
    X * heisenbergRowUnit hk = 0 := by
  have hn : 2 ≤ n := heisenbergInteriorFinset_two_le hk
  rw [heisenbergSubalgebra_mul_eq_smul_corner hn]
  have hsum :
      ∑ r ∈ heisenbergInteriorFinset n,
        (X : Matrix (Fin n) (Fin n) R) ⟨0, by omega⟩ r *
          ((heisenbergRowUnit hk : heisenbergSubalgebra n R) : Matrix (Fin n) (Fin n) R)
            r ⟨n - 1, by omega⟩ = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ by
      simp [coe_heisenbergRowUnit, heisenbergInteriorFinset_ne_last hk (by omega)]
  rw [hsum, zero_smul]

/-- Left multiplication of `Y` by `Matrix.heisenbergRowUnit hk` extracts the `(k, n - 1)`-entry of
`Y` times the corner generator. -/
theorem heisenbergRowUnit_mul_eq_smul_corner {n : ℕ} {R : Type*} [CommSemiring R] {k : Fin n}
    (hk : k ∈ heisenbergInteriorFinset n) (Y : heisenbergSubalgebra n R) :
    heisenbergRowUnit hk * Y =
      (Y : Matrix (Fin n) (Fin n) R) k
        ⟨n - 1, by have := (mem_heisenbergInteriorFinset_iff.mp hk).2; omega⟩ •
        heisenbergCornerUnit (by
          have := (mem_heisenbergInteriorFinset_iff.mp hk).1
          have := (mem_heisenbergInteriorFinset_iff.mp hk).2; omega) := by
  have hn : 2 ≤ n := heisenbergInteriorFinset_two_le hk
  rw [heisenbergSubalgebra_mul_eq_smul_corner hn]
  congr 1
  rw [Finset.sum_eq_single k]
  · simp [coe_heisenbergRowUnit]
  · intro r _ hr; simp [coe_heisenbergRowUnit, Ne.symm hr]
  · intro hnot; exact absurd hk hnot

/-- Every element of `Matrix.heisenbergSubalgebra n R` left-annihilates
`Matrix.heisenbergColUnit hk`. -/
theorem heisenbergColUnit_mul_eq_zero {n : ℕ} {R : Type*} [CommSemiring R] {k : Fin n}
    (hk : k ∈ heisenbergInteriorFinset n) (Y : heisenbergSubalgebra n R) :
    heisenbergColUnit hk * Y = 0 := by
  have hn : 2 ≤ n := heisenbergInteriorFinset_two_le hk
  rw [heisenbergSubalgebra_mul_eq_smul_corner hn]
  have hsum :
      ∑ r ∈ heisenbergInteriorFinset n,
        ((heisenbergColUnit hk : heisenbergSubalgebra n R) : Matrix (Fin n) (Fin n) R)
          ⟨0, by omega⟩ r * (Y : Matrix (Fin n) (Fin n) R) r ⟨n - 1, by omega⟩ = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ by
      simp [coe_heisenbergColUnit, heisenbergInteriorFinset_ne_zero hk (by omega)]
  rw [hsum, zero_smul]

/-- Right multiplication of `X` by `Matrix.heisenbergColUnit hk` extracts the `(0, k)`-entry of
`X` times the corner generator. -/
theorem mul_heisenbergColUnit_eq_smul_corner {n : ℕ} {R : Type*} [CommSemiring R] {k : Fin n}
    (hk : k ∈ heisenbergInteriorFinset n) (X : heisenbergSubalgebra n R) :
    X * heisenbergColUnit hk =
      (X : Matrix (Fin n) (Fin n) R)
        ⟨0, Nat.lt_trans (mem_heisenbergInteriorFinset_iff.mp hk).1 k.isLt⟩ k •
        heisenbergCornerUnit (by
          have := (mem_heisenbergInteriorFinset_iff.mp hk).1
          have := (mem_heisenbergInteriorFinset_iff.mp hk).2; omega) := by
  have hn : 2 ≤ n := heisenbergInteriorFinset_two_le hk
  rw [heisenbergSubalgebra_mul_eq_smul_corner hn]
  congr 1
  rw [Finset.sum_eq_single k]
  · simp [coe_heisenbergColUnit]
  · intro r _ hr; simp [coe_heisenbergColUnit, Ne.symm hr]
  · intro hnot; exact absurd hk hnot

/-! ### Center, antitranspose, and isomorphism at `n = 3` -/

/-- The `R`-linear embedding `c ↦ c • E_{0, n-1}` into the center of `heisenbergSubalgebra n R`. -/
def heisenbergCornerHom {n : ℕ} {R : Type*} [CommSemiring R] (hn : 2 ≤ n) :
    R →ₗ[R] heisenbergSubalgebra n R where
  toFun c := c • heisenbergCornerUnit hn
  map_add' c₁ c₂ := add_smul c₁ c₂ (heisenbergCornerUnit hn)
  map_smul' r c := by simp [smul_smul]

/-- Evaluation formula for `Matrix.heisenbergCornerHom hn`. -/
@[simp, grind =]
theorem heisenbergCornerHom_apply {n : ℕ} {R : Type*} [CommSemiring R] (hn : 2 ≤ n) (c : R) :
    heisenbergCornerHom hn c = c • heisenbergCornerUnit hn := by
  unfold heisenbergCornerHom
  rfl

/-- An element of `heisenbergSubalgebra n R` (`2 ≤ n`) lies in the center if and only if all of
its non-corner entries in the first row and last column vanish. -/
theorem mem_center_heisenbergSubalgebra_iff {n : ℕ} {R : Type*} [CommRing R] (hn : 2 ≤ n)
    {X : heisenbergSubalgebra n R} :
    X ∈ NonUnitalSubalgebra.center R (heisenbergSubalgebra n R) ↔
      ∀ k ∈ heisenbergInteriorFinset n,
        (X : Matrix (Fin n) (Fin n) R) ⟨0, by omega⟩ k = 0 ∧
          (X : Matrix (Fin n) (Fin n) R) k ⟨n - 1, by omega⟩ = 0 := by
  rw [NonUnitalSubalgebra.mem_center_iff]
  constructor
  · intro hcent k hk
    constructor
    · have hcomm :
          ((X : Matrix (Fin n) (Fin n) R) ⟨0, by omega⟩ k) •
              heisenbergCornerUnit (R := R) hn =
            (0 : R) • heisenbergCornerUnit (R := R) hn := by
        simpa [mul_heisenbergColUnit_eq_smul_corner hk X,
          heisenbergColUnit_mul_eq_zero hk X] using (hcent (heisenbergColUnit hk)).symm
      exact smul_heisenbergCornerUnit_injective hn hcomm
    · have hcomm :
          ((X : Matrix (Fin n) (Fin n) R) k ⟨n - 1, by omega⟩) •
              heisenbergCornerUnit (R := R) hn =
            (0 : R) • heisenbergCornerUnit (R := R) hn := by
        simpa [mul_heisenbergRowUnit_eq_zero hk X,
          heisenbergRowUnit_mul_eq_smul_corner hk X] using hcent (heisenbergRowUnit hk)
      exact smul_heisenbergCornerUnit_injective hn hcomm
  · intro hzero Y
    have hXY : X * Y = 0 := by
      rw [heisenbergSubalgebra_mul_eq_smul_corner hn]
      have hsum :
          ∑ k ∈ heisenbergInteriorFinset n,
            (X : Matrix (Fin n) (Fin n) R) ⟨0, by omega⟩ k *
              (Y : Matrix (Fin n) (Fin n) R) k ⟨n - 1, by omega⟩ = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by rw [(hzero k hk).1, zero_mul]
      rw [hsum, zero_smul]
    have hYX : Y * X = 0 := by
      rw [heisenbergSubalgebra_mul_eq_smul_corner hn]
      have hsum :
          ∑ k ∈ heisenbergInteriorFinset n,
            (Y : Matrix (Fin n) (Fin n) R) ⟨0, by omega⟩ k *
              (X : Matrix (Fin n) (Fin n) R) k ⟨n - 1, by omega⟩ = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by rw [(hzero k hk).2, mul_zero]
      rw [hsum, zero_smul]
    rw [hXY, hYX]

/-- As a subset of `Matrix.heisenbergSubalgebra n R`, the center equals the range of
`Matrix.heisenbergCornerHom hn`. -/
theorem coe_center_heisenbergSubalgebra_eq_range {n : ℕ} {R : Type*} [CommRing R] (hn : 2 ≤ n) :
    (NonUnitalSubalgebra.center R (heisenbergSubalgebra n R) : Set (heisenbergSubalgebra n R)) =
      Set.range (heisenbergCornerHom hn) := by
  ext X
  simp only [SetLike.mem_coe, mem_center_heisenbergSubalgebra_iff hn, Set.mem_range,
    heisenbergCornerHom_apply]
  constructor
  · intro hzero
    refine ⟨(X : Matrix (Fin n) (Fin n) R) ⟨0, by omega⟩ ⟨n - 1, by omega⟩, ?_⟩
    apply Subtype.ext
    ext i j
    simp only [SetLike.val_smul, Matrix.smul_apply, coe_heisenbergCornerUnit, single_apply,
      smul_eq_mul]
    split_ifs with hij
    · obtain ⟨hi, hj⟩ := hij; rw [← hi, ← hj, mul_one]
    · by_cases hlt : i < j
      · by_cases hi0 : i.val = 0
        · have hjlt : j.val + 1 < n := by
            have := j.isLt
            have hne : j.val + 1 ≠ n :=
              fun h ↦ hij ⟨Fin.ext hi0.symm, Fin.ext (by simp only; omega)⟩
            omega
          have hjmem : j ∈ heisenbergInteriorFinset n :=
            mem_heisenbergInteriorFinset_iff.mpr ⟨by simp only [Fin.lt_def] at hlt; omega, hjlt⟩
          have hi' : i = ⟨0, i.pos⟩ := Fin.ext hi0
          rw [hi', (hzero j hjmem).1, mul_zero]
        · by_cases hjn : j.val + 1 = n
          · have himem : i ∈ heisenbergInteriorFinset n :=
              mem_heisenbergInteriorFinset_iff.mpr
                ⟨Nat.pos_of_ne_zero hi0, by simp only [Fin.lt_def] at hlt; omega⟩
            have hj' : j = ⟨n - 1, by omega⟩ := by ext; simp only; omega
            rw [hj', (hzero i himem).2, mul_zero]
          · rw [X.property.apply_interior_eq_zero hi0 hjn, mul_zero]
      · rw [X.property.isStrictlyUpperTriangular (le_of_not_gt hlt), mul_zero]
  · rintro ⟨c, rfl⟩ k hk
    simp [coe_heisenbergCornerUnit, (heisenbergInteriorFinset_ne_zero hk (by omega)).symm,
      (heisenbergInteriorFinset_ne_last hk (by omega)).symm]

/-- The `R`-linear isomorphism between `R` and the center of `heisenbergSubalgebra n R` (`2 ≤ n`).
-/
def centerHeisenbergLinearEquiv {n : ℕ} {R : Type*} [CommRing R] (hn : 2 ≤ n) :
    R ≃ₗ[R] NonUnitalSubalgebra.center R (heisenbergSubalgebra n R) where
  toFun c := ⟨heisenbergCornerHom hn c, by
    rw [← SetLike.mem_coe, coe_center_heisenbergSubalgebra_eq_range hn]
    exact ⟨c, rfl⟩⟩
  map_add' c₁ c₂ := Subtype.ext (map_add (heisenbergCornerHom hn) c₁ c₂)
  map_smul' r c := Subtype.ext (map_smul (heisenbergCornerHom hn) r c)
  invFun Z :=
    ((Z : heisenbergSubalgebra n R) : Matrix (Fin n) (Fin n) R) ⟨0, by omega⟩ ⟨n - 1, by omega⟩
  left_inv c := smul_heisenbergCornerUnit_apply_corner hn c
  right_inv Z := by
    have hmem : (Z : heisenbergSubalgebra n R) ∈ Set.range (heisenbergCornerHom hn) := by
      rw [← coe_center_heisenbergSubalgebra_eq_range hn]; exact Z.property
    rcases hmem with ⟨c, hc⟩
    apply Subtype.ext; simp only; rw [← hc]; simp

/-- Coercion of `Matrix.centerHeisenbergLinearEquiv hn c` to `Matrix.heisenbergSubalgebra n R`
equals `Matrix.heisenbergCornerHom hn c`. -/
@[simp, grind =]
theorem coe_centerHeisenbergLinearEquiv_apply {n : ℕ} {R : Type*} [CommRing R] (hn : 2 ≤ n)
    (c : R) :
    ((centerHeisenbergLinearEquiv hn c :
      NonUnitalSubalgebra.center R (heisenbergSubalgebra n R)) : heisenbergSubalgebra n R) =
      heisenbergCornerHom hn c := by
  unfold centerHeisenbergLinearEquiv
  rfl

/-- Every product of two elements of `Matrix.heisenbergSubalgebra n R` (`2 ≤ n`) lies in the
center. -/
theorem mul_mem_center_heisenbergSubalgebra {n : ℕ} {R : Type*} [CommRing R] (hn : 2 ≤ n)
    (X Y : heisenbergSubalgebra n R) :
    X * Y ∈ NonUnitalSubalgebra.center R (heisenbergSubalgebra n R) := by
  rw [← SetLike.mem_coe, coe_center_heisenbergSubalgebra_eq_range hn]
  refine ⟨_, (heisenbergSubalgebra_mul_eq_smul_corner hn X Y).symm⟩

/-- The antitranspose involution on `heisenbergSubalgebra n R`, which is an `R`-linear
anti-automorphism. -/
def heisenbergAntiTranspose (n : ℕ) (R : Type*) [CommRing R] :
    heisenbergSubalgebra n R ≃ₗ[R] heisenbergSubalgebra n R where
  toFun X := ⟨X.val.antitranspose, X.property.antitranspose⟩
  map_add' X Y := Subtype.ext (antitranspose_add X.val Y.val)
  map_smul' c X := Subtype.ext (antitranspose_smul c X.val)
  invFun X := ⟨X.val.antitranspose, X.property.antitranspose⟩
  left_inv X := Subtype.ext (antitranspose_antitranspose X.val)
  right_inv X := Subtype.ext (antitranspose_antitranspose X.val)

/-- The underlying matrix of `Matrix.heisenbergAntiTranspose n R X` is `X.antitranspose`. -/
@[simp, grind =]
theorem coe_heisenbergAntiTranspose (n : ℕ) (R : Type*) [CommRing R]
    (X : heisenbergSubalgebra n R) :
    ((heisenbergAntiTranspose n R X : heisenbergSubalgebra n R) : Matrix (Fin n) (Fin n) R) =
      (X : Matrix (Fin n) (Fin n) R).antitranspose := by
  unfold heisenbergAntiTranspose
  rfl

private def heisenbergThreeCoordEquiv (F : Type*) [CommRing F] :
    heisenbergSubalgebra 3 F ≃ₗ[F] (Fin 3 → F) where
  toFun X := ![(X : Matrix (Fin 3) (Fin 3) F) 0 1,
    (X : Matrix (Fin 3) (Fin 3) F) 1 2, (X : Matrix (Fin 3) (Fin 3) F) 0 2]
  map_add' X Y := by ext k; fin_cases k <;> simp
  map_smul' c X := by ext k; fin_cases k <;> simp
  invFun v :=
    v 0 • heisenbergRowUnit (by decide : (1 : Fin 3) ∈ heisenbergInteriorFinset 3) +
      v 1 • heisenbergColUnit (by decide : (1 : Fin 3) ∈ heisenbergInteriorFinset 3) +
      v 2 • heisenbergCornerUnit (by decide : 2 ≤ 3)
  left_inv X := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [heisenbergSubalgebra_apply_diag, heisenbergSubalgebra_apply_col_zero,
        X.property.apply_of_le (by decide : (1 : Fin 3) ≤ (2 : Fin 3))]
  right_inv v := by ext k; fin_cases k <;> simp

/-- For `n = 3`, the associative Heisenberg algebra `heisenbergSubalgebra 3 F` is canonically
`F`-linearly isomorphic to `TauCeti.heisenberg F`. -/
def heisenbergSubalgebraThreeEquivTauCeti (F : Type*) [CommRing F] :
    heisenbergSubalgebra 3 F ≃ₗ[F] TauCeti.heisenberg F :=
  (heisenbergThreeCoordEquiv F).trans (TauCeti.heisenbergEquivFun F).symm

/-- `Matrix.heisenbergSubalgebraThreeEquivTauCeti F` preserves the underlying `3 × 3` matrix. -/
@[simp, grind =]
theorem coe_heisenbergSubalgebraThreeEquivTauCeti (F : Type*) [CommRing F]
    (X : heisenbergSubalgebra 3 F) :
    ((heisenbergSubalgebraThreeEquivTauCeti F X : TauCeti.heisenberg F) :
      Matrix (Fin 3) (Fin 3) F) = (X : Matrix (Fin 3) (Fin 3) F) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [heisenbergSubalgebraThreeEquivTauCeti, heisenbergThreeCoordEquiv,
      TauCeti.heisenbergEquivFun_symm_apply, heisenbergSubalgebra_apply_diag,
      heisenbergSubalgebra_apply_col_zero,
      X.property.apply_of_le (by decide : (1 : Fin 3) ≤ (2 : Fin 3))]

/-- The inverse of `Matrix.heisenbergSubalgebraThreeEquivTauCeti F` preserves the underlying
`3 × 3` matrix. -/
@[simp, grind =]
theorem heisenbergSubalgebraThreeEquivTauCeti_symm_apply (F : Type*) [CommRing F]
    (A : TauCeti.heisenberg F) :
    (((heisenbergSubalgebraThreeEquivTauCeti F).symm A : heisenbergSubalgebra 3 F) :
      Matrix (Fin 3) (Fin 3) F) = (A : Matrix (Fin 3) (Fin 3) F) := by
  have h := coe_heisenbergSubalgebraThreeEquivTauCeti F
    ((heisenbergSubalgebraThreeEquivTauCeti F).symm A)
  simpa using h.symm

/-! ### Non-vacuity and separation checks -/

section Examples

example :
    let h1 : (1 : Fin 3) ∈ heisenbergInteriorFinset 3 := by decide
    let x := heisenbergRowUnit (R := ℤ) h1
    let y := heisenbergColUnit (R := ℤ) h1
    let z := heisenbergCornerUnit (R := ℤ) (by decide : 2 ≤ 3)
    x * y = z ∧ y * x = 0 ∧ z ≠ 0 ∧ x * y * x = 0 := by
  intro h1 x y z
  refine ⟨?_, heisenbergColUnit_mul_eq_zero h1 x, ?_, heisenbergSubalgebra_mul_mul_eq_zero x y x⟩
  · simpa [x, y, z, coe_heisenbergColUnit] using heisenbergRowUnit_mul_eq_smul_corner h1 y
  · intro hz
    have h02 := congrArg (fun M : heisenbergSubalgebra 3 ℤ ↦
      (M : Matrix (Fin 3) (Fin 3) ℤ) 0 2) hz
    simp [z, coe_heisenbergCornerUnit] at h02

example :
    (single (1 : Fin 4) 2 (1 : ℤ)).IsStrictlyUpperTriangular ∧
      ¬ (single (1 : Fin 4) 2 (1 : ℤ)).IsHeisenbergMatrix := by
  refine ⟨strictBlockTriangular_single (by decide : (1 : Fin 4) < 2) 1, fun h ↦ ?_⟩
  have h12 := h.apply_interior_eq_zero (i := 1) (j := 2) (by decide) (by decide)
  simp at h12

end Examples

end Matrix
