module

public import PaperLib.LinearAlgebra.Matrix.HadamardMatrix.Conjecture
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Tactic.FinCases

/-!
# Three-Dimensional Hadamard Matrices and Hadamard Hypercubes

This module develops the general theory of three-dimensional Hadamard matrices (Hadamard cubes)
and $(v, 3, \ell)$-Hadamard hypercubes over a unital $*$-semiring `R` on a finite index type `ι`,
extending `Matrix.IsHadamard` and `PaperLib.Matrix.ExistsHadamard`.

1. **Slice and line extractors**: `PaperLib.Matrix.cubeSlice₁`, `PaperLib.Matrix.cubeSlice₂`,
   `PaperLib.Matrix.cubeSlice₃` extract the `2`-layers obtained by fixing one coordinate;
   `PaperLib.Matrix.cubeLine₁`, `PaperLib.Matrix.cubeLine₂`, `PaperLib.Matrix.cubeLine₃` extract
   the `1`-layers obtained by fixing two coordinates.
2. **Three-dimensional Hadamard cubes**: `PaperLib.Matrix.IsHadamardCube` requires all entries to
   lie in `unitary R` and all parallel `2`-layers along each of the three coordinate axes to
   satisfy the orthogonality relation
   $\sum H(\dots, a, \dots) H(\dots, b, \dots)^* = |ι|^2 \delta_{ab}$,
   equivalently expressed via the Frobenius inner product `(cubeSlice_i a * (cubeSlice_i b)ᴴ).trace`
   or, over rings with trivial star and no zero divisors (`ℤ`, `ℝ`), via $\{\pm 1\}$ entries.
3. **Constructions and parity obstruction**: `PaperLib.Matrix.ExistsHadamardCube` satisfies
   invariance under finite equivalences, negation, coordinate permutations, integral–real
   equivalence, Kronecker multiplication (`PaperLib.Matrix.existsHadamardCube_mul`), explicit
   realizations at orders `0`, `1`, `2` (`PaperLib.Matrix.cayleyCubeTwo`), and `2 ^ j`, as well as
   the parity obstruction `2 ∣ Fintype.card ι` whenever `1 < Fintype.card ι`
   (`PaperLib.Matrix.IsHadamardCube.two_dvd_card`).
4. **Class-1 vs. class-2 hypercubes**: `PaperLib.Matrix.IsProperHadamardCube` (every `2`-slice is
   an ordinary `Matrix.IsHadamard` matrix, i.e., coplanar parallel `1`-layers are orthogonal) and
   `PaperLib.Matrix.IsHadamardHypercube3` (literal parallel $\ell$-layer orthogonality for
   $\ell \in \{1, 2\}$) coincide with `PaperLib.Matrix.IsHadamardCube` at $\ell = 2$, while at
   $\ell = 1$ a proper cube yields `PaperLib.Matrix.ExistsHadamard (Fintype.card ι)` (impossible
   for `2 < |ι|` with `¬ 4 ∣ |ι|`) and literal all-parallel `1`-layer orthogonality forces
   `Fintype.card ι ≤ 1` by Bessel's inequality.

## Main declarations

- `PaperLib.Matrix.cubeSlice₁`, `PaperLib.Matrix.cubeSlice₁_def`, `PaperLib.Matrix.cubeSlice₂`,
  `PaperLib.Matrix.cubeSlice₂_def`, `PaperLib.Matrix.cubeSlice₃`, `PaperLib.Matrix.cubeSlice₃_def`,
  `PaperLib.Matrix.cubeLine₁`, `PaperLib.Matrix.cubeLine₁_def`, `PaperLib.Matrix.cubeLine₂`,
  `PaperLib.Matrix.cubeLine₂_def`, `PaperLib.Matrix.cubeLine₃`, `PaperLib.Matrix.cubeLine₃_def`:
  `2`-layer and `1`-layer extractors for `3`-arrays and their definitional unfoldings.
- `PaperLib.Matrix.IsHadamardCube`, `PaperLib.Matrix.IsHadamardCube.of_offDiag`,
  `PaperLib.Matrix.isHadamardCube_iff_trivialStar`:
  Hadamard cube predicate and specializations.
- `PaperLib.Matrix.IsHadamardCube.rotateLeft`, `PaperLib.Matrix.IsHadamardCube.rotateRight`,
  `PaperLib.Matrix.IsHadamardCube.swap₁₂`, `PaperLib.Matrix.IsHadamardCube.swap₂₃`,
  `PaperLib.Matrix.IsHadamardCube.swap₁₃`, `PaperLib.Matrix.IsHadamardCube.neg`,
  `PaperLib.Matrix.IsHadamardCube.reindex`, `PaperLib.Matrix.IsHadamardCube.intCast`,
  `PaperLib.Matrix.IsHadamardCube.exists_int_of_real`: symmetry, reindexing, and integer–real
  lifting.
- `PaperLib.Matrix.IsHadamardCube.two_dvd_card`,
  `PaperLib.Matrix.IsHadamardCube.two_dvd_card_of_real`, `PaperLib.Matrix.ExistsHadamardCube`,
  `PaperLib.Matrix.cayleyCubeTwo`, `PaperLib.Matrix.existsHadamardCube_two`,
  `PaperLib.Matrix.existsHadamardCube_mul`, `PaperLib.Matrix.existsHadamardCube_two_pow`,
  `PaperLib.Matrix.not_existsHadamardCube_of_odd`: parity obstruction and infinite families.
- `PaperLib.Matrix.IsProperHadamardCube`, `PaperLib.Matrix.IsHadamardHypercube3`,
  `PaperLib.Matrix.isHadamardHypercube3_two_iff`,
  `PaperLib.Matrix.IsProperHadamardCube.existsHadamard`,
  `PaperLib.Matrix.not_isProperHadamardCube_of_gt_two_of_not_four_dvd`,
  `PaperLib.Matrix.IsHadamardHypercube3.card_le_one_of_one`: class-`1` vs. class-`2`
  characterizations and obstructions.

## References

* Amin Bahmanian, Sho Suda, *A Hadamard Cube of Order 22*, arXiv:2610.01065 (2026) (source
  licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix
open scoped Kronecker

/-! ### 1. Layer Extractors and the Hadamard Cube Predicate -/

section Definitions

variable {ι R : Type*}

/-- The `2`-layer obtained by fixing the first coordinate of `H : ι → ι → ι → R` to `a`. -/
@[expose] def cubeSlice₁ (H : ι → ι → ι → R) (a : ι) : Matrix ι ι R :=
  Matrix.of fun j k ↦ H a j k

/-- Definitional unfolding of `Matrix.cubeSlice₁`. -/
lemma cubeSlice₁_def (H : ι → ι → ι → R) (a : ι) :
    cubeSlice₁ H a = Matrix.of fun j k ↦ H a j k := rfl

/-- Entrywise evaluation of `Matrix.cubeSlice₁`. -/
@[simp, grind =]
lemma cubeSlice₁_apply (H : ι → ι → ι → R) (a j k : ι) :
    cubeSlice₁ H a j k = H a j k := rfl

/-- The `2`-layer obtained by fixing the second coordinate of `H : ι → ι → ι → R` to `b`. -/
@[expose] def cubeSlice₂ (H : ι → ι → ι → R) (b : ι) : Matrix ι ι R :=
  Matrix.of fun i k ↦ H i b k

/-- Definitional unfolding of `Matrix.cubeSlice₂`. -/
lemma cubeSlice₂_def (H : ι → ι → ι → R) (b : ι) :
    cubeSlice₂ H b = Matrix.of fun i k ↦ H i b k := rfl

/-- Entrywise evaluation of `Matrix.cubeSlice₂`. -/
@[simp, grind =]
lemma cubeSlice₂_apply (H : ι → ι → ι → R) (b i k : ι) :
    cubeSlice₂ H b i k = H i b k := rfl

/-- The `2`-layer obtained by fixing the third coordinate of `H : ι → ι → ι → R` to `c`. -/
@[expose] def cubeSlice₃ (H : ι → ι → ι → R) (c : ι) : Matrix ι ι R :=
  Matrix.of fun i j ↦ H i j c

/-- Definitional unfolding of `Matrix.cubeSlice₃`. -/
lemma cubeSlice₃_def (H : ι → ι → ι → R) (c : ι) :
    cubeSlice₃ H c = Matrix.of fun i j ↦ H i j c := rfl

/-- Entrywise evaluation of `Matrix.cubeSlice₃`. -/
@[simp, grind =]
lemma cubeSlice₃_apply (H : ι → ι → ι → R) (c i j : ι) :
    cubeSlice₃ H c i j = H i j c := rfl

/-- The `1`-layer obtained by fixing the second and third coordinates of `H` to `(b, c)`. -/
@[expose] def cubeLine₁ (H : ι → ι → ι → R) (b c : ι) : ι → R :=
  fun i ↦ H i b c

/-- Definitional unfolding of `Matrix.cubeLine₁`. -/
lemma cubeLine₁_def (H : ι → ι → ι → R) (b c : ι) :
    cubeLine₁ H b c = fun i ↦ H i b c := rfl

/-- Coordinate evaluation of `Matrix.cubeLine₁`. -/
@[simp, grind =]
lemma cubeLine₁_apply (H : ι → ι → ι → R) (b c i : ι) :
    cubeLine₁ H b c i = H i b c := rfl

/-- The `1`-layer obtained by fixing the first and third coordinates of `H` to `(a, c)`. -/
@[expose] def cubeLine₂ (H : ι → ι → ι → R) (a c : ι) : ι → R :=
  fun j ↦ H a j c

/-- Definitional unfolding of `Matrix.cubeLine₂`. -/
lemma cubeLine₂_def (H : ι → ι → ι → R) (a c : ι) :
    cubeLine₂ H a c = fun j ↦ H a j c := rfl

/-- Coordinate evaluation of `Matrix.cubeLine₂`. -/
@[simp, grind =]
lemma cubeLine₂_apply (H : ι → ι → ι → R) (a c j : ι) :
    cubeLine₂ H a c j = H a j c := rfl

/-- The `1`-layer obtained by fixing the first and second coordinates of `H` to `(a, b)`. -/
@[expose] def cubeLine₃ (H : ι → ι → ι → R) (a b : ι) : ι → R :=
  fun k ↦ H a b k

/-- Definitional unfolding of `Matrix.cubeLine₃`. -/
lemma cubeLine₃_def (H : ι → ι → ι → R) (a b : ι) :
    cubeLine₃ H a b = fun k ↦ H a b k := rfl

/-- Coordinate evaluation of `Matrix.cubeLine₃`. -/
@[simp, grind =]
lemma cubeLine₃_apply (H : ι → ι → ι → R) (a b k : ι) :
    cubeLine₃ H a b k = H a b k := rfl

variable [Fintype ι] [DecidableEq ι] [Semiring R] [StarRing R]

/-- A three-dimensional Hadamard matrix, or Hadamard cube, over a `*`-semiring `R`: every entry
is unitary in `R`, and any two parallel `2`-layers along each of the three coordinate directions
satisfy the Frobenius orthogonality relation
`∑ H(..., a, ...) * star (H(..., b, ...)) = |ι|^2 * δ_{ab}`. -/
@[mk_iff]
structure IsHadamardCube (H : ι → ι → ι → R) : Prop where
  apply_mem (i j k : ι) : H i j k ∈ unitary R
  ortho₁ (a b : ι) :
    ∑ j : ι, ∑ k : ι, H a j k * star (H b j k) =
      if a = b then (Fintype.card ι : R) ^ 2 else 0
  ortho₂ (a b : ι) :
    ∑ i : ι, ∑ k : ι, H i a k * star (H i b k) =
      if a = b then (Fintype.card ι : R) ^ 2 else 0
  ortho₃ (a b : ι) :
    ∑ i : ι, ∑ j : ι, H i j a * star (H i j b) =
      if a = b then (Fintype.card ι : R) ^ 2 else 0

omit [DecidableEq ι] [StarRing R] in
private lemma sum_sum_one_eq_card_sq :
    ∑ _ : ι, ∑ _ : ι, (1 : R) = (Fintype.card ι : R) ^ 2 := by
  simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, pow_two]

/-- Construct `Matrix.IsHadamardCube` by checking only unitary entries and off-diagonal `2`-layer
orthogonality; the diagonal identity `a = b` follows automatically from `a ∈ unitary R`. -/
theorem IsHadamardCube.of_offDiag {H : ι → ι → ι → R}
    (hentry : ∀ i j k : ι, H i j k ∈ unitary R)
    (h₁ : ∀ a b : ι, a ≠ b → ∑ j : ι, ∑ k : ι, H a j k * star (H b j k) = 0)
    (h₂ : ∀ a b : ι, a ≠ b → ∑ i : ι, ∑ k : ι, H i a k * star (H i b k) = 0)
    (h₃ : ∀ a b : ι, a ≠ b → ∑ i : ι, ∑ j : ι, H i j a * star (H i j b) = 0) :
    IsHadamardCube H where
  apply_mem := hentry
  ortho₁ a b := by
    by_cases hab : a = b
    · subst hab
      have hsq : ∀ j k : ι, H a j k * star (H a j k) = 1 := fun j k ↦
        Unitary.coe_mul_star_self ⟨H a j k, hentry a j k⟩
      simp [hsq, pow_two]
    · simp [hab, h₁ a b hab]
  ortho₂ a b := by
    by_cases hab : a = b
    · subst hab
      have hsq : ∀ i k : ι, H i a k * star (H i a k) = 1 := fun i k ↦
        Unitary.coe_mul_star_self ⟨H i a k, hentry i a k⟩
      simp [hsq, pow_two]
    · simp [hab, h₂ a b hab]
  ortho₃ a b := by
    by_cases hab : a = b
    · subst hab
      have hsq : ∀ i j : ι, H i j a * star (H i j a) = 1 := fun i j ↦
        Unitary.coe_mul_star_self ⟨H i j a, hentry i j a⟩
      simp [hsq, pow_two]
    · simp [hab, h₃ a b hab]

end Definitions

/-! ### 2. Frobenius Trace, Trivial-Star Equivalence, and Invariances -/

section Properties

variable {ι R : Type*} [Fintype ι] [DecidableEq ι]

section Semiring

variable [Semiring R] [StarRing R] {H : ι → ι → ι → R}

/-- Every entry of a Hadamard cube over a ring with trivial star and no zero divisors is `1` or
`-1`. -/
theorem IsHadamardCube.entry_eq_one_or_neg_one {S : Type*} [Ring S] [StarRing S]
    [TrivialStar S] [NoZeroDivisors S] {K : ι → ι → ι → S} (hK : IsHadamardCube K)
    (i j k : ι) : K i j k = 1 ∨ K i j k = -1 :=
  Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hK.apply_mem i j k)

/-- Every entry of a Hadamard cube over a ring with trivial star and no zero divisors squares to
`1`. -/
theorem IsHadamardCube.entry_sq {S : Type*} [Ring S] [StarRing S] [TrivialStar S]
    [NoZeroDivisors S] {K : ι → ι → ι → S} (hK : IsHadamardCube K) (i j k : ι) :
    K i j k ^ 2 = 1 := by
  rcases hK.entry_eq_one_or_neg_one i j k with h | h <;> simp [h]

/-- Characterization of `Matrix.IsHadamardCube` over a ring with trivial star and no zero divisors
(such as `ℤ` or `ℝ`) in terms of `{±1}` entries and explicit `2`-layer inner products. -/
theorem isHadamardCube_iff_trivialStar {S : Type*} [Ring S] [StarRing S] [TrivialStar S]
    [NoZeroDivisors S] (K : ι → ι → ι → S) :
    IsHadamardCube K ↔
      (∀ i j k : ι, K i j k = 1 ∨ K i j k = -1) ∧
      (∀ a b : ι, ∑ j : ι, ∑ k : ι, K a j k * K b j k =
        if a = b then (Fintype.card ι : S) ^ 2 else 0) ∧
      (∀ a b : ι, ∑ i : ι, ∑ k : ι, K i a k * K i b k =
        if a = b then (Fintype.card ι : S) ^ 2 else 0) ∧
      (∀ a b : ι, ∑ i : ι, ∑ j : ι, K i j a * K i j b =
        if a = b then (Fintype.card ι : S) ^ 2 else 0) := by
  simp only [isHadamardCube_iff, Unitary.mem_iff_eq_one_or_eq_neg_one, star_trivial]

/-- Frobenius inner product of parallel direction-`1` slices of a Hadamard cube. -/
theorem IsHadamardCube.cubeSlice₁_trace_mul_conjTranspose (hH : IsHadamardCube H) (a b : ι) :
    (cubeSlice₁ H a * (cubeSlice₁ H b)ᴴ).trace =
      if a = b then (Fintype.card ι : R) ^ 2 else 0 := by
  simpa [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, cubeSlice₁_apply,
    Matrix.conjTranspose_apply] using hH.ortho₁ a b

/-- Frobenius inner product of parallel direction-`2` slices of a Hadamard cube. -/
theorem IsHadamardCube.cubeSlice₂_trace_mul_conjTranspose (hH : IsHadamardCube H) (a b : ι) :
    (cubeSlice₂ H a * (cubeSlice₂ H b)ᴴ).trace =
      if a = b then (Fintype.card ι : R) ^ 2 else 0 := by
  simpa [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, cubeSlice₂_apply,
    Matrix.conjTranspose_apply] using hH.ortho₂ a b

/-- Frobenius inner product of parallel direction-`3` slices of a Hadamard cube. -/
theorem IsHadamardCube.cubeSlice₃_trace_mul_conjTranspose (hH : IsHadamardCube H) (a b : ι) :
    (cubeSlice₃ H a * (cubeSlice₃ H b)ᴴ).trace =
      if a = b then (Fintype.card ι : R) ^ 2 else 0 := by
  simpa [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, cubeSlice₃_apply,
    Matrix.conjTranspose_apply] using hH.ortho₃ a b

/-- Cyclic left rotation of coordinates preserves `Matrix.IsHadamardCube`. -/
theorem IsHadamardCube.rotateLeft (hH : IsHadamardCube H) :
    IsHadamardCube (fun i j k ↦ H j k i) where
  apply_mem i j k := hH.apply_mem j k i
  ortho₁ a b := hH.ortho₃ a b
  ortho₂ a b := by
    rw [Finset.sum_comm]
    exact hH.ortho₁ a b
  ortho₃ a b := by
    rw [Finset.sum_comm]
    exact hH.ortho₂ a b

/-- Cyclic right rotation of coordinates preserves `Matrix.IsHadamardCube`. -/
theorem IsHadamardCube.rotateRight (hH : IsHadamardCube H) :
    IsHadamardCube (fun i j k ↦ H k i j) :=
  hH.rotateLeft.rotateLeft

/-- Reindexing all three coordinates by an equivalence preserves `Matrix.IsHadamardCube`. -/
theorem IsHadamardCube.reindex {ι' : Type*} [Fintype ι'] [DecidableEq ι'] (e : ι' ≃ ι)
    (hH : IsHadamardCube H) : IsHadamardCube (fun i j k ↦ H (e i) (e j) (e k)) where
  apply_mem i j k := hH.apply_mem (e i) (e j) (e k)
  ortho₁ a b := by
    rw [Fintype.sum_equiv e _ (fun j ↦ ∑ k : ι, H (e a) j k * star (H (e b) j k))
        (fun j' ↦ Fintype.sum_equiv e _ _ (fun _ ↦ rfl))]
    simpa [Fintype.card_congr e, e.apply_eq_iff_eq] using hH.ortho₁ (e a) (e b)
  ortho₂ a b := by
    rw [Fintype.sum_equiv e _ (fun i ↦ ∑ k : ι, H i (e a) k * star (H i (e b) k))
        (fun i' ↦ Fintype.sum_equiv e _ _ (fun _ ↦ rfl))]
    simpa [Fintype.card_congr e, e.apply_eq_iff_eq] using hH.ortho₂ (e a) (e b)
  ortho₃ a b := by
    rw [Fintype.sum_equiv e _ (fun i ↦ ∑ j : ι, H i j (e a) * star (H i j (e b)))
        (fun i' ↦ Fintype.sum_equiv e _ _ (fun _ ↦ rfl))]
    simpa [Fintype.card_congr e, e.apply_eq_iff_eq] using hH.ortho₃ (e a) (e b)

/-- Equivalence invariance of `Matrix.IsHadamardCube`. -/
@[simp]
theorem isHadamardCube_reindex_iff {ι' : Type*} [Fintype ι'] [DecidableEq ι'] (e : ι' ≃ ι)
    (H : ι → ι → ι → R) :
    IsHadamardCube (fun i j k ↦ H (e i) (e j) (e k)) ↔ IsHadamardCube H :=
  ⟨fun h ↦ by
    have h' := h.reindex e.symm
    simpa only [Equiv.apply_symm_apply] using h',
   fun h ↦ h.reindex e⟩

end Semiring

section CommSemiring

variable [CommSemiring R] [StarRing R] {H : ι → ι → ι → R}

/-- Over a commutative `*`-semiring, swapping the first two coordinates preserves
`Matrix.IsHadamardCube`. -/
theorem IsHadamardCube.swap₁₂ (hH : IsHadamardCube H) :
    IsHadamardCube (fun i j k ↦ H j i k) where
  apply_mem i j k := hH.apply_mem j i k
  ortho₁ a b := hH.ortho₂ a b
  ortho₂ a b := hH.ortho₁ a b
  ortho₃ a b := by
    rw [Finset.sum_comm]
    exact hH.ortho₃ a b

/-- Over a commutative `*`-semiring, swapping the last two coordinates preserves
`Matrix.IsHadamardCube`. -/
theorem IsHadamardCube.swap₂₃ (hH : IsHadamardCube H) :
    IsHadamardCube (fun i j k ↦ H i k j) where
  apply_mem i j k := hH.apply_mem i k j
  ortho₁ a b := by
    rw [Finset.sum_comm]
    exact hH.ortho₁ a b
  ortho₂ a b := hH.ortho₃ a b
  ortho₃ a b := hH.ortho₂ a b

/-- Over a commutative `*`-semiring, swapping the first and third coordinates preserves
`Matrix.IsHadamardCube`. -/
theorem IsHadamardCube.swap₁₃ (hH : IsHadamardCube H) :
    IsHadamardCube (fun i j k ↦ H k j i) :=
  hH.swap₁₂.swap₂₃.swap₁₂

end CommSemiring

section Ring

variable [Ring R] [StarRing R] {H : ι → ι → ι → R}

/-- Entrywise negation preserves `Matrix.IsHadamardCube`. -/
theorem IsHadamardCube.neg (hH : IsHadamardCube H) : IsHadamardCube (-H) where
  apply_mem i j k := by
    simpa [Unitary.mem_iff] using hH.apply_mem i j k
  ortho₁ a b := by simpa using hH.ortho₁ a b
  ortho₂ a b := by simpa using hH.ortho₂ a b
  ortho₃ a b := by simpa using hH.ortho₃ a b

/-- Entrywise negation characterizes `Matrix.IsHadamardCube`. -/
@[simp]
theorem isHadamardCube_neg_iff : IsHadamardCube (-H) ↔ IsHadamardCube H :=
  ⟨fun h ↦ by simpa using h.neg, (·.neg)⟩

end Ring

section IntReal

/-- Casting an integral Hadamard cube entrywise from `ℤ` to `ℝ` yields a real Hadamard cube. -/
theorem IsHadamardCube.intCast {B : ι → ι → ι → ℤ} (hB : IsHadamardCube B) :
    IsHadamardCube (fun i j k ↦ (B i j k : ℝ)) where
  apply_mem i j k := by
    rw [Unitary.mem_iff_eq_one_or_eq_neg_one]
    rcases hB.entry_eq_one_or_neg_one i j k with h | h <;> simp [h]
  ortho₁ a b := by
    have h := congrArg (Int.cast : ℤ → ℝ) (hB.ortho₁ a b)
    simpa [apply_ite] using h
  ortho₂ a b := by
    have h := congrArg (Int.cast : ℤ → ℝ) (hB.ortho₂ a b)
    simpa [apply_ite] using h
  ortho₃ a b := by
    have h := congrArg (Int.cast : ℤ → ℝ) (hB.ortho₃ a b)
    simpa [apply_ite] using h

/-- Every real Hadamard cube lifts to an integral Hadamard cube whose cast recovers the original
array. -/
theorem IsHadamardCube.exists_int_of_real {H : ι → ι → ι → ℝ} (hH : IsHadamardCube H) :
    ∃ B : ι → ι → ι → ℤ, IsHadamardCube B ∧ (fun i j k ↦ (B i j k : ℝ)) = H := by
  classical
  let B : ι → ι → ι → ℤ := fun i j k ↦ if H i j k = 1 then 1 else -1
  have hcast : (fun i j k ↦ (B i j k : ℝ)) = H := by
    ext i j k
    simp only [B]
    rcases hH.entry_eq_one_or_neg_one i j k with h | h
    · simp [h]
    · norm_num [h]
  refine ⟨B, ⟨fun i j k ↦ ?_, ?_, ?_, ?_⟩, hcast⟩
  · rw [Unitary.mem_iff_eq_one_or_eq_neg_one]
    dsimp [B]
    split_ifs <;> simp
  · intro a b
    apply Int.cast_injective (α := ℝ)
    have hEntry : ∀ i j k : ι, (B i j k : ℝ) = H i j k := fun i j k ↦
      congrFun (congrFun (congrFun hcast i) j) k
    simpa [apply_ite, hEntry] using hH.ortho₁ a b
  · intro a b
    apply Int.cast_injective (α := ℝ)
    have hEntry : ∀ i j k : ι, (B i j k : ℝ) = H i j k := fun i j k ↦
      congrFun (congrFun (congrFun hcast i) j) k
    simpa [apply_ite, hEntry] using hH.ortho₂ a b
  · intro a b
    apply Int.cast_injective (α := ℝ)
    have hEntry : ∀ i j k : ι, (B i j k : ℝ) = H i j k := fun i j k ↦
      congrFun (congrFun (congrFun hcast i) j) k
    simpa [apply_ite, hEntry] using hH.ortho₃ a b

/-- Every integral Hadamard cube of order strictly greater than `1` has even order. -/
theorem IsHadamardCube.two_dvd_card {B : ι → ι → ι → ℤ} (hB : IsHadamardCube B)
    (hcard : 1 < Fintype.card ι) : 2 ∣ Fintype.card ι := by
  obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp hcard
  have horth : ∑ j : ι, ∑ k : ι, B a j k * B b j k = 0 := by
    simpa [hab] using hB.ortho₁ a b
  have hdvd : ∀ j k : ι, (2 : ℤ) ∣ 1 + B a j k * B b j k := fun j k ↦ by
    rcases hB.entry_eq_one_or_neg_one a j k with ha | ha <;>
      rcases hB.entry_eq_one_or_neg_one b j k with hb | hb <;> simp [ha, hb]
  have hsum : ∑ j : ι, ∑ k : ι, (1 + B a j k * B b j k) = (Fintype.card ι : ℤ) ^ 2 := by
    simp_rw [Finset.sum_add_distrib]
    rw [horth, add_zero, sum_sum_one_eq_card_sq]
  have h2sq : 2 ∣ Fintype.card ι ^ 2 := by
    rw [← Int.ofNat_dvd, Nat.cast_pow, ← hsum]
    exact Finset.dvd_sum fun j _ ↦ Finset.dvd_sum fun k _ ↦ hdvd j k
  exact Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2sq

/-- Every real Hadamard cube of order strictly greater than `1` has even order. -/
theorem IsHadamardCube.two_dvd_card_of_real {H : ι → ι → ι → ℝ} (hH : IsHadamardCube H)
    (hcard : 1 < Fintype.card ι) : 2 ∣ Fintype.card ι := by
  obtain ⟨B, hB, _⟩ := hH.exists_int_of_real
  exact hB.two_dvd_card hcard

end IntReal

end Properties

/-! ### 3. Existence Predicate, Constructions, and Parity Obstructions -/

section Existence

/-- `Matrix.ExistsHadamardCube n` asserts the existence of a real Hadamard cube of order `n`. -/
@[expose] def ExistsHadamardCube (n : ℕ) : Prop :=
  ∃ H : Fin n → Fin n → Fin n → ℝ, IsHadamardCube H

/-- Definitional equality for `Matrix.ExistsHadamardCube`. -/
lemma existsHadamardCube_def (n : ℕ) :
    ExistsHadamardCube n = (∃ H : Fin n → Fin n → Fin n → ℝ, IsHadamardCube H) :=
  rfl

/-- Unfolding characterization of `PaperLib.Matrix.ExistsHadamardCube`. -/
@[grind =]
theorem existsHadamardCube_iff (n : ℕ) :
    ExistsHadamardCube n ↔ ∃ H : Fin n → Fin n → Fin n → ℝ, IsHadamardCube H :=
  Iff.rfl

/-- A real Hadamard cube of order `n` exists if and only if an integral Hadamard cube of order `n`
exists. -/
theorem existsHadamardCube_iff_int (n : ℕ) :
    ExistsHadamardCube n ↔ ∃ B : Fin n → Fin n → Fin n → ℤ, IsHadamardCube B := by
  rw [existsHadamardCube_iff]
  constructor
  · rintro ⟨H, hH⟩
    obtain ⟨B, hB, _⟩ := hH.exists_int_of_real
    exact ⟨B, hB⟩
  · rintro ⟨B, hB⟩
    exact ⟨fun i j k ↦ (B i j k : ℝ), hB.intCast⟩

/-- Invariance of `Matrix.ExistsHadamardCube` across finite index types of cardinality `n`. -/
theorem existsHadamardCube_iff_fintype {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (hcard : Fintype.card ι = n) :
    ExistsHadamardCube n ↔ ∃ H : ι → ι → ι → ℝ, IsHadamardCube H := by
  rw [existsHadamardCube_iff]
  let e : ι ≃ Fin n := Fintype.equivFinOfCardEq hcard
  constructor
  · rintro ⟨H, hH⟩
    exact ⟨fun i j k ↦ H (e i) (e j) (e k), hH.reindex e⟩
  · rintro ⟨H, hH⟩
    exact ⟨fun i j k ↦ H (e.symm i) (e.symm j) (e.symm k), hH.reindex e.symm⟩

/-- The empty `0 × 0 × 0` array is vacuously a Hadamard cube, so `ExistsHadamardCube 0` holds. -/
theorem existsHadamardCube_zero : ExistsHadamardCube 0 := by
  refine ⟨fun i _ _ ↦ i.elim0, ⟨fun i ↦ i.elim0, fun a ↦ a.elim0,
    fun a ↦ a.elim0, fun a ↦ a.elim0⟩⟩

/-- The trivial `1 × 1 × 1` array with constant entry `1` is a Hadamard cube. -/
theorem existsHadamardCube_one : ExistsHadamardCube 1 := by
  refine ⟨fun _ _ _ ↦ 1, ⟨fun _ _ _ ↦ one_mem _, ?_, ?_, ?_⟩⟩ <;>
    intro a b <;> fin_cases a <;> fin_cases b <;> simp

/-- Explicit order-`2` symmetric Cayley Hadamard cube $H(i, j, k) = (-1)^{i j + j k + k i}$. -/
@[expose] def cayleyCubeTwo : Fin 2 → Fin 2 → Fin 2 → ℝ :=
  fun i j k ↦ if (i.val * j.val + j.val * k.val + k.val * i.val) % 2 = 0 then 1 else -1

/-- Definitional unfolding of `Matrix.cayleyCubeTwo`. -/
lemma cayleyCubeTwo_def :
    cayleyCubeTwo =
      fun i j k : Fin 2 ↦
        if (i.val * j.val + j.val * k.val + k.val * i.val) % 2 = 0 then (1 : ℝ) else -1 :=
  rfl

/-- Evaluation formula for `Matrix.cayleyCubeTwo`. -/
@[simp, grind =]
lemma cayleyCubeTwo_apply (i j k : Fin 2) :
    cayleyCubeTwo i j k =
      if (i.val * j.val + j.val * k.val + k.val * i.val) % 2 = 0 then 1 else -1 :=
  rfl

/-- `Matrix.cayleyCubeTwo` is a real Hadamard cube of order `2`. -/
theorem isHadamardCube_cayleyCubeTwo : IsHadamardCube cayleyCubeTwo := by
  rw [isHadamardCube_iff_trivialStar]
  refine ⟨fun i j k ↦ ?_, ?_, ?_, ?_⟩
  · dsimp [cayleyCubeTwo]
    split_ifs <;> simp
  · intro a b; fin_cases a <;> fin_cases b <;> norm_num [Fin.sum_univ_two, cayleyCubeTwo]
  · intro a b; fin_cases a <;> fin_cases b <;> norm_num [Fin.sum_univ_two, cayleyCubeTwo]
  · intro a b; fin_cases a <;> fin_cases b <;> norm_num [Fin.sum_univ_two, cayleyCubeTwo]

/-- Unconditional witness: a real Hadamard cube of order `2` exists. -/
theorem existsHadamardCube_two : ExistsHadamardCube 2 :=
  ⟨cayleyCubeTwo, isHadamardCube_cayleyCubeTwo⟩

/-- Kronecker-product closure for `Matrix.IsHadamardCube` over a commutative `*`-semiring. -/
theorem IsHadamardCube.kronecker {ι₁ ι₂ R : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂] [CommSemiring R] [StarRing R]
    {H₁ : ι₁ → ι₁ → ι₁ → R} {H₂ : ι₂ → ι₂ → ι₂ → R}
    (h₁ : IsHadamardCube H₁) (h₂ : IsHadamardCube H₂) :
    IsHadamardCube (fun a b c : ι₁ × ι₂ ↦ H₁ a.1 b.1 c.1 * H₂ a.2 b.2 c.2) where
  apply_mem a b c := mul_mem (h₁.apply_mem a.1 b.1 c.1) (h₂.apply_mem a.2 b.2 c.2)
  ortho₁ a b := by
    have hsum :
        (∑ j : ι₁ × ι₂, ∑ k : ι₁ × ι₂,
          (H₁ a.1 j.1 k.1 * H₂ a.2 j.2 k.2) * star (H₁ b.1 j.1 k.1 * H₂ b.2 j.2 k.2)) =
          (∑ j₁ : ι₁, ∑ k₁ : ι₁, H₁ a.1 j₁ k₁ * star (H₁ b.1 j₁ k₁)) *
            (∑ j₂ : ι₂, ∑ k₂ : ι₂, H₂ a.2 j₂ k₂ * star (H₂ b.2 j₂ k₂)) := by
      simp only [star_mul', Fintype.sum_prod_type]
      have hinner : ∀ j₁ : ι₁, ∀ j₂ : ι₂,
          (∑ k₁ : ι₁, ∑ k₂ : ι₂,
            (H₁ a.1 j₁ k₁ * H₂ a.2 j₂ k₂) * (star (H₁ b.1 j₁ k₁) * star (H₂ b.2 j₂ k₂))) =
            (∑ k₁ : ι₁, H₁ a.1 j₁ k₁ * star (H₁ b.1 j₁ k₁)) *
              (∑ k₂ : ι₂, H₂ a.2 j₂ k₂ * star (H₂ b.2 j₂ k₂)) := fun j₁ j₂ ↦ by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k₂ _ ↦ by ring
      rw [Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ hinner j₁ j₂,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
      rw [Finset.mul_sum]
    rw [hsum, h₁.ortho₁ a.1 b.1, h₂.ortho₁ a.2 b.2]
    by_cases ha : a.1 = b.1 <;> by_cases hb : a.2 = b.2 <;>
      simp [Prod.ext_iff, ha, hb, Fintype.card_prod, Nat.cast_mul, mul_pow]
  ortho₂ a b := by
    have hsum :
        (∑ i : ι₁ × ι₂, ∑ k : ι₁ × ι₂,
          (H₁ i.1 a.1 k.1 * H₂ i.2 a.2 k.2) * star (H₁ i.1 b.1 k.1 * H₂ i.2 b.2 k.2)) =
          (∑ i₁ : ι₁, ∑ k₁ : ι₁, H₁ i₁ a.1 k₁ * star (H₁ i₁ b.1 k₁)) *
            (∑ i₂ : ι₂, ∑ k₂ : ι₂, H₂ i₂ a.2 k₂ * star (H₂ i₂ b.2 k₂)) := by
      simp only [star_mul', Fintype.sum_prod_type]
      have hinner : ∀ i₁ : ι₁, ∀ i₂ : ι₂,
          (∑ k₁ : ι₁, ∑ k₂ : ι₂,
            (H₁ i₁ a.1 k₁ * H₂ i₂ a.2 k₂) * (star (H₁ i₁ b.1 k₁) * star (H₂ i₂ b.2 k₂))) =
            (∑ k₁ : ι₁, H₁ i₁ a.1 k₁ * star (H₁ i₁ b.1 k₁)) *
              (∑ k₂ : ι₂, H₂ i₂ a.2 k₂ * star (H₂ i₂ b.2 k₂)) := fun i₁ i₂ ↦ by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k₂ _ ↦ by ring
      rw [Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ hinner i₁ i₂,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
      rw [Finset.mul_sum]
    rw [hsum, h₁.ortho₂ a.1 b.1, h₂.ortho₂ a.2 b.2]
    by_cases ha : a.1 = b.1 <;> by_cases hb : a.2 = b.2 <;>
      simp [Prod.ext_iff, ha, hb, Fintype.card_prod, Nat.cast_mul, mul_pow]
  ortho₃ a b := by
    have hsum :
        (∑ i : ι₁ × ι₂, ∑ j : ι₁ × ι₂,
          (H₁ i.1 j.1 a.1 * H₂ i.2 j.2 a.2) * star (H₁ i.1 j.1 b.1 * H₂ i.2 j.2 b.2)) =
          (∑ i₁ : ι₁, ∑ j₁ : ι₁, H₁ i₁ j₁ a.1 * star (H₁ i₁ j₁ b.1)) *
            (∑ i₂ : ι₂, ∑ j₂ : ι₂, H₂ i₂ j₂ a.2 * star (H₂ i₂ j₂ b.2)) := by
      simp only [star_mul', Fintype.sum_prod_type]
      have hinner : ∀ i₁ : ι₁, ∀ i₂ : ι₂,
          (∑ j₁ : ι₁, ∑ j₂ : ι₂,
            (H₁ i₁ j₁ a.1 * H₂ i₂ j₂ a.2) * (star (H₁ i₁ j₁ b.1) * star (H₂ i₂ j₂ b.2))) =
            (∑ j₁ : ι₁, H₁ i₁ j₁ a.1 * star (H₁ i₁ j₁ b.1)) *
              (∑ j₂ : ι₂, H₂ i₂ j₂ a.2 * star (H₂ i₂ j₂ b.2)) := fun i₁ i₂ ↦ by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j₂ _ ↦ by ring
      rw [Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ hinner i₁ i₂,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
      rw [Finset.mul_sum]
    rw [hsum, h₁.ortho₃ a.1 b.1, h₂.ortho₃ a.2 b.2]
    by_cases ha : a.1 = b.1 <;> by_cases hb : a.2 = b.2 <;>
      simp [Prod.ext_iff, ha, hb, Fintype.card_prod, Nat.cast_mul, mul_pow]

/-- Multiplicative closure of Hadamard cube orders via Kronecker products. -/
theorem existsHadamardCube_mul {m n : ℕ} (hm : ExistsHadamardCube m) (hn : ExistsHadamardCube n) :
    ExistsHadamardCube (m * n) := by
  obtain ⟨H₁, h₁⟩ := hm
  obtain ⟨H₂, h₂⟩ := hn
  rw [existsHadamardCube_iff_fintype (Fintype.card_prod (Fin m) (Fin n) |>.trans
    (by simp [Fintype.card_fin]))]
  exact ⟨fun a b c ↦ H₁ a.1 b.1 c.1 * H₂ a.2 b.2 c.2, h₁.kronecker h₂⟩

/-- Unconditional existence of real Hadamard cubes at every power of `2`. -/
theorem existsHadamardCube_two_pow : ∀ j : ℕ, ExistsHadamardCube (2 ^ j)
  | 0 => by simpa using existsHadamardCube_one
  | j + 1 => by
      rw [pow_succ']
      exact existsHadamardCube_mul existsHadamardCube_two (existsHadamardCube_two_pow j)

/-- Every order `n > 1` admitting a real Hadamard cube is even. -/
theorem two_dvd_of_existsHadamardCube {n : ℕ} (hn : 1 < n) (h : ExistsHadamardCube n) : 2 ∣ n := by
  obtain ⟨H, hH⟩ := h
  simpa only [Fintype.card_fin] using
    hH.two_dvd_card_of_real (by simpa only [Fintype.card_fin] using hn)

/-- No real Hadamard cube exists at any odd order `n > 1`. -/
theorem not_existsHadamardCube_of_odd {n : ℕ} (hn : 1 < n) (hodd : n % 2 = 1) :
    ¬ ExistsHadamardCube n :=
  fun h ↦ by have := two_dvd_of_existsHadamardCube hn h; omega

end Existence

/-! ### 4. Class-1 vs. Class-2 Hadamard Hypercubes -/

section HypercubeClass

variable {ι R : Type*} [Fintype ι] [DecidableEq ι]

section Semiring

variable [Semiring R] [StarRing R]

/-- A `3`-array is a *proper* (coplanar class-`1`) Hadamard cube if every `2`-layer slice in all
three coordinate directions is an ordinary `Matrix.IsHadamard` matrix. -/
@[expose] def IsProperHadamardCube (H : ι → ι → ι → R) : Prop :=
  (∀ a : ι, (cubeSlice₁ H a).IsHadamard) ∧
  (∀ b : ι, (cubeSlice₂ H b).IsHadamard) ∧
  (∀ c : ι, (cubeSlice₃ H c).IsHadamard)

/-- Definitional unfolding of `Matrix.IsProperHadamardCube`. -/
lemma isProperHadamardCube_def (H : ι → ι → ι → R) :
    IsProperHadamardCube H =
      ((∀ a : ι, (cubeSlice₁ H a).IsHadamard) ∧
       (∀ b : ι, (cubeSlice₂ H b).IsHadamard) ∧
       (∀ c : ι, (cubeSlice₃ H c).IsHadamard)) :=
  rfl

/-- Characterization of `PaperLib.Matrix.IsProperHadamardCube` via slicewise `Matrix.IsHadamard`. -/
@[grind =]
theorem isProperHadamardCube_iff (H : ι → ι → ι → R) :
    IsProperHadamardCube H ↔
      (∀ a : ι, (cubeSlice₁ H a).IsHadamard) ∧
      (∀ b : ι, (cubeSlice₂ H b).IsHadamard) ∧
      (∀ c : ι, (cubeSlice₃ H c).IsHadamard) :=
  Iff.rfl

/-- Predicate for a `(v, 3, ℓ)`-Hadamard hypercube of class `ℓ ∈ {1, 2}`: every entry is unitary,
and any two distinct parallel `ℓ`-layers along each coordinate orientation are orthogonal (`ℓ = 2`
recovers `Matrix.IsHadamardCube`, while `ℓ = 1` requires pairwise orthogonality of all parallel
`1`-layers). -/
@[expose] def IsHadamardHypercube3 (ℓ : ℕ) (H : ι → ι → ι → R) : Prop :=
  (ℓ = 1 ∨ ℓ = 2) ∧
  (ℓ = 1 →
    (∀ i j k : ι, H i j k ∈ unitary R) ∧
    (∀ b₁ c₁ b₂ c₂ : ι,
      ∑ i : ι, H i b₁ c₁ * star (H i b₂ c₂) =
        if b₁ = b₂ ∧ c₁ = c₂ then (Fintype.card ι : R) else 0) ∧
    (∀ a₁ c₁ a₂ c₂ : ι,
      ∑ j : ι, H a₁ j c₁ * star (H a₂ j c₂) =
        if a₁ = a₂ ∧ c₁ = c₂ then (Fintype.card ι : R) else 0) ∧
    (∀ a₁ b₁ a₂ b₂ : ι,
      ∑ k : ι, H a₁ b₁ k * star (H a₂ b₂ k) =
        if a₁ = a₂ ∧ b₁ = b₂ then (Fintype.card ι : R) else 0)) ∧
  (ℓ = 2 → IsHadamardCube H)

/-- Definitional unfolding of `Matrix.IsHadamardHypercube3`. -/
lemma isHadamardHypercube3_def (ℓ : ℕ) (H : ι → ι → ι → R) :
    IsHadamardHypercube3 ℓ H =
      ((ℓ = 1 ∨ ℓ = 2) ∧
       (ℓ = 1 →
         (∀ i j k : ι, H i j k ∈ unitary R) ∧
         (∀ b₁ c₁ b₂ c₂ : ι,
           ∑ i : ι, H i b₁ c₁ * star (H i b₂ c₂) =
             if b₁ = b₂ ∧ c₁ = c₂ then (Fintype.card ι : R) else 0) ∧
         (∀ a₁ c₁ a₂ c₂ : ι,
           ∑ j : ι, H a₁ j c₁ * star (H a₂ j c₂) =
             if a₁ = a₂ ∧ c₁ = c₂ then (Fintype.card ι : R) else 0) ∧
         (∀ a₁ b₁ a₂ b₂ : ι,
           ∑ k : ι, H a₁ b₁ k * star (H a₂ b₂ k) =
             if a₁ = a₂ ∧ b₁ = b₂ then (Fintype.card ι : R) else 0)) ∧
       (ℓ = 2 → IsHadamardCube H)) :=
  rfl

/-- A `(v, 3, 2)`-Hadamard hypercube is equivalent to a Hadamard cube. -/
@[simp]
theorem isHadamardHypercube3_two_iff (H : ι → ι → ι → R) :
    IsHadamardHypercube3 2 H ↔ IsHadamardCube H := by
  simp [IsHadamardHypercube3]

/-- Characterization of a `(v, 3, 1)`-Hadamard hypercube in terms of parallel `1`-layers. -/
theorem isHadamardHypercube3_one_iff (H : ι → ι → ι → R) :
    IsHadamardHypercube3 1 H ↔
      (∀ i j k : ι, H i j k ∈ unitary R) ∧
      (∀ b₁ c₁ b₂ c₂ : ι,
        ∑ i : ι, H i b₁ c₁ * star (H i b₂ c₂) =
          if b₁ = b₂ ∧ c₁ = c₂ then (Fintype.card ι : R) else 0) ∧
      (∀ a₁ c₁ a₂ c₂ : ι,
        ∑ j : ι, H a₁ j c₁ * star (H a₂ j c₂) =
          if a₁ = a₂ ∧ c₁ = c₂ then (Fintype.card ι : R) else 0) ∧
      (∀ a₁ b₁ a₂ b₂ : ι,
        ∑ k : ι, H a₁ b₁ k * star (H a₂ b₂ k) =
          if a₁ = a₂ ∧ b₁ = b₂ then (Fintype.card ι : R) else 0) := by
  simp [IsHadamardHypercube3]

end Semiring

section CommSemiring

variable [CommSemiring R] [StarRing R]

/-- Any `(v, 3, 1)`-Hadamard hypercube over a commutative `*`-semiring restricts to a proper
(slicewise Hadamard) cube. -/
theorem IsHadamardHypercube3.isProperHadamardCube_of_one {H : ι → ι → ι → R}
    (hH : IsHadamardHypercube3 1 H) : IsProperHadamardCube H := by
  obtain ⟨hentry, h1, h2, h3⟩ := (isHadamardHypercube3_one_iff H).mp hH
  refine ⟨fun a ↦ ⟨fun j k ↦ hentry a j k, ?_, ?_⟩,
    fun b ↦ ⟨fun i k ↦ hentry i b k, ?_, ?_⟩,
    fun c ↦ ⟨fun i j ↦ hentry i j c, ?_, ?_⟩⟩ <;> ext p q
  · simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, smul_eq_mul,
      eq_comm] using h3 a p a q
  · have h := h2 a q a p
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, cubeSlice₁_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    simp_rw [mul_comm (star _)]
    simpa [eq_comm] using h
  · simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, smul_eq_mul,
      eq_comm] using h3 p b q b
  · have h := h1 b q b p
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, cubeSlice₂_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    simp_rw [mul_comm (star _)]
    simpa [eq_comm] using h
  · simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, smul_eq_mul,
      eq_comm] using h2 p c q c
  · have h := h1 q c p c
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, cubeSlice₃_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    simp_rw [mul_comm (star _)]
    simpa [eq_comm] using h

end CommSemiring

section IntRealClass

/-- Casting an integral proper Hadamard cube entrywise to `ℝ` yields a real proper Hadamard
cube. -/
theorem IsProperHadamardCube.intCast {B : ι → ι → ι → ℤ} (hB : IsProperHadamardCube B) :
    IsProperHadamardCube (fun i j k ↦ (B i j k : ℝ)) := by
  have hcast₁ : ∀ a, cubeSlice₁ (fun i j k ↦ (B i j k : ℝ)) a =
      (cubeSlice₁ B a).map (Int.cast : ℤ → ℝ) := fun a ↦ rfl
  have hcast₂ : ∀ b, cubeSlice₂ (fun i j k ↦ (B i j k : ℝ)) b =
      (cubeSlice₂ B b).map (Int.cast : ℤ → ℝ) := fun b ↦ rfl
  have hcast₃ : ∀ c, cubeSlice₃ (fun i j k ↦ (B i j k : ℝ)) c =
      (cubeSlice₃ B c).map (Int.cast : ℤ → ℝ) := fun c ↦ rfl
  exact ⟨fun a ↦ hcast₁ a ▸ IsHadamard.intCast (hB.1 a),
    fun b ↦ hcast₂ b ▸ IsHadamard.intCast (hB.2.1 b),
    fun c ↦ hcast₃ c ▸ IsHadamard.intCast (hB.2.2 c)⟩

/-- A real proper Hadamard cube on a nonempty finite index type `ι` implies the existence of a real
Hadamard matrix of order `Fintype.card ι`. -/
theorem IsProperHadamardCube.existsHadamard [Nonempty ι] {H : ι → ι → ι → ℝ}
    (hH : IsProperHadamardCube H) : ExistsHadamard (Fintype.card ι) := by
  obtain ⟨a₀⟩ := ‹Nonempty ι›
  exact (existsHadamard_iff_fintype rfl).mpr ⟨cubeSlice₁ H a₀, hH.1 a₀⟩

/-- An integral proper Hadamard cube on a nonempty finite index type `ι` implies the existence of a
real Hadamard matrix of order `Fintype.card ι`. -/
theorem IsProperHadamardCube.existsHadamard_of_int [Nonempty ι] {B : ι → ι → ι → ℤ}
    (hB : IsProperHadamardCube B) : ExistsHadamard (Fintype.card ι) :=
  hB.intCast.existsHadamard

/-- Any real proper Hadamard cube of order strictly greater than `2` has order divisible by `4`. -/
theorem IsProperHadamardCube.four_dvd_card {H : ι → ι → ι → ℝ} (hH : IsProperHadamardCube H)
    (hcard : 2 < Fintype.card ι) : 4 ∣ Fintype.card ι := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  exact four_dvd_of_existsHadamard hcard hH.existsHadamard

/-- No real proper Hadamard cube exists when `2 < Fintype.card ι` and `¬ 4 ∣ Fintype.card ι`. -/
theorem not_isProperHadamardCube_of_gt_two_of_not_four_dvd {H : ι → ι → ι → ℝ}
    (hcard : 2 < Fintype.card ι) (hdvd : ¬ 4 ∣ Fintype.card ι) :
    ¬ IsProperHadamardCube H :=
  fun hH ↦ hdvd (hH.four_dvd_card hcard)

/-- No integral proper Hadamard cube exists when `2 < Fintype.card ι` and
`¬ 4 ∣ Fintype.card ι`. -/
theorem not_isProperHadamardCube_int_of_gt_two_of_not_four_dvd {B : ι → ι → ι → ℤ}
    (hcard : 2 < Fintype.card ι) (hdvd : ¬ 4 ∣ Fintype.card ι) :
    ¬ IsProperHadamardCube B :=
  fun hB ↦ not_isProperHadamardCube_of_gt_two_of_not_four_dvd hcard hdvd hB.intCast

/-- No real `(v, 3, 1)`-Hadamard hypercube exists when `2 < Fintype.card ι` and
`¬ 4 ∣ Fintype.card ι`. -/
theorem not_isHadamardHypercube3_one_of_gt_two_of_not_four_dvd {H : ι → ι → ι → ℝ}
    (hcard : 2 < Fintype.card ι) (hdvd : ¬ 4 ∣ Fintype.card ι) :
    ¬ IsHadamardHypercube3 1 H :=
  fun hH ↦ not_isProperHadamardCube_of_gt_two_of_not_four_dvd hcard hdvd
    hH.isProperHadamardCube_of_one

/-- No integral `(v, 3, 1)`-Hadamard hypercube exists when `2 < Fintype.card ι` and
`¬ 4 ∣ Fintype.card ι`. -/
theorem not_isHadamardHypercube3_one_int_of_gt_two_of_not_four_dvd {B : ι → ι → ι → ℤ}
    (hcard : 2 < Fintype.card ι) (hdvd : ¬ 4 ∣ Fintype.card ι) :
    ¬ IsHadamardHypercube3 1 B :=
  fun hB ↦ not_isProperHadamardCube_int_of_gt_two_of_not_four_dvd hcard hdvd
    hB.isProperHadamardCube_of_one

/-- By Bessel's inequality, literal pairwise orthogonality of all parallel `1`-layers forces
`Fintype.card ι ≤ 1`. -/
theorem IsHadamardHypercube3.card_le_one_of_one {H : ι → ι → ι → ℝ}
    (hH : IsHadamardHypercube3 1 H) : Fintype.card ι ≤ 1 := by
  by_contra hlt
  have _hgt : 1 < Fintype.card ι := Nat.lt_of_not_le hlt
  obtain ⟨k₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
  obtain ⟨hentry, _, _, h3⟩ := (isHadamardHypercube3_one_iff H).mp hH
  let n : ℝ := (Fintype.card ι : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr (by omega)
  let c : ι × ι → ℝ := fun p ↦ H p.1 p.2 k₀
  have hc_sq : ∀ p : ι × ι, c p ^ 2 = 1 := fun p ↦ by
    rcases Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hentry p.1 p.2 k₀) with h | h <;> simp [c, h]
  let w : ι → ℝ := fun k ↦ (if k = k₀ then (1 : ℝ) else 0) - ∑ p : ι × ι, (c p / n) * H p.1 p.2 k
  have hdot : ∀ p q : ι × ι, ∑ k : ι, H p.1 p.2 k * H q.1 q.2 k = if p = q then n else 0 :=
    fun p q ↦ by
      simpa [n, Prod.ext_iff] using h3 p.1 p.2 q.1 q.2
  have hw_nonneg : 0 ≤ ∑ k : ι, w k ^ 2 := Finset.sum_nonneg fun k _ ↦ sq_nonneg (w k)
  have hcross : ∑ p : ι × ι, ∑ k : ι, (c p / n) * H p.1 p.2 k *
      (if k = k₀ then (1 : ℝ) else 0) = ∑ p : ι × ι, c p ^ 2 / n := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp [c, sq, div_mul_eq_mul_div]
  have hquad : ∑ p : ι × ι, ∑ q : ι × ι,
      (c p / n) * (c q / n) * (∑ k : ι, H p.1 p.2 k * H q.1 q.2 k) =
      ∑ p : ι × ι, c p ^ 2 / n := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [hdot p, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [div_mul_div_comm, ← sq, div_mul_eq_mul_div, mul_div_mul_right _ n hn_pos.ne']
  have hexpand : ∑ k : ι, w k ^ 2 =
      1 - 2 * (∑ p : ι × ι, c p ^ 2 / n) + ∑ p : ι × ι, c p ^ 2 / n := by
    have hsplit : ∀ k : ι, w k ^ 2 =
        (if k = k₀ then (1 : ℝ) else 0) ^ 2 -
          2 * (∑ p : ι × ι, (c p / n) * H p.1 p.2 k * (if k = k₀ then (1 : ℝ) else 0)) +
          ∑ p : ι × ι, ∑ q : ι × ι, (c p / n) * (c q / n) * (H p.1 p.2 k * H q.1 q.2 k) := by
      intro k
      dsimp only [w]
      rw [sub_sq, sq (∑ p : ι × ι, _), Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      congr 1
      · congr 1
        refine Finset.sum_congr rfl fun p _ ↦ by ring
      · refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hunit : ∑ k : ι, (if k = k₀ then (1 : ℝ) else 0) ^ 2 = (1 : ℝ) := by
      rw [Finset.sum_eq_single k₀] <;> simp
    rw [hunit, Finset.sum_comm (s := Finset.univ) (t := Finset.univ), hcross]
    congr 1
    rw [Finset.sum_comm]
    have hswap : (∑ p : ι × ι, ∑ k : ι, ∑ q : ι × ι,
        (c p / n) * (c q / n) * (H p.1 p.2 k * H q.1 q.2 k)) =
        ∑ p : ι × ι, ∑ q : ι × ι,
          (c p / n) * (c q / n) * (∑ k : ι, H p.1 p.2 k * H q.1 q.2 k) := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Finset.mul_sum]
    rw [hswap, hquad]
  have hsum_c : ∑ p : ι × ι, c p ^ 2 / n = (Fintype.card ι : ℝ) := by
    simp only [hc_sq]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul,
      ← mul_div_assoc, mul_one, Nat.cast_mul]
    exact mul_div_cancel_right₀ (Fintype.card ι : ℝ) hn_pos.ne'
  rw [hexpand, hsum_c] at hw_nonneg
  have hle : (Fintype.card ι : ℝ) ≤ 1 := by linarith
  have hle_nat : Fintype.card ι ≤ 1 := by exact_mod_cast hle
  omega

/-- The order-`2` Cayley cube `Matrix.cayleyCubeTwo` is a proper Hadamard cube (every `2`-slice
is a `2 × 2` Hadamard matrix), demonstrating that `Matrix.IsProperHadamardCube` is non-vacuous
at order `2`. -/
theorem isProperHadamardCube_cayleyCubeTwo : IsProperHadamardCube cayleyCubeTwo := by
  refine ⟨?_, ?_, ?_⟩ <;> intro a <;>
    refine ⟨fun p q ↦ ?_, ?_, ?_⟩
  · exact isHadamardCube_cayleyCubeTwo.apply_mem a p q
  · ext p q; fin_cases a <;> fin_cases p <;> fin_cases q <;>
      norm_num [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, cayleyCubeTwo]
  · ext p q; fin_cases a <;> fin_cases p <;> fin_cases q <;>
      norm_num [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, cayleyCubeTwo]
  · exact isHadamardCube_cayleyCubeTwo.apply_mem p a q
  · ext p q; fin_cases a <;> fin_cases p <;> fin_cases q <;>
      norm_num [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, cayleyCubeTwo]
  · ext p q; fin_cases a <;> fin_cases p <;> fin_cases q <;>
      norm_num [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, cayleyCubeTwo]
  · exact isHadamardCube_cayleyCubeTwo.apply_mem p q a
  · ext p q; fin_cases a <;> fin_cases p <;> fin_cases q <;>
      norm_num [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, cayleyCubeTwo]
  · ext p q; fin_cases a <;> fin_cases p <;> fin_cases q <;>
      norm_num [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, cayleyCubeTwo]

/-- Separation witness: `Matrix.cayleyCubeTwo` is a proper Hadamard cube (slicewise Hadamard)
and a class-`2` Hadamard hypercube, yet is not a literal `(2, 3, 1)`-Hadamard hypercube. -/
theorem not_isHadamardHypercube3_one_cayleyCubeTwo :
    ¬ IsHadamardHypercube3 1 cayleyCubeTwo :=
  fun h ↦ by have := h.card_le_one_of_one; simp at this

end IntRealClass

end HypercubeClass

end PaperLib.Matrix

end
