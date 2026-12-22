module

public import Mathlib.Basic.Real.Basic
public import TauCeti.Geometry.Convex.Cone.Alternative

/-!
# Gordan and Motzkin Theorems of the Alternative

This module establishes the vector-space and matrix forms of Gordan's theorem of the alternative
and Motzkin's transposition theorem of the alternative over an arbitrary linearly ordered field
`K`, deriving them algebraically from Tucker's theorem
(`TauCeti.exists_nonneg_sum_smul_eq_zero_and_forall_coeff_add_dual_pos`) in
`TauCeti.Geometry.Convex.Cone.Alternative` without topological completeness or finite-dimensionality
assumptions on the ambient module.

Specifically, we prove:

1. **Vector-space Motzkin alternative (`Module.Dual`)**: for finite families `a : ι₁ → V` and
   `b : ι₂ → V` in a `K`-module `V`, a linear functional `φ : Module.Dual K V` satisfies
   `φ (a i) < 0` for all `i` and `φ (b j) ≤ 0` for all `j` if and only if every pair of
   nonnegative weight families `y : ι₁ → K` and `z : ι₂ → K` with
   `(∑ i, y i • a i) + (∑ j, z j • b j) = 0` satisfies `y = 0`.
2. **Matrix Gordan alternative (`Matrix`)**: for any `A : Matrix m n K` over finite index types `m`
   and `n` (including empty index types), `∃ x : n → K, ∀ i, (A *ᵥ x) i < 0` holds if and only if
   every `y : m → K` with `0 ≤ y` and `Aᵀ *ᵥ y = 0` (equivalently `y ᵥ* A = 0`) satisfies `y = 0`.
3. **Matrix Motzkin transposition alternative (`Matrix`)**: for `A : Matrix m₁ n K` and
   `B : Matrix m₂ n K` over finite index types, `∃ x : n → K, (∀ i, (A *ᵥ x) i < 0) ∧ B *ᵥ x ≤ 0`
   holds if and only if every `y : m₁ → K` and `z : m₂ → K` with `0 ≤ y`, `0 ≤ z`, and
   `Aᵀ *ᵥ y + Bᵀ *ᵥ z = 0` (equivalently `y ᵥ* A + z ᵥ* B = 0`) satisfy `y = 0`, together with
   inhomogeneous block-column `[A | d]` de-homogenization and dual corollaries for
   `∀ i, (A *ᵥ η) i < d i` (and `B *ᵥ η ≤ 0`).
4. **Separation witnesses (`Fin 2 → ℚ` and `Fin 2 → ℝ`)**: concrete primal-feasible and
   dual-certified `2 × 2` matrix systems over both `ℚ` and `ℝ` for Gordan and Motzkin, including a
   Motzkin system whose strict block and non-strict block are individually feasible while their
   conjunction is infeasible with an explicit nonzero `(y, z)` certificate.

## Main declarations

- `Module.Dual.exists_forall_lt_zero_and_le_zero_iff`,
  `Module.Dual.xor_exists_forall_lt_zero_and_le_zero`: vector-space Motzkin theorem of the
  alternative in equivalence and exclusive-or forms.
- `Matrix.exists_forall_mulVec_lt_zero_iff`, `Matrix.exists_forall_mulVec_lt_zero_iff_vecMul`,
  `Matrix.xor_exists_forall_mulVec_lt_zero`, `Matrix.xor_exists_forall_mulVec_lt_zero_vecMul`:
  matrix Gordan theorem of the alternative in `mulVec` and `vecMul` forms.
- `Matrix.exists_forall_mulVec_lt_zero_and_le_zero_iff`,
  `Matrix.exists_forall_mulVec_lt_zero_and_le_zero_iff_vecMul`,
  `Matrix.xor_exists_forall_mulVec_lt_zero_and_le_zero`,
  `Matrix.xor_exists_forall_mulVec_lt_zero_and_le_zero_vecMul`: matrix Motzkin transposition
  theorem of the alternative in `mulVec` and `vecMul` forms.
- `Matrix.exists_neg_and_forall_mulVec_add_mul_lt_zero_iff`,
  `Matrix.exists_forall_mulVec_lt_iff`, `Matrix.xor_exists_forall_mulVec_lt`,
  `Matrix.exists_neg_and_forall_mulVec_add_mul_lt_zero_and_le_zero_iff`,
  `Matrix.exists_forall_mulVec_lt_and_le_zero_iff`,
  `Matrix.xor_exists_forall_mulVec_lt_and_le_zero`: block-column `[A | d]` homogenization
  equivalences via `η = (-ξ)⁻¹ • ζ` and inhomogeneous strict and mixed alternatives.
- `Matrix.exists_nontrivial_mulVec_lt_zero_separation_rat`,
  `Matrix.exists_nontrivial_mulVec_lt_zero_separation_real`,
  `Matrix.exists_nontrivial_mulVec_lt_zero_and_le_zero_separation_rat`,
  `Matrix.exists_nontrivial_mulVec_lt_zero_and_le_zero_separation_real`: explicit `Fin 2 → ℚ` and
  `Fin 2 → ℝ` primal and dual separation witnesses for Gordan and Motzkin.

## References

* Vsevolod I. Ivanov, *Multiobjective Programming and Weighting Scalar Problem*,
  arXiv:2509.01108 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### Vector-space Motzkin theorem of the alternative -/

namespace Module.Dual

section VectorSpaceMotzkin

variable {ι₁ ι₂ K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup V] [Module K V] [Fintype ι₁] [Fintype ι₂]

/-- **Vector-space Motzkin theorem of the alternative (equivalence form).** Over any linearly
ordered field `K`, for finite families `a : ι₁ → V` and `b : ι₂ → V` in a `K`-module `V`, there
exists a linear functional `φ : Module.Dual K V` satisfying `φ (a i) < 0` for all `i` and
`φ (b j) ≤ 0` for all `j` if and only if every pair of nonnegative coefficient vectors
`y : ι₁ → K` and `z : ι₂ → K` with `(∑ i, y i • a i) + (∑ j, z j • b j) = 0` satisfies `y = 0`. -/
theorem exists_forall_lt_zero_and_le_zero_iff (a : ι₁ → V) (b : ι₂ → V) :
    (∃ φ : Module.Dual K V, (∀ i, φ (a i) < 0) ∧ (∀ j, φ (b j) ≤ 0)) ↔
      ∀ (y : ι₁ → K) (z : ι₂ → K),
        0 ≤ y → 0 ≤ z → (∑ i, y i • a i) + (∑ j, z j • b j) = 0 → y = 0 := by
  constructor
  · rintro ⟨φ, ha, hb⟩ y z hy hz hsum
    have hφ : (∑ i, (-φ (a i)) * y i) + (∑ j, (-φ (b j)) * z j) = 0 := by
      have h0 := congrArg φ hsum
      simp only [map_add, map_sum, map_smul, smul_eq_mul, map_zero] at h0
      have hneg := congrArg Neg.neg h0
      rw [neg_add, neg_zero] at hneg
      simpa only [Finset.sum_neg_distrib, mul_neg, neg_mul, mul_comm] using hneg
    have ha_pos : ∀ i, 0 < -φ (a i) := fun i ↦ neg_pos.mpr (ha i)
    have ha_nonneg : 0 ≤ (fun i ↦ -φ (a i)) ⬝ᵥ y :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (ha_pos i).le (hy i)
    have hb_nonneg : 0 ≤ ∑ j, (-φ (b j)) * z j :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (neg_nonneg.mpr (hb j)) (hz j)
    have hdot_zero : (fun i ↦ -φ (a i)) ⬝ᵥ y = 0 := by
      refine le_antisymm ?_ ha_nonneg
      calc (fun i ↦ -φ (a i)) ⬝ᵥ y
          ≤ (fun i ↦ -φ (a i)) ⬝ᵥ y + ∑ j, (-φ (b j)) * z j :=
            le_add_of_nonneg_right hb_nonneg
        _ = 0 := hφ
    exact (TauCeti.dotProduct_eq_zero_iff_of_pos ha_pos hy).mp hdot_zero
  · intro h
    obtain ⟨w, ψ, hw, hsum, hψ, hpos⟩ :=
      TauCeti.exists_nonneg_sum_smul_eq_zero_and_forall_coeff_add_dual_pos (K := K) (Sum.elim a b)
    rw [Fintype.sum_sum_type] at hsum
    simp only [Sum.elim_inl, Sum.elim_inr] at hsum
    have hy0 : (fun i ↦ w (Sum.inl i)) = 0 :=
      h (fun i ↦ w (Sum.inl i)) (fun j ↦ w (Sum.inr j))
        (fun i ↦ hw (Sum.inl i)) (fun j ↦ hw (Sum.inr j)) hsum
    refine ⟨-ψ, fun i ↦ ?_, fun j ↦ ?_⟩
    · have hi : 0 < w (Sum.inl i) + ψ (a i) := by simpa using hpos (Sum.inl i)
      have hwi : w (Sum.inl i) = 0 := congrFun hy0 i
      rw [hwi, zero_add] at hi
      simpa using hi
    · simpa using hψ (Sum.inr j)

/-- **Vector-space Motzkin theorem of the alternative (exclusive-or form).** Over any linearly
ordered field `K`, for finite families `a : ι₁ → V` and `b : ι₂ → V` in a `K`-module `V`, either
there exists `φ : Module.Dual K V` with `φ (a i) < 0` for all `i` and `φ (b j) ≤ 0` for all `j`,
or there exist `y : ι₁ → K` and `z : ι₂ → K` with `0 ≤ y`, `y ≠ 0`, `0 ≤ z`, and
`(∑ i, y i • a i) + (∑ j, z j • b j) = 0`, and never both. -/
theorem xor_exists_forall_lt_zero_and_le_zero (a : ι₁ → V) (b : ι₂ → V) :
    Xor (∃ φ : Module.Dual K V, (∀ i, φ (a i) < 0) ∧ (∀ j, φ (b j) ≤ 0))
      (∃ (y : ι₁ → K) (z : ι₂ → K),
        0 ≤ y ∧ y ≠ 0 ∧ 0 ≤ z ∧ (∑ i, y i • a i) + (∑ j, z j • b j) = 0) := by
  rw [xor_iff_iff_not, exists_forall_lt_zero_and_le_zero_iff (K := K) a b]
  push Not
  constructor
  · intro h y z hy hyne hz hsum
    exact hyne (h y z hy hz hsum)
  · intro h y z hy hz hsum
    by_contra hyne
    exact h y z hy hyne hz hsum

end VectorSpaceMotzkin

end Module.Dual

/-! ### Matrix Gordan and Motzkin theorems of the alternative -/

namespace Matrix

section CoordinateDualHelpers

private def dotProductDual {K n : Type*} [CommSemiring K] [Fintype n]
    (x : n → K) : Module.Dual K (n → K) where
  toFun v := v ⬝ᵥ x
  map_add' u v := add_dotProduct u v x
  map_smul' c v := by simp [smul_dotProduct]

private lemma dual_apply_eq_dotProduct {K n : Type*} [CommSemiring K] [Fintype n]
    (φ : Module.Dual K (n → K)) :
    ∃ x : n → K, ∀ v : n → K, φ v = v ⬝ᵥ x := by
  classical
  refine ⟨fun j ↦ φ (Pi.single j 1), fun v ↦ ?_⟩
  conv_lhs => rw [pi_eq_sum_univ' v]
  simp [map_sum, map_smul, dotProduct]

private lemma sum_smul_row_eq_mulVec_transpose {K m n : Type*} [CommSemiring K] [Fintype m]
    (A : Matrix m n K) (y : m → K) :
    ∑ i, y i • A i = Aᵀ *ᵥ y := by
  ext j
  simp [mulVec, dotProduct, mul_comm]

end CoordinateDualHelpers

section GordanAndMotzkin

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Matrix Gordan theorem of the alternative (equivalence form).** Over any linearly ordered
field `K` and finite index types `m` and `n` (including empty index types), the strict homogeneous
system `∀ i, (A *ᵥ x) i < 0` has a solution `x : n → K` if and only if every nonnegative vector
`y : m → K` satisfying `Aᵀ *ᵥ y = 0` equals `0`. -/
theorem exists_forall_mulVec_lt_zero_iff {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n K) :
    (∃ x : n → K, ∀ i, (A *ᵥ x) i < 0) ↔
      ∀ y : m → K, 0 ≤ y → Aᵀ *ᵥ y = 0 → y = 0 := by
  have hprimal :
      (∃ x : n → K, ∀ i, (A *ᵥ x) i < 0) ↔
        ∃ φ : Module.Dual K (n → K), ∀ i, 0 < φ (-A i) := by
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨dotProductDual x, fun i ↦ ?_⟩
      change 0 < (-A i) ⬝ᵥ x
      rw [neg_dotProduct, neg_pos]
      exact hx i
    · rintro ⟨φ, hφ⟩
      obtain ⟨x, hx⟩ := dual_apply_eq_dotProduct φ
      refine ⟨x, fun i ↦ ?_⟩
      have hi := hφ i
      rw [hx (-A i), neg_dotProduct, neg_pos] at hi
      exact hi
  rw [hprimal, TauCeti.exists_forall_dual_pos_iff (K := K) (fun i ↦ -A i)]
  have hdual (y : m → K) : (∑ i, y i • (-A i) = 0) ↔ Aᵀ *ᵥ y = 0 := by
    simp only [smul_neg, Finset.sum_neg_distrib, neg_eq_zero, sum_smul_row_eq_mulVec_transpose]
  simp only [hdual]

/-- **Matrix Gordan theorem of the alternative (row-vector `vecMul` equivalence form).** Over any
linearly ordered field `K` and finite index types `m` and `n`, the strict homogeneous system
`∀ i, (A *ᵥ x) i < 0` has a solution `x : n → K` if and only if every nonnegative vector
`y : m → K` satisfying `y ᵥ* A = 0` equals `0`. -/
theorem exists_forall_mulVec_lt_zero_iff_vecMul {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n K) :
    (∃ x : n → K, ∀ i, (A *ᵥ x) i < 0) ↔
      ∀ y : m → K, 0 ≤ y → y ᵥ* A = 0 → y = 0 := by
  rw [A.exists_forall_mulVec_lt_zero_iff]
  simp only [mulVec_transpose]

/-- **Matrix Gordan theorem of the alternative (exclusive-or form).** Over any linearly ordered
field `K` and finite index types `m` and `n`, either there exists `x : n → K` with
`∀ i, (A *ᵥ x) i < 0`, or there exists `y : m → K` with `Aᵀ *ᵥ y = 0`, `0 ≤ y`, and `y ≠ 0`, and
never both. -/
theorem xor_exists_forall_mulVec_lt_zero {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n K) :
    Xor (∃ x : n → K, ∀ i, (A *ᵥ x) i < 0)
      (∃ y : m → K, Aᵀ *ᵥ y = 0 ∧ 0 ≤ y ∧ y ≠ 0) := by
  rw [xor_iff_iff_not, A.exists_forall_mulVec_lt_zero_iff]
  push Not
  exact ⟨fun h y hyA hy0 ↦ h y hy0 hyA, fun h y hy0 hyA ↦ h y hyA hy0⟩

/-- **Matrix Gordan theorem of the alternative (row-vector `vecMul` exclusive-or form).** Over any
linearly ordered field `K` and finite index types `m` and `n`, either there exists `x : n → K` with
`∀ i, (A *ᵥ x) i < 0`, or there exists `y : m → K` with `y ᵥ* A = 0`, `0 ≤ y`, and `y ≠ 0`, and
never both. -/
theorem xor_exists_forall_mulVec_lt_zero_vecMul {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n K) :
    Xor (∃ x : n → K, ∀ i, (A *ᵥ x) i < 0)
      (∃ y : m → K, y ᵥ* A = 0 ∧ 0 ≤ y ∧ y ≠ 0) := by
  simpa only [mulVec_transpose] using A.xor_exists_forall_mulVec_lt_zero

/-- **Matrix Motzkin transposition theorem of the alternative (equivalence form).** Over any
linearly ordered field `K` and finite index types `m₁`, `m₂`, and `n`, the mixed strict and
non-strict homogeneous system `(∀ i, (A *ᵥ x) i < 0) ∧ B *ᵥ x ≤ 0` has a solution `x : n → K` if
and only if every pair of nonnegative vectors `y : m₁ → K` and `z : m₂ → K` satisfying
`Aᵀ *ᵥ y + Bᵀ *ᵥ z = 0` satisfies `y = 0`. -/
theorem exists_forall_mulVec_lt_zero_and_le_zero_iff {m₁ m₂ n : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n]
    (A : Matrix m₁ n K) (B : Matrix m₂ n K) :
    (∃ x : n → K, (∀ i, (A *ᵥ x) i < 0) ∧ B *ᵥ x ≤ 0) ↔
      ∀ (y : m₁ → K) (z : m₂ → K), 0 ≤ y → 0 ≤ z → Aᵀ *ᵥ y + Bᵀ *ᵥ z = 0 → y = 0 := by
  have hprimal :
      (∃ x : n → K, (∀ i, (A *ᵥ x) i < 0) ∧ B *ᵥ x ≤ 0) ↔
        ∃ φ : Module.Dual K (n → K), (∀ i, φ (A i) < 0) ∧ (∀ k, φ (B k) ≤ 0) := by
    constructor
    · rintro ⟨x, hA, hB⟩
      exact ⟨dotProductDual x, hA, hB⟩
    · rintro ⟨φ, hA, hB⟩
      obtain ⟨x, hx⟩ := dual_apply_eq_dotProduct φ
      refine ⟨x, fun i ↦ ?_, fun k ↦ ?_⟩
      · simpa [mulVec, hx (A i)] using hA i
      · simpa [mulVec, hx (B k)] using hB k
  rw [hprimal, Module.Dual.exists_forall_lt_zero_and_le_zero_iff (K := K) A B]
  simp only [sum_smul_row_eq_mulVec_transpose]

/-- **Matrix Motzkin transposition theorem of the alternative (row-vector `vecMul` equivalence
form).** Over any linearly ordered field `K` and finite index types `m₁`, `m₂`, and `n`, the mixed
homogeneous system `(∀ i, (A *ᵥ x) i < 0) ∧ B *ᵥ x ≤ 0` has a solution `x : n → K` if and only if
every pair of nonnegative vectors `y : m₁ → K` and `z : m₂ → K` satisfying `y ᵥ* A + z ᵥ* B = 0`
satisfies `y = 0`. -/
theorem exists_forall_mulVec_lt_zero_and_le_zero_iff_vecMul {m₁ m₂ n : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n]
    (A : Matrix m₁ n K) (B : Matrix m₂ n K) :
    (∃ x : n → K, (∀ i, (A *ᵥ x) i < 0) ∧ B *ᵥ x ≤ 0) ↔
      ∀ (y : m₁ → K) (z : m₂ → K), 0 ≤ y → 0 ≤ z → y ᵥ* A + z ᵥ* B = 0 → y = 0 := by
  rw [A.exists_forall_mulVec_lt_zero_and_le_zero_iff B]
  simp only [mulVec_transpose]

/-- **Matrix Motzkin transposition theorem of the alternative (exclusive-or form).** Over any
linearly ordered field `K` and finite index types `m₁`, `m₂`, and `n`, either there exists
`x : n → K` with `(∀ i, (A *ᵥ x) i < 0) ∧ B *ᵥ x ≤ 0`, or there exist `y : m₁ → K` and
`z : m₂ → K` with `Aᵀ *ᵥ y + Bᵀ *ᵥ z = 0`, `0 ≤ y`, `y ≠ 0`, and `0 ≤ z`, and never both. -/
theorem xor_exists_forall_mulVec_lt_zero_and_le_zero {m₁ m₂ n : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n]
    (A : Matrix m₁ n K) (B : Matrix m₂ n K) :
    Xor (∃ x : n → K, (∀ i, (A *ᵥ x) i < 0) ∧ B *ᵥ x ≤ 0)
      (∃ (y : m₁ → K) (z : m₂ → K), Aᵀ *ᵥ y + Bᵀ *ᵥ z = 0 ∧ 0 ≤ y ∧ y ≠ 0 ∧ 0 ≤ z) := by
  rw [xor_iff_iff_not, A.exists_forall_mulVec_lt_zero_and_le_zero_iff B]
  push Not
  constructor
  · intro h y z hsum hy0 hyne hz0
    exact hyne (h y z hy0 hz0 hsum)
  · intro h y z hy0 hz0 hsum
    by_contra hyne
    exact h y z hsum hy0 hyne hz0

/-- **Matrix Motzkin transposition theorem of the alternative (row-vector `vecMul` exclusive-or
form).** Over any linearly ordered field `K` and finite index types `m₁`, `m₂`, and `n`, either
there exists `x : n → K` with `(∀ i, (A *ᵥ x) i < 0) ∧ B *ᵥ x ≤ 0`, or there exist `y : m₁ → K`
and `z : m₂ → K` with `y ᵥ* A + z ᵥ* B = 0`, `0 ≤ y`, `y ≠ 0`, and `0 ≤ z`, and never both. -/
theorem xor_exists_forall_mulVec_lt_zero_and_le_zero_vecMul {m₁ m₂ n : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n]
    (A : Matrix m₁ n K) (B : Matrix m₂ n K) :
    Xor (∃ x : n → K, (∀ i, (A *ᵥ x) i < 0) ∧ B *ᵥ x ≤ 0)
      (∃ (y : m₁ → K) (z : m₂ → K), y ᵥ* A + z ᵥ* B = 0 ∧ 0 ≤ y ∧ y ≠ 0 ∧ 0 ≤ z) := by
  simpa only [mulVec_transpose] using A.xor_exists_forall_mulVec_lt_zero_and_le_zero B

/-! ### Inhomogeneous block-column `[A | d]` de-homogenization and alternatives -/

/-- **Block-column `[A | d]` de-homogenization for mixed strict and non-strict systems.** Over any
linearly ordered field `K`, there exist `ζ : n → K` and `ξ : K` with `ξ < 0`,
`∀ i, (A *ᵥ ζ) i + ξ * d i < 0`, and `B *ᵥ ζ ≤ 0` if and only if there exists `η : n → K` with
`∀ i, (A *ᵥ η) i < d i` and `B *ᵥ η ≤ 0` (via `η = (-ξ)⁻¹ • ζ` and `(ζ, ξ) = (η, -1)`). -/
theorem exists_neg_and_forall_mulVec_add_mul_lt_zero_and_le_zero_iff
    {m₁ m₂ n : Type*} [Fintype n]
    (A : Matrix m₁ n K) (d : m₁ → K) (B : Matrix m₂ n K) :
    (∃ (ζ : n → K) (ξ : K), ξ < 0 ∧ (∀ i, (A *ᵥ ζ) i + ξ * d i < 0) ∧ B *ᵥ ζ ≤ 0) ↔
      ∃ η : n → K, (∀ i, (A *ᵥ η) i < d i) ∧ B *ᵥ η ≤ 0 := by
  constructor
  · rintro ⟨ζ, ξ, hξ, hA, hB⟩
    have hneg_pos : 0 < -ξ := neg_pos.mpr hξ
    have hinv_pos : 0 < (-ξ)⁻¹ := inv_pos.mpr hneg_pos
    refine ⟨(-ξ)⁻¹ • ζ, fun i ↦ ?_, fun k ↦ ?_⟩
    · rw [mulVec_smul, Pi.smul_apply, smul_eq_mul]
      have hi : (A *ᵥ ζ) i < (-ξ) * d i := by
        have hlt := add_lt_add_right (hA i) ((-ξ) * d i)
        simpa [neg_mul] using hlt
      have hmul := mul_lt_mul_of_pos_left hi hinv_pos
      rwa [← mul_assoc, inv_mul_cancel₀ hneg_pos.ne', one_mul] at hmul
    · rw [mulVec_smul, Pi.smul_apply, smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos hinv_pos.le (hB k)
  · rintro ⟨η, hA, hB⟩
    refine ⟨η, -1, neg_one_lt_zero, fun i ↦ ?_, hB⟩
    simpa [sub_eq_add_neg] using sub_lt_zero.mpr (hA i)

/-- **Block-column `[A | d]` de-homogenization for strict linear inequality systems.** Over any
linearly ordered field `K`, there exist `ζ : n → K` and `ξ : K` with `ξ < 0` and
`∀ i, (A *ᵥ ζ) i + ξ * d i < 0` if and only if there exists `η : n → K` with
`∀ i, (A *ᵥ η) i < d i` (via `η = (-ξ)⁻¹ • ζ` and `(ζ, ξ) = (η, -1)`). -/
theorem exists_neg_and_forall_mulVec_add_mul_lt_zero_iff
    {m n : Type*} [Fintype n]
    (A : Matrix m n K) (d : m → K) :
    (∃ (ζ : n → K) (ξ : K), ξ < 0 ∧ ∀ i, (A *ᵥ ζ) i + ξ * d i < 0) ↔
      ∃ η : n → K, ∀ i, (A *ᵥ η) i < d i := by
  have h := A.exists_neg_and_forall_mulVec_add_mul_lt_zero_and_le_zero_iff d
    (Matrix.of (Empty.elim : Empty → n → K))
  simpa [Pi.le_def] using h

/-- **Inhomogeneous Motzkin alternative (equivalence form).** Over any linearly ordered field `K`
and finite index types `m₁`, `m₂`, and `n`, the affine strict and homogeneous non-strict system
`(∀ i, (A *ᵥ η) i < d i) ∧ B *ᵥ η ≤ 0` has a solution `η : n → K` if and only if every pair of
nonnegative vectors `y : m₁ → K` and `z : m₂ → K` satisfying `Aᵀ *ᵥ y + Bᵀ *ᵥ z = 0` and
`d ⬝ᵥ y ≤ 0` satisfies `y = 0`. -/
theorem exists_forall_mulVec_lt_and_le_zero_iff {m₁ m₂ n : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n]
    (A : Matrix m₁ n K) (d : m₁ → K) (B : Matrix m₂ n K) :
    (∃ η : n → K, (∀ i, (A *ᵥ η) i < d i) ∧ B *ᵥ η ≤ 0) ↔
      ∀ (y : m₁ → K) (z : m₂ → K),
        0 ≤ y → 0 ≤ z → Aᵀ *ᵥ y + Bᵀ *ᵥ z = 0 → d ⬝ᵥ y ≤ 0 → y = 0 := by
  rw [← A.exists_neg_and_forall_mulVec_add_mul_lt_zero_and_le_zero_iff d B]
  let M : Matrix (m₁ ⊕ Unit) (n ⊕ Unit) K :=
    Matrix.of fun r c ↦
      Sum.elim (fun i ↦ Sum.elim (A i) (fun _ ↦ d i) c)
        (fun _ ↦ Sum.elim 0 (fun _ ↦ (1 : K)) c) r
  let N : Matrix m₂ (n ⊕ Unit) K :=
    Matrix.of fun k c ↦ Sum.elim (B k) 0 c
  have hM_inl (w : n ⊕ Unit → K) (i : m₁) :
      (M *ᵥ w) (Sum.inl i) = (A *ᵥ fun j ↦ w (Sum.inl j)) i + w (Sum.inr ()) * d i := by
    simp [M, mulVec, dotProduct, Fintype.sum_sum_type, mul_comm (d i)]
  have hM_inr (w : n ⊕ Unit → K) :
      (M *ᵥ w) (Sum.inr ()) = w (Sum.inr ()) := by
    simp [M, mulVec, dotProduct, Fintype.sum_sum_type]
  have hN (w : n ⊕ Unit → K) (k : m₂) :
      (N *ᵥ w) k = (B *ᵥ fun j ↦ w (Sum.inl j)) k := by
    simp [N, mulVec, dotProduct, Fintype.sum_sum_type]
  have hprimal :
      (∃ (ζ : n → K) (ξ : K), ξ < 0 ∧ (∀ i, (A *ᵥ ζ) i + ξ * d i < 0) ∧ B *ᵥ ζ ≤ 0) ↔
        ∃ w : n ⊕ Unit → K, (∀ r, (M *ᵥ w) r < 0) ∧ N *ᵥ w ≤ 0 := by
    constructor
    · rintro ⟨ζ, ξ, hξ, hA, hB⟩
      refine ⟨Sum.elim ζ (fun _ ↦ ξ), fun r ↦ ?_, fun k ↦ ?_⟩
      · cases r with
        | inl i => simpa [hM_inl] using hA i
        | inr u => cases u; simpa [hM_inr] using hξ
      · simpa [hN] using hB k
    · rintro ⟨w, hM, hNw⟩
      refine ⟨fun j ↦ w (Sum.inl j), w (Sum.inr ()), ?_, fun i ↦ ?_, fun k ↦ ?_⟩
      · simpa [hM_inr] using hM (Sum.inr ())
      · simpa [hM_inl] using hM (Sum.inl i)
      · simpa [hN] using hNw k
  rw [hprimal, M.exists_forall_mulVec_lt_zero_and_le_zero_iff N]
  have hdual_inl (u : m₁ ⊕ Unit → K) (z : m₂ → K) (j : n) :
      (Mᵀ *ᵥ u + Nᵀ *ᵥ z) (Sum.inl j) =
        (Aᵀ *ᵥ (fun i ↦ u (Sum.inl i)) + Bᵀ *ᵥ z) j := by
    simp only [Pi.add_apply, mulVec, dotProduct, transpose_apply, Fintype.sum_sum_type]
    simp [M, N]
  have hdual_inr (u : m₁ ⊕ Unit → K) (z : m₂ → K) :
      (Mᵀ *ᵥ u + Nᵀ *ᵥ z) (Sum.inr ()) =
        d ⬝ᵥ (fun i ↦ u (Sum.inl i)) + u (Sum.inr ()) := by
    simp only [Pi.add_apply, mulVec, dotProduct, transpose_apply, Fintype.sum_sum_type]
    simp [M, N]
  constructor
  · intro h y z hy0 hz0 hAB hdy
    let u : m₁ ⊕ Unit → K := Sum.elim y (fun _ ↦ -(d ⬝ᵥ y))
    have hu0 : 0 ≤ u := fun r ↦ by
      cases r with
      | inl i => exact hy0 i
      | inr v => exact neg_nonneg.mpr hdy
    have hMN : Mᵀ *ᵥ u + Nᵀ *ᵥ z = 0 := by
      ext c
      cases c with
      | inl j =>
        rw [hdual_inl]
        simpa [u] using congrFun hAB j
      | inr v =>
        cases v
        rw [hdual_inr]
        simp [u]
    have hu_eq : u = 0 := h u z hu0 hz0 hMN
    ext i
    exact congrFun hu_eq (Sum.inl i)
  · intro h u z hu0 hz0 hMN
    let y : m₁ → K := fun i ↦ u (Sum.inl i)
    have hAB : Aᵀ *ᵥ y + Bᵀ *ᵥ z = 0 := by
      ext j
      have hj := congrFun hMN (Sum.inl j)
      rwa [hdual_inl] at hj
    have hdy_add : d ⬝ᵥ y + u (Sum.inr ()) = 0 := by
      have hr := congrFun hMN (Sum.inr ())
      rwa [hdual_inr] at hr
    have hdy : d ⬝ᵥ y ≤ 0 := by
      have hu_unit : 0 ≤ u (Sum.inr ()) := hu0 (Sum.inr ())
      have hle : d ⬝ᵥ y + 0 ≤ d ⬝ᵥ y + u (Sum.inr ()) := add_le_add_right hu_unit _
      simpa [hdy_add] using hle
    have hy_zero : y = 0 := h y z (fun i ↦ hu0 (Sum.inl i)) hz0 hAB hdy
    ext r
    cases r with
    | inl i => exact congrFun hy_zero i
    | inr v =>
      cases v
      simpa [hy_zero] using hdy_add

/-- **Inhomogeneous Motzkin alternative (exclusive-or form).** Over any linearly ordered field `K`
and finite index types `m₁`, `m₂`, and `n`, either there exists `η : n → K` with
`(∀ i, (A *ᵥ η) i < d i) ∧ B *ᵥ η ≤ 0`, or there exist `y : m₁ → K` and `z : m₂ → K` with
`Aᵀ *ᵥ y + Bᵀ *ᵥ z = 0`, `0 ≤ y`, `y ≠ 0`, `0 ≤ z`, and `d ⬝ᵥ y ≤ 0`, and never both. -/
theorem xor_exists_forall_mulVec_lt_and_le_zero {m₁ m₂ n : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n]
    (A : Matrix m₁ n K) (d : m₁ → K) (B : Matrix m₂ n K) :
    Xor (∃ η : n → K, (∀ i, (A *ᵥ η) i < d i) ∧ B *ᵥ η ≤ 0)
      (∃ (y : m₁ → K) (z : m₂ → K),
        Aᵀ *ᵥ y + Bᵀ *ᵥ z = 0 ∧ 0 ≤ y ∧ y ≠ 0 ∧ 0 ≤ z ∧ d ⬝ᵥ y ≤ 0) := by
  rw [xor_iff_iff_not, A.exists_forall_mulVec_lt_and_le_zero_iff d B]
  push Not
  constructor
  · intro h y z hAB hy0 hyne hz0
    exact lt_of_not_ge fun hdy ↦ hyne (h y z hy0 hz0 hAB hdy)
  · intro h y z hy0 hz0 hAB hdy
    by_contra hyne
    exact (h y z hAB hy0 hyne hz0).not_ge hdy

/-- **Inhomogeneous strict inequality alternative (equivalence form).** Over any linearly ordered
field `K` and finite index types `m` and `n`, the strict affine system `∀ i, (A *ᵥ η) i < d i` has
a solution `η : n → K` if and only if every nonnegative vector `y : m → K` satisfying `Aᵀ *ᵥ y = 0`
and `d ⬝ᵥ y ≤ 0` equals `0`. -/
theorem exists_forall_mulVec_lt_iff {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n K) (d : m → K) :
    (∃ η : n → K, ∀ i, (A *ᵥ η) i < d i) ↔
      ∀ y : m → K, 0 ≤ y → Aᵀ *ᵥ y = 0 → d ⬝ᵥ y ≤ 0 → y = 0 := by
  let B : Matrix Empty n K := Matrix.of Empty.elim
  have hB0 (z : Empty → K) : Bᵀ *ᵥ z = 0 := by
    ext j
    simp [B, mulVec, dotProduct]
  have h := A.exists_forall_mulVec_lt_and_le_zero_iff d B
  simpa [Pi.le_def, hB0] using h

/-- **Inhomogeneous strict inequality alternative (exclusive-or form).** Over any linearly ordered
field `K` and finite index types `m` and `n`, either there exists `η : n → K` with
`∀ i, (A *ᵥ η) i < d i`, or there exists `y : m → K` with `Aᵀ *ᵥ y = 0`, `0 ≤ y`, `y ≠ 0`, and
`d ⬝ᵥ y ≤ 0`, and never both. -/
theorem xor_exists_forall_mulVec_lt {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n K) (d : m → K) :
    Xor (∃ η : n → K, ∀ i, (A *ᵥ η) i < d i)
      (∃ y : m → K, Aᵀ *ᵥ y = 0 ∧ 0 ≤ y ∧ y ≠ 0 ∧ d ⬝ᵥ y ≤ 0) := by
  rw [xor_iff_iff_not, A.exists_forall_mulVec_lt_iff d]
  push Not
  constructor
  · intro h y hyA hy0 hyne
    exact lt_of_not_ge fun hdy ↦ hyne (h y hy0 hyA hdy)
  · intro h y hy0 hyA hdy
    by_contra hyne
    exact (h y hyA hy0 hyne).not_ge hdy

end GordanAndMotzkin

/-! ### Concrete separation witnesses over `ℚ` and `ℝ` -/

section Witnesses

private lemma exists_nontrivial_mulVec_lt_zero_separation_aux
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    ∃ (A₁ A₂ : Matrix (Fin 2) (Fin 2) K),
      Nontrivial (Fin 2 → K) ∧
        (∃ x : Fin 2 → K, ∀ i, (A₁ *ᵥ x) i < 0) ∧
        (¬ ∃ x : Fin 2 → K, ∀ i, (A₂ *ᵥ x) i < 0) ∧
        (∃ y : Fin 2 → K, A₂ᵀ *ᵥ y = 0 ∧ 0 ≤ y ∧ y ≠ 0) := by
  let A₁ : Matrix (Fin 2) (Fin 2) K :=
    Matrix.of fun i j ↦ if i = 0 then 1 else if j = 0 then 1 else 2
  let A₂ : Matrix (Fin 2) (Fin 2) K :=
    Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else -2) else (if j = 0 then -1 else 2)
  have hfeas : ∃ x : Fin 2 → K, ∀ i, (A₁ *ᵥ x) i < 0 := by
    refine ⟨fun _ ↦ -1, fun i ↦ ?_⟩
    fin_cases i <;> norm_num [A₁, mulVec, dotProduct, Fin.sum_univ_two]
  have hcert : ∃ y : Fin 2 → K, A₂ᵀ *ᵥ y = 0 ∧ 0 ≤ y ∧ y ≠ 0 := by
    refine ⟨fun _ ↦ 1, funext fun j ↦ ?_, fun _ ↦ zero_le_one, fun h0 ↦ ?_⟩
    · fin_cases j <;> norm_num [A₂, mulVec, dotProduct, Fin.sum_univ_two]
    · exact one_ne_zero (congrFun h0 0)
  have hinfeas : ¬ ∃ x : Fin 2 → K, ∀ i, (A₂ *ᵥ x) i < 0 :=
    A₂.xor_exists_forall_mulVec_lt_zero.elim (fun h ↦ absurd hcert h.2) (fun h ↦ h.2)
  exact ⟨A₁, A₂, inferInstance, hfeas, hinfeas, hcert⟩

private lemma exists_nontrivial_mulVec_lt_zero_and_le_zero_separation_aux
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    ∃ (A₁ A₂ B : Matrix (Fin 2) (Fin 2) K),
      Nontrivial (Fin 2 → K) ∧
        (∃ x : Fin 2 → K, (∀ i, (A₁ *ᵥ x) i < 0) ∧ B *ᵥ x ≤ 0) ∧
        (∃ x : Fin 2 → K, ∀ i, (A₂ *ᵥ x) i < 0) ∧
        (∃ x : Fin 2 → K, x ≠ 0 ∧ B *ᵥ x ≤ 0) ∧
        (¬ ∃ x : Fin 2 → K, (∀ i, (A₂ *ᵥ x) i < 0) ∧ B *ᵥ x ≤ 0) ∧
        (∃ (y z : Fin 2 → K),
          A₂ᵀ *ᵥ y + Bᵀ *ᵥ z = 0 ∧ 0 ≤ y ∧ y ≠ 0 ∧ 0 ≤ z ∧ z ≠ 0) := by
  let A₁ : Matrix (Fin 2) (Fin 2) K :=
    Matrix.of fun i j ↦ if i = j then -2 else 1
  let A₂ : Matrix (Fin 2) (Fin 2) K :=
    Matrix.of fun i j ↦ if i = j then 2 else -1
  let B : Matrix (Fin 2) (Fin 2) K :=
    Matrix.of fun i j ↦ if i = j then -1 else 0
  have hjoint_feas : ∃ x : Fin 2 → K, (∀ i, (A₁ *ᵥ x) i < 0) ∧ B *ᵥ x ≤ 0 := by
    refine ⟨fun _ ↦ 1, fun i ↦ ?_, fun k ↦ ?_⟩
    · fin_cases i <;> norm_num [A₁, mulVec, dotProduct, Fin.sum_univ_two]
    · fin_cases k <;> norm_num [B, mulVec, dotProduct, Fin.sum_univ_two]
  have hA₂_feas : ∃ x : Fin 2 → K, ∀ i, (A₂ *ᵥ x) i < 0 := by
    refine ⟨fun _ ↦ -1, fun i ↦ ?_⟩
    fin_cases i <;> norm_num [A₂, mulVec, dotProduct, Fin.sum_univ_two]
  have hB_feas : ∃ x : Fin 2 → K, x ≠ 0 ∧ B *ᵥ x ≤ 0 := by
    refine ⟨fun _ ↦ 1, fun h0 ↦ one_ne_zero (congrFun h0 0), fun k ↦ ?_⟩
    fin_cases k <;> norm_num [B, mulVec, dotProduct, Fin.sum_univ_two]
  have hcert_full :
      ∃ (y z : Fin 2 → K),
        A₂ᵀ *ᵥ y + Bᵀ *ᵥ z = 0 ∧ 0 ≤ y ∧ y ≠ 0 ∧ 0 ≤ z ∧ z ≠ 0 := by
    refine ⟨fun _ ↦ 1, fun _ ↦ 1, funext fun j ↦ ?_,
      fun _ ↦ zero_le_one, fun h0 ↦ one_ne_zero (congrFun h0 0),
      fun _ ↦ zero_le_one, fun h0 ↦ one_ne_zero (congrFun h0 0)⟩
    fin_cases j <;>
      · simp only [Pi.add_apply, Pi.zero_apply, mulVec, dotProduct, transpose_apply,
          Fin.sum_univ_two]
        norm_num [A₂, B]
  have hcert_motzkin :
      ∃ (y z : Fin 2 → K), A₂ᵀ *ᵥ y + Bᵀ *ᵥ z = 0 ∧ 0 ≤ y ∧ y ≠ 0 ∧ 0 ≤ z := by
    obtain ⟨y, z, hsum, hy0, hyne, hz0, -⟩ := hcert_full
    exact ⟨y, z, hsum, hy0, hyne, hz0⟩
  have hinfeas : ¬ ∃ x : Fin 2 → K, (∀ i, (A₂ *ᵥ x) i < 0) ∧ B *ᵥ x ≤ 0 :=
    (A₂.xor_exists_forall_mulVec_lt_zero_and_le_zero B).elim
      (fun h ↦ absurd hcert_motzkin h.2) (fun h ↦ h.2)
  exact ⟨A₁, A₂, B, inferInstance, hjoint_feas, hA₂_feas, hB_feas, hinfeas, hcert_full⟩

/-- Concrete `Fin 2 → ℚ` primal and dual separation witness for Gordan's theorem of the
alternative: exhibits a feasible `2 × 2` rational strict system `∀ i, (A₁ *ᵥ x) i < 0` alongside an
infeasible `2 × 2` rational strict system `∀ i, (A₂ *ᵥ x) i < 0` certified by a nonzero nonnegative
multiplier `y : Fin 2 → ℚ` with `A₂ᵀ *ᵥ y = 0`. -/
theorem exists_nontrivial_mulVec_lt_zero_separation_rat :
    ∃ (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℚ),
      Nontrivial (Fin 2 → ℚ) ∧
        (∃ x : Fin 2 → ℚ, ∀ i, (A₁ *ᵥ x) i < 0) ∧
        (¬ ∃ x : Fin 2 → ℚ, ∀ i, (A₂ *ᵥ x) i < 0) ∧
        (∃ y : Fin 2 → ℚ, A₂ᵀ *ᵥ y = 0 ∧ 0 ≤ y ∧ y ≠ 0) :=
  exists_nontrivial_mulVec_lt_zero_separation_aux

/-- Concrete `Fin 2 → ℝ` primal and dual separation witness for Gordan's theorem of the
alternative: exhibits a feasible `2 × 2` real strict system `∀ i, (A₁ *ᵥ x) i < 0` alongside an
infeasible `2 × 2` real strict system `∀ i, (A₂ *ᵥ x) i < 0` certified by a nonzero nonnegative
multiplier `y : Fin 2 → ℝ` with `A₂ᵀ *ᵥ y = 0`. -/
theorem exists_nontrivial_mulVec_lt_zero_separation_real :
    ∃ (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ),
      Nontrivial (Fin 2 → ℝ) ∧
        (∃ x : Fin 2 → ℝ, ∀ i, (A₁ *ᵥ x) i < 0) ∧
        (¬ ∃ x : Fin 2 → ℝ, ∀ i, (A₂ *ᵥ x) i < 0) ∧
        (∃ y : Fin 2 → ℝ, A₂ᵀ *ᵥ y = 0 ∧ 0 ≤ y ∧ y ≠ 0) :=
  exists_nontrivial_mulVec_lt_zero_separation_aux

/-- Concrete `Fin 2 → ℚ` primal and dual separation witness for Motzkin's transposition theorem of
the alternative: exhibits a jointly feasible `2 × 2` rational mixed system
`(∀ i, (A₁ *ᵥ x) i < 0) ∧ B *ᵥ x ≤ 0` alongside a `2 × 2` rational pair `(A₂, B)` where
`∀ i, (A₂ *ᵥ x) i < 0` is feasible on its own and `B *ᵥ x ≤ 0` has a nonzero feasible point on its
own, yet the joint system is infeasible and certified by nonzero `y, z : Fin 2 → ℚ` with `0 ≤ y`,
`0 ≤ z`, and `A₂ᵀ *ᵥ y + Bᵀ *ᵥ z = 0`. -/
theorem exists_nontrivial_mulVec_lt_zero_and_le_zero_separation_rat :
    ∃ (A₁ A₂ B : Matrix (Fin 2) (Fin 2) ℚ),
      Nontrivial (Fin 2 → ℚ) ∧
        (∃ x : Fin 2 → ℚ, (∀ i, (A₁ *ᵥ x) i < 0) ∧ B *ᵥ x ≤ 0) ∧
        (∃ x : Fin 2 → ℚ, ∀ i, (A₂ *ᵥ x) i < 0) ∧
        (∃ x : Fin 2 → ℚ, x ≠ 0 ∧ B *ᵥ x ≤ 0) ∧
        (¬ ∃ x : Fin 2 → ℚ, (∀ i, (A₂ *ᵥ x) i < 0) ∧ B *ᵥ x ≤ 0) ∧
        (∃ (y z : Fin 2 → ℚ),
          A₂ᵀ *ᵥ y + Bᵀ *ᵥ z = 0 ∧ 0 ≤ y ∧ y ≠ 0 ∧ 0 ≤ z ∧ z ≠ 0) :=
  exists_nontrivial_mulVec_lt_zero_and_le_zero_separation_aux

/-- Concrete `Fin 2 → ℝ` primal and dual separation witness for Motzkin's transposition theorem of
the alternative: exhibits a jointly feasible `2 × 2` real mixed system
`(∀ i, (A₁ *ᵥ x) i < 0) ∧ B *ᵥ x ≤ 0` alongside a `2 × 2` real pair `(A₂, B)` where
`∀ i, (A₂ *ᵥ x) i < 0` is feasible on its own and `B *ᵥ x ≤ 0` has a nonzero feasible point on its
own, yet the joint system is infeasible and certified by nonzero `y, z : Fin 2 → ℝ` with `0 ≤ y`,
`0 ≤ z`, and `A₂ᵀ *ᵥ y + Bᵀ *ᵥ z = 0`. -/
theorem exists_nontrivial_mulVec_lt_zero_and_le_zero_separation_real :
    ∃ (A₁ A₂ B : Matrix (Fin 2) (Fin 2) ℝ),
      Nontrivial (Fin 2 → ℝ) ∧
        (∃ x : Fin 2 → ℝ, (∀ i, (A₁ *ᵥ x) i < 0) ∧ B *ᵥ x ≤ 0) ∧
        (∃ x : Fin 2 → ℝ, ∀ i, (A₂ *ᵥ x) i < 0) ∧
        (∃ x : Fin 2 → ℝ, x ≠ 0 ∧ B *ᵥ x ≤ 0) ∧
        (¬ ∃ x : Fin 2 → ℝ, (∀ i, (A₂ *ᵥ x) i < 0) ∧ B *ᵥ x ≤ 0) ∧
        (∃ (y z : Fin 2 → ℝ),
          A₂ᵀ *ᵥ y + Bᵀ *ᵥ z = 0 ∧ 0 ≤ y ∧ y ≠ 0 ∧ 0 ≤ z ∧ z ≠ 0) :=
  exists_nontrivial_mulVec_lt_zero_and_le_zero_separation_aux

end Witnesses

end Matrix
