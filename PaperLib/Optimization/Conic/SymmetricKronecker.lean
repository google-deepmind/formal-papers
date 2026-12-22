module

public import TauCeti.LinearAlgebra.Matrix.SchurComplement.Basic
public import PaperLib.Optimization.Conic.SymmFrobenius
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef

/-!
# Symmetric Vectorization, Symmetric Kronecker Products, Rank-One Square Roots, and Box Conjugates

This module develops foundational algebraic, spectral, and convex-analytic machinery for interior
point methods on symmetric cones and variable-metric conic optimization:

1. **Symmetric vectorization (`Matrix.UpperTriIdx`, `Matrix.svec`, `Matrix.svecInv`)**:
   the upper-triangular index set `UpperTriIdx n := { p : Fin n × Fin n // p.1 ≤ p.2 }` of
   cardinality `n * (n + 1) / 2`, the isometric symmetric vectorization `Matrix.svec` scaling
   off-diagonal entries by $\sqrt{2}$, its symmetric inverse `Matrix.svecInv`, the Frobenius trace
   isometry `Matrix.dotProduct_svec_eq_trace_mul`, and the bundled linear isometry equivalence
   `Matrix.SymmFrobenius.svecLinearIsometryEquiv` identifying `Matrix.SymmFrobenius (Fin n)` with
   `EuclideanSpace ℝ (UpperTriIdx n)`.
2. **Symmetric Kronecker product (`Matrix.symmKronecker`) and AHO spectral theorem**:
   the Alizadeh–Haeberly–Overton (1998) symmetric Kronecker product `G ⊗_s H` characterized by
   `(G ⊗_s H) *ᵥ A.svec = ((1 / 2 : ℝ) • (G * A * Hᵀ + H * A * Gᵀ)).svec` for symmetric `A`, its
   symmetry, transpose, identity, composition `(A ⊗_s A) * (B ⊗_s B) = (A * B) ⊗_s (A * B)`, and
   positive (semi)definiteness preservation, together with the AHO spectral theorem showing that an
   orthonormal eigenbasis of a symmetric matrix `W` induces an orthonormal eigenbasis
   `Matrix.svecBasis w` diagonalizing `W ⊗_s W` (eigenvalues `λ i * λ j`, `i ≤ j`) and
   `1 + W ⊗_s W` (eigenvalues `1 + λ i * λ j`).
3. **Rank-one square roots**:
   the closed-form symmetric positive-definite square root
   `Matrix.rankOneSqrt u α = 1 + (√(1 + α) - 1) • vecMulVec u u` of `1 + α • vecMulVec u u` for
   unit `u` and `α > -1` (plus the unnormalized contraction variant `Matrix.rankOneSubSqrt`).
   (Block Schur-complement inversion `Matrix.inv_fromBlocks₁₁_eq` / `Matrix.inv_fromBlocks₂₂_eq`
   is re-exported from `TauCeti.LinearAlgebra.Matrix.SchurComplement.Basic`.)
4. **Box constraints and Fenchel conjugates (`Set.boxSet`, `Set.boxConjugate`)**:
   coordinate boxes `[l, u]`, their convexity, support function / Fenchel conjugate
   `∑ i, max (l i * y i) (u i * y i)` with exact `sSup` attainment by the coordinatewise selector
   `Set.boxSupportArgmax`, sublinearity, and Fenchel–Young equality characterization.
5. **Nontrivial concrete witnesses**:
   explicit `Fin 2` witnesses for `svec`, `symmKronecker`, AHO eigenvalues, `rankOneSqrt`, and
   `boxConjugate` on nontrivial carriers.

## Main declarations

- `Matrix.UpperTriIdx`, `Matrix.card_upperTriIdx`, `Matrix.svec`, `Matrix.svecInv`,
  `Matrix.dotProduct_svec_eq_trace_mul`, `Matrix.svec_outerSelf_add`,
  `Matrix.SymmFrobenius.svecLinearEquiv`, `Matrix.SymmFrobenius.svecLinearIsometryEquiv`.
- `Matrix.symmKronecker`, `Matrix.symmKronecker_mulVec_svec`, `Matrix.symmKronecker_comm`,
  `Matrix.symmKronecker_transpose`, `Matrix.isSymm_symmKronecker_self`,
  `Matrix.symmKronecker_one_one`, `Matrix.symmKronecker_mul_self`,
  `Matrix.posSemidef_symmKronecker_self`, `Matrix.posDef_symmKronecker_self`.
- `Matrix.svecBasis`, `Matrix.orthonormal_svecBasis`, `Matrix.symmKronecker_mulVec_svecBasis`,
  `Matrix.one_add_symmKronecker_mulVec_svecBasis`, `Matrix.svecOrthonormalBasis`.
- `Matrix.rankOneSqrt`, `Matrix.isSymm_rankOneSqrt`, `Matrix.sq_rankOneSqrt`,
  `Matrix.posDef_rankOneSqrt`, `Matrix.rankOneSubSqrt`.
- `Set.boxSet`, `Set.convex_boxSet`, `Set.boxConjugate`, `Set.boxSupportArgmax`,
  `Set.dotProduct_le_boxConjugate`, `Set.boxConjugate_eq_sSup`,
  `Set.dotProduct_eq_boxConjugate_iff`.
-/

@[expose] public section

/-! ### 1. Symmetric vectorization (`UpperTriIdx`, `svec`, `svecInv`) -/

namespace Matrix

/-- Upper-triangular index pairs `(i, j)` with `i ≤ j` on `Fin n`. -/
abbrev UpperTriIdx (n : ℕ) : Type := { p : Fin n × Fin n // p.1 ≤ p.2 }

/-- Cardinality of `Matrix.UpperTriIdx n` is `n * (n + 1) / 2`. -/
theorem card_upperTriIdx (n : ℕ) : Fintype.card (UpperTriIdx n) = n * (n + 1) / 2 := by
  have h1 : Fintype.card (UpperTriIdx n) =
      (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≤ p.2)).card :=
    Fintype.card_subtype _
  have h2 : (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≤ p.2)).card =
      ∑ j : Fin n, (j.val + 1) := by
    have hbi : Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≤ p.2) =
        (Finset.univ.sigma (fun j : Fin n ↦ Finset.univ.filter (fun i : Fin n ↦ i ≤ j))).map
          ⟨fun x ↦ (x.2, x.1), fun a b h ↦ by
            cases a; cases b; simp only [Prod.mk.injEq] at h
            exact Sigma.ext h.2 (heq_of_eq h.1)⟩ := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_sigma]
      exact ⟨fun hij ↦ ⟨⟨j, i⟩, hij, rfl⟩, by rintro ⟨⟨a, b⟩, hba, hab⟩; cases hab; exact hba⟩
    rw [hbi, Finset.card_map, Finset.card_sigma]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hbij : (Finset.univ.filter (fun i : Fin n ↦ i ≤ j)).card =
      (Finset.range (j.val + 1)).card :=
      Finset.card_bij (fun i _ ↦ i.val)
        (fun i hi ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hi).2))
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun k hk ↦ ⟨⟨k, lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) j.isLt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)⟩,
          rfl⟩)
    rw [hbij, Finset.card_range]
  have h3 : (∑ j : Fin n, (j.val + 1)) = n * (n + 1) / 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ k + 1) n]
    clear h1 h2
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      have hmul : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
      rw [hmul, Nat.add_mul_div_left _ _ zero_lt_two]
  exact h1.trans (h2.trans h3)

/-- Symmetric vectorization $\mathrm{svec}(A) \in \mathbb{R}^{\mathtt{UpperTriIdx}(n)}$ storing
diagonal entries `A i i` and off-diagonal entries `√2 * A i j` (`i < j`). -/
noncomputable def svec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : UpperTriIdx n → ℝ :=
  fun u ↦ if u.val.1 = u.val.2 then A u.val.1 u.val.2 else √2 * A u.val.1 u.val.2

/-- Definitional formula for `Matrix.svec`. -/
lemma svec_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    A.svec = fun u ↦ if u.val.1 = u.val.2 then A u.val.1 u.val.2 else √2 * A u.val.1 u.val.2 := rfl

@[simp, grind =] lemma svec_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (u : UpperTriIdx n) :
    A.svec u = if u.val.1 = u.val.2 then A u.val.1 u.val.2 else √2 * A u.val.1 u.val.2 := rfl

/-- Diagonal entry formula for `Matrix.svec`. -/
lemma svec_apply_diag {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    A.svec ⟨(i, i), le_rfl⟩ = A i i := by simp

/-- Strictly upper-triangular entry formula for `Matrix.svec`. -/
lemma svec_apply_of_lt {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {i j : Fin n} (hij : i < j) :
    A.svec ⟨(i, j), hij.le⟩ = √2 * A i j := by
  simp [hij.ne]

/-- Inverse symmetric vectorization $\mathrm{svec}^{-1}(v) \in \mathbb{S}^n$, placing `v (i, i)` on
the diagonal and `v (min i j, max i j) / √2` off the diagonal. -/
noncomputable def svecInv {n : ℕ} (v : UpperTriIdx n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if i = j then v ⟨(i, i), le_rfl⟩
    else if hlt : i ≤ j then v ⟨(i, j), hlt⟩ / √2
    else v ⟨(j, i), le_of_not_ge hlt⟩ / √2

/-- Definitional formula for `Matrix.svecInv`. -/
lemma svecInv_def {n : ℕ} (v : UpperTriIdx n → ℝ) :
    svecInv v = Matrix.of fun i j ↦
      if i = j then v ⟨(i, i), le_rfl⟩
      else if hlt : i ≤ j then v ⟨(i, j), hlt⟩ / √2
      else v ⟨(j, i), le_of_not_ge hlt⟩ / √2 := rfl

@[simp] lemma svecInv_apply_diag {n : ℕ} (v : UpperTriIdx n → ℝ) (i : Fin n) :
    svecInv v i i = v ⟨(i, i), le_rfl⟩ := by simp [svecInv_def]

/-- Strictly upper-triangular entry formula for `Matrix.svecInv`. -/
lemma svecInv_apply_of_lt {n : ℕ} (v : UpperTriIdx n → ℝ) {i j : Fin n} (hij : i < j) :
    svecInv v i j = v ⟨(i, j), hij.le⟩ / √2 := by
  simp [svecInv_def, hij.ne, hij.le]

/-- Strictly lower-triangular entry formula for `Matrix.svecInv`. -/
lemma svecInv_apply_of_gt {n : ℕ} (v : UpperTriIdx n → ℝ) {i j : Fin n} (hij : j < i) :
    svecInv v i j = v ⟨(j, i), hij.le⟩ / √2 := by
  simp [svecInv_def, hij.ne', not_le.mpr hij]

/-- Every matrix `Matrix.svecInv v` is symmetric. -/
theorem isSymm_svecInv {n : ℕ} (v : UpperTriIdx n → ℝ) : (svecInv v).IsSymm := by
  ext i j
  simp only [transpose_apply]
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · rw [svecInv_apply_of_gt v hlt, svecInv_apply_of_lt v hlt]
  · rfl
  · rw [svecInv_apply_of_lt v hgt, svecInv_apply_of_gt v hgt]

@[simp] lemma svec_zero {n : ℕ} : (0 : Matrix (Fin n) (Fin n) ℝ).svec = 0 := by
  ext u; simp

@[simp] lemma svec_add {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    (A + B).svec = A.svec + B.svec := by
  ext u
  simp only [svec_apply, Matrix.add_apply, Pi.add_apply]
  split_ifs <;> ring

@[simp] lemma svec_sub {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    (A - B).svec = A.svec - B.svec := by
  ext u
  simp only [svec_apply, Matrix.sub_apply, Pi.sub_apply]
  split_ifs <;> ring

@[simp] lemma svec_neg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : (-A).svec = -A.svec := by
  ext u
  simp only [svec_apply, Matrix.neg_apply, Pi.neg_apply]
  split_ifs <;> ring

@[simp] lemma svec_smul {n : ℕ} (c : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    (c • A).svec = c • A.svec := by
  ext u
  simp only [svec_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

@[simp] lemma svec_sum {ι : Type*} {n : ℕ} (s : Finset ι) (f : ι → Matrix (Fin n) (Fin n) ℝ) :
    (∑ k ∈ s, f k).svec = ∑ k ∈ s, (f k).svec := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

@[simp] lemma svecInv_zero {n : ℕ} : svecInv (0 : UpperTriIdx n → ℝ) = 0 := by
  ext i j
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · simp [svecInv_apply_of_lt _ hlt]
  · simp
  · simp [svecInv_apply_of_gt _ hgt]

@[simp] lemma svecInv_add {n : ℕ} (u v : UpperTriIdx n → ℝ) :
    svecInv (u + v) = svecInv u + svecInv v := by
  ext i j
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · simp [svecInv_apply_of_lt _ hlt, add_div]
  · simp
  · simp [svecInv_apply_of_gt _ hgt, add_div]

@[simp] lemma svecInv_sub {n : ℕ} (u v : UpperTriIdx n → ℝ) :
    svecInv (u - v) = svecInv u - svecInv v := by
  ext i j
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · simp [svecInv_apply_of_lt _ hlt, sub_div]
  · simp
  · simp [svecInv_apply_of_gt _ hgt, sub_div]

@[simp] lemma svecInv_neg {n : ℕ} (v : UpperTriIdx n → ℝ) :
    svecInv (-v) = -svecInv v := by
  ext i j
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · simp [svecInv_apply_of_lt _ hlt, neg_div]
  · simp
  · simp [svecInv_apply_of_gt _ hgt, neg_div]

@[simp] lemma svecInv_smul {n : ℕ} (c : ℝ) (v : UpperTriIdx n → ℝ) :
    svecInv (c • v) = c • svecInv v := by
  ext i j
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · simp [svecInv_apply_of_lt _ hlt, mul_div_assoc]
  · simp
  · simp [svecInv_apply_of_gt _ hgt, mul_div_assoc]

/-- `Matrix.svec` is left-inverse to `Matrix.svecInv`. -/
@[simp] theorem svec_svecInv {n : ℕ} (v : UpperTriIdx n → ℝ) : (svecInv v).svec = v := by
  have hrt : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  ext ⟨⟨i, j⟩, hij⟩
  rcases eq_or_lt_of_le (show i ≤ j from hij) with rfl | hlt
  · simp
  · rw [svec_apply_of_lt _ hlt, svecInv_apply_of_lt _ hlt, mul_div_cancel₀ _ hrt]

/-- `Matrix.svecInv` is left-inverse to `Matrix.svec` on symmetric matrices. -/
theorem svecInv_svec {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    svecInv A.svec = A := by
  have hrt : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  ext i j
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · rw [svecInv_apply_of_lt _ hlt, svec_apply_of_lt _ hlt, mul_div_cancel_left₀ _ hrt]
  · simp
  · rw [svecInv_apply_of_gt _ hgt, svec_apply_of_lt _ hgt, mul_div_cancel_left₀ _ hrt,
      hA.apply i j]

/-- Injectivity of `Matrix.svec` on symmetric matrices. -/
theorem svec_injective_of_isSymm {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) (h : A.svec = B.svec) : A = B := by
  rw [← svecInv_svec hA, ← svecInv_svec hB, h]

/-- **Frobenius trace isometry of `Matrix.svec`**: for symmetric `A, B : Matrix (Fin n) (Fin n) ℝ`,
`A.svec ⬝ᵥ B.svec = (A * B).trace`. -/
theorem dotProduct_svec_eq_trace_mul {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) :
    A.svec ⬝ᵥ B.svec = (A * B).trace := by
  have hsq2 : (√2 : ℝ) * √2 = 2 := Real.mul_self_sqrt zero_le_two
  have htr : (A * B).trace = ∑ p : Fin n × Fin n, A p.1 p.2 * B p.1 p.2 := by
    rw [trace, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hB.apply j i]
  rw [htr, dotProduct]
  have hsub : (∑ u : UpperTriIdx n, A.svec u * B.svec u) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≤ p.2),
        (if p.1 = p.2 then A p.1 p.2 * B p.1 p.2 else 2 * (A p.1 p.2 * B p.1 p.2)) := by
    let g : Fin n × Fin n → ℝ := fun p ↦
      if p.1 = p.2 then A p.1 p.2 * B p.1 p.2 else 2 * (A p.1 p.2 * B p.1 p.2)
    have h1 : (∑ u : UpperTriIdx n, A.svec u * B.svec u) = ∑ u : UpperTriIdx n, g u.val := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      simp only [svec_apply, g]
      split_ifs with h
      · rfl
      · calc (√2 * A u.val.1 u.val.2) * (√2 * B u.val.1 u.val.2)
          _ = (√2 * √2) * (A u.val.1 u.val.2 * B u.val.1 u.val.2) := by ring
          _ = 2 * (A u.val.1 u.val.2 * B u.val.1 u.val.2) := by rw [hsq2]
    rw [h1]
    exact (Finset.sum_subtype (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≤ p.2))
      (fun p ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ p))) g).symm
  rw [hsub]
  let S_eq := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 = p.2)
  let S_lt := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)
  let S_gt := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.2 < p.1)
  have hpart_le : Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≤ p.2) = S_eq ∪ S_lt := by
    ext ⟨i, j⟩; simp [S_eq, S_lt, le_iff_eq_or_lt]
  have hdisj_el : Disjoint S_eq S_lt := by
    rw [Finset.disjoint_filter]; intro p _ heq hlt; exact hlt.ne heq
  have hpart_all : (Finset.univ : Finset (Fin n × Fin n)) = (S_eq ∪ S_lt) ∪ S_gt := by
    ext ⟨i, j⟩
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff,
      S_eq, S_lt, S_gt]
    rcases lt_trichotomy i j with h | h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
  have hdisj_all : Disjoint (S_eq ∪ S_lt) S_gt := by
    rw [Finset.disjoint_union_left]
    refine ⟨?_, ?_⟩
    · rw [Finset.disjoint_filter]; intro p _ heq hgt; exact hgt.ne' heq
    · rw [Finset.disjoint_filter]; intro p _ hlt hgt; exact lt_asymm hlt hgt
  have hswap : ∑ p ∈ S_gt, A p.1 p.2 * B p.1 p.2 = ∑ p ∈ S_lt, A p.1 p.2 * B p.1 p.2 := by
    refine Finset.sum_bij (fun p _ ↦ (p.2, p.1))
      (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
      (fun a _ b _ h ↦ by cases a; cases b; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1)
      (fun q hq ↦ ⟨(q.2, q.1),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩, rfl⟩)
      (fun p _ ↦ ?_)
    rw [hA.apply p.1 p.2, hB.apply p.1 p.2]
  rw [hpart_le, Finset.sum_union hdisj_el]
  have hsum_eq : ∑ p ∈ S_eq, (if p.1 = p.2 then A p.1 p.2 * B p.1 p.2
      else 2 * (A p.1 p.2 * B p.1 p.2)) = ∑ p ∈ S_eq, A p.1 p.2 * B p.1 p.2 :=
    Finset.sum_congr rfl fun p hp ↦ by simp [(Finset.mem_filter.mp hp).2]
  have hsum_lt : ∑ p ∈ S_lt, (if p.1 = p.2 then A p.1 p.2 * B p.1 p.2
      else 2 * (A p.1 p.2 * B p.1 p.2)) = 2 * ∑ p ∈ S_lt, A p.1 p.2 * B p.1 p.2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p hp ↦ by simp [(Finset.mem_filter.mp hp).2.ne]
  rw [hsum_eq, hsum_lt, hpart_all, Finset.sum_union hdisj_all, Finset.sum_union hdisj_el, hswap]
  ring

/-- Inner product of `svec (1)` with `v` recovers `(svecInv v).trace`. -/
theorem dotProduct_svec_one_eq_trace_svecInv {n : ℕ} (v : UpperTriIdx n → ℝ) :
    (1 : Matrix (Fin n) (Fin n) ℝ).svec ⬝ᵥ v = (svecInv v).trace := by
  conv_lhs => rw [← svec_svecInv v]
  rw [dotProduct_svec_eq_trace_mul isSymm_one (isSymm_svecInv v), Matrix.one_mul]

/-- Explicit formula for `svec (vecMulVec u v + vecMulVec v u)`. -/
theorem svec_outerSelf_add {n : ℕ} (u v : Fin n → ℝ) (idx : UpperTriIdx n) :
    (vecMulVec u v + vecMulVec v u).svec idx =
      if idx.val.1 = idx.val.2 then 2 * (u idx.val.1 * v idx.val.1)
      else √2 * (u idx.val.1 * v idx.val.2 + v idx.val.1 * u idx.val.2) := by
  simp only [svec_apply, Matrix.add_apply, vecMulVec_apply]
  split_ifs with h
  · rw [h]; ring
  · rfl

/-- Bundled `ℝ`-linear equivalence between `Matrix.SymmFrobenius (Fin n)` and
`UpperTriIdx n → ℝ` given by `Matrix.svec` and `Matrix.svecInv`. -/
noncomputable def SymmFrobenius.svecLinearEquiv (n : ℕ) :
    SymmFrobenius (Fin n) ≃ₗ[ℝ] (UpperTriIdx n → ℝ) where
  toFun X := X.toMatrix.svec
  invFun v := SymmFrobenius.ofIsSymm (svecInv v) (isSymm_svecInv v)
  map_add' X Y := by simp
  map_smul' c X := by simp
  left_inv X := by
    apply SymmFrobenius.toMatrix_injective
    simpa only [SymmFrobenius.toMatrix_ofIsSymm] using svecInv_svec X.isSymm_toMatrix
  right_inv v := by simp

/-- Definitional formula for `Matrix.SymmFrobenius.svecLinearEquiv`. -/
lemma SymmFrobenius.svecLinearEquiv_def (n : ℕ) (X : SymmFrobenius (Fin n)) :
    SymmFrobenius.svecLinearEquiv n X = X.toMatrix.svec := rfl

@[simp, grind =] lemma SymmFrobenius.svecLinearEquiv_apply {n : ℕ} (X : SymmFrobenius (Fin n)) :
    SymmFrobenius.svecLinearEquiv n X = X.toMatrix.svec := rfl

@[simp, grind =] lemma SymmFrobenius.svecLinearEquiv_symm_apply {n : ℕ} (v : UpperTriIdx n → ℝ) :
    ((SymmFrobenius.svecLinearEquiv n).symm v).toMatrix = svecInv v := rfl

/-- Bundled linear isometry equivalence identifying the Frobenius Hilbert space
`Matrix.SymmFrobenius (Fin n)` with `EuclideanSpace ℝ (UpperTriIdx n)`. -/
noncomputable def SymmFrobenius.svecLinearIsometryEquiv (n : ℕ) :
    SymmFrobenius (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (UpperTriIdx n) where
  toLinearEquiv := (SymmFrobenius.svecLinearEquiv n).trans (WithLp.linearEquiv 2 ℝ _).symm
  norm_map' X := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), SymmFrobenius.norm_sq_eq_trace_sq,
      EuclideanSpace.norm_sq_eq]
    have hdot := dotProduct_svec_eq_trace_mul X.isSymm_toMatrix X.isSymm_toMatrix
    rw [← hdot, dotProduct]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    change ‖X.toMatrix.svec u‖ ^ 2 = X.toMatrix.svec u * X.toMatrix.svec u
    rw [Real.norm_eq_abs, sq_abs, sq]

/-- Definitional formula for `Matrix.SymmFrobenius.svecLinearIsometryEquiv`. -/
lemma SymmFrobenius.svecLinearIsometryEquiv_def (n : ℕ) (X : SymmFrobenius (Fin n)) :
    (SymmFrobenius.svecLinearIsometryEquiv n X).ofLp = X.toMatrix.svec := rfl

@[simp, grind =] lemma SymmFrobenius.svecLinearIsometryEquiv_apply {n : ℕ}
    (X : SymmFrobenius (Fin n)) :
    (SymmFrobenius.svecLinearIsometryEquiv n X).ofLp = X.toMatrix.svec := rfl

@[simp, grind =] lemma SymmFrobenius.svecLinearIsometryEquiv_symm_apply {n : ℕ}
    (v : EuclideanSpace ℝ (UpperTriIdx n)) :
    ((SymmFrobenius.svecLinearIsometryEquiv n).symm v).toMatrix = svecInv v.ofLp := rfl

/-! ### 2. Symmetric Kronecker product (`symmKronecker`) and AHO spectral theorem -/

/-- The Alizadeh–Haeberly–Overton symmetric Kronecker product `G ⊗_s H` as a matrix on
`UpperTriIdx n`, defined columnwise via its action on `svecInv (Pi.single v 1)`. -/
noncomputable def symmKronecker {n : ℕ} (G H : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (UpperTriIdx n) (UpperTriIdx n) ℝ :=
  Matrix.of fun u v ↦
    ((1 / 2 : ℝ) • (G * svecInv (Pi.single v 1) * Hᵀ + H * svecInv (Pi.single v 1) * Gᵀ)).svec u

/-- Definitional entry formula for `Matrix.symmKronecker`. -/
lemma symmKronecker_def {n : ℕ} (G H : Matrix (Fin n) (Fin n) ℝ) :
    symmKronecker G H = Matrix.of fun u v ↦
      ((1 / 2 : ℝ) •
        (G * svecInv (Pi.single v 1) * Hᵀ + H * svecInv (Pi.single v 1) * Gᵀ)).svec u := rfl

@[simp] lemma symmKronecker_apply {n : ℕ} (G H : Matrix (Fin n) (Fin n) ℝ)
    (u v : UpperTriIdx n) :
    symmKronecker G H u v =
      ((1 / 2 : ℝ) •
        (G * svecInv (Pi.single v 1) * Hᵀ + H * svecInv (Pi.single v 1) * Gᵀ)).svec u := rfl

/-- Action of `Matrix.symmKronecker G H` on an arbitrary vector `v : UpperTriIdx n → ℝ`. -/
theorem symmKronecker_mulVec {n : ℕ} (G H : Matrix (Fin n) (Fin n) ℝ) (v : UpperTriIdx n → ℝ) :
    symmKronecker G H *ᵥ v =
      ((1 / 2 : ℝ) • (G * svecInv v * Hᵀ + H * svecInv v * Gᵀ)).svec := by
  have hv : v = ∑ k : UpperTriIdx n, v k • Pi.single k (1 : ℝ) := by
    ext u
    simp [Finset.sum_apply, Pi.single_apply]
  have hsvecInv_sum : svecInv v = ∑ k : UpperTriIdx n, v k • svecInv (Pi.single k (1 : ℝ)) := by
    conv_lhs => rw [hv]
    have hsum : ∀ (s : Finset (UpperTriIdx n)) (f : UpperTriIdx n → UpperTriIdx n → ℝ),
        svecInv (∑ k ∈ s, f k) = ∑ k ∈ s, svecInv (f k) := by
      intro s f
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha, ih]
    rw [hsum]
    exact Finset.sum_congr rfl fun k _ ↦ svecInv_smul (v k) _
  ext u
  rw [mulVec, dotProduct]
  have hlin : ((1 / 2 : ℝ) • (G * svecInv v * Hᵀ + H * svecInv v * Gᵀ)).svec u =
      ∑ k : UpperTriIdx n,
        v k * ((1 / 2 : ℝ) •
          (G * svecInv (Pi.single k 1) * Hᵀ + H * svecInv (Pi.single k 1) * Gᵀ)).svec u := by
    rw [hsvecInv_sum, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul,
      ← Finset.sum_add_distrib, Finset.smul_sum, svec_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsm : (1 / 2 : ℝ) • (G * (v k • svecInv (Pi.single k 1)) * Hᵀ +
        H * (v k • svecInv (Pi.single k 1)) * Gᵀ) =
        v k • ((1 / 2 : ℝ) •
          (G * svecInv (Pi.single k 1) * Hᵀ + H * svecInv (Pi.single k 1) * Gᵀ)) := by
      simp only [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, smul_comm (1 / 2 : ℝ) (v k)]
    rw [hsm, svec_smul, Pi.smul_apply, smul_eq_mul]
  rw [hlin]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [symmKronecker_apply, mul_comm]

/-- Defining action identity of the symmetric Kronecker product on symmetric matrices:
`(G ⊗_s H) *ᵥ A.svec = ((1 / 2 : ℝ) • (G * A * Hᵀ + H * A * Gᵀ)).svec`. -/
theorem symmKronecker_mulVec_svec {n : ℕ} (G H : Matrix (Fin n) (Fin n) ℝ)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    symmKronecker G H *ᵥ A.svec = ((1 / 2 : ℝ) • (G * A * Hᵀ + H * A * Gᵀ)).svec := by
  rw [symmKronecker_mulVec, svecInv_svec hA]

/-- Action of `G ⊗_s G` on a symmetric matrix `A`: `(G ⊗_s G) *ᵥ A.svec = (G * A * Gᵀ).svec`. -/
theorem symmKronecker_self_mulVec_svec {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    symmKronecker G G *ᵥ A.svec = (G * A * Gᵀ).svec := by
  rw [symmKronecker_mulVec_svec G G hA, ← two_smul ℝ (G * A * Gᵀ), smul_smul]
  norm_num

/-- Action of `G ⊗_s G` on `svec 1`: `(G ⊗_s G) *ᵥ (1).svec = (G * Gᵀ).svec`. -/
theorem symmKronecker_self_mulVec_svec_one {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) :
    symmKronecker G G *ᵥ (1 : Matrix (Fin n) (Fin n) ℝ).svec = (G * Gᵀ).svec := by
  rw [symmKronecker_self_mulVec_svec G isSymm_one, Matrix.mul_one]

/-- Commutativity of the symmetric Kronecker product: `G ⊗_s H = H ⊗_s G`. -/
theorem symmKronecker_comm {n : ℕ} (G H : Matrix (Fin n) (Fin n) ℝ) :
    symmKronecker G H = symmKronecker H G := by
  ext u v
  simp only [symmKronecker_apply, add_comm]

/-- Helper: `(1/2) • (G * A * Hᵀ + H * A * Gᵀ)` is symmetric whenever `A` is symmetric. -/
private lemma isSymm_half_sandwich {n : ℕ} (G H : Matrix (Fin n) (Fin n) ℝ)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    ((1 / 2 : ℝ) • (G * A * Hᵀ + H * A * Gᵀ)).IsSymm := by
  rw [IsSymm, transpose_smul, transpose_add, transpose_mul, transpose_mul, transpose_mul,
    transpose_mul, transpose_transpose, transpose_transpose, hA.eq, Matrix.mul_assoc,
    Matrix.mul_assoc, add_comm]

/-- Transpose of the symmetric Kronecker product: `(G ⊗_s H)ᵀ = Gᵀ ⊗_s Hᵀ`. -/
theorem symmKronecker_transpose {n : ℕ} (G H : Matrix (Fin n) (Fin n) ℝ) :
    (symmKronecker G H)ᵀ = symmKronecker Gᵀ Hᵀ := by
  have hbil : ∀ u v : UpperTriIdx n → ℝ,
      u ⬝ᵥ (symmKronecker G H *ᵥ v) = (symmKronecker Gᵀ Hᵀ *ᵥ u) ⬝ᵥ v := by
    intro u v
    set U := svecInv u
    set V := svecInv v
    have hU : U.IsSymm := isSymm_svecInv u
    have hV : V.IsSymm := isSymm_svecInv v
    rw [symmKronecker_mulVec, symmKronecker_mulVec]
    conv_lhs => rw [← svec_svecInv u]
    conv_rhs => rw [← svec_svecInv v]
    rw [dotProduct_svec_eq_trace_mul hU (isSymm_half_sandwich G H hV),
      dotProduct_svec_eq_trace_mul (isSymm_half_sandwich Gᵀ Hᵀ hU) hV]
    simp only [Matrix.mul_smul, Matrix.smul_mul, trace_smul, Matrix.mul_add, Matrix.add_mul,
      trace_add, transpose_transpose]
    congr 1
    have h1 : (U * (G * V * Hᵀ)).trace = (Gᵀ * U * H * V).trace := by
      have hsymm : (U * (G * V * Hᵀ))ᵀ = H * V * Gᵀ * U := by
        rw [transpose_mul, transpose_mul, transpose_mul, transpose_transpose, hU.eq, hV.eq]
        simp only [Matrix.mul_assoc]
      calc (U * (G * V * Hᵀ)).trace
        _ = (U * (G * V * Hᵀ))ᵀ.trace := (trace_transpose _).symm
        _ = (H * V * Gᵀ * U).trace := by rw [hsymm]
        _ = (Gᵀ * U * (H * V)).trace := by
            rw [Matrix.mul_assoc (H * V), trace_mul_comm]
        _ = (Gᵀ * U * H * V).trace := by simp only [Matrix.mul_assoc]
    have h2 : (U * (H * V * Gᵀ)).trace = (Hᵀ * U * G * V).trace := by
      have hsymm : (U * (H * V * Gᵀ))ᵀ = G * V * Hᵀ * U := by
        rw [transpose_mul, transpose_mul, transpose_mul, transpose_transpose, hU.eq, hV.eq]
        simp only [Matrix.mul_assoc]
      calc (U * (H * V * Gᵀ)).trace
        _ = (U * (H * V * Gᵀ))ᵀ.trace := (trace_transpose _).symm
        _ = (G * V * Hᵀ * U).trace := by rw [hsymm]
        _ = (Hᵀ * U * (G * V)).trace := by
            rw [Matrix.mul_assoc (G * V), trace_mul_comm]
        _ = (Hᵀ * U * G * V).trace := by simp only [Matrix.mul_assoc]
    rw [h1, h2]
  ext i j
  have h := hbil (Pi.single j 1) (Pi.single i 1)
  have hlhs : Pi.single j (1 : ℝ) ⬝ᵥ (symmKronecker G H *ᵥ Pi.single i 1) =
      symmKronecker G H j i := by
    simp [single_dotProduct, mulVec_single]
  have hrhs : (symmKronecker Gᵀ Hᵀ *ᵥ Pi.single j 1) ⬝ᵥ Pi.single i (1 : ℝ) =
      symmKronecker Gᵀ Hᵀ i j := by
    simp [dotProduct_single, mulVec_single]
  rw [hlhs, hrhs] at h
  exact h

/-- Symmetry of `W ⊗_s W` whenever `W` is symmetric. -/
theorem isSymm_symmKronecker_self {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsSymm) :
    (symmKronecker W W).IsSymm := by
  rw [IsSymm, symmKronecker_transpose, hW.eq]

/-- Identity law: `1 ⊗_s 1 = 1`. -/
@[simp] theorem symmKronecker_one_one {n : ℕ} :
    symmKronecker (1 : Matrix (Fin n) (Fin n) ℝ) 1 = 1 := by
  ext u v
  have hhalf : (1 / 2 : ℝ) •
      ((1 : Matrix (Fin n) (Fin n) ℝ) * svecInv (Pi.single v 1) * (1 : Matrix (Fin n) (Fin n) ℝ)ᵀ +
        (1 : Matrix (Fin n) (Fin n) ℝ) * svecInv (Pi.single v 1) *
          (1 : Matrix (Fin n) (Fin n) ℝ)ᵀ) =
      svecInv (Pi.single v 1) := by
    rw [transpose_one, Matrix.one_mul, Matrix.mul_one, ← two_smul ℝ (svecInv (Pi.single v 1)),
      smul_smul]
    norm_num
  rw [symmKronecker_apply, hhalf, svec_svecInv, Matrix.one_apply, Pi.single_apply, eq_comm]

/-- Multiplicativity on diagonal symmetric Kronecker squares:
`(A ⊗_s A) * (B ⊗_s B) = (A * B) ⊗_s (A * B)`. -/
theorem symmKronecker_mul_self {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    symmKronecker A A * symmKronecker B B = symmKronecker (A * B) (A * B) := by
  apply ext_of_mulVec_single
  intro v
  rw [← mulVec_mulVec]
  set M := svecInv (Pi.single v (1 : ℝ))
  have hM : M.IsSymm := isSymm_svecInv _
  have hBM : (B * M * Bᵀ).IsSymm := by
    rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hM.eq, Matrix.mul_assoc]
  have hsingle : Pi.single v (1 : ℝ) = M.svec := (svec_svecInv _).symm
  rw [hsingle, symmKronecker_self_mulVec_svec B hM, symmKronecker_self_mulVec_svec A hBM,
    symmKronecker_self_mulVec_svec (A * B) hM, transpose_mul]
  simp only [Matrix.mul_assoc]

/-- Quadratic form identity for `W ⊗_s W`: for symmetric `W`,
`v ⬝ᵥ ((W ⊗_s W) *ᵥ v) = (W * svecInv v * W * svecInv v).trace`. -/
theorem dotProduct_symmKronecker_self_mulVec {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.IsSymm) (v : UpperTriIdx n → ℝ) :
    v ⬝ᵥ (symmKronecker W W *ᵥ v) = (svecInv v * (W * svecInv v * W)).trace := by
  have hV : (svecInv v).IsSymm := isSymm_svecInv v
  have hWV : (W * svecInv v * Wᵀ).IsSymm := by
    rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hV.eq, Matrix.mul_assoc]
  conv_lhs => rw [← svec_svecInv v]
  rw [symmKronecker_self_mulVec_svec W hV, dotProduct_svec_eq_trace_mul hV hWV, hW.eq]

private lemma trace_symm_mul_sq_eq_conjTranspose_mul_self {n : ℕ}
    {V R : Matrix (Fin n) (Fin n) ℝ} (hV : V.IsSymm) (hR : R.IsHermitian) :
    (V * (R * R * V * (R * R))).trace = ((R * V * R)ᴴ * (R * V * R)).trace := by
  rw [conjTranspose_mul, conjTranspose_mul, hR.eq, (isHermitian_iff_isSymm.mpr hV).eq]
  have h1 : V * (R * R * V * (R * R)) = (V * R * R * V * R) * R := by
    simp only [Matrix.mul_assoc]
  have h2 : R * (V * R * R * V * R) = R * (V * R) * (R * V * R) := by
    simp only [Matrix.mul_assoc]
  rw [h1, trace_mul_comm, h2]

/-- Positive semidefiniteness preservation: if `W.PosSemidef`, then `(W ⊗_s W).PosSemidef`. -/
theorem posSemidef_symmKronecker_self {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.PosSemidef) : (symmKronecker W W).PosSemidef := by
  have hWsymm : W.IsSymm := isHermitian_iff_isSymm.mp hW.isHermitian
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_iff_isSymm.mpr (isSymm_symmKronecker_self hWsymm)) fun v ↦ ?_
  rw [star_trivial, dotProduct_symmKronecker_self_mulVec hWsymm]
  have hV : (svecInv v).IsSymm := isSymm_svecInv v
  open scoped MatrixOrder in
  let R := CFC.sqrt W
  have hR : R.IsHermitian := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg W)).isHermitian
  have hRR : R * R = W := CFC.sqrt_mul_sqrt_self W hW.nonneg
  rw [← hRR, trace_symm_mul_sq_eq_conjTranspose_mul_self hV hR]
  exact (posSemidef_conjTranspose_mul_self (R * svecInv v * R)).trace_nonneg

/-- Positive definiteness preservation: if `W.PosDef`, then `(W ⊗_s W).PosDef`. -/
theorem posDef_symmKronecker_self {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.PosDef) : (symmKronecker W W).PosDef := by
  have hWsymm : W.IsSymm := isHermitian_iff_isSymm.mp hW.isHermitian
  refine PosDef.of_dotProduct_mulVec_pos
    (isHermitian_iff_isSymm.mpr (isSymm_symmKronecker_self hWsymm)) fun v hv ↦ ?_
  rw [star_trivial, dotProduct_symmKronecker_self_mulVec hWsymm]
  have hV : (svecInv v).IsSymm := isSymm_svecInv v
  open scoped MatrixOrder in
  let R := CFC.sqrt W
  have hR : R.IsHermitian := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg W)).isHermitian
  have hRR : R * R = W := CFC.sqrt_mul_sqrt_self W hW.posSemidef.nonneg
  have hM_ne : R * svecInv v * R ≠ 0 := by
    intro h0
    have hW_unit : IsUnit W := hW.isUnit
    have hR_unit : IsUnit R := by
      have hdet : IsUnit (R * R).det := by rw [hRR]; exact (isUnit_iff_isUnit_det W).mp hW_unit
      rw [det_mul] at hdet
      exact (isUnit_iff_isUnit_det R).mpr (isUnit_of_mul_isUnit_left hdet)
    obtain ⟨uR, huR⟩ := hR_unit
    have hV0 : svecInv v = 0 := by
      have h1 : (↑uR⁻¹ : Matrix (Fin n) (Fin n) ℝ) * (R * svecInv v * R) *
          (↑uR⁻¹ : Matrix (Fin n) (Fin n) ℝ) = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]
      rw [← huR] at h1
      calc svecInv v = (↑uR⁻¹ * ↑uR : Matrix (Fin n) (Fin n) ℝ) * svecInv v * (↑uR * ↑uR⁻¹) := by
            rw [Units.inv_mul, Units.mul_inv, Matrix.one_mul, Matrix.mul_one]
        _ = (↑uR⁻¹ : Matrix (Fin n) (Fin n) ℝ) * (↑uR * svecInv v * ↑uR) * ↑uR⁻¹ := by
            simp only [Matrix.mul_assoc]
        _ = 0 := h1
    apply hv
    rw [← svec_svecInv v, hV0, svec_zero]
  rw [← hRR, trace_symm_mul_sq_eq_conjTranspose_mul_self hV hR]
  have hnn := (posSemidef_conjTranspose_mul_self (R * svecInv v * R)).trace_nonneg
  refine lt_of_le_of_ne hnn fun heq ↦ hM_ne ?_
  exact trace_conjTranspose_mul_self_eq_zero_iff.mp heq.symm

/-! ### 3. AHO Spectral Theorem for `W ⊗_s W` and `1 + W ⊗_s W` -/

/-- The Alizadeh–Haeberly–Overton symmetric vector basis induced by `w : Fin n → Fin n → ℝ`:
diagonal elements `svec (w i w iᵀ)` and off-diagonal elements
`(1 / √2) • svec (w i w jᵀ + w j w iᵀ)` (`i < j`). -/
noncomputable def svecBasis {n : ℕ} (w : Fin n → Fin n → ℝ) (u : UpperTriIdx n) :
    UpperTriIdx n → ℝ :=
  if u.val.1 = u.val.2 then (vecMulVec (w u.val.1) (w u.val.1)).svec
  else (1 / √2 : ℝ) • (vecMulVec (w u.val.1) (w u.val.2) + vecMulVec (w u.val.2) (w u.val.1)).svec

/-- Definitional formula for `Matrix.svecBasis`. -/
lemma svecBasis_def {n : ℕ} (w : Fin n → Fin n → ℝ) (u : UpperTriIdx n) :
    svecBasis w u =
      if u.val.1 = u.val.2 then (vecMulVec (w u.val.1) (w u.val.1)).svec
      else (1 / √2 : ℝ) •
        (vecMulVec (w u.val.1) (w u.val.2) + vecMulVec (w u.val.2) (w u.val.1)).svec := rfl

@[simp] lemma svecBasis_diag {n : ℕ} (w : Fin n → Fin n → ℝ) (i : Fin n) :
    svecBasis w ⟨(i, i), le_rfl⟩ = (vecMulVec (w i) (w i)).svec := by
  simp [svecBasis_def]

/-- Off-diagonal entry formula for `Matrix.svecBasis`. -/
lemma svecBasis_of_lt {n : ℕ} (w : Fin n → Fin n → ℝ) {i j : Fin n} (hij : i < j) :
    svecBasis w ⟨(i, j), hij.le⟩ =
      (1 / √2 : ℝ) • (vecMulVec (w i) (w j) + vecMulVec (w j) (w i)).svec := by
  simp [svecBasis_def, hij.ne]

private lemma isSymm_vecMulVec_self {n : ℕ} (x : Fin n → ℝ) : (vecMulVec x x).IsSymm := by
  ext i j; simp [vecMulVec_apply, mul_comm]

private lemma isSymm_vecMulVec_add_swap {n : ℕ} (x y : Fin n → ℝ) :
    (vecMulVec x y + vecMulVec y x).IsSymm := by
  ext i j; simp [vecMulVec_apply, add_comm, mul_comm]

private lemma trace_vecMulVec_mul_vecMulVec {n : ℕ} (a b c d : Fin n → ℝ) :
    (vecMulVec a b * vecMulVec c d).trace = (b ⬝ᵥ c) * (d ⬝ᵥ a) := by
  rw [vecMulVec_mul_vecMulVec]
  simp only [trace, diag_apply, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, dotProduct]
  calc ∑ i : Fin n, a i * ((∑ j : Fin n, b j * c j) * d i)
    _ = (∑ j : Fin n, b j * c j) * ∑ i : Fin n, d i * a i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring

private lemma mul_vecMulVec_mul_transpose {n : ℕ} (G H : Matrix (Fin n) (Fin n) ℝ)
    (a b : Fin n → ℝ) :
    G * vecMulVec a b * Hᵀ = vecMulVec (G *ᵥ a) (H *ᵥ b) := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, vecMulVec_apply, transpose_apply, mulVec, dotProduct]
  calc ∑ k : Fin n, (∑ l : Fin n, G i l * (a l * b k)) * H j k
    _ = ∑ k : Fin n, (∑ l : Fin n, G i l * a l) * (b k * H j k) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ ↦ by ring
    _ = (∑ l : Fin n, G i l * a l) * ∑ k : Fin n, H j k * b k := by
        rw [← Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- **AHO orthonormality**: when `w : Fin n → Fin n → ℝ` is an orthonormal family in `ℝⁿ`, the
vectors `Matrix.svecBasis w u` (`u : UpperTriIdx n`) are pairwise orthonormal in
`UpperTriIdx n → ℝ`. -/
theorem orthonormal_svecBasis {n : ℕ} {w : Fin n → Fin n → ℝ}
    (hw : ∀ i j, w i ⬝ᵥ w j = if i = j then 1 else 0) (u v : UpperTriIdx n) :
    svecBasis w u ⬝ᵥ svecBasis w v = if u = v then 1 else 0 := by
  have hsq2 : (√2 : ℝ) * √2 = 2 := Real.mul_self_sqrt zero_le_two
  rcases u with ⟨⟨i, j⟩, hij⟩
  rcases v with ⟨⟨k, l⟩, hkl⟩
  have hite : (if (⟨(i, j), hij⟩ : UpperTriIdx n) = ⟨(k, l), hkl⟩ then (1 : ℝ) else 0) =
      if i = k ∧ j = l then 1 else 0 := by
    refine ite_congr (propext ?_) (fun _ ↦ rfl) (fun _ ↦ rfl)
    simp [Subtype.ext_iff]
  rw [hite]
  rcases eq_or_lt_of_le (show i ≤ j from hij) with rfl | hij_lt <;>
    rcases eq_or_lt_of_le (show k ≤ l from hkl) with rfl | hkl_lt
  · rw [svecBasis_diag, svecBasis_diag,
      dotProduct_svec_eq_trace_mul (isSymm_vecMulVec_self _) (isSymm_vecMulVec_self _),
      trace_vecMulVec_mul_vecMulVec, hw, hw]
    by_cases hik : i = k <;> simp [hik]
  · rw [svecBasis_diag, svecBasis_of_lt _ hkl_lt, dotProduct_smul,
      dotProduct_svec_eq_trace_mul (isSymm_vecMulVec_self _) (isSymm_vecMulVec_add_swap _ _),
      Matrix.mul_add, trace_add, trace_vecMulVec_mul_vecMulVec, trace_vecMulVec_mul_vecMulVec,
      hw, hw, hw, hw, smul_eq_mul]
    have hneq : ¬ (i = k ∧ i = l) := fun ⟨h1, h2⟩ ↦ hkl_lt.ne (h1.symm.trans h2)
    have hmul1 : (if i = k then (1 : ℝ) else 0) * (if l = i then 1 else 0) = 0 := by
      split_ifs with h1 h2
      · exact False.elim (hkl_lt.ne (h1.symm.trans h2.symm))
      · ring
      · ring
      · ring
    have hmul2 : (if i = l then (1 : ℝ) else 0) * (if k = i then 1 else 0) = 0 := by
      split_ifs with h1 h2
      · exact False.elim (hkl_lt.ne (h2.trans h1))
      · ring
      · ring
      · ring
    simp [hneq, hmul1, hmul2]
  · rw [svecBasis_of_lt _ hij_lt, svecBasis_diag, smul_dotProduct,
      dotProduct_svec_eq_trace_mul (isSymm_vecMulVec_add_swap _ _) (isSymm_vecMulVec_self _),
      Matrix.add_mul, trace_add, trace_vecMulVec_mul_vecMulVec, trace_vecMulVec_mul_vecMulVec,
      hw, hw, hw, hw, smul_eq_mul]
    have hneq : ¬ (i = k ∧ j = k) := fun ⟨h1, h2⟩ ↦ hij_lt.ne (h1.trans h2.symm)
    have hmul1 : (if j = k then (1 : ℝ) else 0) * (if k = i then 1 else 0) = 0 := by
      split_ifs with h1 h2
      · exact False.elim (hij_lt.ne (h2.symm.trans h1.symm))
      · ring
      · ring
      · ring
    have hmul2 : (if i = k then (1 : ℝ) else 0) * (if k = j then 1 else 0) = 0 := by
      split_ifs with h1 h2
      · exact False.elim (hij_lt.ne (h1.trans h2))
      · ring
      · ring
      · ring
    simp [hneq, hmul1, hmul2]
  · rw [svecBasis_of_lt _ hij_lt, svecBasis_of_lt _ hkl_lt, smul_dotProduct, dotProduct_smul,
      dotProduct_svec_eq_trace_mul (isSymm_vecMulVec_add_swap _ _) (isSymm_vecMulVec_add_swap _ _),
      Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, trace_add, trace_add, trace_add,
      trace_vecMulVec_mul_vecMulVec, trace_vecMulVec_mul_vecMulVec,
      trace_vecMulVec_mul_vecMulVec, trace_vecMulVec_mul_vecMulVec,
      hw, hw, hw, hw, hw, hw, hw, hw, smul_eq_mul, smul_eq_mul]
    have hjl : ¬ (j = k ∧ l = i) := fun ⟨h1, h2⟩ ↦ lt_asymm hij_lt (h2 ▸ h1 ▸ hkl_lt)
    have hik : ¬ (i = l ∧ k = j) := fun ⟨h1, h2⟩ ↦ lt_asymm hij_lt (h1 ▸ h2 ▸ hkl_lt)
    have h1 : (if j = k then (1 : ℝ) else 0) * (if l = i then 1 else 0) = 0 := by
      split_ifs with ha hb
      · exact False.elim (hjl ⟨ha, hb⟩)
      · ring
      · ring
      · ring
    have h2 : (if i = l then (1 : ℝ) else 0) * (if k = j then 1 else 0) = 0 := by
      split_ifs with ha hb
      · exact False.elim (hik ⟨ha, hb⟩)
      · ring
      · ring
      · ring
    rw [h1, h2]
    by_cases hmatch : i = k ∧ j = l
    · rcases hmatch with ⟨rfl, rfl⟩
      simp only [↓reduceIte, mul_one, zero_add, add_zero, and_self]
      rw [one_div, ← mul_assoc, ← mul_inv, hsq2]
      norm_num
    · have h3 : (if j = l then (1 : ℝ) else 0) * (if k = i then 1 else 0) = 0 := by
        split_ifs with ha hb
        · exact False.elim (hmatch ⟨hb.symm, ha⟩)
        · ring
        · ring
        · ring
      have h4 : (if i = k then (1 : ℝ) else 0) * (if l = j then 1 else 0) = 0 := by
        split_ifs with ha hb
        · exact False.elim (hmatch ⟨ha, hb.symm⟩)
        · ring
        · ring
        · ring
      simp [hmatch, h3, h4]

/-- **AHO Spectral Theorem for `W ⊗_s W`**: if `W *ᵥ w i = μ i • w i` for all `i`, then every
`Matrix.svecBasis w u` (`u = (i, j)`, `i ≤ j`) is an eigenvector of `W ⊗_s W` with eigenvalue
`μ i * μ j` (without requiring `W` to be symmetric). -/
theorem symmKronecker_mulVec_svecBasis {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    {w : Fin n → Fin n → ℝ} {μ : Fin n → ℝ} (heig : ∀ i, W *ᵥ w i = μ i • w i)
    (u : UpperTriIdx n) :
    symmKronecker W W *ᵥ svecBasis w u = (μ u.val.1 * μ u.val.2) • svecBasis w u := by
  rcases u with ⟨⟨i, j⟩, hij⟩
  change symmKronecker W W *ᵥ svecBasis w ⟨(i, j), hij⟩ =
    (μ i * μ j) • svecBasis w ⟨(i, j), hij⟩
  rcases eq_or_lt_of_le (show i ≤ j from hij) with rfl | hij_lt
  · rw [svecBasis_diag, symmKronecker_self_mulVec_svec W (isSymm_vecMulVec_self _),
      mul_vecMulVec_mul_transpose W W (w i) (w i), heig i, smul_vecMulVec, vecMulVec_smul,
      smul_smul, svec_smul]
  · rw [svecBasis_of_lt _ hij_lt, mulVec_smul,
      symmKronecker_self_mulVec_svec W (isSymm_vecMulVec_add_swap _ _),
      Matrix.mul_add, Matrix.add_mul,
      mul_vecMulVec_mul_transpose W W (w i) (w j),
      mul_vecMulVec_mul_transpose W W (w j) (w i), heig i, heig j,
      smul_vecMulVec, vecMulVec_smul, smul_vecMulVec, vecMulVec_smul,
      smul_smul, smul_smul, mul_comm (μ j) (μ i), ← smul_add, svec_smul, smul_comm]

/-- Diagonal specialization of the AHO eigenvector identity:
`(W ⊗_s W) *ᵥ svec (w i w iᵀ) = (μ i ^ 2) • svec (w i w iᵀ)`. -/
theorem symmKronecker_mulVec_svecBasis_diag {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    {w : Fin n → Fin n → ℝ} {μ : Fin n → ℝ} (heig : ∀ i, W *ᵥ w i = μ i • w i) (i : Fin n) :
    symmKronecker W W *ᵥ svecBasis w ⟨(i, i), le_rfl⟩ =
      (μ i ^ 2) • svecBasis w ⟨(i, i), le_rfl⟩ := by
  rw [symmKronecker_mulVec_svecBasis heig ⟨(i, i), le_rfl⟩, sq]

/-- Shifted AHO Spectral Theorem for `1 + W ⊗_s W`: the same orthonormal basis `svecBasis w`
diagonalizes `1 + W ⊗_s W` with eigenvalues `1 + μ i * μ j`. -/
theorem one_add_symmKronecker_mulVec_svecBasis {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    {w : Fin n → Fin n → ℝ} {μ : Fin n → ℝ}
    (heig : ∀ i, W *ᵥ w i = μ i • w i) (u : UpperTriIdx n) :
    (1 + symmKronecker W W) *ᵥ svecBasis w u =
      (1 + μ u.val.1 * μ u.val.2) • svecBasis w u := by
  rw [add_mulVec, one_mulVec, symmKronecker_mulVec_svecBasis heig u, add_smul, one_smul]

/-- Bundled `OrthonormalBasis` of `EuclideanSpace ℝ (UpperTriIdx n)` formed by the AHO vectors
`Matrix.svecBasis w`. -/
noncomputable def svecOrthonormalBasis {n : ℕ} {w : Fin n → Fin n → ℝ}
    (hw : ∀ i j, w i ⬝ᵥ w j = if i = j then 1 else 0) :
    OrthonormalBasis (UpperTriIdx n) ℝ (EuclideanSpace ℝ (UpperTriIdx n)) := by
  let v : UpperTriIdx n → EuclideanSpace ℝ (UpperTriIdx n) :=
    fun u ↦ WithLp.toLp 2 (svecBasis w u)
  have hon : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro u₁ u₂
    rw [PiLp.inner_apply]
    have h := orthonormal_svecBasis hw u₂ u₁
    rw [dotProduct] at h
    have hsum : (∑ k : UpperTriIdx n, inner ℝ ((v u₁).ofLp k) ((v u₂).ofLp k)) =
        ∑ k : UpperTriIdx n, svecBasis w u₂ k * svecBasis w u₁ k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [v, RCLike.inner_apply]
    rw [hsum, h]
    by_cases heq : u₁ = u₂ <;> simp [heq, eq_comm]
  have hsp : Submodule.span ℝ (Set.range v) = ⊤ := by
    by_cases hne : Nonempty (UpperTriIdx n)
    · exact hon.linearIndependent.span_eq_top_of_card_eq_finrank (finrank_euclideanSpace.symm)
    · rw [not_nonempty_iff] at hne
      ext x
      simp only [Submodule.mem_top, iff_true]
      have hx0 : x = 0 := by ext u; exact isEmptyElim u
      rw [hx0]
      exact Submodule.zero_mem _
  exact OrthonormalBasis.mkOfOrthogonalEqBot hon (by rw [hsp, Submodule.top_orthogonal_eq_bot])

@[simp] lemma svecOrthonormalBasis_apply {n : ℕ} {w : Fin n → Fin n → ℝ}
    (hw : ∀ i j, w i ⬝ᵥ w j = if i = j then 1 else 0) (u : UpperTriIdx n) :
    (svecOrthonormalBasis hw u).ofLp = svecBasis w u := by
  simp [svecOrthonormalBasis]

/-! ### 4. Rank-one square roots -/

section RankOneSqrtBasic

variable {ι : Type*} [DecidableEq ι]

/-- Closed-form symmetric square root
`1 + (√(1 + α) - 1) • vecMulVec u u` of `1 + α • vecMulVec u u` for a unit vector `u` and
`α > -1`. -/
noncomputable def rankOneSqrt (u : ι → ℝ) (α : ℝ) : Matrix ι ι ℝ :=
  1 + (√(1 + α) - 1) • vecMulVec u u

/-- Definitional formula for `Matrix.rankOneSqrt`. -/
lemma rankOneSqrt_def (u : ι → ℝ) (α : ℝ) :
    rankOneSqrt u α = 1 + (√(1 + α) - 1) • vecMulVec u u := rfl

@[simp] lemma rankOneSqrt_apply (u : ι → ℝ) (α : ℝ) (i j : ι) :
    rankOneSqrt u α i j = (1 : Matrix ι ι ℝ) i j + (√(1 + α) - 1) * (u i * u j) := rfl

/-- `Matrix.rankOneSqrt u α` is always symmetric. -/
theorem isSymm_rankOneSqrt (u : ι → ℝ) (α : ℝ) : (rankOneSqrt u α).IsSymm := by
  ext i j
  simp only [transpose_apply, rankOneSqrt_apply, Matrix.one_apply, eq_comm, mul_comm (u j)]

end RankOneSqrtBasic

private lemma vecMulVec_mulVec_eq {ι : Type*} [Fintype ι] (a b x : ι → ℝ) :
    vecMulVec a b *ᵥ x = (b ⬝ᵥ x) • a := by
  ext i
  simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

section RankOneSqrt

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Squaring identity: when `u ⬝ᵥ u = 1` and `-1 ≤ α`,
`(rankOneSqrt u α) ^ 2 = 1 + α • vecMulVec u u`. -/
theorem sq_rankOneSqrt {u : ι → ℝ} (hu : u ⬝ᵥ u = 1) {α : ℝ} (hα : -1 ≤ α) :
    rankOneSqrt u α * rankOneSqrt u α = 1 + α • vecMulVec u u := by
  have hnn : 0 ≤ 1 + α := by linarith
  have hsq : √(1 + α) * √(1 + α) = 1 + α := Real.mul_self_sqrt hnn
  have hmul : vecMulVec u u * vecMulVec u u = vecMulVec u u := by
    rw [vecMulVec_mul_vecMulVec, hu, one_smul]
  rw [rankOneSqrt_def, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul,
    Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_smul, hmul,
    smul_smul]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have hcoeff : (√(1 + α) - 1) + (√(1 + α) - 1) + (√(1 + α) - 1) * (√(1 + α) - 1) = α := by
    nlinarith [hsq]
  calc (1 : Matrix ι ι ℝ) i j + (√(1 + α) - 1) * vecMulVec u u i j +
        ((√(1 + α) - 1) * vecMulVec u u i j +
          (√(1 + α) - 1) * (√(1 + α) - 1) * vecMulVec u u i j)
    _ = (1 : Matrix ι ι ℝ) i j +
          ((√(1 + α) - 1) + (√(1 + α) - 1) + (√(1 + α) - 1) * (√(1 + α) - 1)) *
            vecMulVec u u i j := by ring
    _ = (1 : Matrix ι ι ℝ) i j + α * vecMulVec u u i j := by rw [hcoeff]

/-- Positive definiteness of `Matrix.rankOneSqrt u α` when `u ⬝ᵥ u = 1` and `-1 < α`. -/
theorem posDef_rankOneSqrt {u : ι → ℝ} (hu : u ⬝ᵥ u = 1) {α : ℝ} (hα : -1 < α) :
    (rankOneSqrt u α).PosDef := by
  have hpos : 0 < 1 + α := by linarith
  have hrt_pos : 0 < √(1 + α) := Real.sqrt_pos.mpr hpos
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr (isSymm_rankOneSqrt u α))
    fun x hx ↦ ?_
  rw [star_trivial, rankOneSqrt_def, add_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec_eq,
    dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hcs : (u ⬝ᵥ x) ^ 2 ≤ x ⬝ᵥ x := by
    have hnn : 0 ≤ (x - (u ⬝ᵥ x) • u) ⬝ᵥ (x - (u ⬝ᵥ x) • u) := by
      simp only [dotProduct]
      exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
    have hexp : (x - (u ⬝ᵥ x) • u) ⬝ᵥ (x - (u ⬝ᵥ x) • u) = x ⬝ᵥ x - (u ⬝ᵥ x) ^ 2 := by
      simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        hu, dotProduct_comm x u]
      ring
    linarith
  have hx_pos : 0 < x ⬝ᵥ x := by
    have hne : ∃ i, x i ≠ 0 := by
      by_contra! hall
      exact hx (funext hall)
    obtain ⟨i₀, hi₀⟩ := hne
    exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (x i))
      ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
  have hrew : x ⬝ᵥ x + (√(1 + α) - 1) * ((u ⬝ᵥ x) * (x ⬝ᵥ u)) =
      (x ⬝ᵥ x - (u ⬝ᵥ x) ^ 2) + √(1 + α) * (u ⬝ᵥ x) ^ 2 := by
    rw [dotProduct_comm x u]; ring
  rw [hrew]
  rcases eq_or_ne (u ⬝ᵥ x) 0 with h0 | hne
  · rw [h0]; nlinarith
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hcs) (mul_pos hrt_pos (sq_pos_of_ne_zero hne))

/-- Unnormalized rank-one contraction square root `(I - η⁻¹ v vᵀ)^{1/2}` for `v : ι → ℝ` and
`η > 0` with `v ⬝ᵥ v ≤ η`, equal to `1` when `v = 0` and to
`1 - ((1 - √(1 - (v ⬝ᵥ v) / η)) / (v ⬝ᵥ v)) • vecMulVec v v` otherwise. -/
noncomputable def rankOneSubSqrt (v : ι → ℝ) (η : ℝ) : Matrix ι ι ℝ :=
  if v ⬝ᵥ v = 0 then 1
  else 1 - ((1 - √(1 - (v ⬝ᵥ v) / η)) / (v ⬝ᵥ v)) • vecMulVec v v

/-- Definitional unfolding of `Matrix.rankOneSubSqrt`. -/
lemma rankOneSubSqrt_def (v : ι → ℝ) (η : ℝ) :
    rankOneSubSqrt v η =
      if v ⬝ᵥ v = 0 then 1
      else 1 - ((1 - √(1 - (v ⬝ᵥ v) / η)) / (v ⬝ᵥ v)) • vecMulVec v v := rfl

/-- Symmetry of `Matrix.rankOneSubSqrt v η`. -/
theorem isSymm_rankOneSubSqrt (v : ι → ℝ) (η : ℝ) : (rankOneSubSqrt v η).IsSymm := by
  rw [rankOneSubSqrt_def]
  split_ifs
  · exact isSymm_one
  · ext i j
    simp only [transpose_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
      vecMulVec_apply, smul_eq_mul, eq_comm, mul_comm (v j)]

/-- Squaring identity for the unnormalized rank-one contraction square root:
when `0 < η` and `v ⬝ᵥ v ≤ η`, `(rankOneSubSqrt v η) ^ 2 = 1 - η⁻¹ • vecMulVec v v`. -/
theorem sq_rankOneSubSqrt (v : ι → ℝ) {η : ℝ} (hη : 0 < η) (hvη : v ⬝ᵥ v ≤ η) :
    rankOneSubSqrt v η * rankOneSubSqrt v η = 1 - η⁻¹ • vecMulVec v v := by
  rw [rankOneSubSqrt_def]
  split_ifs with h0
  · have hv0 : v = 0 := by
      ext i
      have hge : ∀ j, 0 ≤ v j * v j := fun j ↦ mul_self_nonneg (v j)
      have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hge j)).mp h0 i (Finset.mem_univ i)
      exact mul_self_eq_zero.mp hi
    simp [hv0]
  · set s := v ⬝ᵥ v
    have hs_pos : 0 < s := by
      have hnn : 0 ≤ s := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)
      exact lt_of_le_of_ne hnn (Ne.symm h0)
    have hnn : 0 ≤ 1 - s / η := by
      rw [sub_nonneg, div_le_one hη]; exact hvη
    set r : ℝ := √(1 - s / η)
    have hsq : r * r = 1 - s / η := Real.mul_self_sqrt hnn
    set c : ℝ := (1 - r) / s
    have hmul : vecMulVec v v * vecMulVec v v = s • vecMulVec v v := by
      rw [vecMulVec_mul_vecMulVec, vecMulVec_smul]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_smul, hmul, smul_smul,
      smul_smul]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have hcoeff : 2 * c - c * c * s = η⁻¹ := by
      have hcs : c * s = 1 - r := div_mul_cancel₀ (1 - r) hs_pos.ne'
      have hnum : (2 * c - c * c * s) * s = s / η := by
        calc (2 * c - c * c * s) * s = 2 * (c * s) - (c * s) * (c * s) := by ring
          _ = 2 * (1 - r) - (1 - r) * (1 - r) := by rw [hcs]
          _ = 1 - r * r := by ring
          _ = s / η := by rw [hsq]; ring
      exact mul_right_cancel₀ hs_pos.ne' (hnum.trans (by rw [div_eq_inv_mul, mul_comm]))
    calc (1 : Matrix ι ι ℝ) i j - c * vecMulVec v v i j -
          (c * vecMulVec v v i j - c * c * s * vecMulVec v v i j)
      _ = (1 : Matrix ι ι ℝ) i j - (2 * c - c * c * s) * vecMulVec v v i j := by ring
      _ = (1 : Matrix ι ι ℝ) i j - η⁻¹ * vecMulVec v v i j := by rw [hcoeff]

end RankOneSqrt

end Matrix

/-! ### 5. Box constraints and Fenchel conjugates -/

namespace Set

section BoxSet

variable {ι : Type*}

/-- Coordinatewise closed box `[l, u] = {x : ι → ℝ | ∀ i, l i ≤ x i ∧ x i ≤ u i}`. -/
def boxSet (l u : ι → ℝ) : Set (ι → ℝ) :=
  {x | ∀ i, l i ≤ x i ∧ x i ≤ u i}

/-- Definitional equality for `Set.boxSet`. -/
lemma boxSet_def (l u : ι → ℝ) : boxSet l u = {x | ∀ i, l i ≤ x i ∧ x i ≤ u i} := rfl

@[simp, grind =] lemma mem_boxSet_iff {l u x : ι → ℝ} :
    x ∈ boxSet l u ↔ ∀ i, l i ≤ x i ∧ x i ≤ u i := .rfl

/-- `Set.boxSet l u` is nonempty if and only if `∀ i, l i ≤ u i`. -/
theorem nonempty_boxSet_iff {l u : ι → ℝ} : (boxSet l u).Nonempty ↔ ∀ i, l i ≤ u i :=
  ⟨fun ⟨_, hx⟩ i ↦ (hx i).1.trans (hx i).2, fun h ↦ ⟨l, fun i ↦ ⟨le_rfl, h i⟩⟩⟩

/-- Every coordinate box `Set.boxSet l u` is convex over `ℝ`. -/
theorem convex_boxSet (l u : ι → ℝ) : Convex ℝ (boxSet l u) := by
  intro x hx y hy a b ha hb hab i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨?_, ?_⟩
  · calc l i = a * l i + b * l i := by linear_combination -l i * hab
      _ ≤ a * x i + b * y i :=
        add_le_add (mul_le_mul_of_nonneg_left (hx i).1 ha) (mul_le_mul_of_nonneg_left (hy i).1 hb)
  · calc a * x i + b * y i ≤ a * u i + b * u i :=
        add_le_add (mul_le_mul_of_nonneg_left (hx i).2 ha) (mul_le_mul_of_nonneg_left (hy i).2 hb)
      _ = u i := by linear_combination u i * hab

/-- Coordinatewise support-function maximizer over `[l, u]` in direction `y`:
selects `u i` when `0 ≤ y i` and `l i` when `y i < 0`. -/
noncomputable def boxSupportArgmax (l u y : ι → ℝ) : ι → ℝ := by
  classical
  exact fun i ↦ if 0 ≤ y i then u i else l i

/-- Evaluation formula for `Set.boxSupportArgmax`. -/
lemma boxSupportArgmax_apply (l u y : ι → ℝ) (i : ι) :
    boxSupportArgmax l u y i = if 0 ≤ y i then u i else l i := by
  classical
  simp only [boxSupportArgmax]

/-- When `l ≤ u`, `Set.boxSupportArgmax l u y` belongs to `Set.boxSet l u`. -/
theorem boxSupportArgmax_mem_boxSet {l u : ι → ℝ} (hlu : ∀ i, l i ≤ u i) (y : ι → ℝ) :
    boxSupportArgmax l u y ∈ boxSet l u := by
  intro i
  rw [boxSupportArgmax_apply]
  split_ifs
  · exact ⟨hlu i, le_rfl⟩
  · exact ⟨le_rfl, hlu i⟩

end BoxSet

section BoxConjugate

variable {ι : Type*} [Fintype ι]

/-- Fenchel conjugate (support function) of the indicator of `Set.boxSet l u`:
`boxConjugate l u y = ∑ i, max (l i * y i) (u i * y i)`. -/
def boxConjugate (l u y : ι → ℝ) : ℝ :=
  ∑ i : ι, max (l i * y i) (u i * y i)

/-- Definitional formula for `Set.boxConjugate`. -/
lemma boxConjugate_def (l u y : ι → ℝ) :
    boxConjugate l u y = ∑ i : ι, max (l i * y i) (u i * y i) := rfl

@[simp] lemma boxConjugate_zero (l u : ι → ℝ) : boxConjugate l u 0 = 0 := by
  simp [boxConjugate_def]

/-- Fenchel–Young upper bound: for every `x ∈ boxSet l u`, `x ⬝ᵥ y ≤ boxConjugate l u y`. -/
theorem dotProduct_le_boxConjugate {l u x : ι → ℝ} (hx : x ∈ boxSet l u) (y : ι → ℝ) :
    x ⬝ᵥ y ≤ boxConjugate l u y := by
  rw [dotProduct, boxConjugate_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rcases le_total 0 (y i) with hy | hy
  · exact (mul_le_mul_of_nonneg_right (hx i).2 hy).trans (le_max_right _ _)
  · exact (mul_le_mul_of_nonpos_right (hx i).1 hy).trans (le_max_left _ _)

/-- Exact attainment by `Set.boxSupportArgmax`: when `l ≤ u`,
`boxSupportArgmax l u y ⬝ᵥ y = boxConjugate l u y`. -/
theorem dotProduct_boxSupportArgmax_eq_boxConjugate {l u : ι → ℝ} (hlu : ∀ i, l i ≤ u i)
    (y : ι → ℝ) :
    boxSupportArgmax l u y ⬝ᵥ y = boxConjugate l u y := by
  rw [dotProduct, boxConjugate_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [boxSupportArgmax_apply]
  split_ifs with hy
  · exact (max_eq_right (mul_le_mul_of_nonneg_right (hlu i) hy)).symm
  · exact (max_eq_left (mul_le_mul_of_nonpos_right (hlu i) (le_of_not_ge hy))).symm

/-- Existence of a box maximizer attaining `Set.boxConjugate l u y` whenever `l ≤ u`. -/
theorem exists_mem_boxSet_dotProduct_eq_boxConjugate {l u : ι → ℝ} (hlu : ∀ i, l i ≤ u i)
    (y : ι → ℝ) :
    ∃ x ∈ boxSet l u, x ⬝ᵥ y = boxConjugate l u y :=
  ⟨boxSupportArgmax l u y, boxSupportArgmax_mem_boxSet hlu y,
    dotProduct_boxSupportArgmax_eq_boxConjugate hlu y⟩

/-- **Box Fenchel conjugate theorem**: whenever `∀ i, l i ≤ u i`,
`boxConjugate l u y = sSup {r | ∃ x ∈ boxSet l u, x ⬝ᵥ y = r}`. -/
theorem boxConjugate_eq_sSup {l u : ι → ℝ} (hlu : ∀ i, l i ≤ u i) (y : ι → ℝ) :
    boxConjugate l u y = sSup {r : ℝ | ∃ x ∈ boxSet l u, x ⬝ᵥ y = r} := by
  have hne : ({r : ℝ | ∃ x ∈ boxSet l u, x ⬝ᵥ y = r}).Nonempty :=
    ⟨boxConjugate l u y, exists_mem_boxSet_dotProduct_eq_boxConjugate hlu y⟩
  have hbdd : BddAbove {r : ℝ | ∃ x ∈ boxSet l u, x ⬝ᵥ y = r} :=
    ⟨boxConjugate l u y, by rintro r ⟨x, hx, rfl⟩; exact dotProduct_le_boxConjugate hx y⟩
  refine le_antisymm ?_ (csSup_le hne ?_)
  · exact le_csSup hbdd (exists_mem_boxSet_dotProduct_eq_boxConjugate hlu y)
  · rintro r ⟨x, hx, rfl⟩
    exact dotProduct_le_boxConjugate hx y

/-- **Fenchel–Young equality characterization** for `Set.boxSet l u`: for `x ∈ boxSet l u`,
`x ⬝ᵥ y = boxConjugate l u y` if and only if for every coordinate `i`, `y i > 0 → x i = u i` and
`y i < 0 → x i = l i`. -/
theorem dotProduct_eq_boxConjugate_iff {l u x : ι → ℝ} (hx : x ∈ boxSet l u) (y : ι → ℝ) :
    x ⬝ᵥ y = boxConjugate l u y ↔ ∀ i, (0 < y i → x i = u i) ∧ (y i < 0 → x i = l i) := by
  have hle : ∀ i, x i * y i ≤ max (l i * y i) (u i * y i) := fun i ↦ by
    rcases le_total 0 (y i) with hy | hy
    · exact (mul_le_mul_of_nonneg_right (hx i).2 hy).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_right (hx i).1 hy).trans (le_max_left _ _)
  rw [dotProduct, boxConjugate_def]
  have hsum_iff : (∑ i : ι, x i * y i = ∑ i : ι, max (l i * y i) (u i * y i)) ↔
      ∀ i : ι, x i * y i = max (l i * y i) (u i * y i) := by
    refine ⟨fun h i ↦ ?_, fun h ↦ Finset.sum_congr rfl fun i _ ↦ h i⟩
    have hdiff : ∑ j : ι, (max (l j * y j) (u j * y j) - x j * y j) = 0 := by
      rw [Finset.sum_sub_distrib, h, sub_self]
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sub_nonneg.mpr (hle j))).mp hdiff i
      (Finset.mem_univ i)
    linarith
  rw [hsum_iff]
  refine forall_congr' fun i ↦ ⟨fun hi ↦ ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩, fun ⟨hpos, hneg⟩ ↦ ?_⟩
  · have hmax : max (l i * y i) (u i * y i) = u i * y i :=
      max_eq_right (mul_le_mul_of_nonneg_right ((hx i).1.trans (hx i).2) hy.le)
    exact mul_right_cancel₀ hy.ne' (hi.trans hmax)
  · have hmax : max (l i * y i) (u i * y i) = l i * y i :=
      max_eq_left (mul_le_mul_of_nonpos_right ((hx i).1.trans (hx i).2) hy.le)
    exact mul_right_cancel₀ hy.ne (hi.trans hmax)
  · rcases lt_trichotomy (y i) 0 with hy | hy | hy
    · rw [hneg hy, max_eq_left (mul_le_mul_of_nonpos_right ((hx i).1.trans (hx i).2) hy.le)]
    · simp [hy]
    · rw [hpos hy, max_eq_right (mul_le_mul_of_nonneg_right ((hx i).1.trans (hx i).2) hy.le)]

/-- Subadditivity of `Set.boxConjugate l u` when `l ≤ u`. -/
theorem boxConjugate_add_le {l u : ι → ℝ} (hlu : ∀ i, l i ≤ u i) (y₁ y₂ : ι → ℝ) :
    boxConjugate l u (y₁ + y₂) ≤ boxConjugate l u y₁ + boxConjugate l u y₂ := by
  have h1 := dotProduct_le_boxConjugate (boxSupportArgmax_mem_boxSet hlu (y₁ + y₂)) y₁
  have h2 := dotProduct_le_boxConjugate (boxSupportArgmax_mem_boxSet hlu (y₁ + y₂)) y₂
  have h3 := dotProduct_boxSupportArgmax_eq_boxConjugate hlu (y₁ + y₂)
  rw [dotProduct_add] at h3
  linarith

/-- Positive homogeneity of `Set.boxConjugate l u`. -/
theorem boxConjugate_smul_of_nonneg (l u : ι → ℝ) {a : ℝ} (ha : 0 ≤ a) (y : ι → ℝ) :
    boxConjugate l u (a • y) = a * boxConjugate l u y := by
  simp only [boxConjugate_def, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_max_of_nonneg _ _ ha]
  congr 1 <;> ring

end BoxConjugate

end Set

/-! ### 6. Concrete `Fin 2` non-vacuity and separation witnesses -/

namespace Matrix

/-- Explicit `Fin 2` witness verifying `card_upperTriIdx 2 = 3`, `svec` Frobenius trace isometry,
positive definiteness of `W ⊗_s W`, and exact AHO eigenvalues `(4, 6, 9)` for `diag(2, 3)`. -/
theorem exists_svec_symmKronecker_aho_witness_fin_two :
    Fintype.card (UpperTriIdx 2) = 3 ∧
    ∃ (W : Matrix (Fin 2) (Fin 2) ℝ) (w : Fin 2 → Fin 2 → ℝ) (μ : Fin 2 → ℝ),
      W.PosDef ∧ (symmKronecker W W).PosDef ∧
      W.svec ⬝ᵥ W.svec = (W * W).trace ∧
      (∀ i j, w i ⬝ᵥ w j = if i = j then 1 else 0) ∧
      (∀ i, W *ᵥ w i = μ i • w i) ∧
      symmKronecker W W *ᵥ svecBasis w ⟨(0, 0), le_rfl⟩ =
        (4 : ℝ) • svecBasis w ⟨(0, 0), le_rfl⟩ ∧
      symmKronecker W W *ᵥ svecBasis w ⟨(0, 1), by decide⟩ =
        (6 : ℝ) • svecBasis w ⟨(0, 1), by decide⟩ ∧
      symmKronecker W W *ᵥ svecBasis w ⟨(1, 1), le_rfl⟩ =
        (9 : ℝ) • svecBasis w ⟨(1, 1), le_rfl⟩ := by
  refine ⟨by rw [card_upperTriIdx], ?_⟩
  let μ : Fin 2 → ℝ := ![2, 3]
  let W : Matrix (Fin 2) (Fin 2) ℝ := diagonal μ
  let w : Fin 2 → Fin 2 → ℝ := fun i ↦ Pi.single i 1
  have hWpd : W.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num [μ]
  have hw : ∀ i j, w i ⬝ᵥ w j = if i = j then 1 else 0 := by
    intro i j
    simp [w, Pi.single_apply, eq_comm]
  have heig : ∀ i, W *ᵥ w i = μ i • w i := by
    intro i
    ext k
    simp only [W, w, mulVec_diagonal, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
      mul_zero]
    split_ifs with h
    · rw [h]
    · rfl
  refine ⟨W, w, μ, hWpd, posDef_symmKronecker_self hWpd,
    dotProduct_svec_eq_trace_mul hWpd.isHermitian hWpd.isHermitian, hw, heig, ?_, ?_, ?_⟩
  · have h := symmKronecker_mulVec_svecBasis heig ⟨(0, 0), le_rfl⟩
    have hμ : μ 0 * μ 0 = 4 := by norm_num [μ]
    simpa only [hμ] using h
  · have h := symmKronecker_mulVec_svecBasis heig ⟨(0, 1), by decide⟩
    have hμ : μ 0 * μ 1 = 6 := by norm_num [μ]
    simpa only [hμ] using h
  · have h := symmKronecker_mulVec_svecBasis heig ⟨(1, 1), le_rfl⟩
    have hμ : μ 1 * μ 1 = 9 := by norm_num [μ]
    simpa only [hμ] using h

/-- Explicit `Fin 2` witness for `Matrix.rankOneSqrt` (`α = 3`, `√(1 + α) = 2`) verifying symmetry,
positive definiteness, and exact squaring to `1 + 3 • vecMulVec u u`. -/
theorem exists_rankOneSqrt_witness_fin_two :
    ∃ u : Fin 2 → ℝ, u ⬝ᵥ u = 1 ∧
      (rankOneSqrt u 3).PosDef ∧
      rankOneSqrt u 3 * rankOneSqrt u 3 = 1 + (3 : ℝ) • vecMulVec u u := by
  let u : Fin 2 → ℝ := ![1, 0]
  have hu : u ⬝ᵥ u = 1 := by simp [u, dotProduct, Fin.sum_univ_two]
  exact ⟨u, hu, posDef_rankOneSqrt hu (by norm_num), sq_rankOneSqrt hu (by norm_num)⟩

/-- Explicit `Fin 2` witness for `Set.boxSet` and `Set.boxConjugate` showing both box membership,
strict exclusion of an exterior point, exact Fenchel conjugate attainment, and Fenchel–Young
equality characterization. -/
theorem exists_boxConjugate_witness_fin_two :
    ∃ (l u y x_in x_out : Fin 2 → ℝ),
      x_in ∈ Set.boxSet l u ∧ x_out ∉ Set.boxSet l u ∧
      x_in ⬝ᵥ y = Set.boxConjugate l u y ∧
      Set.boxConjugate l u y = 7 := by
  let l : Fin 2 → ℝ := ![-1, -2]
  let u : Fin 2 → ℝ := ![3, 4]
  let y : Fin 2 → ℝ := ![1, -2]
  let x_in : Fin 2 → ℝ := ![3, -2]
  let x_out : Fin 2 → ℝ := ![5, 0]
  refine ⟨l, u, y, x_in, x_out, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num [l, u, x_in]
  · intro h
    have h0 := (h 0).2
    norm_num [u, x_out] at h0
  · simp [dotProduct, Set.boxConjugate_def, Fin.sum_univ_two, l, u, y, x_in]
    norm_num
  · simp [Set.boxConjugate_def, Fin.sum_univ_two, l, u, y]
    norm_num

end Matrix
