module

public import Mathlib.Algebra.Ring.Rat
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.PNat.Basic

import PaperLib.Combinatorics.Ramsey.VanDerWaerden
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Partition Regular Linear Systems and Rado's Single-Equation Theorem

This module develops partition regularity of homogeneous linear systems `A x = 0` over `ℕ+`,
Rado's columns condition over semirings and fields, structural invariance under palette
normalization, column permutations, invertible row operations, scalar multiples, and base-ring
maps, classical specializations (`x₁ + x₂ - x₃ = 0`, `x₁ - 2 x₂ + x₃ = 0`, and `2 x₁ - x₂ = 0`),
the homogeneous Brauer progression lemma with step multiplier, and Rado's single-equation theorem.

## Main declarations

- `Matrix.IsMonoVec`, `Matrix.IsPartitionRegular`, `Matrix.SatisfiesColumnsCondition`:
  monochromatic vectors in `(ℕ+)^n`, partition regularity, and Rado's columns condition.
- `Matrix.singleEqMatrix`, `Matrix.schurMatrix`, `Matrix.arithProgMatrix`,
  `Matrix.doubleValueMatrix`: single-equation `1 × n` matrices and classical specializations.
- `Matrix.isPartitionRegular_iff_forall_fin`, `Matrix.isPartitionRegular_submatrix_equiv_iff`,
  `Matrix.satisfiesColumnsCondition_submatrix_equiv_iff`, `Matrix.isPartitionRegular_mul_unit_iff`,
  `Matrix.satisfiesColumnsCondition_mul_unit_iff`, `Matrix.isPartitionRegular_smul_iff`,
  `Matrix.satisfiesColumnsCondition_smul_iff`: palette and row/column invariance laws.
- `Nat.exists_homogeneous_brauer_bound`, `PNat.exists_mono_homogeneous_prog`: finitary and
  infinitary homogeneous progression lemmas with step multiplier `q ≥ 1`.
- `Matrix.satisfiesColumnsCondition_singleEqMatrix_iff`,
  `Matrix.isPartitionRegular_singleEqMatrix_iff_exists_sum_eq_zero`,
  `Matrix.isPartitionRegular_singleEqMatrix_iff_satisfiesColumnsCondition`,
  `Matrix.rado_single_equation_tfae`: Rado's single-equation theorem over `ℤ` and `ℚ`.
-/

public section

namespace Matrix

/-! ### 1. Monochromatic Vectors, Partition Regularity, and Rado's Columns Condition -/

section Defs

/-- A positive-integer vector `x : n → ℕ+` is monochromatic under a coloring `c : ℕ+ → κ` if there
exists a color `i : κ` such that `c (x j) = i` for every coordinate `j : n`. -/
def IsMonoVec {n κ : Type*} (c : ℕ+ → κ) (x : n → ℕ+) : Prop := ∃ i : κ, ∀ j : n, c (x j) = i

/-- Definitional equality for `Matrix.IsMonoVec`. -/
lemma isMonoVec_def {n κ : Type*} (c : ℕ+ → κ) (x : n → ℕ+) :
    IsMonoVec c x = (∃ i : κ, ∀ j : n, c (x j) = i) := by rfl

/-- Unfolding equivalence for `Matrix.IsMonoVec`. -/
@[simp, grind =] lemma isMonoVec_iff {n κ : Type*} {c : ℕ+ → κ} {x : n → ℕ+} :
    IsMonoVec c x ↔ ∃ i : κ, ∀ j : n, c (x j) = i := by rfl

/-- Any constant vector `fun _ ↦ a` in `(ℕ+)^n` is monochromatic under every coloring. -/
theorem IsMonoVec.const {n κ : Type*} (c : ℕ+ → κ) (a : ℕ+) : IsMonoVec c (fun _ : n ↦ a) :=
  ⟨c a, fun _ ↦ rfl⟩

/-- Reindexing coordinates of a monochromatic vector along `f : n' → n` preserves it. -/
theorem IsMonoVec.comp_right {n n' κ : Type*} {c : ℕ+ → κ} {x : n → ℕ+}
    (hx : IsMonoVec c x) (f : n' → n) : IsMonoVec c (x ∘ f) :=
  let ⟨i, hi⟩ := hx; ⟨i, fun j ↦ hi (f j)⟩

/-- Post-composing a coloring `c : ℕ+ → κ` with `g : κ → κ'` preserves monochromaticity. -/
theorem IsMonoVec.comp_left {n κ κ' : Type*} {c : ℕ+ → κ} {x : n → ℕ+}
    (hx : IsMonoVec c x) (g : κ → κ') : IsMonoVec (g ∘ c) x :=
  let ⟨i, hi⟩ := hx; ⟨g i, fun j ↦ congrArg g (hi j)⟩

/-- Post-composing a coloring with `e : κ ≃ κ'` preserves and reflects monochromaticity. -/
theorem isMonoVec_comp_equiv_iff {n κ κ' : Type*} (e : κ ≃ κ') (c : ℕ+ → κ) (x : n → ℕ+) :
    IsMonoVec (e ∘ c) x ↔ IsMonoVec c x :=
  ⟨fun h ↦ by simpa [Function.comp_def] using h.comp_left e.symm, fun h ↦ h.comp_left e⟩

/-- A matrix `A : Matrix m n R` is partition regular over `ℕ+` if for every nonempty finite color
type `κ` and every coloring `c : ℕ+ → κ`, there exists a monochromatic vector `x : n → ℕ+` under
`c` satisfying `A.mulVec (fun j ↦ (x j : R)) = 0`. -/
def IsPartitionRegular {m n R : Type*} [Semiring R] [Fintype n] (A : Matrix m n R) : Prop :=
  ∀ (κ : Type) [Finite κ] [Nonempty κ] (c : ℕ+ → κ),
    ∃ x : n → ℕ+, IsMonoVec c x ∧ A.mulVec (fun j ↦ (x j : R)) = 0

/-- Definitional equality for `Matrix.IsPartitionRegular`. -/
lemma isPartitionRegular_def {m n R : Type*} [Semiring R] [Fintype n] (A : Matrix m n R) :
    A.IsPartitionRegular = (∀ (κ : Type) [Finite κ] [Nonempty κ] (c : ℕ+ → κ),
      ∃ x : n → ℕ+, IsMonoVec c x ∧ A.mulVec (fun j ↦ (x j : R)) = 0) := by rfl

/-- Unfolding equivalence for `Matrix.IsPartitionRegular`. -/
@[simp, grind =]
lemma isPartitionRegular_iff {m n R : Type*} [Semiring R] [Fintype n] {A : Matrix m n R} :
    A.IsPartitionRegular ↔ ∀ (κ : Type) [Finite κ] [Nonempty κ] (c : ℕ+ → κ),
      ∃ x : n → ℕ+, IsMonoVec c x ∧ A.mulVec (fun j ↦ (x j : R)) = 0 := by rfl

/-- Universe-polymorphic elimination for `Matrix.IsPartitionRegular` over a nonempty finite palette
`κ` in any universe `Type*`. -/
theorem IsPartitionRegular.exists_mono_mulVec_eq_zero {m n R : Type*} {κ : Type*}
    [Semiring R] [Fintype n] [Finite κ] [Nonempty κ] {A : Matrix m n R}
    (hA : A.IsPartitionRegular) (c : ℕ+ → κ) :
    ∃ (i : κ) (x : n → ℕ+), (∀ j : n, c (x j) = i) ∧ A.mulVec (fun j ↦ (x j : R)) = 0 := by
  obtain ⟨r, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
  have hFin_ne : Nonempty (Fin r) := Nonempty.map e ‹Nonempty κ›
  obtain ⟨x, hx_mono, hx_sol⟩ := hA (Fin r) (e ∘ c)
  obtain ⟨i, hi⟩ := (isMonoVec_comp_equiv_iff e c x).mp hx_mono
  exact ⟨i, x, hi, hx_sol⟩

/-- Rado's columns condition over a semiring `K`: there exists an ordered partition
`B : Fin t → Finset n` of `n` into nonempty pairwise disjoint blocks such that for every block `s`,
the sum of columns in `B s` belongs to the `K`-span of columns from strictly earlier blocks
`u < s` (at `s = 0`, the empty span is `⊥`, so `∑ j ∈ B 0, A.col j = 0`). -/
def SatisfiesColumnsCondition {m n K : Type*} [Semiring K] (A : Matrix m n K) : Prop :=
  ∃ (t : ℕ) (B : Fin t → Finset n),
    (∀ s : Fin t, (B s).Nonempty) ∧
    (∀ s₁ s₂ : Fin t, s₁ ≠ s₂ → ∀ j : n, j ∈ B s₁ → j ∉ B s₂) ∧
    (∀ j : n, ∃ s : Fin t, j ∈ B s) ∧
    ∀ s : Fin t, (∑ j ∈ B s, A.col j) ∈
      Submodule.span K {v : m → K | ∃ u : Fin t, u < s ∧ ∃ j ∈ B u, A.col j = v}

/-- Definitional equality for `Matrix.SatisfiesColumnsCondition`. -/
lemma satisfiesColumnsCondition_def {m n K : Type*} [Semiring K] (A : Matrix m n K) :
    A.SatisfiesColumnsCondition = (∃ (t : ℕ) (B : Fin t → Finset n), (∀ s, (B s).Nonempty) ∧
      (∀ s₁ s₂, s₁ ≠ s₂ → ∀ j ∈ B s₁, j ∉ B s₂) ∧ (∀ j, ∃ s, j ∈ B s) ∧
      ∀ s, (∑ j ∈ B s, A.col j) ∈
        Submodule.span K {v | ∃ u < s, ∃ j ∈ B u, A.col j = v}) := by rfl

/-- Unfolding equivalence for `Matrix.SatisfiesColumnsCondition`. -/
@[simp, grind =]
lemma satisfiesColumnsCondition_iff {m n K : Type*} [Semiring K] {A : Matrix m n K} :
    A.SatisfiesColumnsCondition ↔ ∃ (t : ℕ) (B : Fin t → Finset n), (∀ s, (B s).Nonempty) ∧
      (∀ s₁ s₂, s₁ ≠ s₂ → ∀ j ∈ B s₁, j ∉ B s₂) ∧ (∀ j, ∃ s, j ∈ B s) ∧
      ∀ s, (∑ j ∈ B s, A.col j) ∈
        Submodule.span K {v | ∃ u < s, ∃ j ∈ B u, A.col j = v} := by rfl

/-- Explicit head-zero and tail-span form of `Matrix.SatisfiesColumnsCondition` when `[Nonempty n]`:
the ordered partition has `t + 1 ≥ 1` nonempty blocks, the initial block `B 0` sums to `0`, and each
later block `B s.succ` lies in the `K`-span of columns from strictly earlier blocks. -/
theorem satisfiesColumnsCondition_iff_head_zero_and_tail_span {m n K : Type*} [Semiring K]
    [Nonempty n] {A : Matrix m n K} :
    A.SatisfiesColumnsCondition ↔
      ∃ (t : ℕ) (B : Fin (t + 1) → Finset n),
        (∀ s : Fin (t + 1), (B s).Nonempty) ∧
        (∀ s₁ s₂ : Fin (t + 1), s₁ ≠ s₂ → ∀ j : n, j ∈ B s₁ → j ∉ B s₂) ∧
        (∀ j : n, ∃ s : Fin (t + 1), j ∈ B s) ∧
        (∑ j ∈ B 0, A.col j) = 0 ∧
        ∀ s : Fin t, (∑ j ∈ B s.succ, A.col j) ∈ Submodule.span K
          {v : m → K | ∃ u : Fin (t + 1), u < s.succ ∧ ∃ j ∈ B u, A.col j = v} := by
  refine ⟨?_, ?_⟩
  · rintro ⟨t, B, hne, hdisj, hcov, hspan⟩
    obtain ⟨s₀, _⟩ := hcov ‹Nonempty n›.some
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · exact Fin.elim0 s₀
    obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht)
    refine ⟨t', B, hne, hdisj, hcov, ?_, fun s ↦ hspan s.succ⟩
    have h0 := hspan 0
    have hempty : {v : m → K | ∃ u : Fin (t' + 1), u < 0 ∧ ∃ j ∈ B u, A.col j = v} = ∅ := by
      ext v; simp
    rwa [hempty, Submodule.span_empty, Submodule.mem_bot] at h0
  · rintro ⟨t, B, hne, hdisj, hcov, hzero, htail⟩
    exact ⟨t + 1, B, hne, hdisj, hcov,
      Fin.cases (by rw [hzero]; exact Submodule.zero_mem _) (fun s' ↦ htail s')⟩

end Defs

/-! ### 2. Structural Invariance Laws and Classical Specializations -/

section Invariance

/-- Palette normalization for `Matrix.IsPartitionRegular`: `A` is partition regular over `ℕ+` if
and only if every `r`-coloring `c : ℕ+ → Fin r` (`1 ≤ r`) admits a monochromatic solution. -/
theorem isPartitionRegular_iff_forall_fin {m n R : Type*} [Semiring R] [Fintype n]
    {A : Matrix m n R} :
    A.IsPartitionRegular ↔ ∀ (r : ℕ), 1 ≤ r → ∀ c : ℕ+ → Fin r,
      ∃ x : n → ℕ+, IsMonoVec c x ∧ A.mulVec (fun j ↦ (x j : R)) = 0 := by
  refine ⟨fun hA r hr c ↦ ?_, fun hfin κ _ _ c ↦ ?_⟩
  · have hne : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
    exact hA (Fin r) c
  · obtain ⟨r, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
    have hne : Nonempty (Fin r) := Nonempty.map e ‹Nonempty κ›
    obtain ⟨x, hx_mono, hx_sol⟩ := hfin r (Fin.pos hne.some) (e ∘ c)
    exact ⟨x, (isMonoVec_comp_equiv_iff e c x).mp hx_mono, hx_sol⟩

/-- Invariance of `Matrix.IsPartitionRegular` along an injective ring morphism `f : R →+* S`. -/
theorem isPartitionRegular_map_iff_of_injective {m n R S : Type*} [Semiring R] [Semiring S]
    [Fintype n] (f : R →+* S) (hf : Function.Injective f) (A : Matrix m n R) :
    (A.map f).IsPartitionRegular ↔ A.IsPartitionRegular := by
  have hmulVec : ∀ x : n → ℕ+,
      (A.map f).mulVec (fun j ↦ (x j : S)) = 0 ↔ A.mulVec (fun j ↦ (x j : R)) = 0 := fun x ↦ by
    simp only [funext_iff, Pi.zero_apply, mulVec, dotProduct, map_apply]
    refine forall_congr' fun i ↦ ?_
    have hcast : (∑ j : n, f (A i j) * (x j : S)) = f (∑ j : n, A i j * (x j : R)) := by
      rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [map_mul, map_natCast]
    rw [hcast, ← map_zero f, hf.eq_iff]
  simp only [isPartitionRegular_iff, hmulVec]

/-- Partition regularity of `A : Matrix m n ℤ` agrees with that of `A.map Int.cast` over `ℚ`. -/
theorem isPartitionRegular_map_intCast_iff {m n : Type*} [Fintype n] (A : Matrix m n ℤ) :
    (A.map (Int.cast : ℤ → ℚ)).IsPartitionRegular ↔ A.IsPartitionRegular :=
  isPartitionRegular_map_iff_of_injective (Int.castRingHom ℚ) Int.cast_injective A

/-- Column-permutation invariance of `Matrix.IsPartitionRegular` along `e : n' ≃ n`. -/
theorem isPartitionRegular_submatrix_equiv_iff {m n n' R : Type*} [Semiring R]
    [Fintype n] [Fintype n'] (A : Matrix m n R) (e : n' ≃ n) :
    (A.submatrix id e).IsPartitionRegular ↔ A.IsPartitionRegular := by
  refine ⟨fun h κ _ _ c ↦ ?_, fun h κ _ _ c ↦ ?_⟩
  · obtain ⟨x, hx_mono, hx_sol⟩ := h κ c
    have hsub := submatrix_mulVec_equiv A (fun j ↦ (x j : R)) id e
    refine ⟨x ∘ e.symm, hx_mono.comp_right e.symm, ?_⟩
    simpa [Function.comp_def] using hsub.symm.trans hx_sol
  · obtain ⟨y, hy_mono, hy_sol⟩ := h κ c
    have hsub := submatrix_mulVec_equiv A (fun j ↦ (y (e j) : R)) id e
    have hcomp : ((fun j ↦ (y (e j) : R)) ∘ e.symm) = fun j ↦ (y j : R) := by ext j; simp
    rw [hcomp, hy_sol] at hsub
    exact ⟨y ∘ e, hy_mono.comp_right e, hsub⟩

private lemma satisfiesColumnsCondition_submatrix_of_equiv {m n n' K : Type*} [Semiring K]
    (A : Matrix m n K) (e : n' ≃ n) (hA : A.SatisfiesColumnsCondition) :
    (A.submatrix id e).SatisfiesColumnsCondition := by
  obtain ⟨t, B, hne, hdisj, hcov, hspan⟩ := hA
  refine ⟨t, fun s ↦ (B s).map e.symm.toEmbedding, fun s ↦ (hne s).map, ?_,
    fun j ↦ let ⟨s, hs⟩ := hcov (e j); ⟨s, Finset.mem_map_equiv.mpr hs⟩, fun s ↦ ?_⟩
  · intro s₁ s₂ hs j hj₁ hj₂
    rw [Finset.mem_map_equiv] at hj₁ hj₂
    exact hdisj s₁ s₂ hs (e j) hj₁ hj₂
  · have hsum : ∑ j ∈ (B s).map e.symm.toEmbedding, (A.submatrix id e).col j =
        ∑ k ∈ B s, A.col k := by
      rw [Finset.sum_map]; exact Finset.sum_congr rfl fun k _ ↦ by ext i; simp [col]
    have hset : {v : m → K | ∃ u : Fin t, u < s ∧
          ∃ j ∈ (B u).map e.symm.toEmbedding, (A.submatrix id e).col j = v} =
        {v : m → K | ∃ u : Fin t, u < s ∧ ∃ k ∈ B u, A.col k = v} := by
      ext v; simp only [Set.mem_ofPred_eq, Finset.mem_map_equiv]
      exact exists_congr fun u ↦ and_congr_right fun _ ↦
        ⟨fun ⟨j, hj, hv⟩ ↦ ⟨e j, hj, by ext i; simpa [col] using congrFun hv i⟩,
         fun ⟨k, hk, hv⟩ ↦ ⟨e.symm k, by simpa using hk, by ext i; simpa [col] using congrFun hv i⟩⟩
    rw [hsum, hset]; exact hspan s

/-- Column-permutation invariance of `Matrix.SatisfiesColumnsCondition` along `e : n' ≃ n`. -/
theorem satisfiesColumnsCondition_submatrix_equiv_iff {m n n' K : Type*} [Semiring K]
    (A : Matrix m n K) (e : n' ≃ n) :
    (A.submatrix id e).SatisfiesColumnsCondition ↔ A.SatisfiesColumnsCondition := by
  refine ⟨fun h ↦ ?_, satisfiesColumnsCondition_submatrix_of_equiv A e⟩
  have h' := satisfiesColumnsCondition_submatrix_of_equiv (A.submatrix id e) e.symm h
  have hsub : (A.submatrix id e).submatrix id e.symm = A := by ext i j; simp
  rwa [hsub] at h'

/-- Columnwise application of `L : (m → R) ≃ₗ[R] (m' → R)` preserves `IsPartitionRegular`. -/
theorem isPartitionRegular_comp_linearEquiv_iff {m m' n R : Type*} [Semiring R] [Fintype n]
    (L : (m → R) ≃ₗ[R] (m' → R)) (A : Matrix m n R) :
    (of fun i' j ↦ L (A.col j) i').IsPartitionRegular ↔ A.IsPartitionRegular := by
  have hmulVec : ∀ x : n → ℕ+,
      (of fun i' j ↦ L (A.col j) i').mulVec (fun j ↦ (x j : R)) =
        L (A.mulVec (fun j ↦ (x j : R))) := fun x ↦ by
    have hlin : A.mulVec (fun j ↦ (x j : R)) = ∑ j : n, (x j : ℕ) • A.col j := by
      ext i; simp only [mulVec, dotProduct, col, Finset.sum_apply, nsmul_eq_mul]
      exact Finset.sum_congr rfl fun j _ ↦ (Nat.cast_commute (x j : ℕ) (A i j)).symm
    rw [hlin, map_sum]; ext i'
    simp only [mulVec, dotProduct, of_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_nsmul, Pi.smul_apply, nsmul_eq_mul]
    exact (Nat.cast_commute (x j : ℕ) (L (A.col j) i')).symm
  have hzero : ∀ x : n → ℕ+, (of fun i' j ↦ L (A.col j) i').mulVec (fun j ↦ (x j : R)) = 0 ↔
      A.mulVec (fun j ↦ (x j : R)) = 0 :=
    fun x ↦ by rw [hmulVec x, LinearEquiv.map_eq_zero_iff]
  simp only [isPartitionRegular_iff, hzero]

private lemma satisfiesColumnsCondition_comp_of_linearEquiv {m m' n K : Type*} [Semiring K]
    (L : (m → K) ≃ₗ[K] (m' → K)) (A : Matrix m n K) (hA : A.SatisfiesColumnsCondition) :
    (of fun i' j ↦ L (A.col j) i').SatisfiesColumnsCondition := by
  obtain ⟨t, B, hne, hdisj, hcov, hspan⟩ := hA
  refine ⟨t, B, hne, hdisj, hcov, fun s ↦ ?_⟩
  have hcol : ∀ j : n, (of fun i' k ↦ L (A.col k) i').col j = L (A.col j) := fun _ ↦ rfl
  have hsum : ∑ j ∈ B s, (of fun i' k ↦ L (A.col k) i').col j = L (∑ j ∈ B s, A.col j) := by
    rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ hcol j
  have hset : {v : m' → K | ∃ u : Fin t, u < s ∧
        ∃ j ∈ B u, (of fun i' k ↦ L (A.col k) i').col j = v} =
      (L.toLinearMap : (m → K) → (m' → K)) ''
        {v : m → K | ∃ u : Fin t, u < s ∧ ∃ j ∈ B u, A.col j = v} := by
    ext v; simp only [hcol, Set.mem_ofPred_eq, Set.mem_image]
    exact ⟨fun ⟨u, hu, j, hj, hv⟩ ↦ ⟨A.col j, ⟨u, hu, j, hj, rfl⟩, hv⟩,
      fun ⟨_, ⟨u, hu, j, hj, rfl⟩, hv⟩ ↦ ⟨u, hu, j, hj, hv⟩⟩
  rw [hsum, hset, ← Submodule.map_span]
  exact Submodule.mem_map_of_mem (hspan s)

/-- Columnwise application of `L : (m → K) ≃ₗ[K] (m' → K)` preserves Rado's columns condition. -/
theorem satisfiesColumnsCondition_comp_linearEquiv_iff {m m' n K : Type*} [Semiring K]
    (L : (m → K) ≃ₗ[K] (m' → K)) (A : Matrix m n K) :
    (of fun i' j ↦ L (A.col j) i').SatisfiesColumnsCondition ↔ A.SatisfiesColumnsCondition := by
  refine ⟨fun h ↦ ?_, satisfiesColumnsCondition_comp_of_linearEquiv L A⟩
  have h' := satisfiesColumnsCondition_comp_of_linearEquiv L.symm (of fun i' j ↦ L (A.col j) i') h
  have hback : (of fun i j ↦ L.symm ((of fun i' k ↦ L (A.col k) i').col j) i) = A := by
    ext i j; simp only [of_apply]
    have hcol : (of fun i' k ↦ L (A.col k) i').col j = L (A.col j) := by rfl
    rw [hcol, LinearEquiv.symm_apply_apply]; rfl
  rwa [hback] at h'

/-- Row-operation invariance of `Matrix.IsPartitionRegular` under `P : (Matrix m m R)ˣ`. -/
theorem isPartitionRegular_mul_unit_iff {m n R : Type*} [CommSemiring R]
    [Fintype m] [DecidableEq m] [Fintype n] (P : (Matrix m m R)ˣ) (A : Matrix m n R) :
    ((P : Matrix m m R) * A).IsPartitionRegular ↔ A.IsPartitionRegular := by
  refine ⟨fun h κ _ _ c ↦ ?_, fun h κ _ _ c ↦ ?_⟩
  · obtain ⟨x, hx_mono, hx_sol⟩ := h κ c
    have h1 := congrArg (mulVec (↑P⁻¹ : Matrix m m R)) hx_sol
    rw [mulVec_mulVec, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul, mulVec_zero] at h1
    exact ⟨x, hx_mono, h1⟩
  · obtain ⟨x, hx_mono, hx_sol⟩ := h κ c
    exact ⟨x, hx_mono, by rw [← mulVec_mulVec, hx_sol, mulVec_zero]⟩

/-- Row-operation invariance of `Matrix.SatisfiesColumnsCondition` under `P : (Matrix m m K)ˣ`. -/
theorem satisfiesColumnsCondition_mul_unit_iff {m n K : Type*} [CommSemiring K]
    [Fintype m] [DecidableEq m] (P : (Matrix m m K)ˣ) (A : Matrix m n K) :
    ((P : Matrix m m K) * A).SatisfiesColumnsCondition ↔ A.SatisfiesColumnsCondition := by
  let L : (m → K) ≃ₗ[K] (m → K) :=
    { toFun := mulVec (P : Matrix m m K), map_add' := mulVec_add (P : Matrix m m K)
      map_smul' := fun c v ↦ by simp [mulVec_smul]
      invFun := mulVec (↑P⁻¹ : Matrix m m K)
      left_inv := fun v ↦ by rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
      right_inv := fun v ↦ by rw [mulVec_mulVec, Units.mul_inv, one_mulVec] }
  have hPA : (P : Matrix m m K) * A = of fun i j ↦ L (A.col j) i := by
    ext i j; simp [L, Matrix.mul_apply, mulVec, dotProduct, col]
  rw [hPA, satisfiesColumnsCondition_comp_linearEquiv_iff]

/-- Nonzero scalar-multiple invariance of `Matrix.IsPartitionRegular` when `[NoZeroDivisors R]`. -/
theorem isPartitionRegular_smul_iff {m n R : Type*} [Semiring R] [NoZeroDivisors R]
    [Fintype n] {a : R} (ha : a ≠ 0) (A : Matrix m n R) :
    (a • A).IsPartitionRegular ↔ A.IsPartitionRegular := by
  have hzero : ∀ x : n → ℕ+,
      (a • A).mulVec (fun j ↦ (x j : R)) = 0 ↔ A.mulVec (fun j ↦ (x j : R)) = 0 := fun x ↦ by
    simp only [funext_iff, smul_mulVec, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, mul_eq_zero]
    exact forall_congr' fun _ ↦ or_iff_right ha
  simp only [isPartitionRegular_iff, hzero]

/-- Nonzero scalar-multiple invariance of `Matrix.SatisfiesColumnsCondition` over any field `K`. -/
theorem satisfiesColumnsCondition_smul_iff {m n K : Type*} [Field K]
    {a : K} (ha : a ≠ 0) (A : Matrix m n K) :
    (a • A).SatisfiesColumnsCondition ↔ A.SatisfiesColumnsCondition := by
  let L : (m → K) ≃ₗ[K] (m → K) :=
    { toFun := fun v ↦ a • v, map_add' := smul_add a
      map_smul' := fun c v ↦ by ext i; exact mul_left_comm a c (v i)
      invFun := fun v ↦ a⁻¹ • v
      left_inv := fun v ↦ inv_smul_smul₀ ha v
      right_inv := fun v ↦ smul_inv_smul₀ ha v }
  have haA : a • A = of fun i j ↦ L (A.col j) i := by rfl
  rw [haA, satisfiesColumnsCondition_comp_linearEquiv_iff]

end Invariance

section Specializations

/-- The `1 × n` single-equation matrix `Matrix.of fun _ j ↦ c j` indexed by `Unit × n`. -/
def singleEqMatrix {n R : Type*} (c : n → R) : Matrix Unit n R := of fun _ j ↦ c j

/-- Definitional equality for `Matrix.singleEqMatrix`. -/
lemma singleEqMatrix_def {n R : Type*} (c : n → R) : singleEqMatrix c = of fun _ j ↦ c j := by rfl

/-- Entry evaluation of `Matrix.singleEqMatrix c` at `(u, j)`. -/
@[simp, grind =] lemma singleEqMatrix_apply {n R : Type*} (c : n → R) (u : Unit) (j : n) :
    singleEqMatrix c u j = c j := by rfl

/-- Evaluating `(singleEqMatrix c).mulVec v` vanishes iff `∑ j : n, c j * v j = 0`. -/
@[simp, grind =]
theorem singleEqMatrix_mulVec_eq_zero_iff {n R : Type*} [NonUnitalNonAssocSemiring R] [Fintype n]
    (c : n → R) (v : n → R) :
    (singleEqMatrix c).mulVec v = 0 ↔ ∑ j : n, c j * v j = 0 := by
  simp [funext_iff, mulVec, dotProduct]

/-- Schur's `1 × 3` matrix `[1, 1, -1]` representing `x₁ + x₂ - x₃ = 0`. -/
def schurMatrix (R : Type*) [Ring R] : Matrix Unit (Fin 3) R := singleEqMatrix ![1, 1, -1]

/-- Definitional equality for `Matrix.schurMatrix`. -/
lemma schurMatrix_def (R : Type*) [Ring R] : schurMatrix R = singleEqMatrix ![1, 1, -1] := by rfl

/-- Entry evaluation of `Matrix.schurMatrix R` at `(u, j)`. -/
@[simp, grind =] lemma schurMatrix_apply (R : Type*) [Ring R] (u : Unit) (j : Fin 3) :
    schurMatrix R u j = (![1, 1, -1] : Fin 3 → R) j := by rfl

/-- Schur's matrix `[1, 1, -1]` over `ℚ` satisfies Rado's columns condition via `({0, 2}, {1})`. -/
theorem satisfiesColumnsCondition_schurMatrix :
    (schurMatrix ℚ).SatisfiesColumnsCondition := by
  rw [satisfiesColumnsCondition_iff_head_zero_and_tail_span]
  let B : Fin 2 → Finset (Fin 3) := ![{0, 2}, {1}]
  refine ⟨1, B, fun s ↦ by fin_cases s <;> decide, ?_,
    fun j ↦ by fin_cases j; exacts [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], ?_, ?_⟩
  · intro s₁ s₂ hs j hj₁ hj₂
    fin_cases s₁ <;> fin_cases s₂ <;>
      first | exact hs rfl | (revert hj₁ hj₂; fin_cases j <;> decide)
  · ext u
    change (∑ j ∈ ({0, 2} : Finset (Fin 3)), (schurMatrix ℚ).col j) u = 0
    rw [Finset.sum_apply, Finset.sum_pair (by decide)]; norm_num [col, schurMatrix]
  · intro s
    have hs : s.succ = (1 : Fin 2) := by fin_cases s; rfl
    rw [hs]
    have hmem : (schurMatrix ℚ).col 0 ∈ Submodule.span ℚ
        {v : Unit → ℚ | ∃ u : Fin 2, u < (1 : Fin 2) ∧ ∃ j ∈ B u, (schurMatrix ℚ).col j = v} :=
      Submodule.subset_span ⟨0, by decide, 0, by decide, rfl⟩
    have heq : ∑ j ∈ B 1, (schurMatrix ℚ).col j = (schurMatrix ℚ).col 0 := by
      ext u; change (∑ j ∈ ({1} : Finset (Fin 3)), (schurMatrix ℚ).col j) u = _
      rw [Finset.sum_apply, Finset.sum_singleton]; norm_num [col, schurMatrix]
    rwa [heq]

/-- The `1 × 3` arithmetic progression matrix `[1, -2, 1]` representing `x₁ - 2 x₂ + x₃ = 0`. -/
def arithProgMatrix (R : Type*) [Ring R] : Matrix Unit (Fin 3) R := singleEqMatrix ![1, -2, 1]

/-- Definitional equality for `Matrix.arithProgMatrix`. -/
lemma arithProgMatrix_def (R : Type*) [Ring R] : arithProgMatrix R = singleEqMatrix ![1, -2, 1] :=
  by rfl

/-- Entry evaluation of `Matrix.arithProgMatrix R` at `(u, j)`. -/
@[simp, grind =] lemma arithProgMatrix_apply (R : Type*) [Ring R] (u : Unit) (j : Fin 3) :
    arithProgMatrix R u j = (![1, -2, 1] : Fin 3 → R) j := by rfl

/-- The progression matrix `[1, -2, 1]` over `ℚ` satisfies Rado's columns condition. -/
theorem satisfiesColumnsCondition_arithProgMatrix :
    (arithProgMatrix ℚ).SatisfiesColumnsCondition := by
  rw [satisfiesColumnsCondition_iff_head_zero_and_tail_span]
  refine ⟨0, fun _ ↦ Finset.univ, fun _ ↦ ⟨0, Finset.mem_univ 0⟩,
    fun s₁ s₂ hs ↦ absurd (Fin.ext (by omega)) hs,
    fun j ↦ ⟨0, Finset.mem_univ j⟩, ?_, fun s ↦ Fin.elim0 s⟩
  ext u
  have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  change (∑ j ∈ (Finset.univ : Finset (Fin 3)), (arithProgMatrix ℚ).col j) u = 0
  rw [Finset.sum_apply, huniv, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  norm_num [col, arithProgMatrix]

/-- The `1 × 2` double-value matrix `[2, -1]` representing `2 x₁ - x₂ = 0`. -/
def doubleValueMatrix (R : Type*) [Ring R] : Matrix Unit (Fin 2) R := singleEqMatrix ![2, -1]

/-- Definitional equality for `Matrix.doubleValueMatrix`. -/
lemma doubleValueMatrix_def (R : Type*) [Ring R] :
    doubleValueMatrix R = singleEqMatrix ![2, -1] := by rfl

/-- Entry evaluation of `Matrix.doubleValueMatrix R` at `(u, j)`. -/
@[simp, grind =] lemma doubleValueMatrix_apply (R : Type*) [Ring R] (u : Unit) (j : Fin 2) :
    doubleValueMatrix R u j = (![2, -1] : Fin 2 → R) j := by rfl

/-- The `1 × 2` matrix `[2, -1]` over `ℚ` fails Rado's columns condition. -/
theorem not_satisfiesColumnsCondition_doubleValueMatrix :
    ¬ (doubleValueMatrix ℚ).SatisfiesColumnsCondition := by
  rw [satisfiesColumnsCondition_iff_head_zero_and_tail_span]
  rintro ⟨_, B, hne, _, _, hzero, _⟩
  have hval : (∑ j ∈ B 0, (doubleValueMatrix ℚ).col j) () = 0 := congrFun hzero ()
  rw [Finset.sum_apply] at hval
  by_cases h0 : (0 : Fin 2) ∈ B 0 <;> by_cases h1 : (1 : Fin 2) ∈ B 0
  · have hB : B 0 = {0, 1} := by ext j; fin_cases j <;> simp [h0, h1]
    rw [hB, Finset.sum_pair (by decide)] at hval; norm_num [col, doubleValueMatrix] at hval
  · have hB : B 0 = {0} := by ext j; fin_cases j <;> simp [h0, h1]
    rw [hB, Finset.sum_singleton] at hval; norm_num [col, doubleValueMatrix] at hval
  · have hB : B 0 = {1} := by ext j; fin_cases j <;> simp [h0, h1]
    rw [hB, Finset.sum_singleton] at hval; norm_num [col, doubleValueMatrix] at hval
  · obtain ⟨j, hj⟩ := hne 0; fin_cases j; exacts [h0 hj, h1 hj]

/-- The `1 × 2` matrix `[2, -1]` over `ℚ` is not partition regular over `ℕ+` (`2`-adic parity). -/
theorem not_isPartitionRegular_doubleValueMatrix :
    ¬ (doubleValueMatrix ℚ).IsPartitionRegular := by
  intro hpr
  let c : ℕ+ → Fin 2 := fun x ↦ ⟨((x : ℕ).factorization 2) % 2, Nat.mod_lt _ (by omega)⟩
  obtain ⟨x, ⟨i, hi⟩, hsol⟩ := hpr (Fin 2) c
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  rw [doubleValueMatrix_def, singleEqMatrix_mulVec_eq_zero_iff, huniv,
    Finset.sum_pair (by decide)] at hsol
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hsol
  have hx_rat : (2 : ℚ) * (x 0 : ℕ) = (x 1 : ℕ) := by linarith
  have hx_nat : (x 1 : ℕ) = 2 * (x 0 : ℕ) := by exact_mod_cast hx_rat.symm
  have hfact : ((x 1 : ℕ).factorization 2) = ((x 0 : ℕ).factorization 2) + 1 := by
    rw [hx_nat, Nat.factorization_mul (by omega) (x 0).ne_zero, add_apply,
      Nat.Prime.factorization_self Nat.prime_two, add_comm]
  have hmod : ((x 1 : ℕ).factorization 2) % 2 = ((x 0 : ℕ).factorization 2) % 2 :=
    congrArg Fin.val ((hi 1).trans (hi 0).symm)
  omega

end Specializations

end Matrix

/-! ### 3. Homogeneous Progression Lemma with Step Multiplier -/

namespace Nat

/-- **Homogeneous Progression Lemma with Step Multiplier**: for every palette size `r : ℕ` and
positive integers `1 ≤ q` and `1 ≤ k`, there exists `N ≥ 1` such that every `r`-coloring
`c : {x : ℕ // 1 ≤ x ∧ x ≤ N} → Fin r` admits `a, d ≥ 1` and `i : Fin r` satisfying `q * d ≤ N`,
`q * a + k * d ≤ N`, `c (q * d) = i`, and `c (q * a + u * d) = i` for all `0 ≤ u ≤ k`. -/
theorem exists_homogeneous_brauer_bound (r q k : ℕ) (hq : 1 ≤ q) (hk : 1 ≤ k) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ c : {x : ℕ // 1 ≤ x ∧ x ≤ N} → Fin r,
      ∃ (a d : ℕ) (i : Fin r) (ha : 1 ≤ a) (hd : 1 ≤ d) (hqd : q * d ≤ N)
        (hqakd : q * a + k * d ≤ N),
          c ⟨q * d, Nat.mul_pos hq hd, hqd⟩ = i ∧
          ∀ (u : ℕ) (hu : u ≤ k),
            c ⟨q * a + u * d, by have := Nat.mul_pos hq ha; omega, by
              have := Nat.mul_le_mul_right d hu; omega⟩ = i := by
  induction r with
  | zero => exact ⟨1, le_rfl, fun c ↦ Fin.elim0 (c ⟨1, le_rfl, le_rfl⟩)⟩
  | succ r ih =>
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · exact ⟨q + k, by omega, fun _ ↦ ⟨1, 1, 0, le_rfl, le_rfl, by omega, by omega,
        Fin.ext (by omega), fun _ _ ↦ Fin.ext (by omega)⟩⟩
    obtain ⟨Nr, hNr_pos, hNr⟩ := ih
    let L : ℕ := k * Nr + 1
    let M : ℕ := max (Nat.vanDerWaerden (r + 1) L) 1
    have hM_pos : 1 ≤ M := le_max_right _ _
    have hM_ramsey : Nat.IsArithProgRamsey M (fun _ : Fin (r + 1) ↦ L) :=
      (Nat.isArithProgRamsey_vanDerWaerden (r + 1) L).mono_left (le_max_left _ _)
    let N : ℕ := q * (q * M)
    refine ⟨N, Nat.mul_pos hq (Nat.mul_pos hq hM_pos), fun c ↦ ?_⟩
    have hqM_le_N : q * M ≤ N := Nat.le_mul_of_pos_left (q * M) hq
    let c_tilde : {y : ℕ // 1 ≤ y ∧ y ≤ M} → Fin (r + 1) :=
      fun y ↦ c ⟨q * y.val, Nat.mul_pos hq y.property.1,
          (Nat.mul_le_mul_left q y.property.2).trans hqM_le_N⟩
    obtain ⟨i₀, a₀, d₀, ha₀_pos, hd₀_pos, hprog₀'⟩ :=
      Nat.isArithProgRamsey_iff_iccOne.mp hM_ramsey c_tilde
    have had₀ : a₀ + (L - 1) * d₀ ≤ M := (hprog₀' (L - 1) (by omega)).1.2
    have hprog₀ : ∀ (u : ℕ) (hu : u < L), c_tilde ⟨a₀ + u * d₀, (hprog₀' u hu).1⟩ = i₀ :=
      fun u hu ↦ (hprog₀' u hu).2
    have hkNrd₀ : a₀ + k * Nr * d₀ ≤ M := by
      have hL1 : L - 1 = k * Nr := by omega
      simpa [hL1] using had₀
    have hd₀Nr_le_M : d₀ * Nr ≤ M := by
      have h1 := Nat.mul_le_mul_right (Nr * d₀) hk; nlinarith
    have hstep_bound : ∀ z : ℕ, z ≤ Nr → q * (q * (d₀ * z)) ≤ N := fun z hz ↦
      Nat.mul_le_mul_left q (Nat.mul_le_mul_left q ((Nat.mul_le_mul_left d₀ hz).trans hd₀Nr_le_M))
    by_cases hex : ∃ (z : ℕ) (hz1 : 1 ≤ z) (hz2 : z ≤ Nr),
        c ⟨q * (q * (d₀ * z)), Nat.mul_pos hq (Nat.mul_pos hq (Nat.mul_pos hd₀_pos hz1)),
          hstep_bound z hz2⟩ = i₀
    · obtain ⟨z, hz1, hz2, hcz⟩ := hex
      let d : ℕ := q * (d₀ * z)
      have hqakd : q * a₀ + k * d ≤ N := by
        have hkz : k * z * d₀ ≤ k * Nr * d₀ :=
          Nat.mul_le_mul_right d₀ (Nat.mul_le_mul_left k hz2)
        have h2 : a₀ + k * z * d₀ ≤ M := by omega
        have h3 : q * a₀ + k * d = q * (a₀ + k * z * d₀) := by dsimp only [d]; ring
        exact h3 ▸ (Nat.mul_le_mul_left q h2).trans hqM_le_N
      refine ⟨a₀, d, i₀, ha₀_pos, Nat.mul_pos hq (Nat.mul_pos hd₀_pos hz1),
        hstep_bound z hz2, hqakd, hcz, fun u hu ↦ ?_⟩
      have huz : u * z < L := by have := Nat.mul_le_mul hu hz2; omega
      have hval : q * (a₀ + u * z * d₀) = q * a₀ + u * d := by dsimp only [d]; ring
      exact (congrArg c (Subtype.ext hval.symm)).trans (hprog₀ (u * z) huz)
    · push Not at hex
      let shrinkColor : {j : Fin (r + 1) // j ≠ i₀} → Fin r := fun j ↦
        if hj : j.val.val < i₀.val then ⟨j.val.val, by omega⟩
        else ⟨j.val.val - 1, by
          have hne : j.val.val ≠ i₀.val := fun h ↦ j.property (Fin.ext h)
          have hlt := j.val.isLt; omega⟩
      have hshrink_inj : ∀ x y : {j : Fin (r + 1) // j ≠ i₀},
          shrinkColor x = shrinkColor y → x.val = y.val := fun x y hxy ↦ by
        have hval := congrArg Fin.val hxy; dsimp only [shrinkColor] at hval
        have hne_x : x.val.val ≠ i₀.val := fun h ↦ x.property (Fin.ext h)
        have hne_y : y.val.val ≠ i₀.val := fun h ↦ y.property (Fin.ext h)
        split_ifs at hval <;> simp only at hval <;> exact Fin.ext (by omega)
      let c_sub : {z : ℕ // 1 ≤ z ∧ z ≤ Nr} → {j : Fin (r + 1) // j ≠ i₀} := fun z ↦
        ⟨c ⟨q * (q * (d₀ * z.val)), Nat.mul_pos hq (Nat.mul_pos hq
            (Nat.mul_pos hd₀_pos z.property.1)),
          hstep_bound z.val z.property.2⟩, fun h ↦ hex z.val z.property.1 z.property.2 h⟩
      obtain ⟨a₁, d₁, i₁, ha₁_pos, hd₁_pos, hqd₁, hqakd₁, hcd₁, hprog₁⟩ :=
        hNr (fun z ↦ shrinkColor (c_sub z))
      let s : ℕ := q * (q * d₀)
      have hs_pos : 1 ≤ s := Nat.mul_pos hq (Nat.mul_pos hq hd₀_pos)
      let a : ℕ := s * a₁
      let d : ℕ := s * d₁
      have hqd : q * d ≤ N := by
        have h1 : q * d = q * (q * (d₀ * (q * d₁))) := by dsimp only [d, s]; ring
        exact h1 ▸ hstep_bound (q * d₁) hqd₁
      have hqakd : q * a + k * d ≤ N := by
        have h1 : q * a + k * d = q * (q * (d₀ * (q * a₁ + k * d₁))) := by
          dsimp only [a, d, s]; ring
        exact h1 ▸ hstep_bound (q * a₁ + k * d₁) hqakd₁
      let z_step : {z : ℕ // 1 ≤ z ∧ z ≤ Nr} := ⟨q * d₁, Nat.mul_pos hq hd₁_pos, hqd₁⟩
      refine ⟨a, d, (c_sub z_step).val, Nat.mul_pos hs_pos ha₁_pos, Nat.mul_pos hs_pos hd₁_pos,
        hqd, hqakd, ?_, fun u hu ↦ ?_⟩
      · have hval : q * d = q * (q * (d₀ * z_step.val)) := by dsimp only [d, s, z_step]; ring
        exact congrArg c (Subtype.ext hval)
      · let z_u : {z : ℕ // 1 ≤ z ∧ z ≤ Nr} :=
          ⟨q * a₁ + u * d₁, by have := Nat.mul_pos hq ha₁_pos; omega, by
            have := Nat.mul_le_mul_right d₁ hu; omega⟩
        have hfull_eq : (c_sub z_u).val = (c_sub z_step).val :=
          hshrink_inj (c_sub z_u) (c_sub z_step) ((hprog₁ u hu).trans hcd₁.symm)
        have hval : q * a + u * d = q * (q * (d₀ * z_u.val)) := by dsimp only [a, d, s, z_u]; ring
        exact (congrArg c (Subtype.ext hval)).trans hfull_eq

end Nat

namespace PNat

/-- Infinitary homogeneous Brauer progression lemma on `ℕ+`: for every finite palette `κ`, positive
integers `q, k : ℕ+`, and coloring `c : ℕ+ → κ`, there exist `a, d : ℕ+` and `i : κ` with
`c (q * d) = i` and `c ⟨(q : ℕ) * (a : ℕ) + u * (d : ℕ), _⟩ = i` for all `0 ≤ u ≤ (k : ℕ)`. -/
theorem exists_mono_homogeneous_prog {κ : Type*} [Finite κ] (q k : ℕ+) (c : ℕ+ → κ) :
    ∃ (a d : ℕ+) (i : κ), c (q * d) = i ∧ ∀ u : ℕ, u ≤ (k : ℕ) →
      c ⟨(q : ℕ) * (a : ℕ) + u * (d : ℕ),
        Nat.add_pos_left (Nat.mul_pos q.pos a.pos) (u * (d : ℕ))⟩ = i := by
  have hκ : Nonempty κ := ⟨c 1⟩
  obtain ⟨r, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
  obtain ⟨N, _, hN⟩ := Nat.exists_homogeneous_brauer_bound r (q : ℕ) (k : ℕ) q.pos k.pos
  obtain ⟨a, d, i, ha, hd, _, _, hcd, hprog⟩ := hN (fun x ↦ e (c ⟨x.val, x.property.1⟩))
  exact ⟨⟨a, ha⟩, ⟨d, hd⟩, e.symm i,
    e.injective (by rw [Equiv.apply_symm_apply]; exact hcd),
    fun u hu ↦ e.injective (by rw [Equiv.apply_symm_apply]; exact hprog u hu)⟩

end PNat

/-! ### 4. Rado's Single-Equation Theorem -/

namespace Matrix

section RadoSingleEquation

private lemma natAbs_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∑ i ∈ s, f i).natAbs ≤ ∑ i ∈ s, (f i).natAbs := by
  classical
  refine Finset.induction_on s (by simp) fun a t hat ih ↦ ?_
  rw [Finset.sum_insert hat, Finset.sum_insert hat]
  exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

/-- Partition regularity of `singleEqMatrix c` over `R` is equivalent to every finite nonempty
coloring `χ : ℕ+ → κ` admitting a monochromatic `x : n → ℕ+` with `∑ j, c j * (x j : R) = 0`. -/
theorem isPartitionRegular_singleEqMatrix_iff {n R : Type*} [Semiring R] [Fintype n]
    (c : n → R) :
    (singleEqMatrix c).IsPartitionRegular ↔
      ∀ (κ : Type) [Finite κ] [Nonempty κ] (χ : ℕ+ → κ),
        ∃ x : n → ℕ+, IsMonoVec χ x ∧ ∑ j : n, c j * (x j : R) = 0 := by
  simp only [isPartitionRegular_iff, singleEqMatrix_mulVec_eq_zero_iff]

/-- Over `ℚ` and `ℤ`, partition regularity of `singleEqMatrix` is unconditionally equivalent. -/
theorem isPartitionRegular_singleEqMatrix_rat_iff_int {n : Type*} [Fintype n] (c : n → ℤ) :
    (singleEqMatrix fun j ↦ (c j : ℚ)).IsPartitionRegular ↔
      (singleEqMatrix c).IsPartitionRegular := by
  have hmap : (singleEqMatrix fun j ↦ (c j : ℚ)) = (singleEqMatrix c).map (Int.cast : ℤ → ℚ) := rfl
  rw [hmap, isPartitionRegular_map_intCast_iff]

/-- Rado's columns condition for a `1 × n` matrix `singleEqMatrix c` with nonzero entries over a
field `K` (`[Finite n] [Nonempty n]`) holds iff some nonempty `J : Finset n` has
`∑ j ∈ J, c j = 0`. -/
theorem satisfiesColumnsCondition_singleEqMatrix_iff {n K : Type*} [Field K]
    [Finite n] [Nonempty n] {c : n → K} (hc : ∀ j : n, c j ≠ 0) :
    (singleEqMatrix c).SatisfiesColumnsCondition ↔
      ∃ J : Finset n, J.Nonempty ∧ ∑ j ∈ J, c j = 0 := by
  rw [satisfiesColumnsCondition_iff_head_zero_and_tail_span]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, B, hne, _, _, hzero, _⟩
    have hval : (∑ j ∈ B 0, (singleEqMatrix c).col j) () = 0 := congrFun hzero ()
    exact ⟨B 0, hne 0, by rwa [Finset.sum_apply] at hval⟩
  · rintro ⟨J, ⟨j₀, hj₀⟩, hJ_sum⟩
    classical
    cases nonempty_fintype n
    have hJ_ne' : J.Nonempty := ⟨j₀, hj₀⟩
    have hJ_zero_col : (∑ j ∈ J, (singleEqMatrix c).col j) = 0 := by
      ext u; change (∑ j ∈ J, (singleEqMatrix c).col j) u = 0
      rwa [Finset.sum_apply]
    by_cases hJ_univ : J = Finset.univ
    · subst hJ_univ
      exact ⟨0, fun _ ↦ Finset.univ, fun _ ↦ hJ_ne',
        fun s₁ s₂ hs ↦ absurd (Fin.ext (by omega)) hs,
        fun j ↦ ⟨0, Finset.mem_univ j⟩, hJ_zero_col, fun s ↦ Fin.elim0 s⟩
    · have hJc_ne : Jᶜ.Nonempty := by
        rw [← Finset.ne_empty_iff_nonempty]; intro hempty; apply hJ_univ
        ext j; simp only [Finset.mem_univ, iff_true]; by_contra hj
        exact Finset.notMem_empty j (hempty ▸ Finset.mem_compl.mpr hj)
      let B : Fin 2 → Finset n := ![J, Jᶜ]
      refine ⟨1, B, fun s ↦ by fin_cases s; exacts [hJ_ne', hJc_ne], ?_,
        fun j ↦ if hj : j ∈ J then ⟨0, hj⟩ else ⟨1, Finset.mem_compl.mpr hj⟩, hJ_zero_col, ?_⟩
      · intro s₁ s₂ hs j hj₁ hj₂
        fin_cases s₁ <;> fin_cases s₂
        exacts [hs rfl, (Finset.mem_compl.mp hj₂) hj₁, (Finset.mem_compl.mp hj₁) hj₂, hs rfl]
      · intro s
        have hs : s.succ = (1 : Fin 2) := by fin_cases s; rfl
        rw [hs]
        let v₀ : Unit → K := (singleEqMatrix c).col j₀
        have hv₀_mem : v₀ ∈ Submodule.span K {v : Unit → K | ∃ u : Fin 2, u < (1 : Fin 2) ∧
            ∃ j ∈ B u, (singleEqMatrix c).col j = v} :=
          Submodule.subset_span ⟨0, by decide, j₀, hj₀, rfl⟩
        let w : Unit → K := ∑ j ∈ B 1, (singleEqMatrix c).col j
        have hw_eq : w = (w () / c j₀) • v₀ := by
          ext ⟨⟩; simp only [Pi.smul_apply, smul_eq_mul, v₀, col]
          exact (div_mul_cancel₀ (w ()) (hc j₀)).symm
        change w ∈ _; rw [hw_eq]; exact Submodule.smul_mem _ _ hv₀_mem

/-- Sufficiency in Rado's single-equation theorem: if a nonempty `J : Finset n` satisfies
`∑ j ∈ J, c j = 0` for nonzero integers `c : n → ℤ`, then `singleEqMatrix c` is partition regular
over `ℕ+`. -/
theorem isPartitionRegular_singleEqMatrix_of_exists_sum_eq_zero {n : Type*} [Fintype n]
    {c : n → ℤ} (hc : ∀ j : n, c j ≠ 0)
    (hJ : ∃ J : Finset n, J.Nonempty ∧ ∑ j ∈ J, c j = 0) :
    (singleEqMatrix c).IsPartitionRegular := by
  classical
  obtain ⟨J, ⟨j₀, hj₀⟩, hJ_sum⟩ := hJ
  rw [isPartitionRegular_iff_forall_fin]
  intro r hr χ
  let S : ℤ := ∑ j ∈ Jᶜ, c j
  by_cases hS : S = 0
  · refine ⟨fun _ ↦ 1, IsMonoVec.const χ 1, ?_⟩
    rw [singleEqMatrix_mulVec_eq_zero_iff]
    have h1 : (∑ j : n, c j * ((1 : ℕ+) : ℤ)) = ∑ j : n, c j := by simp
    have hSc : ∑ j ∈ Jᶜ, c j = 0 := hS
    rw [h1, ← Finset.sum_add_sum_compl J, hJ_sum, hSc, add_zero]
  · have hex_opp : ∃ j_star ∈ J, c j_star * S < 0 := by
      rcases lt_or_gt_of_ne hS with hS_neg | hS_pos
      · by_contra hno; push Not at hno
        have hnonpos : ∀ j ∈ J, c j ≤ 0 := fun j hj ↦ by have := hno j hj; nlinarith
        exact hc j₀ ((Finset.sum_eq_zero_iff_of_nonpos hnonpos).mp hJ_sum j₀ hj₀)
      · by_contra hno; push Not at hno
        have hnonneg : ∀ j ∈ J, 0 ≤ c j := fun j hj ↦ by have := hno j hj; nlinarith
        exact hc j₀ ((Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hJ_sum j₀ hj₀)
    obtain ⟨j_star, hj_star_mem, hopp⟩ := hex_opp
    let q : ℕ := (c j_star).natAbs
    let k : ℕ := S.natAbs
    have hq_pos : 1 ≤ q := Int.natAbs_pos.mpr (hc j_star)
    have hk_pos : 1 ≤ k := Int.natAbs_pos.mpr hS
    have hrel : c j_star * (k : ℤ) + (q : ℤ) * S = 0 := by
      rcases lt_trichotomy (c j_star) 0 with hc_neg | hc_zero | hc_pos
      · have hS_pos : 0 < S := by nlinarith
        rw [Int.ofNat_natAbs_of_nonpos hc_neg.le, Int.natAbs_of_nonneg hS_pos.le]; ring
      · exact absurd hc_zero (hc j_star)
      · have hS_neg : S < 0 := by nlinarith
        rw [Int.natAbs_of_nonneg hc_pos.le, Int.ofNat_natAbs_of_nonpos hS_neg.le]; ring
    obtain ⟨a, d, i, hc_qd, hprog⟩ :=
      PNat.exists_mono_homogeneous_prog ⟨q, hq_pos⟩ ⟨k, hk_pos⟩ χ
    let val_star : ℕ+ := ⟨q * (a : ℕ) + k * (d : ℕ), Nat.add_pos_left (Nat.mul_pos hq_pos a.pos) _⟩
    let val_J : ℕ+ := ⟨q * (a : ℕ), Nat.mul_pos hq_pos a.pos⟩
    let val_Jc : ℕ+ := ⟨q, hq_pos⟩ * d
    let x : n → ℕ+ := fun j ↦ if j = j_star then val_star else if j ∈ J then val_J else val_Jc
    have hx_mono : IsMonoVec χ x := ⟨i, fun j ↦ by
      dsimp only [x]; split_ifs
      · simpa [val_star] using hprog k le_rfl
      · simpa [val_J] using hprog 0 (Nat.zero_le k)
      · exact hc_qd⟩
    refine ⟨x, hx_mono, ?_⟩
    rw [singleEqMatrix_mulVec_eq_zero_iff, ← Finset.sum_add_sum_compl J]
    have hsum_Jc : ∑ j ∈ Jᶜ, c j * (x j : ℤ) = S * ((q : ℤ) * (d : ℤ)) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_not_J : j ∉ J := Finset.mem_compl.mp hj
      have hj_ne_star : j ≠ j_star := fun h ↦ hj_not_J (h ▸ hj_star_mem)
      have hnat : ((x j : ℕ+) : ℕ) = q * (d : ℕ) := by
        simp only [x, hj_ne_star, hj_not_J, ↓reduceIte, val_Jc]; rfl
      have hxj : (x j : ℤ) = (q : ℤ) * (d : ℤ) := by exact_mod_cast hnat
      rw [hxj]
    have hsum_J : ∑ j ∈ J, c j * (x j : ℤ) =
        (∑ j ∈ J, c j) * ((q : ℤ) * (a : ℤ)) + c j_star * ((k : ℤ) * (d : ℤ)) := by
      rw [← Finset.insert_erase hj_star_mem, Finset.sum_insert (Finset.notMem_erase j_star J),
        Finset.sum_insert (Finset.notMem_erase j_star J)]
      have hx_star : (x j_star : ℤ) = (q : ℤ) * (a : ℤ) + (k : ℤ) * (d : ℤ) := by simp [x, val_star]
      have herase : ∑ j ∈ J.erase j_star, c j * (x j : ℤ) =
          (∑ j ∈ J.erase j_star, c j) * ((q : ℤ) * (a : ℤ)) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j hj ↦ ?_
        obtain ⟨hj_ne, hj_in⟩ := Finset.mem_erase.mp hj
        have hxj : (x j : ℤ) = (q : ℤ) * (a : ℤ) := by simp [x, hj_ne, hj_in, val_J]
        rw [hxj]
      rw [hx_star, herase]; ring
    rw [hsum_J, hsum_Jc, hJ_sum, zero_mul, zero_add]
    calc c j_star * ((k : ℤ) * (d : ℤ)) + S * ((q : ℤ) * (d : ℤ))
      _ = (c j_star * (k : ℤ) + (q : ℤ) * S) * (d : ℤ) := by ring
      _ = 0 := by rw [hrel, zero_mul]

/-- Necessity in Rado's single-equation theorem: if `singleEqMatrix c` (`[Fintype n] [Nonempty n]`)
is partition regular over `ℕ+`, then some nonempty subset `J : Finset n` has `∑ j ∈ J, c j = 0`. -/
theorem exists_sum_eq_zero_of_isPartitionRegular_singleEqMatrix {n : Type*}
    [Fintype n] [Nonempty n] {c : n → ℤ} (hpr : (singleEqMatrix c).IsPartitionRegular) :
    ∃ J : Finset n, J.Nonempty ∧ ∑ j ∈ J, c j = 0 := by
  classical
  let B : ℕ := ∑ j : n, (c j).natAbs
  obtain ⟨p, hpB, hp⟩ := Nat.exists_infinite_primes (B + 2)
  have hp_fact : Fact p.Prime := ⟨hp⟩
  let Palette : Type := {u : ZMod p // u ≠ 0}
  have hPalette_ne : Nonempty Palette := ⟨⟨1, one_ne_zero⟩⟩
  let mPart : ℕ+ → ℕ := fun x ↦ (x : ℕ) / p ^ ((x : ℕ).factorization p)
  let χ : ℕ+ → Palette := fun x ↦
    ⟨(mPart x : ZMod p), fun h0 ↦
      Nat.not_dvd_ordCompl hp x.ne_zero ((ZMod.natCast_eq_zero_iff (mPart x) p).mp h0)⟩
  obtain ⟨x, ⟨u, hmono⟩, hsol⟩ := hpr Palette χ
  rw [singleEqMatrix_mulVec_eq_zero_iff] at hsol
  let e : ℕ := Finset.univ.inf' Finset.univ_nonempty (fun j ↦ (x j : ℕ).factorization p)
  let J : Finset n := Finset.univ.filter (fun j ↦ (x j : ℕ).factorization p = e)
  have hJ_nonempty : J.Nonempty := by
    obtain ⟨j₀, _, hj₀⟩ :=
      Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j ↦ (x j : ℕ).factorization p)
    exact ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀.symm⟩⟩
  have hle_e : ∀ j : n, e ≤ (x j : ℕ).factorization p :=
    fun j ↦ Finset.inf'_le (fun k ↦ (x k : ℕ).factorization p) (Finset.mem_univ j)
  have hx_decomp : ∀ j : n, (x j : ℤ) =
      (p : ℤ) ^ e * ((p : ℤ) ^ ((x j : ℕ).factorization p - e) * (mPart (x j) : ℤ)) := fun j ↦ by
    have hnat : p ^ ((x j : ℕ).factorization p) * mPart (x j) = (x j : ℕ) :=
      Nat.ordProj_mul_ordCompl_eq_self (x j : ℕ) p
    have hpow : p ^ ((x j : ℕ).factorization p) = p ^ e * p ^ ((x j : ℕ).factorization p - e) := by
      rw [← pow_add, Nat.add_sub_of_le (hle_e j)]
    have hnat' : (x j : ℕ) = p ^ e * (p ^ ((x j : ℕ).factorization p - e) * mPart (x j)) :=
      hnat.symm.trans (by rw [hpow, mul_assoc])
    exact_mod_cast hnat'
  have hdiv : ∑ j : n,
      c j * ((p : ℤ) ^ ((x j : ℕ).factorization p - e) * (mPart (x j) : ℤ)) = 0 := by
    have hsum' : (p : ℤ) ^ e *
        ∑ j : n, c j * ((p : ℤ) ^ ((x j : ℕ).factorization p - e) * (mPart (x j) : ℤ)) = 0 := by
      rw [Finset.mul_sum]
      refine (Finset.sum_congr rfl (fun j _ ↦ ?_)).trans hsol
      rw [hx_decomp j]; ring
    exact (mul_eq_zero.mp hsum').resolve_left (pow_ne_zero e (Int.natCast_ne_zero.mpr hp.ne_zero))
  have hmod : (u.val : ZMod p) * (∑ j ∈ J, (c j : ZMod p)) = 0 := by
    have hcast := congrArg (Int.cast : ℤ → ZMod p) hdiv
    rw [Int.cast_zero] at hcast
    push_cast at hcast
    rw [← Finset.sum_add_sum_compl J] at hcast
    have hcompl : ∑ j ∈ Jᶜ,
        (c j : ZMod p) * ((p : ZMod p) ^ ((x j : ℕ).factorization p - e) * (mPart (x j) : ZMod p)) =
          0 := Finset.sum_eq_zero fun j hj ↦ by
      have hj_ne : (x j : ℕ).factorization p ≠ e := by simpa [J] using hj
      have hj_gt : 1 ≤ (x j : ℕ).factorization p - e := by have := hle_e j; omega
      have hp0 : (p : ZMod p) ^ ((x j : ℕ).factorization p - e) = 0 := by
        rw [CharP.cast_eq_zero (ZMod p) p, zero_pow (by omega)]
      rw [hp0, zero_mul, mul_zero]
    have hJsum : ∑ j ∈ J,
        (c j : ZMod p) * ((p : ZMod p) ^ ((x j : ℕ).factorization p - e) * (mPart (x j) : ZMod p)) =
          (u.val : ZMod p) * ∑ j ∈ J, (c j : ZMod p) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hchi : (mPart (x j) : ZMod p) = u.val := congrArg Subtype.val (hmono j)
      rw [(Finset.mem_filter.mp hj).2, Nat.sub_self, pow_zero, one_mul, hchi, mul_comm]
    rwa [hcompl, add_zero, hJsum] at hcast
  have hdvd : (p : ℤ) ∣ ∑ j ∈ J, c j := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa using (mul_eq_zero.mp hmod).resolve_left u.property
  have habs_lt : (∑ j ∈ J, c j).natAbs < p := by
    have h1 := natAbs_sum_le J c
    have h2 : ∑ j ∈ J, (c j).natAbs ≤ B :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    omega
  refine ⟨J, hJ_nonempty, ?_⟩
  obtain ⟨k, hk⟩ := hdvd
  have hk_abs : (∑ j ∈ J, c j).natAbs = p * k.natAbs := by
    rw [hk, Int.natAbs_mul, Int.natAbs_natCast]
  have hk0 : k.natAbs = 0 := by
    rcases Nat.eq_zero_or_pos k.natAbs with h0 | hpos
    · exact h0
    · have := Nat.le_mul_of_pos_right p hpos; omega
  rw [hk, Int.natAbs_eq_zero.mp hk0, mul_zero]

/-- **Rado's Single-Equation Theorem** (subset-sum characterization over `ℤ`): for a nonempty
finite index type `n` and nonzero integer coefficients `c : n → ℤ`, `singleEqMatrix c` is partition
regular over `ℕ+` iff some nonempty subset `J : Finset n` satisfies `∑ j ∈ J, c j = 0`. -/
theorem isPartitionRegular_singleEqMatrix_iff_exists_sum_eq_zero {n : Type*}
    [Fintype n] [Nonempty n] {c : n → ℤ} (hc : ∀ j : n, c j ≠ 0) :
    (singleEqMatrix c).IsPartitionRegular ↔ ∃ J : Finset n, J.Nonempty ∧ ∑ j ∈ J, c j = 0 :=
  ⟨exists_sum_eq_zero_of_isPartitionRegular_singleEqMatrix,
    isPartitionRegular_singleEqMatrix_of_exists_sum_eq_zero hc⟩

/-- **Rado's Single-Equation Theorem** (subset-sum characterization over `ℚ`): for a nonempty
finite index type `n` and nonzero integer coefficients `c : n → ℤ`,
`singleEqMatrix (fun j ↦ (c j : ℚ))` is partition regular over `ℕ+` iff some nonempty subset
`J : Finset n` satisfies `∑ j ∈ J, c j = 0`. -/
theorem isPartitionRegular_singleEqMatrix_rat_iff_exists_sum_eq_zero {n : Type*}
    [Fintype n] [Nonempty n] {c : n → ℤ} (hc : ∀ j : n, c j ≠ 0) :
    (singleEqMatrix fun j ↦ (c j : ℚ)).IsPartitionRegular ↔
      ∃ J : Finset n, J.Nonempty ∧ ∑ j ∈ J, c j = 0 := by
  rw [isPartitionRegular_singleEqMatrix_rat_iff_int,
    isPartitionRegular_singleEqMatrix_iff_exists_sum_eq_zero hc]

/-- **Rado's Single-Equation Theorem** (columns-condition equivalence): for a nonempty finite index
type `n` and nonzero integer coefficients `c : n → ℤ`, `singleEqMatrix (fun j ↦ (c j : ℚ))` is
partition regular over `ℕ+` iff it satisfies Rado's columns condition over `ℚ`. -/
theorem isPartitionRegular_singleEqMatrix_iff_satisfiesColumnsCondition {n : Type*}
    [Fintype n] [Nonempty n] {c : n → ℤ} (hc : ∀ j : n, c j ≠ 0) :
    (singleEqMatrix fun j ↦ (c j : ℚ)).IsPartitionRegular ↔
      (singleEqMatrix fun j ↦ (c j : ℚ)).SatisfiesColumnsCondition := by
  have hc_rat : ∀ j : n, (c j : ℚ) ≠ 0 := fun j ↦ Int.cast_ne_zero.mpr (hc j)
  rw [isPartitionRegular_singleEqMatrix_rat_iff_exists_sum_eq_zero hc,
    satisfiesColumnsCondition_singleEqMatrix_iff hc_rat]
  exact exists_congr fun J ↦ and_congr_right fun _ ↦ by norm_cast

/-- **Rado's Single-Equation Theorem** (`List.TFAE` three-way equivalence): for a nonempty finite
index type `n` and nonzero integer coefficients `c : n → ℤ`, the following are equivalent:
1. the homogeneous equation `∑ j : n, c j * x j = 0` is partition regular over `ℕ+`;
2. the `1 × n` rational matrix `singleEqMatrix (fun j ↦ (c j : ℚ))` satisfies Rado's columns
   condition over `ℚ`;
3. there exists a nonempty subset `J : Finset n` such that `∑ j ∈ J, c j = 0`. -/
theorem rado_single_equation_tfae {n : Type*} [Fintype n] [Nonempty n]
    {c : n → ℤ} (hc : ∀ j : n, c j ≠ 0) :
    [ (singleEqMatrix c).IsPartitionRegular,
      (singleEqMatrix fun j ↦ (c j : ℚ)).SatisfiesColumnsCondition,
      ∃ J : Finset n, J.Nonempty ∧ ∑ j ∈ J, c j = 0 ].TFAE := by
  tfae_have 1 ↔ 2 := (isPartitionRegular_singleEqMatrix_rat_iff_int c).symm.trans
    (isPartitionRegular_singleEqMatrix_iff_satisfiesColumnsCondition hc)
  tfae_have 1 ↔ 3 := isPartitionRegular_singleEqMatrix_iff_exists_sum_eq_zero hc
  tfae_finish

/-- Schur's `1 × 3` matrix `[1, 1, -1]` is partition regular over `ℕ+`. -/
theorem isPartitionRegular_schurMatrix : (schurMatrix ℚ).IsPartitionRegular := by
  let c : Fin 3 → ℤ := ![1, 1, -1]
  have hcast : schurMatrix ℚ = singleEqMatrix fun j ↦ (c j : ℚ) := by
    ext u j; fin_cases j <;> norm_num [schurMatrix, c]
  have hc : ∀ j, c j ≠ 0 := fun j ↦ by fin_cases j <;> decide
  exact hcast ▸ (isPartitionRegular_singleEqMatrix_iff_satisfiesColumnsCondition hc).mpr
    (hcast ▸ satisfiesColumnsCondition_schurMatrix)

/-- The `1 × 3` arithmetic progression matrix `[1, -2, 1]` is partition regular over `ℕ+`. -/
theorem isPartitionRegular_arithProgMatrix : (arithProgMatrix ℚ).IsPartitionRegular := by
  let c : Fin 3 → ℤ := ![1, -2, 1]
  have hcast : arithProgMatrix ℚ = singleEqMatrix fun j ↦ (c j : ℚ) := by
    ext u j; fin_cases j <;> norm_num [arithProgMatrix, c]
  have hc : ∀ j, c j ≠ 0 := fun j ↦ by fin_cases j <;> decide
  exact hcast ▸ (isPartitionRegular_singleEqMatrix_iff_satisfiesColumnsCondition hc).mpr
    (hcast ▸ satisfiesColumnsCondition_arithProgMatrix)

/-- Separation witnesses for `Matrix.IsPartitionRegular` on nontrivial `Fin 3` and `Fin 2`. -/
theorem exists_nontrivial_isPartitionRegular_separation :
    Nontrivial (Fin 3) ∧ Nontrivial (Fin 2) ∧ Nontrivial ℚ ∧
      (∃ A : Matrix Unit (Fin 3) ℚ, A.IsPartitionRegular) ∧
      (∃ B : Matrix Unit (Fin 2) ℚ, ¬ B.IsPartitionRegular) :=
  ⟨inferInstance, inferInstance, inferInstance, ⟨schurMatrix ℚ, isPartitionRegular_schurMatrix⟩,
    ⟨doubleValueMatrix ℚ, not_isPartitionRegular_doubleValueMatrix⟩⟩

/-- Separation witnesses for `Matrix.SatisfiesColumnsCondition` on `Fin 3` and `Fin 2`. -/
theorem exists_nontrivial_satisfiesColumnsCondition_separation :
    Nontrivial (Fin 3) ∧ Nontrivial (Fin 2) ∧ Nontrivial ℚ ∧
      (∃ A : Matrix Unit (Fin 3) ℚ, A.SatisfiesColumnsCondition) ∧
      (∃ B : Matrix Unit (Fin 2) ℚ, ¬ B.SatisfiesColumnsCondition) :=
  ⟨inferInstance, inferInstance, inferInstance,
    ⟨schurMatrix ℚ, satisfiesColumnsCondition_schurMatrix⟩,
    ⟨doubleValueMatrix ℚ, not_satisfiesColumnsCondition_doubleValueMatrix⟩⟩

end RadoSingleEquation

end Matrix
