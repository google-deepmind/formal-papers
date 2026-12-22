module

public import PaperLib.InformationTheory.Coding.Gabidulin
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Rank Distance, Singleton Bound, MRD Codes, and Linear Equivalence

This module extends `PaperLib.InformationTheory.Coding.Gabidulin` with set-level metric and
Singleton-bound theory, set-level MRD characterizations, and rectangular/square linear equivalence
of matrix rank-metric codes over arbitrary and finite fields (Delsarte 1978; Gabidulin 1985), proved
under standard Lean axioms:

1. **Set-level rank distance, Singleton bound, and MRD codes**:
   `RankMetric.rankDist_apply`, `RankMetric.rankDist_triangle`, `RankMetric.rankDist_eq_zero_iff`,
   `RankMetric.rankDist_transpose`, `RankMetric.minRankDist_le_min_card_set`, Delsarte's
   Singleton-like bound in cardinality form (`RankMetric.card_le_singleton_bound`),
   `RankMetric.IsSetMRD`, and `RankMetric.isMRD_iff_isSetMRD` relating set-level MRD status to
   `RankMetric.IsMRD`.
2. **Linear equivalence of rectangular and square matrix codes**:
   `RankMetric.matrixBimulLinearMap`, `RankMetric.matrixTransposeBimulLinearMap`,
   `RankMetric.matrixMulEquiv`, `RankMetric.AreRectLinearEquiv`,
   `RankMetric.AreSquareLinearEquiv`, existence of rank-preserving linear automorphisms
   (`RankMetric.AreRectLinearEquiv.exists_linearEquiv`,
   `RankMetric.AreSquareLinearEquiv.exists_linearEquiv`), and invariance of dimension, minimum
   rank distance, and `RankMetric.IsMRD` status.

## Main declarations

* `RankMetric.rankDist_apply`, `RankMetric.rankDist_triangle`, `RankMetric.rankDist_eq_zero_iff`,
  `RankMetric.rankDist_transpose`, `RankMetric.minRankDist_le_min_card_set`,
  `RankMetric.card_le_singleton_bound`, `RankMetric.IsSetMRD`, `RankMetric.isMRD_iff_isSetMRD`.
* `RankMetric.matrixMulEquiv`, `RankMetric.AreRectLinearEquiv`, `RankMetric.AreSquareLinearEquiv`,
  `RankMetric.AreRectLinearEquiv.exists_linearEquiv`,
  `RankMetric.AreSquareLinearEquiv.exists_linearEquiv`,
  `RankMetric.AreRectLinearEquiv.isMRD_iff`, `RankMetric.AreSquareLinearEquiv.isMRD_iff`.

## References

* Daniele Bartoli, Giovanni Zini, Ferdinando Zullo, *Non-minimum tensor rank Gabidulin codes*,
  arXiv:2201.08242 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix

namespace RankMetric

/-! ### Rank distance, minimum rank distance, Delsarte's Singleton bound, and MRD codes -/

section RankDistanceAndSingletonBound

private lemma matrix_rank_pos_of_ne_zero {F m n : Type*} [Field F] [Finite n]
    {M : Matrix m n F} (hM : M ≠ 0) : 0 < M.rank :=
  Nat.pos_of_ne_zero (mt Matrix.rank_eq_zero_iff.mp hM)

/-- Evaluation formula for `RankMetric.rankDist`. -/
@[grind =] theorem rankDist_apply {F m n : Type*} [Field F]
    (A B : Matrix m n F) : rankDist A B = (A - B).rank := by rfl

/-- Triangle inequality for rank distance. -/
theorem rankDist_triangle {F m n : Type*} [Field F] [Finite n] (A B D : Matrix m n F) :
    rankDist A D ≤ rankDist A B + rankDist B D := by
  rw [rankDist_apply, rankDist_apply, rankDist_apply]
  have hsub : A - D = (A - B) + (B - D) := by abel
  rw [hsub]; exact Matrix.rank_add_le (A - B) (B - D)

/-- Rank distance vanishes if and only if the two matrices are equal. -/
theorem rankDist_eq_zero_iff {F m n : Type*} [Field F] [Finite n] {A B : Matrix m n F} :
    rankDist A B = 0 ↔ A = B := by
  rw [rankDist_apply, Matrix.rank_eq_zero_iff, sub_eq_zero]

/-- Matrix transposition preserves `RankMetric.rankDist`. -/
theorem rankDist_transpose {F m n : Type*} [Field F] [Finite m] [Finite n]
    (A B : Matrix m n F) : rankDist Aᵀ Bᵀ = rankDist A B := by
  rw [rankDist_apply, rankDist_apply, ← Matrix.transpose_sub, Matrix.rank_transpose]

/-- On a subsingleton set, `RankMetric.minRankDist` takes the totalized value `0`. -/
theorem minRankDist_of_subsingleton {F m n : Type*} [Field F]
    {C : Set (Matrix m n F)} (hC : C.Subsingleton) : minRankDist C = 0 := by
  rw [minRankDist_def]
  have hemp : {d : ℕ | ∃ A ∈ C, ∃ B ∈ C, A ≠ B ∧ (A - B).rank = d} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨A, hA, B, hB, hne, _⟩ ↦ hne (hC hA hB)
  rw [hemp, Nat.sInf_empty]

/-- Every pair of distinct matrices in `C` has rank distance at least `minRankDist C`. -/
theorem minRankDist_le_of_mem {F m n : Type*} [Field F] {C : Set (Matrix m n F)}
    {A B : Matrix m n F} (hA : A ∈ C) (hB : B ∈ C) (hne : A ≠ B) :
    minRankDist C ≤ (A - B).rank :=
  Nat.sInf_le ⟨A, hA, B, hB, hne, rfl⟩

/-- Every nontrivial code `C` has `1 ≤ minRankDist C`. -/
theorem one_le_minRankDist {F m n : Type*} [Field F] [Finite n] {C : Set (Matrix m n F)}
    (hC : C.Nontrivial) : 1 ≤ minRankDist C := by
  rcases hC with ⟨A₀, hA₀, B₀, hB₀, hne₀⟩
  have hne : {d : ℕ | ∃ A ∈ C, ∃ B ∈ C, A ≠ B ∧ (A - B).rank = d}.Nonempty :=
    ⟨(A₀ - B₀).rank, A₀, hA₀, B₀, hB₀, hne₀, rfl⟩
  rw [minRankDist_def]
  exact le_csInf hne fun _ ⟨A, _, B, _, hAB, hd⟩ ↦
    hd ▸ matrix_rank_pos_of_ne_zero (sub_ne_zero.mpr hAB)

/-- Every nontrivial code `C` contains two distinct matrices attaining `minRankDist C`. -/
theorem exists_mem_rank_sub_eq_minRankDist {F m n : Type*} [Field F]
    {C : Set (Matrix m n F)} (hC : C.Nontrivial) :
    ∃ A ∈ C, ∃ B ∈ C, A ≠ B ∧ (A - B).rank = minRankDist C := by
  rcases hC with ⟨A₀, hA₀, B₀, hB₀, hne₀⟩
  have hne : {d : ℕ | ∃ A ∈ C, ∃ B ∈ C, A ≠ B ∧ (A - B).rank = d}.Nonempty :=
    ⟨(A₀ - B₀).rank, A₀, hA₀, B₀, hB₀, hne₀, rfl⟩
  exact Nat.sInf_mem hne

/-- Upper bound `minRankDist C ≤ Fintype.card n` for every matrix set `C`. -/
theorem minRankDist_le_card_right {F m n : Type*} [Field F] [Fintype n]
    (C : Set (Matrix m n F)) : minRankDist C ≤ Fintype.card n := by
  by_cases hC : C.Nontrivial
  · rcases hC with ⟨A, hA, B, hB, hne⟩
    exact (minRankDist_le_of_mem hA hB hne).trans (Matrix.rank_le_card_width (A - B))
  · rw [minRankDist_of_subsingleton (Set.not_nontrivial_iff.mp hC)]; exact Nat.zero_le _

/-- Upper bound `minRankDist C ≤ min (Fintype.card m) (Fintype.card n)` for any matrix set `C`.
-/
theorem minRankDist_le_min_card_set {F m n : Type*} [Field F] [Fintype m] [Fintype n]
    (C : Set (Matrix m n F)) : minRankDist C ≤ min (Fintype.card m) (Fintype.card n) := by
  by_cases hC : C.Nontrivial
  · rcases hC with ⟨A, hA, B, hB, hne⟩
    exact le_min ((minRankDist_le_of_mem hA hB hne).trans (Matrix.rank_le_card_height (A - B)))
      ((minRankDist_le_of_mem hA hB hne).trans (Matrix.rank_le_card_width (A - B)))
  · rw [minRankDist_of_subsingleton (Set.not_nontrivial_iff.mp hC)]; exact Nat.zero_le _

/-- `(C : Set (Matrix m n F)).Nontrivial` holds if and only if `C ≠ ⊥`. -/
theorem nontrivial_coe_submodule_iff {F m n : Type*} [Field F] {C : Submodule F (Matrix m n F)} :
    (C : Set (Matrix m n F)).Nontrivial ↔ C ≠ ⊥ := by
  refine ⟨fun ⟨A, hA, B, hB, hne⟩ hbot ↦ ?_, fun hC ↦ ?_⟩
  · rw [hbot] at hA hB; exact hne (hA.trans hB.symm)
  · obtain ⟨A, hA, hne⟩ := C.exists_mem_ne_zero_of_ne_bot hC
    exact ⟨A, hA, 0, C.zero_mem, hne⟩

/-- Every nonzero linear code `C ≠ ⊥` has a nontrivial underlying set. -/
theorem coe_nontrivial_of_ne_bot {F m n : Type*} [Field F] {C : Submodule F (Matrix m n F)}
    (hC : C ≠ ⊥) : (C : Set (Matrix m n F)).Nontrivial :=
  nontrivial_coe_submodule_iff.mpr hC

/-- For a linear code `C`, `minRankDist` equals the infimum of ranks of nonzero codewords. -/
theorem minRankDist_coe_submodule {F m n : Type*} [Field F]
    (C : Submodule F (Matrix m n F)) :
    minRankDist (C : Set (Matrix m n F)) = sInf {r : ℕ | ∃ A ∈ C, A ≠ 0 ∧ A.rank = r} :=
  minRankDist_submodule_eq_sInf_rank C

/-- Every nonzero linear code `C ≠ ⊥` satisfies `1 ≤ minRankDist C`. -/
theorem one_le_minRankDist_coe {F m n : Type*} [Field F] [Finite n]
    {C : Submodule F (Matrix m n F)} (hC : C ≠ ⊥) :
    1 ≤ minRankDist (C : Set (Matrix m n F)) :=
  minRankDist_pos_of_ne_bot hC

private def restrictColsLinearMap (F : Type*) [Semiring F] (m : Type*) {n : Type*}
    (S : Finset n) : Matrix m n F →ₗ[F] Matrix m S F where
  toFun A := Matrix.of fun i j ↦ A i j.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma rank_le_card_compl_of_restrictCols_eq_zero {F m n : Type*} [Field F]
    [Fintype n] [DecidableEq n] {S : Finset n} {M : Matrix m n F}
    (h0 : restrictColsLinearMap F m S M = 0) : M.rank ≤ Sᶜ.card := by
  rw [← Matrix.finrank_span_range_col]
  let g : (Sᶜ : Finset n) → m → F := fun j ↦ M.col j.val
  have hsub : Submodule.span F (Set.range M.col) ≤ Submodule.span F (Set.range g) := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    by_cases hj : j ∈ S
    · have hcol : M.col j = 0 := funext fun i ↦ congrFun (congrFun h0 i) ⟨j, hj⟩
      rw [hcol]; exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨⟨j, Finset.mem_compl.mpr hj⟩, rfl⟩
  have hfin : Module.Finite F (Submodule.span F (Set.range g)) :=
    Module.Finite.span_of_finite F (Set.finite_range g)
  exact (Submodule.finrank_mono hsub).trans
    ((finrank_range_le_card g).trans_eq (Fintype.card_coe Sᶜ))

private lemma minRankDist_image_transpose {F m n : Type*} [Field F] [Finite m] [Finite n]
    (C : Set (Matrix m n F)) : minRankDist (Matrix.transpose '' C) = minRankDist C := by
  rw [minRankDist_def, minRankDist_def]; congr 1; ext d; constructor
  · rintro ⟨_, ⟨A, hA, rfl⟩, _, ⟨B, hB, rfl⟩, hne, rfl⟩
    exact ⟨A, hA, B, hB, fun h ↦ hne (congrArg Matrix.transpose h),
      by rw [← Matrix.transpose_sub, Matrix.rank_transpose]⟩
  · rintro ⟨A, hA, B, hB, hne, rfl⟩
    exact ⟨Aᵀ, ⟨A, hA, rfl⟩, Bᵀ, ⟨B, hB, rfl⟩, fun h ↦ hne (Matrix.transpose_injective h),
      by rw [← Matrix.transpose_sub, Matrix.rank_transpose]⟩

private lemma card_le_singleton_bound_of_le {F m n : Type*} [Field F] [Fintype F]
    [Fintype m] [Fintype n] {C : Set (Matrix m n F)} (hC : C.Nontrivial) :
    Nat.card C ≤ Fintype.card F ^ (Fintype.card m * (Fintype.card n - minRankDist C + 1)) := by
  classical
  set d := minRankDist C
  have hd1 : 1 ≤ d := one_le_minRankDist hC
  have hdn : d ≤ Fintype.card n := minRankDist_le_card_right C
  have hk_le : Fintype.card n - d + 1 ≤ (Finset.univ : Finset n).card := by
    rw [Finset.card_univ]; omega
  obtain ⟨S, _, hScard⟩ := Finset.exists_subset_card_eq hk_le
  have hSc_card : Sᶜ.card = d - 1 := by rw [Finset.card_compl, hScard]; omega
  let f : C → Matrix m S F := fun x ↦ restrictColsLinearMap F m S x.val
  have hfinj : Function.Injective f := fun x y hxy ↦ Subtype.ext <| by
    by_contra hne
    have hker : restrictColsLinearMap F m S (x.val - y.val) = 0 := by
      rw [map_sub, sub_eq_zero]; exact hxy
    have hle := rank_le_card_compl_of_restrictCols_eq_zero hker
    have hge : d ≤ (x.val - y.val).rank := minRankDist_le_of_mem x.property y.property hne
    omega
  calc Nat.card C
      ≤ Nat.card (Matrix m S F) := Nat.card_le_card_of_injective f hfinj
    _ = Fintype.card (Matrix m S F) := Nat.card_eq_fintype_card
    _ = Fintype.card F ^ Module.finrank F (Matrix m S F) := Module.card_eq_pow_finrank
    _ = Fintype.card F ^ (Fintype.card m * (Fintype.card n - d + 1)) := by
        simp [Module.finrank_matrix, hScard]

/-- **Delsarte's Singleton-like bound** (Delsarte 1978, Theorem 5.4): every nontrivial code
$C \subseteq M_{m \times n}(F)$ over a finite field $F$ satisfies
$|C| \le |F|^{\max(|m|, |n|) (\min(|m|, |n|) - d(C) + 1)}$. -/
theorem card_le_singleton_bound {F m n : Type*} [Field F] [Fintype F] [Fintype m] [Fintype n]
    {C : Set (Matrix m n F)} (hC : C.Nontrivial) :
    Nat.card C ≤ Fintype.card F ^
      (max (Fintype.card m) (Fintype.card n) *
        (min (Fintype.card m) (Fintype.card n) - minRankDist C + 1)) := by
  by_cases hmn : Fintype.card n ≤ Fintype.card m
  · rw [max_eq_left hmn, min_eq_right hmn]
    exact card_le_singleton_bound_of_le hC
  · push Not at hmn
    rw [max_eq_right hmn.le, min_eq_left hmn.le]
    let C' : Set (Matrix n m F) := Matrix.transpose '' C
    have hC'_nontriv : C'.Nontrivial := by
      rcases hC with ⟨A, hA, B, hB, hne⟩
      exact ⟨Aᵀ, ⟨A, hA, rfl⟩, Bᵀ, ⟨B, hB, rfl⟩, fun h ↦ hne (Matrix.transpose_injective h)⟩
    have hcard : Nat.card C = Nat.card C' :=
      (Nat.card_image_of_injective Matrix.transpose_injective C).symm
    rw [hcard, ← minRankDist_image_transpose C]
    exact card_le_singleton_bound_of_le hC'_nontriv

/-- A matrix code $C \subseteq M_{m \times n}(F)$ over a finite field $F$ is *set-level maximum
rank distance* (*set-level MRD*) if it is nontrivial and attains equality in Delsarte's
Singleton-like cardinality bound. -/
def IsSetMRD {F m n : Type*} [Field F] [Fintype F] [Fintype m] [Fintype n]
    (C : Set (Matrix m n F)) : Prop :=
  C.Nontrivial ∧ Nat.card C = Fintype.card F ^
    (max (Fintype.card m) (Fintype.card n) *
      (min (Fintype.card m) (Fintype.card n) - minRankDist C + 1))

/-- Logical characterization of `RankMetric.IsSetMRD`. -/
@[simp, grind =] theorem isSetMRD_iff {F m n : Type*} [Field F] [Fintype F] [Fintype m]
    [Fintype n] {C : Set (Matrix m n F)} :
    IsSetMRD C ↔ C.Nontrivial ∧ Nat.card C = Fintype.card F ^
      (max (Fintype.card m) (Fintype.card n) *
        (min (Fintype.card m) (Fintype.card n) - minRankDist C + 1)) := by rfl

/-- Over a finite field $F$, an $F$-linear code $C$ satisfies `IsMRD C` if and only if its
underlying set satisfies `IsSetMRD`. -/
theorem isMRD_iff_isSetMRD {F m n : Type*} [Field F] [Fintype F] [Fintype m] [Fintype n]
    (C : Submodule F (Matrix m n F)) :
    IsMRD C ↔ IsSetMRD (C : Set (Matrix m n F)) := by
  classical
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hcard : Nat.card (C : Set (Matrix m n F)) = Fintype.card F ^ Module.finrank F C := by
    change Nat.card C = _
    rw [Nat.card_eq_fintype_card]
    exact Module.card_eq_pow_finrank (K := F) (V := C)
  rw [isMRD_iff, isSetMRD_iff, nontrivial_coe_submodule_iff, hcard, Nat.pow_right_inj hq]

end RankDistanceAndSingletonBound

/-! ### Linear equivalence of rectangular and square rank-metric codes -/

section LinearEquivalence

/-- The $F$-linear bimultiplication map $A \mapsto X A Y$ on matrices. -/
def matrixBimulLinearMap (F : Type*) [CommSemiring F] {m₁ m₂ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype n₁] (X : Matrix m₂ m₁ F) (Y : Matrix n₁ n₂ F) :
    Matrix m₁ n₁ F →ₗ[F] Matrix m₂ n₂ F where
  toFun A := X * A * Y
  map_add' A B := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c A := by simp [Matrix.mul_smul, Matrix.smul_mul]

/-- Evaluation formula for `RankMetric.matrixBimulLinearMap`. -/
@[simp, grind =] theorem matrixBimulLinearMap_apply {F : Type*} [CommSemiring F]
    {m₁ m₂ n₁ n₂ : Type*} [Fintype m₁] [Fintype n₁] (X : Matrix m₂ m₁ F) (Y : Matrix n₁ n₂ F)
    (A : Matrix m₁ n₁ F) :
    matrixBimulLinearMap F X Y A = X * A * Y := by rfl

/-- The $F$-linear transposed bimultiplication map $A \mapsto X A^{\mathsf{T}} Y$ on matrices. -/
def matrixTransposeBimulLinearMap (F : Type*) [CommSemiring F] {m n : Type*}
    [Fintype m] [Fintype n] (X : Matrix n n F) (Y : Matrix m m F) :
    Matrix m n F →ₗ[F] Matrix n m F where
  toFun A := X * Aᵀ * Y
  map_add' A B := by simp [Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' c A := by simp [Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul]

/-- Evaluation formula for `RankMetric.matrixTransposeBimulLinearMap`. -/
@[simp, grind =] theorem matrixTransposeBimulLinearMap_apply {F : Type*} [CommSemiring F]
    {m n : Type*} [Fintype m] [Fintype n] (X : Matrix n n F) (Y : Matrix m m F)
    (A : Matrix m n F) :
    matrixTransposeBimulLinearMap F X Y A = X * Aᵀ * Y := by rfl

/-- Over a field $F$, `X.mulVecLin` is bijective if and only if `X` is an invertible matrix. -/
theorem bijective_mulVecLin_iff_isUnit {F m : Type*} [Field F] [Fintype m] [DecidableEq m]
    {X : Matrix m m F} :
    Function.Bijective X.mulVecLin ↔ IsUnit X := by
  refine ⟨fun hbij ↦ Matrix.mulVec_injective_iff_isUnit.mp hbij.1, fun hu ↦ ?_⟩
  have hinj : Function.Injective X.mulVecLin := Matrix.mulVec_injective_iff_isUnit.mpr hu
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- Left and right multiplication by matrices with bijective `mulVecLin` preserves matrix rank. -/
theorem rank_mul_mul_of_bijective_mulVecLin {F m n : Type*} [Field F] [Fintype m] [Fintype n]
    {X : Matrix m m F} {Y : Matrix n n F} (hX : Function.Bijective X.mulVecLin)
    (hY : Function.Bijective Y.mulVecLin) (A : Matrix m n F) :
    (X * A * Y).rank = A.rank := by
  classical
  have hXdet : IsUnit X.det :=
    (Matrix.isUnit_iff_isUnit_det X).mp (bijective_mulVecLin_iff_isUnit.mp hX)
  have hYdet : IsUnit Y.det :=
    (Matrix.isUnit_iff_isUnit_det Y).mp (bijective_mulVecLin_iff_isUnit.mp hY)
  rw [Matrix.rank_mul_eq_left_of_isUnit_det Y (X * A) hYdet,
    Matrix.rank_mul_eq_right_of_isUnit_det X A hXdet]

/-- The $F$-linear equivalence $A \mapsto X A Y$ for $X \in \mathrm{GL}_m(F)$ and
$Y \in \mathrm{GL}_n(F)$. -/
def matrixMulEquiv (F : Type*) [Field F] {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (X : Matrix.GeneralLinearGroup m F)
    (Y : Matrix.GeneralLinearGroup n F) : Matrix m n F ≃ₗ[F] Matrix m n F where
  toLinearMap := matrixBimulLinearMap F X.val Y.val
  invFun A := (X⁻¹).val * A * (Y⁻¹).val
  left_inv A := by
    change (X⁻¹).val * (X.val * A * Y.val) * (Y⁻¹).val = A
    calc (X⁻¹).val * (X.val * A * Y.val) * (Y⁻¹).val
        = ((X⁻¹).val * X.val) * A * (Y.val * (Y⁻¹).val) := by simp [Matrix.mul_assoc]
      _ = A := by simp
  right_inv A := by
    change X.val * ((X⁻¹).val * A * (Y⁻¹).val) * Y.val = A
    calc X.val * ((X⁻¹).val * A * (Y⁻¹).val) * Y.val
        = (X.val * (X⁻¹).val) * A * ((Y⁻¹).val * Y.val) := by simp [Matrix.mul_assoc]
      _ = A := by simp

/-- Forward evaluation of `RankMetric.matrixMulEquiv`. -/
@[simp, grind =] theorem matrixMulEquiv_apply {F : Type*} [Field F] {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (X : Matrix.GeneralLinearGroup m F) (Y : Matrix.GeneralLinearGroup n F)
    (A : Matrix m n F) :
    matrixMulEquiv F X Y A = X.val * A * Y.val := by rfl

/-- Inverse evaluation of `RankMetric.matrixMulEquiv`. -/
@[simp, grind =] theorem matrixMulEquiv_symm_apply {F : Type*} [Field F] {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (X : Matrix.GeneralLinearGroup m F) (Y : Matrix.GeneralLinearGroup n F)
    (A : Matrix m n F) :
    (matrixMulEquiv F X Y).symm A = (X⁻¹).val * A * (Y⁻¹).val := by rfl

/-- Underlying linear map of `RankMetric.matrixMulEquiv`. -/
@[simp] theorem toLinearMap_matrixMulEquiv {F : Type*} [Field F] {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (X : Matrix.GeneralLinearGroup m F) (Y : Matrix.GeneralLinearGroup n F) :
    (matrixMulEquiv F X Y).toLinearMap = matrixBimulLinearMap F X.val Y.val := by rfl

/-- `RankMetric.matrixMulEquiv` preserves matrix rank. -/
theorem rank_matrixMulEquiv {F : Type*} [Field F] {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (X : Matrix.GeneralLinearGroup m F)
    (Y : Matrix.GeneralLinearGroup n F) (A : Matrix m n F) :
    (matrixMulEquiv F X Y A).rank = A.rank :=
  rank_mul_mul_of_bijective_mulVecLin (bijective_mulVecLin_iff_isUnit.mpr X.isUnit)
    (bijective_mulVecLin_iff_isUnit.mpr Y.isUnit) A

/-- Rectangular linear equivalence of $F$-linear matrix codes $C, C' \le M_{m \times n}(F)$:
$C' = \{X A Y : A \in C\}$ for invertible matrices $X$ and $Y$. -/
def AreRectLinearEquiv {F m n : Type*} [Field F] [Fintype m] [Fintype n]
    (C C' : Submodule F (Matrix m n F)) : Prop :=
  ∃ (X : Matrix m m F) (Y : Matrix n n F),
    Function.Bijective X.mulVecLin ∧ Function.Bijective Y.mulVecLin ∧
      C' = C.map (matrixBimulLinearMap F X Y)

/-- Logical characterization of `RankMetric.AreRectLinearEquiv`. -/
@[simp, grind =] theorem areRectLinearEquiv_iff {F m n : Type*} [Field F] [Fintype m] [Fintype n]
    {C C' : Submodule F (Matrix m n F)} :
    AreRectLinearEquiv C C' ↔
      ∃ (X : Matrix m m F) (Y : Matrix n n F),
        Function.Bijective X.mulVecLin ∧ Function.Bijective Y.mulVecLin ∧
          C' = C.map (matrixBimulLinearMap F X Y) := by rfl

/-- `Matrix.GeneralLinearGroup` characterization of `RankMetric.AreRectLinearEquiv`. -/
theorem areRectLinearEquiv_iff_generalLinearGroup {F m n : Type*} [Field F]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {C C' : Submodule F (Matrix m n F)} :
    AreRectLinearEquiv C C' ↔
      ∃ (X : Matrix.GeneralLinearGroup m F) (Y : Matrix.GeneralLinearGroup n F),
        C' = C.map (matrixMulEquiv F X Y).toLinearMap := by
  rw [areRectLinearEquiv_iff]
  exact ⟨fun ⟨X, Y, hX, hY, hC'⟩ ↦ ⟨(bijective_mulVecLin_iff_isUnit.mp hX).unit,
      (bijective_mulVecLin_iff_isUnit.mp hY).unit, by simpa using hC'⟩,
    fun ⟨X, Y, hC'⟩ ↦ ⟨X.val, Y.val, bijective_mulVecLin_iff_isUnit.mpr X.isUnit,
      bijective_mulVecLin_iff_isUnit.mpr Y.isUnit, by simpa using hC'⟩⟩

/-- Square linear equivalence of $F$-linear matrix codes $C, C' \le M_{n \times n}(F)$: either
$C' = \{X A Y : A \in C\}$ or $C' = \{X A^{\mathsf{T}} Y : A \in C\}$ for invertible $X, Y$. -/
def AreSquareLinearEquiv {F n : Type*} [Field F] [Fintype n]
    (C C' : Submodule F (Matrix n n F)) : Prop :=
  AreRectLinearEquiv C C' ∨
    ∃ (X Y : Matrix n n F),
      Function.Bijective X.mulVecLin ∧ Function.Bijective Y.mulVecLin ∧
        C' = C.map (matrixTransposeBimulLinearMap F X Y)

/-- Logical characterization of `RankMetric.AreSquareLinearEquiv`. -/
@[simp, grind =] theorem areSquareLinearEquiv_iff {F n : Type*} [Field F] [Fintype n]
    {C C' : Submodule F (Matrix n n F)} :
    AreSquareLinearEquiv C C' ↔
      AreRectLinearEquiv C C' ∨
        ∃ (X Y : Matrix n n F),
          Function.Bijective X.mulVecLin ∧ Function.Bijective Y.mulVecLin ∧
            C' = C.map (matrixTransposeBimulLinearMap F X Y) := by rfl

/-- `Matrix.GeneralLinearGroup` characterization of `RankMetric.AreSquareLinearEquiv`. -/
theorem areSquareLinearEquiv_iff_generalLinearGroup {F n : Type*} [Field F]
    [Fintype n] [DecidableEq n] {C C' : Submodule F (Matrix n n F)} :
    AreSquareLinearEquiv C C' ↔
      (∃ X Y : Matrix.GeneralLinearGroup n F, C' = C.map (matrixMulEquiv F X Y).toLinearMap) ∨
        ∃ X Y : Matrix.GeneralLinearGroup n F,
          C' = C.map (matrixTransposeBimulLinearMap F X.val Y.val) := by
  rw [areSquareLinearEquiv_iff, areRectLinearEquiv_iff_generalLinearGroup]
  exact or_congr_right ⟨fun ⟨X, Y, hX, hY, hC'⟩ ↦ ⟨(bijective_mulVecLin_iff_isUnit.mp hX).unit,
      (bijective_mulVecLin_iff_isUnit.mp hY).unit, hC'⟩,
    fun ⟨X, Y, hC'⟩ ↦ ⟨X.val, Y.val, bijective_mulVecLin_iff_isUnit.mpr X.isUnit,
      bijective_mulVecLin_iff_isUnit.mpr Y.isUnit, hC'⟩⟩

private def glTranspose {F n : Type*} [Field F] [Fintype n] [DecidableEq n]
    (X : Matrix.GeneralLinearGroup n F) : Matrix.GeneralLinearGroup n F where
  val := X.valᵀ
  inv := (X⁻¹).valᵀ
  val_inv := by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
  inv_val := by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]

/-- Every rectangular linear equivalence `AreRectLinearEquiv C C'` is realized by a
rank-preserving $F$-linear automorphism `e : Matrix m n F ≃ₗ[F] Matrix m n F`. -/
theorem AreRectLinearEquiv.exists_linearEquiv {F m n : Type*} [Field F] [Fintype m] [Fintype n]
    {C C' : Submodule F (Matrix m n F)} (h : AreRectLinearEquiv C C') :
    ∃ e : Matrix m n F ≃ₗ[F] Matrix m n F,
      (∀ A, (e A).rank = A.rank) ∧ C' = C.map e.toLinearMap := by
  classical
  obtain ⟨X, Y, hC'⟩ := areRectLinearEquiv_iff_generalLinearGroup.mp h
  exact ⟨matrixMulEquiv F X Y, rank_matrixMulEquiv X Y, hC'⟩

/-- Every square linear equivalence `AreSquareLinearEquiv C C'` is realized by a rank-preserving
$F$-linear automorphism `e : Matrix n n F ≃ₗ[F] Matrix n n F`. -/
theorem AreSquareLinearEquiv.exists_linearEquiv {F n : Type*} [Field F] [Fintype n]
    {C C' : Submodule F (Matrix n n F)} (h : AreSquareLinearEquiv C C') :
    ∃ e : Matrix n n F ≃ₗ[F] Matrix n n F,
      (∀ A, (e A).rank = A.rank) ∧ C' = C.map e.toLinearMap := by
  classical
  rcases areSquareLinearEquiv_iff_generalLinearGroup.mp h with ⟨X, Y, hC'⟩ | ⟨X, Y, hC'⟩
  · exact ⟨matrixMulEquiv F X Y, rank_matrixMulEquiv X Y, hC'⟩
  · let e : Matrix n n F ≃ₗ[F] Matrix n n F :=
      (Matrix.transposeLinearEquiv n n F F).trans (matrixMulEquiv F X Y)
    have hmap : e.toLinearMap = matrixTransposeBimulLinearMap F X.val Y.val := by
      ext A i j; simp [e]
    refine ⟨e, fun A ↦ ?_, hmap.symm ▸ hC'⟩
    change (matrixMulEquiv F X Y Aᵀ).rank = A.rank
    rw [rank_matrixMulEquiv, Matrix.rank_transpose]

private lemma minRankDist_map_of_rank_preserving {F m₁ n₁ m₂ n₂ : Type*} [Field F]
    (e : Matrix m₁ n₁ F ≃ₗ[F] Matrix m₂ n₂ F)
    (hrank : ∀ A, (e A).rank = A.rank) (C : Submodule F (Matrix m₁ n₁ F)) :
    minRankDist ((C.map e.toLinearMap : Submodule F (Matrix m₂ n₂ F)) : Set (Matrix m₂ n₂ F)) =
      minRankDist (C : Set (Matrix m₁ n₁ F)) := by
  rw [minRankDist_coe_submodule, minRankDist_coe_submodule]; congr 1; ext r; constructor
  · rintro ⟨_, ⟨A, hA, rfl⟩, hne, rfl⟩
    exact ⟨A, hA, fun h0 ↦ hne (by simp [h0]), (hrank A).symm⟩
  · rintro ⟨A, hA, hne, rfl⟩
    exact ⟨e A, ⟨A, hA, rfl⟩, (LinearEquiv.map_ne_zero_iff e).mpr hne, hrank A⟩

/-- Reflexivity of `RankMetric.AreRectLinearEquiv`. -/
theorem AreRectLinearEquiv.refl {F m n : Type*} [Field F] [Fintype m] [Fintype n]
    (C : Submodule F (Matrix m n F)) : AreRectLinearEquiv C C := by
  classical
  refine areRectLinearEquiv_iff_generalLinearGroup.mpr ⟨1, 1, ?_⟩
  have hid : (matrixMulEquiv F (1 : Matrix.GeneralLinearGroup m F)
      (1 : Matrix.GeneralLinearGroup n F)).toLinearMap = LinearMap.id := by ext A i j; simp
  rw [hid, Submodule.map_id]

/-- Symmetry of `RankMetric.AreRectLinearEquiv`. -/
theorem AreRectLinearEquiv.symm {F m n : Type*} [Field F] [Fintype m] [Fintype n]
    {C C' : Submodule F (Matrix m n F)} (h : AreRectLinearEquiv C C') :
    AreRectLinearEquiv C' C := by
  classical
  obtain ⟨X, Y, rfl⟩ := areRectLinearEquiv_iff_generalLinearGroup.mp h
  refine areRectLinearEquiv_iff_generalLinearGroup.mpr ⟨X⁻¹, Y⁻¹, ?_⟩
  rw [← Submodule.map_comp]
  have hid : (matrixMulEquiv F X⁻¹ Y⁻¹).toLinearMap.comp (matrixMulEquiv F X Y).toLinearMap =
      LinearMap.id := by
    ext A i j
    change (matrixMulEquiv F X Y).symm (matrixMulEquiv F X Y A) i j = A i j
    rw [LinearEquiv.symm_apply_apply]
  rw [hid, Submodule.map_id]

/-- Transitivity of `RankMetric.AreRectLinearEquiv`. -/
theorem AreRectLinearEquiv.trans {F m n : Type*} [Field F] [Fintype m] [Fintype n]
    {C₁ C₂ C₃ : Submodule F (Matrix m n F)} (h₁₂ : AreRectLinearEquiv C₁ C₂)
    (h₂₃ : AreRectLinearEquiv C₂ C₃) : AreRectLinearEquiv C₁ C₃ := by
  classical
  obtain ⟨X₁, Y₁, rfl⟩ := areRectLinearEquiv_iff_generalLinearGroup.mp h₁₂
  obtain ⟨X₂, Y₂, rfl⟩ := areRectLinearEquiv_iff_generalLinearGroup.mp h₂₃
  refine areRectLinearEquiv_iff_generalLinearGroup.mpr ⟨X₂ * X₁, Y₁ * Y₂, ?_⟩
  rw [← Submodule.map_comp]; congr 1
  ext A i j; simp [Matrix.mul_assoc]

/-- Reflexivity of `RankMetric.AreSquareLinearEquiv`. -/
theorem AreSquareLinearEquiv.refl {F n : Type*} [Field F] [Fintype n]
    (C : Submodule F (Matrix n n F)) : AreSquareLinearEquiv C C :=
  Or.inl (AreRectLinearEquiv.refl C)

/-- Symmetry of `RankMetric.AreSquareLinearEquiv`. -/
theorem AreSquareLinearEquiv.symm {F n : Type*} [Field F] [Fintype n]
    {C C' : Submodule F (Matrix n n F)} (h : AreSquareLinearEquiv C C') :
    AreSquareLinearEquiv C' C := by
  classical
  rcases areSquareLinearEquiv_iff_generalLinearGroup.mp h with hrect | ⟨X, Y, rfl⟩
  · exact Or.inl (AreRectLinearEquiv.symm
      (areRectLinearEquiv_iff_generalLinearGroup.mpr hrect))
  · refine areSquareLinearEquiv_iff_generalLinearGroup.mpr
      (Or.inr ⟨glTranspose Y⁻¹, glTranspose X⁻¹, ?_⟩)
    rw [← Submodule.map_comp]
    have hid : (matrixTransposeBimulLinearMap F (glTranspose Y⁻¹).val (glTranspose X⁻¹).val).comp
        (matrixTransposeBimulLinearMap F X.val Y.val) = LinearMap.id := by
      ext A i j
      have hmul : (Y⁻¹).valᵀ * (X.val * Aᵀ * Y.val)ᵀ * (X⁻¹).valᵀ = A := by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
        have hY : (Y⁻¹).valᵀ * Y.valᵀ = 1 := by
          rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
        have hX : X.valᵀ * (X⁻¹).valᵀ = 1 := by
          rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
        calc (Y⁻¹).valᵀ * (Y.valᵀ * (A * X.valᵀ)) * (X⁻¹).valᵀ
            = ((Y⁻¹).valᵀ * Y.valᵀ) * A * (X.valᵀ * (X⁻¹).valᵀ) := by simp [Matrix.mul_assoc]
          _ = A := by rw [hY, hX, Matrix.one_mul, Matrix.mul_one]
      simpa [glTranspose] using congrFun (congrFun hmul i) j
    rw [hid, Submodule.map_id]

/-- Transitivity of `RankMetric.AreSquareLinearEquiv`. -/
theorem AreSquareLinearEquiv.trans {F n : Type*} [Field F] [Fintype n]
    {C₁ C₂ C₃ : Submodule F (Matrix n n F)} (h₁₂ : AreSquareLinearEquiv C₁ C₂)
    (h₂₃ : AreSquareLinearEquiv C₂ C₃) : AreSquareLinearEquiv C₁ C₃ := by
  classical
  rcases areSquareLinearEquiv_iff_generalLinearGroup.mp h₁₂ with ⟨X₁, Y₁, rfl⟩ | ⟨X₁, Y₁, rfl⟩ <;>
    rcases areSquareLinearEquiv_iff_generalLinearGroup.mp h₂₃ with ⟨X₂, Y₂, rfl⟩ | ⟨X₂, Y₂, rfl⟩
  · refine areSquareLinearEquiv_iff_generalLinearGroup.mpr (Or.inl ⟨X₂ * X₁, Y₁ * Y₂, ?_⟩)
    rw [← Submodule.map_comp]; congr 1; ext A i j; simp [Matrix.mul_assoc]
  · refine areSquareLinearEquiv_iff_generalLinearGroup.mpr
      (Or.inr ⟨X₂ * glTranspose Y₁, glTranspose X₁ * Y₂, ?_⟩)
    rw [← Submodule.map_comp]; congr 1; ext A i j
    simp [glTranspose, Matrix.transpose_mul, Matrix.mul_assoc]
  · refine areSquareLinearEquiv_iff_generalLinearGroup.mpr (Or.inr ⟨X₂ * X₁, Y₁ * Y₂, ?_⟩)
    rw [← Submodule.map_comp]; congr 1; ext A i j; simp [Matrix.mul_assoc]
  · refine areSquareLinearEquiv_iff_generalLinearGroup.mpr
      (Or.inl ⟨X₂ * glTranspose Y₁, glTranspose X₁ * Y₂, ?_⟩)
    rw [← Submodule.map_comp]; congr 1; ext A i j
    simp [glTranspose, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

/-- Rectangular linear equivalence preserves nontriviality (`C ≠ ⊥`). -/
theorem AreRectLinearEquiv.ne_bot_iff {F m n : Type*} [Field F] [Fintype m] [Fintype n]
    {C C' : Submodule F (Matrix m n F)} (h : AreRectLinearEquiv C C') :
    C ≠ ⊥ ↔ C' ≠ ⊥ := by
  obtain ⟨e, _, rfl⟩ := h.exists_linearEquiv
  simp [Submodule.map_eq_bot_iff]

/-- Rectangular linear equivalence preserves `Module.finrank`. -/
theorem AreRectLinearEquiv.finrank_eq {F m n : Type*} [Field F] [Fintype m] [Fintype n]
    {C C' : Submodule F (Matrix m n F)} (h : AreRectLinearEquiv C C') :
    Module.finrank F C = Module.finrank F C' := by
  obtain ⟨e, _, rfl⟩ := h.exists_linearEquiv
  exact (e.finrank_map_eq C).symm

/-- Rectangular linear equivalence preserves `RankMetric.minRankDist`. -/
theorem AreRectLinearEquiv.minRankDist_eq {F m n : Type*} [Field F] [Fintype m] [Fintype n]
    {C C' : Submodule F (Matrix m n F)} (h : AreRectLinearEquiv C C') :
    minRankDist (C : Set (Matrix m n F)) = minRankDist (C' : Set (Matrix m n F)) := by
  obtain ⟨e, hrank, rfl⟩ := h.exists_linearEquiv
  exact (minRankDist_map_of_rank_preserving e hrank C).symm

/-- Rectangular linear equivalence preserves `RankMetric.IsMRD`. -/
theorem AreRectLinearEquiv.isMRD_iff {F m n : Type*} [Field F] [Fintype m] [Fintype n]
    {C C' : Submodule F (Matrix m n F)} (h : AreRectLinearEquiv C C') :
    IsMRD C ↔ IsMRD C' := by
  rw [RankMetric.isMRD_iff, RankMetric.isMRD_iff, h.ne_bot_iff, h.finrank_eq,
    h.minRankDist_eq]

/-- Square linear equivalence preserves nontriviality (`C ≠ ⊥`). -/
theorem AreSquareLinearEquiv.ne_bot_iff {F n : Type*} [Field F] [Fintype n]
    {C C' : Submodule F (Matrix n n F)} (h : AreSquareLinearEquiv C C') :
    C ≠ ⊥ ↔ C' ≠ ⊥ := by
  obtain ⟨e, _, rfl⟩ := h.exists_linearEquiv
  simp [Submodule.map_eq_bot_iff]

/-- Square linear equivalence preserves `Module.finrank`. -/
theorem AreSquareLinearEquiv.finrank_eq {F n : Type*} [Field F] [Fintype n]
    {C C' : Submodule F (Matrix n n F)} (h : AreSquareLinearEquiv C C') :
    Module.finrank F C = Module.finrank F C' := by
  obtain ⟨e, _, rfl⟩ := h.exists_linearEquiv
  exact (e.finrank_map_eq C).symm

/-- Square linear equivalence preserves `RankMetric.minRankDist`. -/
theorem AreSquareLinearEquiv.minRankDist_eq {F n : Type*} [Field F] [Fintype n]
    {C C' : Submodule F (Matrix n n F)} (h : AreSquareLinearEquiv C C') :
    minRankDist (C : Set (Matrix n n F)) = minRankDist (C' : Set (Matrix n n F)) := by
  obtain ⟨e, hrank, rfl⟩ := h.exists_linearEquiv
  exact (minRankDist_map_of_rank_preserving e hrank C).symm

/-- Square linear equivalence preserves `RankMetric.IsMRD`. -/
theorem AreSquareLinearEquiv.isMRD_iff {F n : Type*} [Field F] [Fintype n]
    {C C' : Submodule F (Matrix n n F)} (h : AreSquareLinearEquiv C C') :
    IsMRD C ↔ IsMRD C' := by
  rw [RankMetric.isMRD_iff, RankMetric.isMRD_iff, h.ne_bot_iff, h.finrank_eq,
    h.minRankDist_eq]

end LinearEquivalence

end RankMetric
