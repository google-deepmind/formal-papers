module

public import PaperLib.FieldTheory.Finite.LinearizedPolynomial
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.FieldTheory.Finite.Frobenius
public import TauCeti.InformationTheory.Coding.EuclideanDual

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-!
# Matrix Rank-Metric Codes, the Singleton-Like Bound, Delsarte Duality, and Gabidulin Codes

This module develops the foundational theory of rectangular matrix rank-metric codes (Delsarte 1978,
Roth 1991) and vector and matrix Gabidulin codes (Gabidulin 1985):

1. **Matrix rank metric and minimum rank distance**:
   - `RankMetric.rankDist X Y = (X - Y).rank` and `RankMetric.minRankDist C` on sets and linear
     submodules `C : Submodule F (Matrix m n F)`, with the nonzero-weight reduction
     `RankMetric.minRankDist_submodule_eq_sInf_rank`, attainment, and subcode antitonicity.
2. **Delsarte--Roth Singleton-like bound and MRD codes**:
   - `RankMetric.finrank_le_singleton_bound` and `RankMetric.minRankDist_le_singleton_bound`,
     together with `RankMetric.IsMRD` and divisibility of the dimension of an MRD code by
     `max (Fintype.card m) (Fintype.card n)`.
3. **Delsarte trace pairing and dual code**:
   - `RankMetric.traceInner X Y = (X * Yᵀ).trace` and `RankMetric.delsarteDual C`, proving double
     duality `delsarteDual (delsarteDual C) = C`, lattice laws `delsarteDual (C ⊔ D)` and
     `delsarteDual (C ⊓ D)`, and the dimension formula
     `finrank F (delsarteDual C) = card m * card n - finrank F C`.
4. **Vector rank metric, basis matrix expansion, and Gabidulin codes**:
   - `RankMetric.vectorRankWeight`, `RankMetric.basisCoordMatrix`, and the $F$-linear rank-metric
     isometry `RankMetric.basisCoordMatrixLinearEquiv` (`rank_basisCoordMatrix`).
   - `RankMetric.qPolyEval`, the root-subspace kernel bound `RankMetric.finrank_ker_qPolyEval_le`,
     `RankMetric.gabidulinCode`, and `RankMetric.matrixGabidulinCode`, proving exact dimension,
     minimum rank distance `card ν - κ + 1`, the MRD property, and the nested subcode chain.

## Main declarations

* `RankMetric.rankDist`, `RankMetric.minRankDist`,
  `RankMetric.minRankDist_submodule_eq_sInf_rank`,
  `RankMetric.exists_mem_ne_zero_rank_eq_minRankDist`,
  `RankMetric.le_minRankDist_iff_forall_ne_zero`, `RankMetric.minRankDist_anti`.
* `RankMetric.finrank_le_max_mul_min_sub_of_forall_rank_ge`,
  `RankMetric.finrank_le_singleton_bound`, `RankMetric.minRankDist_le_singleton_bound`,
  `RankMetric.IsMRD`, `RankMetric.IsMRD.max_dvd_finrank`.
* `RankMetric.traceInner`, `RankMetric.delsarteDual`, `RankMetric.delsarteDual_delsarteDual`,
  `RankMetric.delsarteDual_sup`, `RankMetric.delsarteDual_inf`,
  `RankMetric.finrank_delsarteDual`.
* `RankMetric.vectorRankWeight`, `RankMetric.basisCoordMatrix`,
  `RankMetric.basisCoordMatrixLinearEquiv`, `RankMetric.rank_basisCoordMatrix`.
* `RankMetric.qPolyEval`, `RankMetric.finrank_ker_qPolyEval_le`,
  `RankMetric.gabidulinEvalMap`, `RankMetric.gabidulinCode`,
  `RankMetric.matrixGabidulinCode`, `RankMetric.finrank_gabidulinCode`,
  `RankMetric.finrank_matrixGabidulinCode`, `RankMetric.minRankDist_matrixGabidulinCode`,
  `RankMetric.isMRD_matrixGabidulinCode`.

## References

* Gianira N. Alfarano, Rakhi Pratihar, Adrien Vinçotte, *Code distances of matrix rank-metric
  codes under Add-and-Remove transformations*, arXiv:2610.03460 (2026) (source licensed under CC
  BY 4.0).
-/

public section

open scoped Matrix

namespace RankMetric

/-! ### 1. Matrix Rank Distance and Minimum Rank Distance -/

section RankDist

variable {m n R : Type*} [CommRing R]

/-- The rank distance `d_rk(X, Y) = rank(X - Y)` between two `m × n` matrices. -/
@[expose] noncomputable def rankDist (X Y : Matrix m n R) : ℕ :=
  (X - Y).rank

/-- Unfolding equation for `RankMetric.rankDist`. -/
theorem rankDist_def (X Y : Matrix m n R) : rankDist X Y = (X - Y).rank := rfl

@[simp, grind =]
theorem rankDist_self [Nontrivial R] (X : Matrix m n R) : rankDist X X = 0 := by
  rw [rankDist_def, sub_self, Matrix.rank_zero]

@[simp, grind =]
theorem rankDist_zero_right (X : Matrix m n R) : rankDist X 0 = X.rank := by
  simp [rankDist_def]

/-- The minimum rank distance of a matrix subset `C ⊆ Matrix m n R`, defined as the infimum of
`rank(X - Y)` over all distinct `X, Y ∈ C`. -/
@[expose] noncomputable def minRankDist (C : Set (Matrix m n R)) : ℕ :=
  sInf {d : ℕ | ∃ X ∈ C, ∃ Y ∈ C, X ≠ Y ∧ (X - Y).rank = d}

/-- Unfolding equation for `RankMetric.minRankDist`. -/
theorem minRankDist_def (C : Set (Matrix m n R)) :
    minRankDist C = sInf {d : ℕ | ∃ X ∈ C, ∃ Y ∈ C, X ≠ Y ∧ (X - Y).rank = d} := rfl

end RankDist

section LinearRankCode

variable {m n F : Type*} [Field F]

theorem rankDist_comm [Finite n] (X Y : Matrix m n F) : rankDist X Y = rankDist Y X := by
  rw [rankDist_def, rankDist_def, ← neg_sub Y X]
  simpa using Matrix.rank_smul_of_mem_nonZeroDivisors (Y - X)
    (mem_nonZeroDivisors_of_ne_zero (neg_ne_zero.mpr (one_ne_zero (α := F))))

@[simp, grind =]
theorem rankDist_zero_left [Finite n] (X : Matrix m n F) : rankDist 0 X = X.rank := by
  rw [rankDist_comm, rankDist_zero_right]

/-- For an `F`-linear matrix code `C : Submodule F (Matrix m n F)`, the pairwise minimum rank
distance coincides with the minimum rank of a nonzero codeword in `C`. -/
theorem minRankDist_submodule_eq_sInf_rank (C : Submodule F (Matrix m n F)) :
    minRankDist (C : Set (Matrix m n F)) = sInf {d : ℕ | ∃ X ∈ C, X ≠ 0 ∧ X.rank = d} := by
  rw [minRankDist_def]
  congr 1
  ext d
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe]
  constructor
  · rintro ⟨X, hX, Y, hY, hne, rfl⟩
    exact ⟨X - Y, C.sub_mem hX hY, sub_ne_zero.mpr hne, rfl⟩
  · rintro ⟨X, hX, hne, rfl⟩
    exact ⟨X, hX, 0, C.zero_mem, hne, by simp⟩

@[grind =]
theorem minRankDist_bot :
    minRankDist ((⊥ : Submodule F (Matrix m n F)) : Set (Matrix m n F)) = 0 := by
  rw [minRankDist_submodule_eq_sInf_rank]
  have hemp : {d : ℕ | ∃ X ∈ (⊥ : Submodule F (Matrix m n F)), X ≠ 0 ∧ X.rank = d} = ∅ := by
    ext d; simp
  rw [hemp, Nat.sInf_empty]

/-- Every nonzero codeword `X ∈ C` has rank at least `minRankDist C`. -/
theorem minRankDist_le_rank_of_mem {C : Submodule F (Matrix m n F)} {X : Matrix m n F}
    (hX : X ∈ C) (hne : X ≠ 0) :
    minRankDist (C : Set (Matrix m n F)) ≤ X.rank := by
  rw [minRankDist_submodule_eq_sInf_rank]
  exact Nat.sInf_le ⟨X, hX, hne, rfl⟩

/-- Every nonzero linear matrix code `C ≠ ⊥` contains a nonzero codeword attaining
`minRankDist C`. -/
theorem exists_mem_ne_zero_rank_eq_minRankDist {C : Submodule F (Matrix m n F)} (hC : C ≠ ⊥) :
    ∃ X ∈ C, X ≠ 0 ∧ X.rank = minRankDist (C : Set (Matrix m n F)) := by
  rw [minRankDist_submodule_eq_sInf_rank]
  obtain ⟨X₀, hX₀, hne₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC
  exact Nat.sInf_mem (s := {d : ℕ | ∃ X ∈ C, X ≠ 0 ∧ X.rank = d}) ⟨X₀.rank, X₀, hX₀, hne₀, rfl⟩

/-- For a nonzero linear matrix code `C ≠ ⊥`, `d ≤ minRankDist C` holds iff every nonzero codeword
in `C` has rank at least `d`. -/
theorem le_minRankDist_iff_forall_ne_zero {C : Submodule F (Matrix m n F)} (hC : C ≠ ⊥) {d : ℕ} :
    d ≤ minRankDist (C : Set (Matrix m n F)) ↔ ∀ X ∈ C, X ≠ 0 → d ≤ X.rank := by
  refine ⟨fun hd X hX hne ↦ hd.trans (minRankDist_le_rank_of_mem hX hne), fun h ↦ ?_⟩
  obtain ⟨X, hX, hne, hrk⟩ := exists_mem_ne_zero_rank_eq_minRankDist hC
  exact hrk ▸ h X hX hne

private lemma matrix_rank_pos_of_ne_zero [Finite n] {X : Matrix m n F} (hX : X ≠ 0) :
    1 ≤ X.rank := by
  by_contra hlt
  have hr0 : X.rank = 0 := by omega
  have : Module.Finite F (Submodule.span F (Set.range X.col)) :=
    Module.Finite.span_of_finite F (Set.finite_range _)
  have hbot : Submodule.span F (Set.range X.col) = ⊥ :=
    Submodule.finrank_eq_zero.mp (by rw [Matrix.finrank_span_range_col, hr0])
  apply hX
  ext i j
  have hcol : X.col j = 0 :=
    (Submodule.mem_bot F).mp (hbot ▸ Submodule.subset_span ⟨j, rfl⟩)
  simpa using congr_fun hcol i

/-- Every nonzero linear matrix code has minimum rank distance at least `1`. -/
theorem minRankDist_pos_of_ne_bot [Finite n] {C : Submodule F (Matrix m n F)} (hC : C ≠ ⊥) :
    1 ≤ minRankDist (C : Set (Matrix m n F)) :=
  (le_minRankDist_iff_forall_ne_zero hC).mpr fun _ _ hne ↦ matrix_rank_pos_of_ne_zero hne

/-- The minimum rank distance of a nonzero linear matrix code is at most
`min (Fintype.card m) (Fintype.card n)`. -/
theorem minRankDist_le_min_card [Fintype m] [Fintype n] {C : Submodule F (Matrix m n F)}
    (hC : C ≠ ⊥) :
    minRankDist (C : Set (Matrix m n F)) ≤ min (Fintype.card m) (Fintype.card n) := by
  obtain ⟨X, hX, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC
  exact (minRankDist_le_rank_of_mem hX hne).trans
    (le_min X.rank_le_card_height X.rank_le_card_width)

/-- Passing to a nonzero subcode `C₁ ≤ C₂` cannot decrease the minimum rank distance. -/
theorem minRankDist_anti {C₁ C₂ : Submodule F (Matrix m n F)} (hC₁ : C₁ ≠ ⊥) (hle : C₁ ≤ C₂) :
    minRankDist (C₂ : Set (Matrix m n F)) ≤ minRankDist (C₁ : Set (Matrix m n F)) := by
  rw [le_minRankDist_iff_forall_ne_zero hC₁]
  intro X hX hne
  exact minRankDist_le_rank_of_mem (hle hX) hne

end LinearRankCode

/-! ### 2. The Delsarte--Roth Singleton-Like Bound and MRD Codes -/

section SingletonBound

variable {m n F : Type*} [Field F]

private lemma rank_le_ncard_support_cols [Finite n] (M : Matrix m n F) (S : Set n)
    (hzero : ∀ j ∉ S, M.col j = 0) : M.rank ≤ S.ncard := by
  classical
  let _ := Fintype.ofFinite S
  have hsub : Submodule.span F (Set.range M.col) ≤
      Submodule.span F (Set.range (fun j : S ↦ M.col j.val)) := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    by_cases hj : j ∈ S
    · exact Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
    · rw [hzero j hj]; exact Submodule.zero_mem _
  have : Module.Finite F (Submodule.span F (Set.range (fun j : S ↦ M.col j.val))) :=
    Module.Finite.span_of_finite F (Set.finite_range _)
  calc M.rank = Module.finrank F (Submodule.span F (Set.range M.col)) :=
        (Matrix.finrank_span_range_col M).symm
    _ ≤ Module.finrank F (Submodule.span F (Set.range (fun j : S ↦ M.col j.val))) :=
        Submodule.finrank_mono hsub
    _ ≤ Fintype.card S := finrank_range_le_card (fun j : S ↦ M.col j.val)
    _ = S.ncard := Set.fintypeCard_eq_ncard S

variable [Fintype n] [Fintype m]

/-- Column-projection Singleton bound: if every nonzero matrix in `C ≤ Matrix m n F` has rank at
least `d ≥ 1`, then `finrank F C ≤ card m * (card n - d + 1)`. -/
theorem finrank_le_card_mul_sub_of_forall_rank_ge {C : Submodule F (Matrix m n F)} {d : ℕ}
    (hd : 1 ≤ d) (hrank : ∀ X ∈ C, X ≠ 0 → d ≤ X.rank) :
    Module.finrank F C ≤ Fintype.card m * (Fintype.card n - d + 1) := by
  classical
  by_cases hC : C = ⊥
  · subst hC; simp
  · obtain ⟨X₀, hX₀, hne₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC
    have hdn : d ≤ Fintype.card n := (hrank X₀ hX₀ hne₀).trans X₀.rank_le_card_width
    have hk : Fintype.card n - d + 1 ≤ (Set.univ : Set n).ncard := by
      rw [Set.ncard_univ, Nat.card_eq_fintype_card]; omega
    obtain ⟨S, -, hScard⟩ := Set.exists_subset_card_eq hk
    let _ := Fintype.ofFinite S
    let π : C →ₗ[F] Matrix m S F :=
      { toFun := fun X i j ↦ X.val i j.val
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hinj : Function.Injective π := by
      rw [injective_iff_map_eq_zero]
      intro ⟨X, hXC⟩ hπ
      apply Subtype.ext
      by_contra hXne
      have hzero : ∀ j ∉ Sᶜ, X.col j = 0 := by
        intro j hj
        have hjS : j ∈ S := by simpa using hj
        ext i
        exact congr_fun (congr_fun hπ i) ⟨j, hjS⟩
      have hrk_le : X.rank ≤ Sᶜ.ncard := rank_le_ncard_support_cols X Sᶜ hzero
      have hsum := Set.ncard_add_ncard_compl S
      rw [Nat.card_eq_fintype_card, hScard] at hsum
      have hrk_ge := hrank X hXC hXne
      omega
    calc Module.finrank F C ≤ Module.finrank F (Matrix m S F) :=
          LinearMap.finrank_le_finrank_of_injective hinj
      _ = Fintype.card m * Fintype.card S := by
          rw [Module.finrank_matrix, Module.finrank_self, mul_one]
      _ = Fintype.card m * (Fintype.card n - d + 1) := by
          rw [Set.fintypeCard_eq_ncard, hScard]

/-- **Delsarte--Roth Singleton-like dimension bound** (for a prescribed rank threshold `d ≥ 1`): if
every nonzero matrix in `C ≤ Matrix m n F` has rank at least `d`, then
`finrank F C ≤ max (card m) (card n) * (min (card m) (card n) - d + 1)`. -/
theorem finrank_le_max_mul_min_sub_of_forall_rank_ge {C : Submodule F (Matrix m n F)} {d : ℕ}
    (hd : 1 ≤ d) (hrank : ∀ X ∈ C, X ≠ 0 → d ≤ X.rank) :
    Module.finrank F C ≤
      max (Fintype.card m) (Fintype.card n) * (min (Fintype.card m) (Fintype.card n) - d + 1) := by
  rcases le_total (Fintype.card n) (Fintype.card m) with hnm | hmn
  · rw [max_eq_left hnm, min_eq_right hnm]
    exact finrank_le_card_mul_sub_of_forall_rank_ge hd hrank
  · rw [max_eq_right hmn, min_eq_left hmn]
    let tr : Matrix m n F ≃ₗ[F] Matrix n m F :=
      { toFun := Matrix.transpose
        invFun := Matrix.transpose
        left_inv := Matrix.transpose_transpose
        right_inv := Matrix.transpose_transpose
        map_add' := Matrix.transpose_add
        map_smul' := Matrix.transpose_smul }
    let C' : Submodule F (Matrix n m F) := C.map tr.toLinearMap
    have hdim : Module.finrank F C = Module.finrank F C' := (LinearEquiv.finrank_map_eq tr C).symm
    rw [hdim]
    refine finrank_le_card_mul_sub_of_forall_rank_ge hd ?_
    rintro _ ⟨X, hX, rfl⟩ hne
    have hX0 : X ≠ 0 := fun h ↦ hne (by simp [tr, h])
    change d ≤ Xᵀ.rank
    rw [Matrix.rank_transpose]
    exact hrank X hX hX0

/-- **Delsarte--Roth Singleton-like dimension bound**: every nonzero linear matrix code
`C ≤ Matrix m n F` satisfies
`finrank F C ≤ max (card m) (card n) * (min (card m) (card n) - minRankDist C + 1)`. -/
theorem finrank_le_singleton_bound {C : Submodule F (Matrix m n F)} (hC : C ≠ ⊥) :
    Module.finrank F C ≤
      max (Fintype.card m) (Fintype.card n) *
        (min (Fintype.card m) (Fintype.card n) - minRankDist (C : Set (Matrix m n F)) + 1) :=
  finrank_le_max_mul_min_sub_of_forall_rank_ge (minRankDist_pos_of_ne_bot hC)
    ((le_minRankDist_iff_forall_ne_zero hC).mp le_rfl)

/-- **Delsarte--Roth Singleton-like distance bound**: every nonzero linear matrix code
`C ≤ Matrix m n F` satisfies
`minRankDist C ≤ min (card m) (card n) - ⌈finrank F C / max (card m) (card n)⌉ + 1`. -/
theorem minRankDist_le_singleton_bound {C : Submodule F (Matrix m n F)} (hC : C ≠ ⊥) :
    minRankDist (C : Set (Matrix m n F)) ≤
      min (Fintype.card m) (Fintype.card n) -
        (Module.finrank F C + max (Fintype.card m) (Fintype.card n) - 1) /
          max (Fintype.card m) (Fintype.card n) + 1 := by
  set μ := max (Fintype.card m) (Fintype.card n)
  set ν := min (Fintype.card m) (Fintype.card n)
  set k := Module.finrank F C
  set d := minRankDist (C : Set (Matrix m n F))
  have hk_le : k ≤ μ * (ν - d + 1) := finrank_le_singleton_bound hC
  have hd_le : d ≤ ν := minRankDist_le_min_card hC
  have hnt : Nontrivial C := Submodule.nontrivial_iff_ne_bot.mpr hC
  have hk_pos : 1 ≤ k := Module.finrank_pos
  have hμ_pos : 1 ≤ μ := by
    by_contra h0
    have hμ0 : μ = 0 := by omega
    rw [hμ0, zero_mul] at hk_le
    omega
  have hceil_le : (k + μ - 1) / μ ≤ ν - d + 1 := by
    rw [Nat.div_le_iff_le_mul_add_pred hμ_pos]
    omega
  omega

/-- A linear matrix code `C ≤ Matrix m n F` is a **Maximum Rank Distance (MRD) code** if it is
nonzero and attains equality in the Delsarte--Roth Singleton-like dimension bound. -/
@[expose] def IsMRD (C : Submodule F (Matrix m n F)) : Prop :=
  C ≠ ⊥ ∧
    Module.finrank F C =
      max (Fintype.card m) (Fintype.card n) *
        (min (Fintype.card m) (Fintype.card n) - minRankDist (C : Set (Matrix m n F)) + 1)

/-- Unfolding equivalence for `RankMetric.IsMRD`. -/
@[simp, grind =]
theorem isMRD_iff {C : Submodule F (Matrix m n F)} :
    IsMRD C ↔
      C ≠ ⊥ ∧
        Module.finrank F C =
          max (Fintype.card m) (Fintype.card n) *
            (min (Fintype.card m) (Fintype.card n) - minRankDist (C : Set (Matrix m n F)) + 1) :=
  Iff.rfl

/-- Every MRD code is nonzero. -/
theorem IsMRD.ne_bot {C : Submodule F (Matrix m n F)} (h : IsMRD C) : C ≠ ⊥ := h.1

/-- Dimension formula for an MRD code. -/
theorem IsMRD.finrank_eq {C : Submodule F (Matrix m n F)} (h : IsMRD C) :
    Module.finrank F C =
      max (Fintype.card m) (Fintype.card n) *
        (min (Fintype.card m) (Fintype.card n) - minRankDist (C : Set (Matrix m n F)) + 1) := h.2

/-- The dimension of an `F`-linear MRD code in `Matrix m n F` is a multiple of
`max (Fintype.card m) (Fintype.card n)`. -/
theorem IsMRD.max_dvd_finrank {C : Submodule F (Matrix m n F)} (h : IsMRD C) :
    max (Fintype.card m) (Fintype.card n) ∣ Module.finrank F C :=
  ⟨min (Fintype.card m) (Fintype.card n) - minRankDist (C : Set (Matrix m n F)) + 1, h.2⟩

end SingletonBound

/-! ### 3. Delsarte Trace Inner Product and Dual Code -/

section DelsarteDual

variable {m n R F : Type*}

/-- Flattening linear equivalence `Matrix m n R ≃ₗ[R] (m × n → R)`. -/
@[expose] def matrixUncurryLinearEquiv (R : Type*) [Semiring R] :
    Matrix m n R ≃ₗ[R] (m × n → R) where
  toFun X p := X p.1 p.2
  invFun f i j := f (i, j)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem matrixUncurryLinearEquiv_apply [Semiring R] (X : Matrix m n R) (p : m × n) :
    matrixUncurryLinearEquiv R X p = X p.1 p.2 := rfl

@[simp, grind =]
theorem matrixUncurryLinearEquiv_symm_apply [Semiring R] (f : m × n → R) (i : m) (j : n) :
    (matrixUncurryLinearEquiv R).symm f i j = f (i, j) := rfl

variable [Fintype m] [Fintype n]

/-- The standard trace inner product `⟨X, Y⟩ = Tr(X Yᵀ)` on `m × n` matrices over a commutative
semiring `R`. -/
@[expose] def traceInner [CommSemiring R] (X Y : Matrix m n R) : R :=
  (X * Yᵀ).trace

/-- Unfolding equation for `RankMetric.traceInner`. -/
theorem traceInner_def [CommSemiring R] (X Y : Matrix m n R) :
    traceInner X Y = (X * Yᵀ).trace := rfl

/-- Coordinate expansion of `RankMetric.traceInner`: `Tr(X Yᵀ) = ∑ i, ∑ j, X i j * Y i j`. -/
theorem traceInner_eq_sum [CommSemiring R] (X Y : Matrix m n R) :
    traceInner X Y = ∑ i : m, ∑ j : n, X i j * Y i j := by
  simp [traceInner_def, Matrix.trace, Matrix.diag, Matrix.mul_apply]

/-- Symmetry of the trace inner product `⟨X, Y⟩ = ⟨Y, X⟩`. -/
theorem traceInner_comm [CommSemiring R] (X Y : Matrix m n R) :
    traceInner X Y = traceInner Y X := by
  simp only [traceInner_eq_sum, mul_comm]

/-- `traceInner X Y` coincides with the standard dot product on `m × n → R` under
`matrixUncurryLinearEquiv`. -/
theorem traceInner_eq_dotProduct [CommSemiring R] (X Y : Matrix m n R) :
    traceInner X Y = matrixUncurryLinearEquiv R X ⬝ᵥ matrixUncurryLinearEquiv R Y := by
  rw [traceInner_eq_sum, dotProduct, Fintype.sum_prod_type]
  rfl

variable [Field F]

/-- The **(Delsarte) dual** `C^⊥` of a linear matrix code `C ≤ Matrix m n F` with respect to the
trace inner product `⟨X, Y⟩ = Tr(X Yᵀ)`. -/
@[expose] def delsarteDual (C : Submodule F (Matrix m n F)) : Submodule F (Matrix m n F) :=
  ((C.map (matrixUncurryLinearEquiv F).toLinearMap).euclideanDual).comap
    (matrixUncurryLinearEquiv F).toLinearMap

/-- Unfolding characterization of `RankMetric.delsarteDual`. -/
theorem delsarteDual_def (C : Submodule F (Matrix m n F)) :
    delsarteDual C =
      ((C.map (matrixUncurryLinearEquiv F).toLinearMap).euclideanDual).comap
        (matrixUncurryLinearEquiv F).toLinearMap := rfl

/-- A matrix `Y` belongs to `delsarteDual C` if and only if `traceInner X Y = 0` for all `X ∈ C`. -/
@[simp, grind =]
theorem mem_delsarteDual_iff {C : Submodule F (Matrix m n F)} {Y : Matrix m n F} :
    Y ∈ delsarteDual C ↔ ∀ X ∈ C, traceInner X Y = 0 := by
  rw [delsarteDual_def, Submodule.mem_comap, Submodule.mem_euclideanDual]
  simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, ← traceInner_eq_dotProduct]

@[simp]
theorem delsarteDual_bot :
    delsarteDual (⊥ : Submodule F (Matrix m n F)) = ⊤ := by
  ext Y; simp [traceInner_def]

@[simp]
theorem delsarteDual_top :
    delsarteDual (⊤ : Submodule F (Matrix m n F)) = ⊥ := by
  rw [delsarteDual_def, Submodule.map_top, LinearEquiv.range, Submodule.euclideanDual_top_eq_bot,
    Submodule.comap_bot, LinearEquiv.ker]

/-- Delsarte duality reverses inclusion. -/
theorem delsarteDual_antitone : Antitone (delsarteDual (m := m) (n := n) (F := F)) :=
  fun _ _ h _ hY ↦ mem_delsarteDual_iff.mpr fun X hX ↦ mem_delsarteDual_iff.mp hY X (h hX)

/-- The Delsarte dual of a sum is the intersection of the Delsarte duals:
`(C + D)^⊥ = C^⊥ ∩ D^⊥`. -/
@[simp]
theorem delsarteDual_sup (C D : Submodule F (Matrix m n F)) :
    delsarteDual (C ⊔ D) = delsarteDual C ⊓ delsarteDual D := by
  rw [delsarteDual_def, Submodule.map_sup, Submodule.euclideanDual_sup, Submodule.comap_inf]
  rfl

/-- Double Delsarte duality recovers the original matrix code: `(C^⊥)^⊥ = C`. -/
@[simp]
theorem delsarteDual_delsarteDual (C : Submodule F (Matrix m n F)) :
    delsarteDual (delsarteDual C) = C := by
  rw [delsarteDual_def, delsarteDual_def,
    Submodule.map_comap_eq_of_surjective (matrixUncurryLinearEquiv F).surjective,
    Submodule.euclideanDual_euclideanDual,
    Submodule.comap_map_eq_of_injective (matrixUncurryLinearEquiv F).injective]

/-- Delsarte duality is injective on linear matrix codes. -/
theorem delsarteDual_injective :
    Function.Injective (delsarteDual (m := m) (n := n) (F := F)) := by
  intro C D h
  simpa only [delsarteDual_delsarteDual] using congrArg delsarteDual h

/-- The Delsarte dual of an intersection is the sum of the Delsarte duals:
`(C ∩ D)^⊥ = C^⊥ + D^⊥`. -/
@[simp]
theorem delsarteDual_inf (C D : Submodule F (Matrix m n F)) :
    delsarteDual (C ⊓ D) = delsarteDual C ⊔ delsarteDual D := by
  apply delsarteDual_injective
  simp

/-- Dual inclusion reverses direction: `C^⊥ ≤ D^⊥ ↔ D ≤ C`. -/
theorem delsarteDual_le_delsarteDual_iff {C D : Submodule F (Matrix m n F)} :
    delsarteDual C ≤ delsarteDual D ↔ D ≤ C :=
  ⟨fun h ↦ by simpa using delsarteDual_antitone h, fun h ↦ delsarteDual_antitone h⟩

/-- The dimensions of a matrix code `C` and its Delsarte dual `C^⊥` sum to `card m * card n`. -/
theorem finrank_add_finrank_delsarteDual (C : Submodule F (Matrix m n F)) :
    Module.finrank F C + Module.finrank F (delsarteDual C) = Fintype.card m * Fintype.card n := by
  have h1 : Module.finrank F (delsarteDual C) =
      Module.finrank F (C.map (matrixUncurryLinearEquiv F).toLinearMap).euclideanDual := by
    have hmap : (delsarteDual C).map (matrixUncurryLinearEquiv F).toLinearMap =
        (C.map (matrixUncurryLinearEquiv F).toLinearMap).euclideanDual :=
      Submodule.map_comap_eq_of_surjective (matrixUncurryLinearEquiv F).surjective _
    rw [← hmap, LinearEquiv.finrank_map_eq]
  have h2 : Module.finrank F C =
      Module.finrank F (C.map (matrixUncurryLinearEquiv F).toLinearMap) :=
    (LinearEquiv.finrank_map_eq (matrixUncurryLinearEquiv F) C).symm
  rw [h1, h2, Submodule.finrank_add_finrank_euclideanDual, Fintype.card_prod]

/-- Explicit dimension formula for the Delsarte dual:
`finrank F (delsarteDual C) = card m * card n - finrank F C`. -/
theorem finrank_delsarteDual (C : Submodule F (Matrix m n F)) :
    Module.finrank F (delsarteDual C) =
      Fintype.card m * Fintype.card n - Module.finrank F C := by
  have h := finrank_add_finrank_delsarteDual C
  omega

end DelsarteDual

/-! ### 4. Vector Rank Metric, Basis Coordinate Matrix, and Gabidulin Codes -/

section VectorRankAndExpansion

variable {F E μ ν : Type*} [Field F] [AddCommGroup E] [Module F E]

variable (F) in
/-- The vector rank weight `wt_rk(x) = dim_F span_F {x_j | j ∈ ν}` of a vector `x : ν → E`. -/
@[expose] noncomputable def vectorRankWeight (x : ν → E) : ℕ :=
  Module.finrank F (Submodule.span F (Set.range x))

/-- Unfolding equation for `RankMetric.vectorRankWeight`. -/
theorem vectorRankWeight_def (x : ν → E) :
    vectorRankWeight F x = Module.finrank F (Submodule.span F (Set.range x)) := rfl

@[simp, grind =]
theorem vectorRankWeight_zero : vectorRankWeight F (0 : ν → E) = 0 := by
  rw [vectorRankWeight_def]
  have hbot : Submodule.span F (Set.range (0 : ν → E)) = ⊥ :=
    le_bot_iff.mp (Submodule.span_le.mpr (by rintro _ ⟨_, rfl⟩; exact Submodule.zero_mem ⊥))
  rw [hbot, finrank_bot]

/-- The coordinate matrix `M_γ(x) ∈ Matrix μ ν F` of a vector `x : ν → E` with respect to an
`F`-basis `γ` of `E`, whose `(r, j)`-entry is `γ.repr (x j) r`. -/
@[expose] noncomputable def basisCoordMatrix (γ : Module.Basis μ F E) (x : ν → E) : Matrix μ ν F :=
  fun r j ↦ γ.repr (x j) r

/-- Unfolding equation for `RankMetric.basisCoordMatrix`. -/
theorem basisCoordMatrix_def (γ : Module.Basis μ F E) (x : ν → E) :
    basisCoordMatrix γ x = fun r j ↦ γ.repr (x j) r := rfl

@[simp, grind =]
theorem basisCoordMatrix_apply (γ : Module.Basis μ F E) (x : ν → E) (r : μ) (j : ν) :
    basisCoordMatrix γ x r j = γ.repr (x j) r := rfl

@[simp]
theorem basisCoordMatrix_zero (γ : Module.Basis μ F E) :
    basisCoordMatrix γ (0 : ν → E) = 0 := by
  ext r j; simp

/-- The `j`-th column of `basisCoordMatrix γ x` is the coordinate vector `γ.repr (x j)`. -/
@[simp]
theorem col_basisCoordMatrix (γ : Module.Basis μ F E) (x : ν → E) (j : ν) :
    (basisCoordMatrix γ x).col j = γ.repr (x j) := rfl

/-- The `γ`-coordinate matrix expansion as an `F`-linear equivalence
`(ν → E) ≃ₗ[F] Matrix μ ν F`. -/
@[expose] noncomputable def basisCoordMatrixLinearEquiv [Fintype μ] (γ : Module.Basis μ F E) :
    (ν → E) ≃ₗ[F] Matrix μ ν F where
  toFun := basisCoordMatrix γ
  invFun M j := γ.equivFun.symm (M.col j)
  left_inv x := by
    ext j
    change γ.equivFun.symm (γ.equivFun (x j)) = x j
    exact γ.equivFun.symm_apply_apply (x j)
  right_inv M := by
    ext r j
    change γ.equivFun (γ.equivFun.symm (M.col j)) r = M r j
    exact congr_fun (γ.equivFun.apply_symm_apply (M.col j)) r
  map_add' x y := by ext r j; simp
  map_smul' c x := by ext r j; simp

@[simp, grind =]
theorem basisCoordMatrixLinearEquiv_apply [Fintype μ] (γ : Module.Basis μ F E) (x : ν → E) :
    basisCoordMatrixLinearEquiv γ x = basisCoordMatrix γ x := rfl

/-- **Rank-metric isometry of the `γ`-coordinate matrix expansion**: for every `x : ν → E`, the
matrix rank of `basisCoordMatrix γ x` equals `vectorRankWeight F x`. -/
theorem rank_basisCoordMatrix [Finite μ] (γ : Module.Basis μ F E) (x : ν → E) :
    (basisCoordMatrix γ x).rank = vectorRankWeight F x := by
  rw [← Matrix.finrank_span_range_col, vectorRankWeight_def]
  have hrange : Set.range (basisCoordMatrix γ x).col =
      γ.equivFun.toLinearMap '' Set.range x := by
    ext v
    simp only [Set.mem_range, Set.mem_image, exists_exists_eq_and]
    rfl
  rw [hrange, ← Submodule.map_span]
  exact LinearEquiv.finrank_map_eq γ.equivFun (Submodule.span F (Set.range x))

/-- Transpose rank-metric isometry: the transpose of `basisCoordMatrix γ x` also has matrix rank
equal to `vectorRankWeight F x`. -/
theorem rank_transpose_basisCoordMatrix [Finite μ] [Finite ν] (γ : Module.Basis μ F E)
    (x : ν → E) :
    (basisCoordMatrix γ x)ᵀ.rank = vectorRankWeight F x := by
  rw [Matrix.rank_transpose, rank_basisCoordMatrix]

end VectorRankAndExpansion

section GabidulinCodes

variable {F E μ ν : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]

variable (F) in
/-- The `F`-linear evaluation endomorphism `x ↦ ∑_{j < κ} f_j x^{|F|^j}` on `E` associated to the
coefficient tuple `f : Fin κ → E` of a `|F|`-linearized polynomial of `|F|`-degree `< κ`. -/
@[expose] noncomputable def qPolyEval {κ : ℕ} (f : Fin κ → E) : E →ₗ[F] E :=
  ∑ j : Fin κ,
    (LinearMap.mulLeft F (f j)).comp ((FiniteField.frobeniusAlgHom F E ^ (j : ℕ)).toLinearMap)

/-- Unfolding equation for `RankMetric.qPolyEval`. -/
theorem qPolyEval_def {κ : ℕ} (f : Fin κ → E) :
    qPolyEval F f =
      ∑ j : Fin κ,
        (LinearMap.mulLeft F (f j)).comp
          ((FiniteField.frobeniusAlgHom F E ^ (j : ℕ)).toLinearMap) := rfl

@[simp, grind =]
theorem qPolyEval_apply {κ : ℕ} (f : Fin κ → E) (x : E) :
    qPolyEval F f x = ∑ j : Fin κ, f j * x ^ (Fintype.card F ^ (j : ℕ)) := by
  simp only [qPolyEval_def, LinearMap.sum_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    TauCeti.FiniteField.frobeniusAlgHom_pow_apply, Nat.card_eq_fintype_card,
    LinearMap.mulLeft_apply]

@[simp]
theorem qPolyEval_zero (κ : ℕ) : qPolyEval F (0 : Fin κ → E) = 0 := by
  ext x; simp

/-- Evaluating `qPolyEval F f` coincides with polynomial evaluation of the lifted `|F|`-linearized
polynomial `qLinearizedMap E |F| (∑ j : Fin κ, monomial j (f j))`. -/
theorem qPolyEval_eq_eval_qLinearizedMap {κ : ℕ} (f : Fin κ → E) (x : E) :
    qPolyEval F f x =
      (Polynomial.qLinearizedMap E (Fintype.card F)
        (∑ j : Fin κ, Polynomial.monomial (j : ℕ) (f j))).eval x := by
  rw [qPolyEval_apply, map_sum, ← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Polynomial.eval_monomial]

/-- **Root-subspace dimension bound for `|F|`-linearized polynomials**: for every nonzero
coefficient tuple `f : Fin κ → E` with `1 ≤ κ`, the `F`-kernel of `qPolyEval F f` has
`F`-dimension at most `κ - 1`. -/
theorem finrank_ker_qPolyEval_le [FiniteDimensional F E] {κ : ℕ} (hκ : 1 ≤ κ) {f : Fin κ → E}
    (hf : f ≠ 0) :
    Module.finrank F (LinearMap.ker (qPolyEval F f)) ≤ κ - 1 := by
  classical
  let P : Polynomial E := ∑ j : Fin κ, Polynomial.monomial (j : ℕ) (f j)
  have hP_ne : P ≠ 0 := by
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hf
    have hj₀_ne : f j₀ ≠ 0 := hj₀
    intro h0
    apply hj₀_ne
    have hc : P.coeff (j₀ : ℕ) = f j₀ := by
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single j₀]
      · simp
      · intro j _ hne
        rw [Polynomial.coeff_monomial_apply]
        exact ite_eq_right (Fin.val_ne_of_ne hne.symm)
      · intro h
        exact (h (Finset.mem_univ j₀)).elim
    rw [← hc, h0, Polynomial.coeff_zero]
  have hP_deg : P.natDegree ≤ κ - 1 := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦ ?_
    exact (Polynomial.natDegree_monomial_le (f j)).trans (by omega)
  set Q : Polynomial E := Polynomial.qLinearizedMap E (Fintype.card F) P
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hQ_ne : Q ≠ 0 := (Polynomial.qLinearizedMap_eq_zero_iff hq).not.mpr hP_ne
  have hQ_deg : Q.natDegree ≤ Fintype.card F ^ (κ - 1) := by
    rw [Polynomial.natDegree_qLinearizedMap hq hP_ne]
    exact Nat.pow_le_pow_right (by omega) hP_deg
  let K := LinearMap.ker (qPolyEval F f)
  have hK_sub : ∀ x : K, x.val ∈ Q.roots := fun x ↦ by
    rw [Polynomial.mem_roots hQ_ne, Polynomial.IsRoot.def, ← qPolyEval_eq_eval_qLinearizedMap]
    exact LinearMap.mem_ker.mp x.property
  have : Finite E := Module.finite_of_finite F
  let _ : Fintype K := Fintype.ofFinite K
  have hcard_le : Fintype.card K ≤ Q.roots.card := by
    have hinj : Function.Injective (Subtype.val : K → E) := Subtype.val_injective
    have hsub : (Finset.univ.map ⟨Subtype.val, hinj⟩).val ⊆ Q.roots := by
      intro x hx
      obtain ⟨y, -, rfl⟩ := Finset.mem_map.mp hx
      exact hK_sub y
    simpa using Multiset.card_le_card ((Multiset.le_iff_subset (Finset.nodup _)).mpr hsub)
  have hcard_pow : Fintype.card K = Fintype.card F ^ Module.finrank F K :=
    Module.card_eq_pow_finrank (K := F) (V := K)
  have hpow_le : Fintype.card F ^ Module.finrank F K ≤ Fintype.card F ^ (κ - 1) :=
    hcard_pow ▸ (hcard_le.trans ((Polynomial.card_roots' Q).trans hQ_deg))
  exact (Nat.pow_le_pow_iff_right hq).mp hpow_le

variable (F) in
/-- The `E`-linear evaluation map `(Fin κ → E) →ₗ[E] (ν → E)` sending a coefficient tuple `f` to
`fun j ↦ qPolyEval F f (g j)`. -/
@[expose] noncomputable def gabidulinEvalMap (g : ν → E) (κ : ℕ) : (Fin κ → E) →ₗ[E] (ν → E) where
  toFun f j := qPolyEval F f (g j)
  map_add' f₁ f₂ := by ext j; simp [add_mul, Finset.sum_add_distrib]
  map_smul' c f := by ext j; simp [mul_assoc, Finset.mul_sum]

@[simp, grind =]
theorem gabidulinEvalMap_apply (g : ν → E) (κ : ℕ) (f : Fin κ → E) (j : ν) :
    gabidulinEvalMap F g κ f j = qPolyEval F f (g j) := rfl

variable (F) in
/-- The vector **Gabidulin code** `Gab(g, κ) ≤ (ν → E)` of dimension parameter `κ` evaluated at
`g : ν → E`, consisting of all evaluation vectors `(f(g_j))_{j ∈ ν}` of `|F|`-linearized
polynomials of `|F|`-degree `< κ`. -/
@[expose] noncomputable def gabidulinCode (g : ν → E) (κ : ℕ) : Submodule E (ν → E) :=
  LinearMap.range (gabidulinEvalMap F g κ)

/-- Unfolding equation for `RankMetric.gabidulinCode`. -/
theorem gabidulinCode_def (g : ν → E) (κ : ℕ) :
    gabidulinCode F g κ = LinearMap.range (gabidulinEvalMap F g κ) := rfl

@[simp, grind =]
theorem mem_gabidulinCode_iff {g : ν → E} {κ : ℕ} {x : ν → E} :
    x ∈ gabidulinCode F g κ ↔ ∃ f : Fin κ → E, ∀ j : ν, qPolyEval F f (g j) = x j := by
  rw [gabidulinCode_def, LinearMap.mem_range]
  simp [funext_iff]

/-- The matrix **Gabidulin code** `Ψ_γ(Gab(g, κ)) ≤ Matrix μ ν F` obtained by expanding
`gabidulinCode F g κ` in an `F`-basis `γ` of `E`. -/
@[expose] noncomputable def matrixGabidulinCode [Fintype μ] (γ : Module.Basis μ F E) (g : ν → E)
    (κ : ℕ) : Submodule F (Matrix μ ν F) :=
  ((gabidulinCode F g κ).restrictScalars F).map (basisCoordMatrixLinearEquiv γ).toLinearMap

/-- Unfolding equation for `RankMetric.matrixGabidulinCode`. -/
theorem matrixGabidulinCode_def [Fintype μ] (γ : Module.Basis μ F E) (g : ν → E) (κ : ℕ) :
    matrixGabidulinCode γ g κ =
      ((gabidulinCode F g κ).restrictScalars F).map (basisCoordMatrixLinearEquiv γ).toLinearMap :=
  rfl

@[simp, grind =]
theorem mem_matrixGabidulinCode_iff [Fintype μ] {γ : Module.Basis μ F E} {g : ν → E} {κ : ℕ}
    {X : Matrix μ ν F} :
    X ∈ matrixGabidulinCode γ g κ ↔ ∃ x ∈ gabidulinCode F g κ, basisCoordMatrix γ x = X := by
  rw [matrixGabidulinCode_def, Submodule.mem_map]
  rfl

/-- Inclusion of vector Gabidulin codes along `a ≤ b`: `Gab(g, a) ≤ Gab(g, b)`. -/
theorem gabidulinCode_mono (g : ν → E) {a b : ℕ} (hab : a ≤ b) :
    gabidulinCode F g a ≤ gabidulinCode F g b := by
  induction hab with
  | refl => exact le_rfl
  | @step m _ ih =>
    refine ih.trans ?_
    rintro _ ⟨f, rfl⟩
    refine ⟨Fin.snoc f 0, ?_⟩
    ext i
    simp [Fin.sum_univ_castSucc]

/-- Inclusion of matrix Gabidulin codes along `a ≤ b`:
`matrixGabidulinCode γ g a ≤ matrixGabidulinCode γ g b`. -/
theorem matrixGabidulinCode_mono [Fintype μ] (γ : Module.Basis μ F E) (g : ν → E) {a b : ℕ}
    (hab : a ≤ b) :
    matrixGabidulinCode γ g a ≤ matrixGabidulinCode γ g b :=
  Submodule.map_mono fun _ hx ↦ gabidulinCode_mono g hab hx

variable [Fintype ν]

/-- If `g : ν → E` is `F`-linearly independent and `f : Fin κ → E` is nonzero with
`1 ≤ κ ≤ Fintype.card ν`, then the evaluation vector `gabidulinEvalMap F g κ f` has vector rank
weight at least `Fintype.card ν - κ + 1`. -/
theorem le_vectorRankWeight_gabidulinEvalMap [FiniteDimensional F E] {g : ν → E}
    (hg : LinearIndependent F g) {κ : ℕ} (hκ : 1 ≤ κ) (hκn : κ ≤ Fintype.card ν)
    {f : Fin κ → E} (hf : f ≠ 0) :
    Fintype.card ν - κ + 1 ≤ vectorRankWeight F (gabidulinEvalMap F g κ f) := by
  let G : (ν → F) →ₗ[F] E := Fintype.linearCombination F g
  have hG_inj : Function.Injective G := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    ext i
    exact Fintype.linearIndependent_iff.mp hg v
      (by simpa [G, Fintype.linearCombination_apply] using hv) i
  let ψ : (ν → F) →ₗ[F] E := (qPolyEval F f).comp G
  have hψ_eq : ψ = Fintype.linearCombination F (gabidulinEvalMap F g κ f) := by
    ext v
    simp [ψ, G, Fintype.linearCombination_apply]
  have hrange : LinearMap.range ψ =
      Submodule.span F (Set.range (gabidulinEvalMap F g κ f)) := by
    rw [hψ_eq, Fintype.range_linearCombination]
  let ι : LinearMap.ker ψ →ₗ[F] LinearMap.ker (qPolyEval F f) :=
    { toFun := fun x ↦ ⟨G x.val, LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp x.property)⟩
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }
  have hι_inj : Function.Injective ι := fun u v h ↦
    Subtype.ext (hG_inj (congrArg Subtype.val h))
  have hker_le : Module.finrank F (LinearMap.ker ψ) ≤
      Module.finrank F (LinearMap.ker (qPolyEval F f)) :=
    LinearMap.finrank_le_finrank_of_injective hι_inj
  have hker_bound : Module.finrank F (LinearMap.ker ψ) ≤ κ - 1 :=
    hker_le.trans (finrank_ker_qPolyEval_le hκ hf)
  have hrn := LinearMap.finrank_range_add_finrank_ker ψ
  rw [hrange, ← vectorRankWeight_def, Module.finrank_fintype_fun_eq_card] at hrn
  omega

/-- When `g : ν → E` is `F`-linearly independent and `κ ≤ Fintype.card ν`, `gabidulinEvalMap F g κ`
is injective. -/
theorem gabidulinEvalMap_injective [FiniteDimensional F E] {g : ν → E}
    (hg : LinearIndependent F g) {κ : ℕ} (hκn : κ ≤ Fintype.card ν) :
    Function.Injective (gabidulinEvalMap F g κ) := by
  rw [injective_iff_map_eq_zero]
  intro f hf0
  by_contra hf_ne
  have hκ1 : 1 ≤ κ := by
    obtain ⟨j, _⟩ := Function.ne_iff.mp hf_ne
    exact Nat.pos_of_ne_zero (Fin.pos j).ne'
  have hle := le_vectorRankWeight_gabidulinEvalMap hg hκ1 hκn hf_ne
  rw [hf0, vectorRankWeight_zero] at hle
  omega

/-- The `E`-dimension of `gabidulinCode F g κ` is `κ` whenever `g` is `F`-linearly independent and
`κ ≤ Fintype.card ν`. -/
theorem finrank_gabidulinCode [FiniteDimensional F E] {g : ν → E} (hg : LinearIndependent F g)
    {κ : ℕ} (hκn : κ ≤ Fintype.card ν) :
    Module.finrank E (gabidulinCode F g κ) = κ := by
  rw [gabidulinCode_def,
    LinearMap.finrank_range_of_inj (gabidulinEvalMap_injective hg hκn),
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

/-- The `F`-dimension of `matrixGabidulinCode γ g κ` is `Fintype.card μ * κ` whenever `g` is
`F`-linearly independent and `κ ≤ Fintype.card ν`. -/
theorem finrank_matrixGabidulinCode [Fintype μ] (γ : Module.Basis μ F E) {g : ν → E}
    (hg : LinearIndependent F g) {κ : ℕ} (hκn : κ ≤ Fintype.card ν) :
    Module.finrank F (matrixGabidulinCode γ g κ) = Fintype.card μ * κ := by
  have : FiniteDimensional F E := Module.Finite.of_basis γ
  rw [matrixGabidulinCode_def, LinearEquiv.finrank_map_eq]
  let φ : (Fin κ → E) →ₗ[F] (ν → E) := (gabidulinEvalMap F g κ).restrictScalars F
  have hrange : LinearMap.range φ = (gabidulinCode F g κ).restrictScalars F := rfl
  have hφ_inj : Function.Injective φ := gabidulinEvalMap_injective hg hκn
  rw [← hrange, LinearMap.finrank_range_of_inj hφ_inj,
    Module.finrank_pi_fintype, Finset.sum_const, Finset.card_fin, smul_eq_mul,
    Module.finrank_eq_card_basis γ, mul_comm]

/-- For `1 ≤ κ ≤ Fintype.card ν`, `matrixGabidulinCode γ g κ` is nonzero whenever `μ` is
nonempty. -/
theorem matrixGabidulinCode_ne_bot [Fintype μ] [Nonempty μ] (γ : Module.Basis μ F E) {g : ν → E}
    (hg : LinearIndependent F g) {κ : ℕ} (hκ : 1 ≤ κ) (hκn : κ ≤ Fintype.card ν) :
    matrixGabidulinCode γ g κ ≠ ⊥ := by
  intro hbot
  have hdim := finrank_matrixGabidulinCode γ hg hκn
  rw [hbot, finrank_bot] at hdim
  have hpos : 0 < Fintype.card μ * κ := Nat.mul_pos Fintype.card_pos hκ
  omega

/-- Every nonzero matrix in `matrixGabidulinCode γ g κ` (`1 ≤ κ ≤ Fintype.card ν`) has rank at
least `Fintype.card ν - κ + 1`. -/
theorem le_rank_of_mem_matrixGabidulinCode [Fintype μ] (γ : Module.Basis μ F E) {g : ν → E}
    (hg : LinearIndependent F g) {κ : ℕ} (hκ : 1 ≤ κ) (hκn : κ ≤ Fintype.card ν)
    {X : Matrix μ ν F} (hX : X ∈ matrixGabidulinCode γ g κ) (hXne : X ≠ 0) :
    Fintype.card ν - κ + 1 ≤ X.rank := by
  have : FiniteDimensional F E := Module.Finite.of_basis γ
  rcases mem_matrixGabidulinCode_iff.mp hX with ⟨x, ⟨f, rfl⟩, rfl⟩
  have hf_ne : f ≠ 0 := fun h0 ↦ hXne (by simp [h0])
  rw [rank_basisCoordMatrix]
  exact le_vectorRankWeight_gabidulinEvalMap hg hκ hκn hf_ne

/-- **Exact minimum rank distance of a matrix Gabidulin code**: for `1 ≤ κ ≤ Fintype.card ν ≤
Fintype.card μ` and `F`-linearly independent `g : ν → E`,
`minRankDist (matrixGabidulinCode γ g κ) = Fintype.card ν - κ + 1`. -/
theorem minRankDist_matrixGabidulinCode [Fintype μ] (γ : Module.Basis μ F E) {g : ν → E}
    (hg : LinearIndependent F g) {κ : ℕ} (hκ : 1 ≤ κ) (hκn : κ ≤ Fintype.card ν) :
    minRankDist (matrixGabidulinCode γ g κ : Set (Matrix μ ν F)) = Fintype.card ν - κ + 1 := by
  have : FiniteDimensional F E := Module.Finite.of_basis γ
  have hνμ : Fintype.card ν ≤ Fintype.card μ := by
    have h1 := hg.fintype_card_le_finrank
    rwa [Module.finrank_eq_card_basis γ] at h1
  have hμ_pos : 0 < Fintype.card μ := by omega
  have : Nonempty μ := Fintype.card_pos_iff.mp hμ_pos
  have hne : matrixGabidulinCode γ g κ ≠ ⊥ := matrixGabidulinCode_ne_bot γ hg hκ hκn
  apply le_antisymm
  · have hsing := finrank_le_singleton_bound hne
    rw [finrank_matrixGabidulinCode γ hg hκn, max_eq_left hνμ, min_eq_right hνμ] at hsing
    have hle := Nat.le_of_mul_le_mul_left hsing hμ_pos
    have hd_le :
        minRankDist (matrixGabidulinCode γ g κ : Set (Matrix μ ν F)) ≤ Fintype.card ν := by
      simpa [min_eq_right hνμ] using minRankDist_le_min_card hne
    omega
  · rw [le_minRankDist_iff_forall_ne_zero hne]
    exact fun X hX hXne ↦ le_rank_of_mem_matrixGabidulinCode γ hg hκ hκn hX hXne

/-- **Every matrix Gabidulin code is an MRD code** (`1 ≤ κ ≤ Fintype.card ν`). -/
theorem isMRD_matrixGabidulinCode [Fintype μ] (γ : Module.Basis μ F E) {g : ν → E}
    (hg : LinearIndependent F g) {κ : ℕ} (hκ : 1 ≤ κ) (hκn : κ ≤ Fintype.card ν) :
    IsMRD (matrixGabidulinCode γ g κ) := by
  have : FiniteDimensional F E := Module.Finite.of_basis γ
  have hνμ : Fintype.card ν ≤ Fintype.card μ := by
    have h1 := hg.fintype_card_le_finrank
    rwa [Module.finrank_eq_card_basis γ] at h1
  have hμ_pos : 0 < Fintype.card μ := by omega
  have : Nonempty μ := Fintype.card_pos_iff.mp hμ_pos
  refine ⟨matrixGabidulinCode_ne_bot γ hg hκ hκn, ?_⟩
  rw [finrank_matrixGabidulinCode γ hg hκn, minRankDist_matrixGabidulinCode γ hg hκ hκn,
    max_eq_left hνμ, min_eq_right hνμ]
  congr 1
  omega

/-- When `κ = Fintype.card ν`, `matrixGabidulinCode γ g κ` is the full matrix space `⊤`. -/
theorem matrixGabidulinCode_eq_top [Fintype μ] (γ : Module.Basis μ F E) {g : ν → E}
    (hg : LinearIndependent F g) {κ : ℕ} (hκ : κ = Fintype.card ν) :
    matrixGabidulinCode γ g κ = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_matrixGabidulinCode γ hg hκ.le, hκ, Module.finrank_matrix, Module.finrank_self,
    mul_one]

end GabidulinCodes

end RankMetric
