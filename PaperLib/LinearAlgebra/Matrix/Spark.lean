module

public import PaperLib.Analysis.InnerProductSpace.BasisCoherence
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.MeasureTheory.Measure.Lebesgue.Matrix

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Matrix.Rank.Closed
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.Matrix.Basic
import TauCeti.MeasureTheory.Measure.Matrix.CharpolyDiscriminant
import TauCeti.MeasureTheory.Measure.Matrix.Schur
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Matrix Spark, General Linear Position, Mutual Coherence Bounds, and Random GLP

Matrix spark, General Linear Position (GLP), column mutual coherence spark bounds, the
Donoho–Elad identity–DFT dictionary `[I_{q^2} F_{q^2}]`, and almost-sure GLP for continuous
and Gaussian random matrices.

## Main declarations

- `Matrix.spark`, `Matrix.InGeneralLinearPosition`, `Matrix.colEuclidean`,
  `Matrix.mutualCoherence`, `Matrix.dftMatrix`, `Matrix.dftBasis`, `Matrix.idDftConcat`.
- `Matrix.natCast_le_spark_iff`, `Matrix.inGeneralLinearPosition_iff_card_add_one_le_spark`,
  `Matrix.inGeneralLinearPosition_iff_forall_submatrix_det_ne_zero`,
  `Matrix.one_add_inv_mutualCoherence_le_spark_ennreal`,
  `Matrix.one_add_inv_mutualCoherence_le_spark_toNat`, `Matrix.spark_idDftConcat`,
  `Matrix.measure_not_inGeneralLinearPosition_eq_zero`,
  `Matrix.ae_inGeneralLinearPosition_of_absolutelyContinuous`,
  `Matrix.ae_inGeneralLinearPosition_of_hasLaw_gaussianReal`.
-/

@[expose] public section

open scoped InnerProductSpace Matrix ENNReal

namespace Matrix

/-! ### Section 1: Matrix Spark -/

section SparkSemiring
variable {m n 𝕜 : Type*} [Semiring 𝕜] [Fintype n]

/-- The spark of `A : Matrix m n 𝕜` in `ℕ∞`: the minimum support cardinality of a nonzero vector
in `ker A.mulVec` (`⊤` when `ker A.mulVec` is trivial). -/
noncomputable def spark (A : Matrix m n 𝕜) : ℕ∞ :=
  ⨅ (x : n → 𝕜) (_ : x ≠ 0) (_ : A.mulVec x = 0), ((Function.support x).ncard : ℕ∞)

theorem spark_def (A : Matrix m n 𝕜) :
    A.spark = ⨅ (x : n → 𝕜) (_ : x ≠ 0) (_ : A.mulVec x = 0), ((Function.support x).ncard : ℕ∞) :=
  rfl

private lemma ncard_support_eq_card_filter {α R : Type*} [Fintype α] [Zero R] [DecidableEq R]
    (x : α → R) : (Function.support x).ncard = (Finset.univ.filter fun j ↦ x j ≠ 0).card := by
  rw [← Set.ncard_coe_finset]; congr 1; ext j; simp

/-- Filter-cardinality expression for `Matrix.spark` when scalar equality is decidable. -/
theorem spark_eq_iInf_card_filter [DecidableEq 𝕜] (A : Matrix m n 𝕜) :
    A.spark = ⨅ (x : n → 𝕜) (_ : x ≠ 0) (_ : A.mulVec x = 0),
      (((Finset.univ.filter fun j ↦ x j ≠ 0).card : ℕ) : ℕ∞) := by
  simp_rw [spark_def, ncard_support_eq_card_filter]

/-- Lower bound characterization of `Matrix.spark`. -/
theorem le_spark_iff {A : Matrix m n 𝕜} {k : ℕ∞} :
    k ≤ A.spark ↔ ∀ x : n → 𝕜, x ≠ 0 → A.mulVec x = 0 → k ≤ ((Function.support x).ncard : ℕ∞) := by
  simp [spark_def]

/-- Every nonzero kernel vector yields an upper bound on `Matrix.spark`. -/
theorem spark_le_of_mulVec_eq_zero {A : Matrix m n 𝕜} {x : n → 𝕜} (hx : x ≠ 0)
    (hAx : A.mulVec x = 0) : A.spark ≤ ((Function.support x).ncard : ℕ∞) :=
  le_spark_iff.mp le_rfl x hx hAx

/-- The spark of any matrix is at least `1`. -/
theorem one_le_spark (A : Matrix m n 𝕜) : 1 ≤ A.spark :=
  le_spark_iff.mpr fun x hx _ ↦ by
    obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := by by_contra! h; exact hx (funext h)
    exact_mod_cast (Set.ncard_pos (Set.toFinite _)).mpr ⟨j, hj⟩

/-- Passing to an injective column submatrix cannot decrease `Matrix.spark`. -/
theorem le_spark_submatrix {n₀ : Type*} [Fintype n₀] (A : Matrix m n 𝕜) {f : n₀ → n}
    (hf : Function.Injective f) : A.spark ≤ (A.submatrix id f).spark := by
  classical
  refine le_spark_iff.mpr fun y hy hAy ↦ ?_
  let x : n → 𝕜 := Function.extend f y 0
  have hx : x ≠ 0 := fun h0 ↦
    hy (funext fun j ↦ by simpa [x, hf.extend_apply] using congr_fun h0 (f j))
  have hAx : A.mulVec x = 0 := funext fun i ↦ by
    have hi := congr_fun hAy i; rw [mulVec, dotProduct] at hi ⊢
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f)) fun j _ hj ↦ by
        have hnot : j ∉ Set.range f := fun ⟨j₀, h⟩ ↦
          hj (by rw [← h]; exact Finset.mem_image_of_mem f (Finset.mem_univ j₀))
        simp [x, Function.extend_apply' _ _ _ hnot],
      Finset.sum_image fun _ _ _ _ hab ↦ hf hab]
    simpa [x, hf.extend_apply] using hi
  have hsupp : Function.support x = f '' Function.support y := by
    ext j; refine ⟨fun hj ↦ ?_, fun ⟨j₀, hj₀, h⟩ ↦ h ▸ by simpa [x, hf.extend_apply] using hj₀⟩
    by_cases hmem : j ∈ Set.range f
    · obtain ⟨j₀, rfl⟩ := hmem; exact ⟨j₀, by simpa [x, hf.extend_apply] using hj, rfl⟩
    · exact absurd (Function.extend_apply' _ _ _ hmem) hj
  rw [← Set.ncard_image_of_injective (Function.support y) hf, ← hsupp]
  exact spark_le_of_mulVec_eq_zero hx hAx
end SparkSemiring

section SparkRing
variable {m n 𝕜 : Type*} [CommRing 𝕜] [Fintype n]

/-- `A.spark = ⊤` if and only if `A.mulVecLin` is injective. -/
theorem spark_eq_top_iff (A : Matrix m n 𝕜) : A.spark = ⊤ ↔ Function.Injective A.mulVecLin := by
  rw [← top_le_iff, le_spark_iff, injective_iff_map_eq_zero]
  exact ⟨fun h x hAx ↦ by_contra fun hx ↦ ENat.natCast_ne_top _ (top_le_iff.mp (h x hx hAx)),
    fun h x hx hAx ↦ absurd (h x hAx) hx⟩

/-- The identity matrix has spark `⊤`. -/
@[simp]
theorem spark_one [DecidableEq n] : (1 : Matrix n n 𝕜).spark = ⊤ :=
  (spark_eq_top_iff _).mpr fun _ _ h ↦ by simpa using h
end SparkRing

section SparkField
variable {m n 𝕜 : Type*} [Field 𝕜] [Fintype n]

private lemma mulVec_eq_sum_smul_col (A : Matrix m n 𝕜) (x : n → 𝕜) :
    A.mulVec x = ∑ j : n, x j • A.col j := by ext i; simp [mulVec, dotProduct, mul_comm]

/-- `(k : ℕ∞) ≤ A.spark` iff every subset of fewer than `k` columns of `A` is independent. -/
theorem natCast_le_spark_iff (A : Matrix m n 𝕜) (k : ℕ) :
    (k : ℕ∞) ≤ A.spark ↔
      ∀ s : Finset n, s.card < k → LinearIndependent 𝕜 (fun j : s ↦ A.col j) := by
  classical
  rw [le_spark_iff]
  refine ⟨fun h s hs ↦ Fintype.linearIndependent_iff.mpr fun g hg ↦ ?_, fun h x hx hAx ↦ ?_⟩
  · let x : n → 𝕜 := fun j ↦ if hj : j ∈ s then g ⟨j, hj⟩ else 0
    have hAx : A.mulVec x = 0 := by
      rw [mulVec_eq_sum_smul_col,
        ← Finset.sum_subset (Finset.subset_univ s) fun j _ hjs ↦ by simp [x, hjs],
        ← Finset.sum_coe_sort s fun j ↦ x j • A.col j]
      simpa [x] using hg
    have hx0 : x = 0 := by_contra fun hx ↦ by
      have hsub : Function.support x ⊆ (s : Set n) := fun j hj ↦ by_contra fun hjs ↦
        hj (dite_eq_right_iff.mpr fun h' ↦ absurd h' hjs)
      have hcard : (Function.support x).ncard ≤ s.card :=
        (Set.ncard_le_ncard hsub (Set.toFinite _)).trans_eq (Set.ncard_coe_finset s)
      have hle : k ≤ (Function.support x).ncard := by exact_mod_cast h x hx hAx
      omega
    exact fun j ↦ by simpa [x, j.property] using congr_fun hx0 j.val
  · by_contra hlt
    let s : Finset n := Finset.univ.filter fun j ↦ x j ≠ 0
    have hsum : ∑ j : s, x j.val • A.col j.val = 0 := by
      rw [Finset.sum_coe_sort s fun j ↦ x j • A.col j,
        Finset.sum_subset (Finset.subset_univ s) fun j _ hjs ↦ by
          simp [show x j = 0 by simpa [s] using hjs], ← mulVec_eq_sum_smul_col, hAx]
    have h0 := Fintype.linearIndependent_iff.mp
      (h s (by rw [← ncard_support_eq_card_filter]; exact_mod_cast lt_of_not_ge hlt))
      (fun j : s ↦ x j.val) hsum
    exact hx (funext fun j ↦ if hjs : j ∈ s then h0 ⟨j, hjs⟩ else by simpa [s] using hjs)

/-- Strict lower bound characterization of `Matrix.spark`. -/
theorem lt_spark_iff_linearIndependent (A : Matrix m n 𝕜) (k : ℕ) :
    (k : ℕ∞) < A.spark ↔
      ∀ s : Finset n, s.card ≤ k → LinearIndependent 𝕜 (fun j : s ↦ A.col j) := by
  have hlt_iff : (k : ℕ∞) < A.spark ↔ ((k + 1 : ℕ) : ℕ∞) ≤ A.spark := by
    cases h : A.spark with | top => simp | coe r => norm_cast
  rw [hlt_iff, natCast_le_spark_iff]; simp_rw [Nat.lt_succ_iff]

/-- `2 ≤ A.spark` if and only if every column of `A` is nonzero. -/
theorem two_le_spark_iff (A : Matrix m n 𝕜) : 2 ≤ A.spark ↔ ∀ j : n, A.col j ≠ 0 := by
  classical
  rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) by rfl, natCast_le_spark_iff]
  refine ⟨fun h j ↦ (h {j} (by simp)).ne_zero ⟨j, Finset.mem_singleton_self j⟩, fun h s hs ↦ ?_⟩
  rcases Nat.lt_succ_iff.mp hs |> le_iff_lt_or_eq.mp with h0 | h1
  · have hs0 : s = ∅ := Finset.card_eq_zero.mp (by omega)
    have : IsEmpty s := ⟨fun j ↦ by simpa [hs0] using j.property⟩
    exact linearIndependent_empty_type
  · obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp h1
    refine Fintype.linearIndependent_iff.mpr fun g hg ⟨x, hx⟩ ↦ ?_
    obtain rfl : x = j := Finset.mem_singleton.mp hx
    rw [Finset.sum_eq_single ⟨x, hx⟩
      (fun y _ hy ↦ absurd (Subtype.ext (Finset.mem_singleton.mp y.property)) hy)
      (fun hm ↦ absurd (Finset.mem_univ _) hm)] at hg
    exact (smul_eq_zero.mp hg).resolve_right (h x)

/-- `A.spark = 1` if and only if `A` has a zero column. -/
theorem spark_eq_one_iff (A : Matrix m n 𝕜) : A.spark = 1 ↔ ∃ j : n, A.col j = 0 := by
  have h1 := one_le_spark A
  rw [show (∃ j : n, A.col j = 0) ↔ ¬ 2 ≤ A.spark by rw [two_le_spark_iff]; push Not; rfl]
  cases h : A.spark with
  | top => simp
  | coe k =>
    rw [h] at h1; have hk1 : 1 ≤ k := by exact_mod_cast h1
    change (k : ℕ∞) = (1 : ℕ) ↔ ¬ ((2 : ℕ) : ℕ∞) ≤ (k : ℕ∞); norm_cast; omega

/-- Whenever `A.spark ≠ ⊤`, `A.spark` is at most `A.rank + 1`. -/
theorem spark_le_rank_add_one_of_ne_top {A : Matrix m n 𝕜} (htop : A.spark ≠ ⊤) :
    A.spark ≤ (A.rank + 1 : ℕ∞) := by
  classical
  by_contra hlt
  have hli_all := (lt_spark_iff_linearIndependent A (A.rank + 1)).mp
    (by simpa [Nat.cast_add, Nat.cast_one] using lt_of_not_ge hlt)
  have hcard_lt : A.rank < Fintype.card n := A.rank_le_card_width.lt_of_ne fun heq ↦
    mt (spark_eq_top_iff A).mpr htop <| (injective_iff_map_eq_zero A.mulVecLin).mpr fun x hx ↦
      funext (Fintype.linearIndependent_iff.mp (linearIndependent_iff_card_eq_finrank_span.mpr
        (by rw [Set.finrank, finrank_span_range_col A, heq])) x
        (by rwa [← mulVec_eq_sum_smul_col]))
  obtain ⟨s, -, hscard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset n))
    (by rw [Finset.card_univ]; omega : A.rank + 1 ≤ Finset.univ.card)
  have : Module.Finite 𝕜 (Submodule.span 𝕜 (Set.range A.col)) :=
    Module.Finite.span_of_finite 𝕜 (Set.finite_range _)
  have hle_rank : s.card ≤ A.rank := by
    have hfr := linearIndependent_iff_card_eq_finrank_span.mp (hli_all s hscard.le)
    rw [← finrank_span_range_col,
      show s.card = Fintype.card s from (Fintype.card_coe s).symm, hfr]
    exact Submodule.finrank_mono (Submodule.span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨j.val, rfl⟩))
  omega

/-- Every underdetermined matrix (`Fintype.card m < Fintype.card n`) has finite spark. -/
theorem spark_ne_top_of_card_lt [Fintype m] (A : Matrix m n 𝕜)
    (hmn : Fintype.card m < Fintype.card n) : A.spark ≠ ⊤ := fun htop ↦ by
  have hle := LinearMap.finrank_le_finrank_of_injective ((spark_eq_top_iff A).mp htop)
  simp only [Module.finrank_pi] at hle; omega

/-- Every underdetermined matrix satisfies `A.spark ≤ Fintype.card m + 1`. -/
theorem spark_le_card_add_one [Fintype m] (A : Matrix m n 𝕜)
    (hmn : Fintype.card m < Fintype.card n) : A.spark ≤ (Fintype.card m + 1 : ℕ∞) :=
  (spark_le_rank_add_one_of_ne_top (spark_ne_top_of_card_lt A hmn)).trans
    (by gcongr; exact_mod_cast A.rank_le_card_height)
end SparkField

/-! ### Section 2: General Linear Position -/

section GeneralLinearPosition
variable {m n 𝕜 : Type*} [Field 𝕜] [Fintype m]

/-- A matrix `A : Matrix m n 𝕜` is in general linear position (GLP) if every subset of at most
`Fintype.card m` columns of `A` is linearly independent. -/
def InGeneralLinearPosition (A : Matrix m n 𝕜) : Prop :=
  ∀ s : Finset n, s.card ≤ Fintype.card m → LinearIndependent 𝕜 (fun j : s ↦ A.col j)

theorem inGeneralLinearPosition_def (A : Matrix m n 𝕜) :
    A.InGeneralLinearPosition ↔
      ∀ s : Finset n, s.card ≤ Fintype.card m → LinearIndependent 𝕜 (fun j : s ↦ A.col j) :=
  Iff.rfl

theorem inGeneralLinearPosition_iff (A : Matrix m n 𝕜) :
    A.InGeneralLinearPosition ↔
      ∀ s : Finset n, s.card ≤ Fintype.card m → LinearIndependent 𝕜 (fun j : s ↦ A.col j) :=
  Iff.rfl

/-- Passing to an injective column submatrix preserves General Linear Position. -/
theorem inGeneralLinearPosition_submatrix {n₀ : Type*} {A : Matrix m n 𝕜}
    (hA : A.InGeneralLinearPosition) {f : n₀ → n} (hf : Function.Injective f) :
    (A.submatrix id f).InGeneralLinearPosition := by
  classical
  intro s hs; let emb : n₀ ↪ n := ⟨f, hf⟩
  exact (hA (s.map emb) (by simpa using hs)).comp
    (fun j : s ↦ (⟨f j.val, Finset.mem_map_of_mem emb j.property⟩ : s.map emb))
    fun _ _ h' ↦ Subtype.ext (hf (Subtype.mk.inj h'))

/-- Unconditional spark characterization of GLP: `A` is in GLP iff `card m + 1 ≤ A.spark`. -/
theorem inGeneralLinearPosition_iff_card_add_one_le_spark [Fintype n] (A : Matrix m n 𝕜) :
    A.InGeneralLinearPosition ↔ (Fintype.card m + 1 : ℕ∞) ≤ A.spark := by
  rw [inGeneralLinearPosition_def,
    show (Fintype.card m + 1 : ℕ∞) = ((Fintype.card m + 1 : ℕ) : ℕ∞) by simp, natCast_le_spark_iff]
  simp_rw [Nat.lt_succ_iff]

/-- Underdetermined spark characterization of General Linear Position. -/
theorem inGeneralLinearPosition_iff_spark_eq_card_add_one [Fintype n] {A : Matrix m n 𝕜}
    (hmn : Fintype.card m < Fintype.card n) :
    A.InGeneralLinearPosition ↔ A.spark = (Fintype.card m + 1 : ℕ∞) := by
  rw [inGeneralLinearPosition_iff_card_add_one_le_spark]
  exact ⟨fun h ↦ le_antisymm (spark_le_card_add_one A hmn) h, fun h ↦ h.ge⟩

/-- GLP holds iff every subset of `min (Fintype.card m) (Fintype.card n)` columns is independent. -/
theorem inGeneralLinearPosition_iff_card_eq_min [Fintype n] (A : Matrix m n 𝕜) :
    A.InGeneralLinearPosition ↔
      ∀ s : Finset n, s.card = min (Fintype.card m) (Fintype.card n) →
        LinearIndependent 𝕜 (fun j : s ↦ A.col j) := by
  classical
  refine ⟨fun h s hs ↦ h s (hs.le.trans (min_le_left _ _)), fun h s hs ↦ ?_⟩
  obtain ⟨t, hst, htcard⟩ := Finset.exists_superset_card_eq (le_min hs s.card_le_univ)
    (min_le_right _ _)
  exact (h t htcard).comp (fun j : s ↦ (⟨j.val, hst j.property⟩ : t))
    fun _ _ h' ↦ Subtype.ext (Subtype.mk.inj h')

/-- Determinant characterization of GLP when `Fintype.card m ≤ Fintype.card n`. -/
theorem inGeneralLinearPosition_iff_forall_submatrix_det_ne_zero [DecidableEq m] [Fintype n]
    {A : Matrix m n 𝕜} (hmn : Fintype.card m ≤ Fintype.card n) :
    A.InGeneralLinearPosition ↔ ∀ f : m ↪ n, (A.submatrix id f).det ≠ 0 := by
  classical
  refine ⟨fun hglp f ↦ ?_,
    fun hdet ↦ (inGeneralLinearPosition_iff_card_eq_min A).mpr fun s hs ↦ ?_⟩
  · have hli : LinearIndependent 𝕜 (A.submatrix id f).col :=
      (hglp (Finset.univ.map f) (by simp)).comp
        (fun i : m ↦ ⟨f i, Finset.mem_map_of_mem f (Finset.mem_univ i)⟩)
        fun _ _ h' ↦ f.injective (Subtype.mk.inj h')
    exact isUnit_iff_ne_zero.mp <| (isUnit_iff_isUnit_det _).mp <|
      mulVec_injective_iff_isUnit.mp fun x y hxy ↦ funext fun i ↦
        sub_eq_zero.mp <| Fintype.linearIndependent_iff.mp hli (x - y)
          (by rw [← mulVec_eq_sum_smul_col, mulVec_sub, hxy, sub_self]) i
  · let e : m ≃ s := Fintype.equivOfCardEq (by simpa [min_eq_left hmn] using hs.symm)
    let f : m ↪ n := e.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
    rw [show (fun j : s ↦ A.col j) = (A.submatrix id f).col ∘ e.symm by ext j i; simp [f, e]]
    exact (linearIndependent_cols_of_det_ne_zero (hdet f)).comp e.symm e.symm.injective

/-- Every matrix in GLP has full rank `min (Fintype.card m) (Fintype.card n)`. -/
theorem rank_eq_min_of_inGeneralLinearPosition [Fintype n] {A : Matrix m n 𝕜}
    (hA : A.InGeneralLinearPosition) : A.rank = min (Fintype.card m) (Fintype.card n) := by
  classical
  refine le_antisymm (le_min A.rank_le_card_height A.rank_le_card_width) ?_
  obtain ⟨s, -, hscard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset n))
    (n := min (Fintype.card m) (Fintype.card n)) (by rw [Finset.card_univ]; exact min_le_right _ _)
  have hfr := linearIndependent_iff_card_eq_finrank_span.mp
    (hA s (hscard.le.trans (min_le_left _ _)))
  rw [← hscard, show s.card = Fintype.card s from (Fintype.card_coe s).symm, hfr,
    ← finrank_span_range_col]
  exact Submodule.finrank_mono (Submodule.span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨j.val, rfl⟩))

/-- The identity matrix is in General Linear Position. -/
theorem inGeneralLinearPosition_one [DecidableEq m] :
    (1 : Matrix m m 𝕜).InGeneralLinearPosition := by
  rw [inGeneralLinearPosition_iff_card_add_one_le_spark, spark_one]; exact le_top
end GeneralLinearPosition

/-- Euclidean characterization of General Linear Position over `[RCLike 𝕜]`. -/
theorem inGeneralLinearPosition_iff_toEuclideanLin_submatrix_injective {m n 𝕜 : Type*}
    [RCLike 𝕜] [Fintype m] [DecidableEq n] (A : Matrix m n 𝕜) :
    A.InGeneralLinearPosition ↔
      ∀ s : Finset n, s.card ≤ Fintype.card m →
        Function.Injective (A.submatrix id (Subtype.val : s → n)).toEuclideanLin := by
  rw [inGeneralLinearPosition_def]
  refine forall_congr' fun s ↦ imp_congr_right fun _ ↦ ?_
  rw [injective_iff_map_eq_zero, Fintype.linearIndependent_iff]
  refine ⟨fun hli x hx ↦ by
      ext j; exact hli (fun j : s ↦ x j) (funext fun i ↦ by
        simpa [toEuclideanLin, toLpLin_apply, mulVec, dotProduct, mul_comm] using
          congr_fun (congr_arg WithLp.ofLp hx) i) j,
    fun hinj g hg j ↦ congr_fun (congr_arg WithLp.ofLp <| hinj (WithLp.toLp 2 g) <| by
      ext i
      simpa [toEuclideanLin, toLpLin_apply, mulVec, dotProduct, mul_comm] using congr_fun hg i) j⟩

private lemma rank_eq_two_of_surjective {n : Type*} [Fintype n] {A : Matrix (Fin 2) n ℝ}
    (hsurj : Function.Surjective A.mulVecLin) : A.rank = 2 := by
  simpa using Matrix.mulVec_surjective_iff_rank_eq_card.mp hsurj

/-- Non-vacuity witness: there exists a `2 × 3` real matrix in General Linear Position. -/
theorem exists_inGeneralLinearPosition_finTwo_finThree :
    ∃ A : Matrix (Fin 2) (Fin 3) ℝ, A.InGeneralLinearPosition := by
  let A : Matrix (Fin 2) (Fin 3) ℝ :=
    Matrix.of fun | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 1 | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 1
  refine ⟨A, (inGeneralLinearPosition_iff_forall_submatrix_det_ne_zero (by decide)).mpr fun f ↦ ?_⟩
  have hne : f 0 ≠ f 1 := f.injective.ne (by decide)
  rw [det_fin_two]; simp only [submatrix_apply, id_eq]
  revert hne; generalize f 0 = a; generalize f 1 = b; fin_cases a <;> fin_cases b <;> simp [A]

/-- Non-tautology witness: GLP is strictly stronger than full rank on `Fin 2 × Fin 3` matrices. -/
theorem exists_rank_eq_two_and_not_inGeneralLinearPosition :
    ∃ A : Matrix (Fin 2) (Fin 3) ℝ, A.rank = 2 ∧ ¬ A.InGeneralLinearPosition := by
  let A : Matrix (Fin 2) (Fin 3) ℝ :=
    Matrix.of fun | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 1 | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 0
  refine ⟨A, rank_eq_two_of_surjective fun y ↦ ⟨![y 0, y 1, 0], funext fun i ↦ by
    fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_three]⟩, fun hglp ↦ ?_⟩
  have h0 := Fintype.linearIndependent_iff.mp (hglp {0, 2} (by decide))
    (fun j ↦ if j.val = 0 then (1 : ℝ) else -1) (by
      rw [Finset.sum_coe_sort ({0, 2} : Finset (Fin 3))
        fun j ↦ (if j = 0 then (1 : ℝ) else -1) • A.col j,
        Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2)]
      ext i; fin_cases i <;> simp [A]) ⟨0, by decide⟩
  norm_num at h0

/-! ### Section 3: Column Mutual Coherence and Donoho–Elad / Geršgorin Spark Bounds -/

section MutualCoherence
variable {m n : Type*}

/-- The `j`-th column of a real matrix `A : Matrix m n ℝ` viewed in `EuclideanSpace ℝ m`. -/
def colEuclidean (A : Matrix m n ℝ) (j : n) : EuclideanSpace ℝ m := WithLp.toLp 2 (A.col j)

theorem colEuclidean_def (A : Matrix m n ℝ) (j : n) :
    A.colEuclidean j = WithLp.toLp 2 (A.col j) := rfl

@[simp, grind =]
theorem colEuclidean_apply (A : Matrix m n ℝ) (j : n) (i : m) : A.colEuclidean j i = A i j := rfl

theorem colEuclidean_eq_zero_iff (A : Matrix m n ℝ) (j : n) :
    A.colEuclidean j = 0 ↔ A.col j = 0 :=
  ⟨fun h ↦ funext fun i ↦ congr_fun (congr_arg WithLp.ofLp h) i,
   fun h ↦ by ext i; exact congr_fun h i⟩

variable [Fintype m]

private lemma pair_coherence_le_one (A : Matrix m n ℝ) (i j : n) :
    |⟪A.colEuclidean i, A.colEuclidean j⟫_ℝ| / (‖A.colEuclidean i‖ * ‖A.colEuclidean j‖) ≤ 1 := by
  by_cases h : ‖A.colEuclidean i‖ * ‖A.colEuclidean j‖ = 0
  · rw [h, div_zero]; norm_num
  · rw [div_le_one (lt_of_le_of_ne (by positivity) (Ne.symm h))]
    exact abs_real_inner_le_norm (A.colEuclidean i) (A.colEuclidean j)

/-- The column mutual coherence of `A : Matrix m n ℝ`: the supremum of `0` and all off-diagonal
normalized inner-product magnitudes `|⟪a_i, a_j⟫| / (‖a_i‖ · ‖a_j‖)` (`i ≠ j`). -/
noncomputable def mutualCoherence (A : Matrix m n ℝ) : ℝ :=
  sSup (insert (0 : ℝ) {c : ℝ | ∃ i j : n, i ≠ j ∧
    c = |⟪A.colEuclidean i, A.colEuclidean j⟫_ℝ| / (‖A.colEuclidean i‖ * ‖A.colEuclidean j‖)})

theorem mutualCoherence_def (A : Matrix m n ℝ) :
    A.mutualCoherence = sSup (insert (0 : ℝ) {c : ℝ | ∃ i j : n, i ≠ j ∧
      c = |⟪A.colEuclidean i, A.colEuclidean j⟫_ℝ| / (‖A.colEuclidean i‖ * ‖A.colEuclidean j‖)}) :=
  rfl

private lemma bddAbove_mutualCoherence_set (A : Matrix m n ℝ) :
    BddAbove (insert (0 : ℝ) {c : ℝ | ∃ i j : n, i ≠ j ∧
      c = |⟪A.colEuclidean i, A.colEuclidean j⟫_ℝ| / (‖A.colEuclidean i‖ * ‖A.colEuclidean j‖)}) :=
  ⟨1, by rintro c (rfl | ⟨i, j, -, rfl⟩); exacts [by norm_num, pair_coherence_le_one A i j]⟩

/-- Column mutual coherence is always nonnegative. -/
theorem mutualCoherence_nonneg (A : Matrix m n ℝ) : 0 ≤ A.mutualCoherence :=
  le_csSup (bddAbove_mutualCoherence_set A) (Set.mem_insert 0 _)

theorem mutualCoherence_le_iff (A : Matrix m n ℝ) {C : ℝ} (hC : 0 ≤ C) :
    A.mutualCoherence ≤ C ↔ ∀ i j : n, i ≠ j →
      |⟪A.colEuclidean i, A.colEuclidean j⟫_ℝ| / (‖A.colEuclidean i‖ * ‖A.colEuclidean j‖) ≤ C :=
  ⟨fun h i j hij ↦ (le_csSup (bddAbove_mutualCoherence_set A)
      (Set.mem_insert_of_mem 0 ⟨i, j, hij, rfl⟩)).trans h,
   fun h ↦ csSup_le (Set.insert_nonempty 0 _) <| by
     rintro c (rfl | ⟨i, j, hij, rfl⟩); exacts [hC, h i j hij]⟩

/-- Column mutual coherence is always at most `1`. -/
theorem mutualCoherence_le_one (A : Matrix m n ℝ) : A.mutualCoherence ≤ 1 :=
  (mutualCoherence_le_iff A zero_le_one).mpr fun i j _ ↦ pair_coherence_le_one A i j

/-- The identity matrix has column mutual coherence `0`. -/
@[simp]
theorem mutualCoherence_one [DecidableEq m] : (1 : Matrix m m ℝ).mutualCoherence = 0 := by
  refine le_antisymm ((mutualCoherence_le_iff _ le_rfl).mpr fun i j hij ↦ ?_)
    (mutualCoherence_nonneg _)
  have hinner : ⟪(1 : Matrix m m ℝ).colEuclidean i, (1 : Matrix m m ℝ).colEuclidean j⟫_ℝ = 0 := by
    rw [PiLp.inner_apply]; exact Finset.sum_eq_zero fun r _ ↦ by
      by_cases hri : r = i <;> simp [Matrix.one_apply, hri, hij]
  simp [hinner]

/-- Pairwise inner-product bound in terms of `Matrix.mutualCoherence`. -/
theorem abs_inner_colEuclidean_le_mutualCoherence (A : Matrix m n ℝ) {i j : n} (hij : i ≠ j) :
    |⟪A.colEuclidean i, A.colEuclidean j⟫_ℝ| ≤
      A.mutualCoherence * ‖A.colEuclidean i‖ * ‖A.colEuclidean j‖ := by
  by_cases h : ‖A.colEuclidean i‖ * ‖A.colEuclidean j‖ = 0
  · rcases mul_eq_zero.mp h with hi | hj <;> simp [norm_eq_zero.mp ‹_›]
  · have hle : |⟪A.colEuclidean i, A.colEuclidean j⟫_ℝ| /
        (‖A.colEuclidean i‖ * ‖A.colEuclidean j‖) ≤ A.mutualCoherence :=
      le_csSup (bddAbove_mutualCoherence_set A) (Set.mem_insert_of_mem 0 ⟨i, j, hij, rfl⟩)
    rw [div_le_iff₀ (lt_of_le_of_ne (by positivity) (Ne.symm h)), ← mul_assoc] at hle; exact hle

/-- Core Geršgorin / Donoho–Elad inequality for nonzero-column real matrices. -/
theorem one_le_mutualCoherence_mul_ncard_support_sub_one [Fintype n] {A : Matrix m n ℝ}
    (hnz : ∀ j : n, A.colEuclidean j ≠ 0) {x : n → ℝ} (hx : x ≠ 0) (hAx : A.mulVec x = 0) :
    1 ≤ A.mutualCoherence * (((Function.support x).ncard : ℝ) - 1) := by
  classical
  set S : Finset n := Finset.univ.filter fun j ↦ x j ≠ 0
  have hSne : S.Nonempty := by
    obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := by by_contra! h; exact hx (funext h)
    exact ⟨j, by simp [S, hj]⟩
  let w : n → ℝ := fun j ↦ |x j| * ‖A.colEuclidean j‖
  obtain ⟨i₀, hi₀S, hi₀max⟩ := S.exists_max_image w hSne
  have hni₀ : 0 < ‖A.colEuclidean i₀‖ := norm_pos_iff.mpr (hnz i₀)
  have hwi₀_pos : 0 < w i₀ := mul_pos (abs_pos.mpr (Finset.mem_filter.mp hi₀S).2) hni₀
  have hvec : ∑ j ∈ S, x j • A.colEuclidean j = 0 := by
    ext r; have hr := congr_fun hAx r
    rw [mulVec, dotProduct, ← Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ by
      simp [show x j = 0 by simpa [S] using hj]] at hr
    simpa [mul_comm] using hr
  have hinner0 : ∑ j ∈ S, x j * ⟪A.colEuclidean i₀, A.colEuclidean j⟫_ℝ = 0 := by
    simpa [inner_sum, inner_smul_right] using congr_arg (fun v ↦ ⟪A.colEuclidean i₀, v⟫_ℝ) hvec
  rw [← Finset.add_sum_erase _ _ hi₀S, real_inner_self_eq_norm_sq] at hinner0
  have hsum_le : ∑ j ∈ S.erase i₀, w j ≤ ((S.card : ℝ) - 1) * w i₀ :=
    (Finset.sum_le_sum fun j hj ↦ hi₀max j (Finset.mem_of_mem_erase hj)).trans_eq <| by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hi₀S,
        Nat.cast_sub (Finset.one_le_card.mpr hSne), Nat.cast_one]
  have hbound : |x i₀| * ‖A.colEuclidean i₀‖ ^ 2 ≤
      A.mutualCoherence * ‖A.colEuclidean i₀‖ * ((S.card : ℝ) - 1) * w i₀ := calc
    |x i₀| * ‖A.colEuclidean i₀‖ ^ 2
      = |∑ j ∈ S.erase i₀, x j * ⟪A.colEuclidean i₀, A.colEuclidean j⟫_ℝ| := by
        rw [← abs_of_nonneg (sq_nonneg ‖A.colEuclidean i₀‖), ← abs_mul,
          eq_neg_of_add_eq_zero_left hinner0, abs_neg]
    _ ≤ ∑ j ∈ S.erase i₀, |x j| * |⟪A.colEuclidean i₀, A.colEuclidean j⟫_ℝ| := by
        simpa only [abs_mul] using Finset.abs_sum_le_sum_abs
          (fun j ↦ x j * ⟪A.colEuclidean i₀, A.colEuclidean j⟫_ℝ) (S.erase i₀)
    _ ≤ ∑ j ∈ S.erase i₀, |x j| * (A.mutualCoherence * ‖A.colEuclidean i₀‖ * ‖A.colEuclidean j‖) :=
        Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
          (abs_inner_colEuclidean_le_mutualCoherence A (Finset.ne_of_mem_erase hj).symm)
          (abs_nonneg _)
    _ = A.mutualCoherence * ‖A.colEuclidean i₀‖ * ∑ j ∈ S.erase i₀, w j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by simp only [w]; ring
    _ ≤ A.mutualCoherence * ‖A.colEuclidean i₀‖ * ((S.card : ℝ) - 1) * w i₀ := by
        nlinarith [mul_nonneg (mutualCoherence_nonneg A) hni₀.le]
  exact le_of_mul_le_mul_right
    (by rw [ncard_support_eq_card_filter]; simp only [w] at hbound ⊢; linarith)
    (mul_pos hni₀ hwi₀_pos)

private lemma mutualCoherence_pos_of_spark_ne_top [Fintype n] {A : Matrix m n ℝ}
    (hnz : ∀ j : n, A.colEuclidean j ≠ 0) (htop : A.spark ≠ ⊤) : 0 < A.mutualCoherence := by
  have hnot_inj : ¬ Function.Injective A.mulVecLin := mt (spark_eq_top_iff A).mpr htop
  rw [injective_iff_map_eq_zero] at hnot_inj; push Not at hnot_inj
  obtain ⟨x, hAx, hx⟩ := hnot_inj
  have h1 := one_le_mutualCoherence_mul_ncard_support_sub_one hnz hx hAx
  by_contra hle; rw [le_antisymm (not_lt.mp hle) (mutualCoherence_nonneg A), zero_mul] at h1
  linarith

private lemma ennreal_one_add_inv_eq {r : ℝ} (hr : 0 < r) :
    1 + (ENNReal.ofReal r)⁻¹ = ENNReal.ofReal (1 + 1 / r) := by
  rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one, one_div,
    ENNReal.ofReal_inv_of_pos hr]

/-- Donoho–Elad support lower bound for any nonzero kernel vector. -/
theorem one_add_inv_mutualCoherence_le_ncard_support [Fintype n] {A : Matrix m n ℝ}
    (hnz : ∀ j : n, A.colEuclidean j ≠ 0) (hcoh : 0 < A.mutualCoherence)
    {x : n → ℝ} (hx : x ≠ 0) (hAx : A.mulVec x = 0) :
    1 + 1 / A.mutualCoherence ≤ ((Function.support x).ncard : ℝ) := by
  linarith [(div_le_iff₀' hcoh).mpr (one_le_mutualCoherence_mul_ncard_support_sub_one hnz hx hAx)]

/-- Underdetermined real matrices with nonzero columns have strictly positive mutual coherence. -/
theorem mutualCoherence_pos_of_card_lt [Fintype n] {A : Matrix m n ℝ}
    (hmn : Fintype.card m < Fintype.card n) (hnz : ∀ j : n, A.colEuclidean j ≠ 0) :
    0 < A.mutualCoherence :=
  mutualCoherence_pos_of_spark_ne_top hnz (spark_ne_top_of_card_lt A hmn)

/-- Extended-nonnegative-real Donoho–Elad / Geršgorin spark lower bound. -/
theorem one_add_inv_mutualCoherence_le_spark_ennreal [Fintype n] {A : Matrix m n ℝ}
    (hnz : ∀ j : n, A.colEuclidean j ≠ 0) :
    1 + (ENNReal.ofReal A.mutualCoherence)⁻¹ ≤ (A.spark : ℝ≥0∞) := by
  cases hspark : A.spark with
  | top => simp
  | coe k =>
    have hcoh_pos := mutualCoherence_pos_of_spark_ne_top hnz (by simp [hspark])
    rw [ennreal_one_add_inv_eq hcoh_pos, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
    refine ENNReal.ofReal_le_ofReal (by_contra fun hgt ↦ ?_)
    have hge : ((k + 1 : ℕ) : ℕ∞) ≤ A.spark := le_spark_iff.mpr fun x hx hAx ↦ by
      have hlt_nat : k < (Function.support x).ncard := by
        exact_mod_cast (lt_of_not_ge hgt).trans_le
          (one_add_inv_mutualCoherence_le_ncard_support hnz hcoh_pos hx hAx)
      exact_mod_cast Nat.succ_le_of_lt hlt_nat
    rw [hspark] at hge; exact Nat.not_succ_le_self k (by exact_mod_cast hge)

/-- Strict extended-nonnegative-real Donoho–Elad spark lower bound when `0 < A.mutualCoherence`. -/
theorem inv_mutualCoherence_lt_spark_ennreal [Fintype n] {A : Matrix m n ℝ}
    (hnz : ∀ j : n, A.colEuclidean j ≠ 0) (hcoh : 0 < A.mutualCoherence) :
    (ENNReal.ofReal A.mutualCoherence)⁻¹ < (A.spark : ℝ≥0∞) :=
  (by rw [add_comm]; exact ENNReal.lt_add_right (by simp [hcoh]) one_ne_zero :
    (ENNReal.ofReal A.mutualCoherence)⁻¹ < 1 + (ENNReal.ofReal A.mutualCoherence)⁻¹).trans_le
    (one_add_inv_mutualCoherence_le_spark_ennreal hnz)

/-- Real-valued Donoho–Elad / Geršgorin spark lower bound when `A.spark ≠ ⊤`. -/
theorem one_add_inv_mutualCoherence_le_spark_toNat [Fintype n] {A : Matrix m n ℝ}
    (hnz : ∀ j : n, A.colEuclidean j ≠ 0) (hcoh : 0 < A.mutualCoherence) (htop : A.spark ≠ ⊤) :
    1 + 1 / A.mutualCoherence ≤ (A.spark.toNat : ℝ) := by
  have hle := one_add_inv_mutualCoherence_le_spark_ennreal hnz
  rwa [ennreal_one_add_inv_eq hcoh, ← ENat.natCast_toNat htop, ENat.toENNReal_coe,
    ← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg _)] at hle

/-- Strict real-valued Donoho–Elad spark lower bound when `A.spark ≠ ⊤`. -/
theorem inv_mutualCoherence_lt_spark_toNat [Fintype n] {A : Matrix m n ℝ}
    (hnz : ∀ j : n, A.colEuclidean j ≠ 0) (hcoh : 0 < A.mutualCoherence) (htop : A.spark ≠ ⊤) :
    1 / A.mutualCoherence < (A.spark.toNat : ℝ) := by
  linarith [one_add_inv_mutualCoherence_le_spark_toNat hnz hcoh htop]

/-- Sufficient mutual-coherence criterion for General Linear Position. -/
theorem inGeneralLinearPosition_of_card_lt_one_add_inv_mutualCoherence [Finite n] {A : Matrix m n ℝ}
    (hnz : ∀ j : n, A.colEuclidean j ≠ 0) (hcoh : 0 < A.mutualCoherence)
    (hcard : (Fintype.card m : ℝ) < 1 + 1 / A.mutualCoherence) : A.InGeneralLinearPosition := by
  let _ := Fintype.ofFinite n
  rw [inGeneralLinearPosition_iff_card_add_one_le_spark]
  by_cases htop : A.spark = ⊤
  · rw [htop]; exact le_top
  · have hlt_nat : Fintype.card m < A.spark.toNat := by
      exact_mod_cast hcard.trans_le (one_add_inv_mutualCoherence_le_spark_toNat hnz hcoh htop)
    rw [← ENat.natCast_toNat htop]; exact_mod_cast Nat.succ_le_of_lt hlt_nat

/-- Sharpness counterexample: dropping nonzero columns allows `A.spark.toNat ≤ 1 / μ(A)`. -/
theorem exists_fullRank_spark_le_inv_mutualCoherence :
    ∃ A : Matrix (Fin 2) (Fin 4) ℝ,
      A.rank = 2 ∧ 0 < A.mutualCoherence ∧ (A.spark.toNat : ℝ) ≤ 1 / A.mutualCoherence := by
  let A : Matrix (Fin 2) (Fin 4) ℝ :=
    Matrix.of fun | 0, 0 => 1 | 0, 1 => 1 | 0, 2 => 0 | 0, 3 => 0
                  | 1, 0 => 0 | 1, 1 => 0 | 1, 2 => 1 | 1, 3 => 0
  have hrank : A.rank = 2 := rank_eq_two_of_surjective fun y ↦ ⟨![y 0, 0, y 1, 0], funext fun i ↦ by
    fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_four]⟩
  have hspark : A.spark = 1 := (spark_eq_one_iff A).mpr ⟨3, by ext i; fin_cases i <;> rfl⟩
  have hcoh : A.mutualCoherence = 1 := le_antisymm A.mutualCoherence_le_one <|
    (show |⟪A.colEuclidean 0, A.colEuclidean 1⟫_ℝ| /
        (‖A.colEuclidean 0‖ * ‖A.colEuclidean 1‖) = 1 by
      simp [PiLp.norm_eq_of_L2, PiLp.inner_apply, Fin.sum_univ_two, A]).symm.trans_le
      (le_csSup (bddAbove_mutualCoherence_set _) (Set.mem_insert_of_mem 0 ⟨0, 1, by decide, rfl⟩))
  exact ⟨A, hrank, by linarith, by rw [hspark, hcoh]; norm_num⟩

/-- Sharpness counterexample: `I_2` has `μ = 0`, so `(ENNReal.ofReal μ)⁻¹ < A.spark` fails. -/
theorem exists_fullRank_nonzero_col_mutualCoherence_eq_zero :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      A.rank = 2 ∧ (∀ j, A.colEuclidean j ≠ 0) ∧ A.mutualCoherence = 0 ∧
      ¬ ((ENNReal.ofReal A.mutualCoherence)⁻¹ < (A.spark : ℝ≥0∞)) :=
  ⟨1, by simp, fun j hj ↦ by
      have := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v j) hj; simp at this,
    mutualCoherence_one, by simp [spark_one]⟩
end MutualCoherence

/-! ### Section 4: Donoho–Elad Identity–DFT Dictionary `[I_{q^2} F_{q^2}]` -/

/-- The normalized `N × N` DFT matrix over `ℂ`, with entry `(√N)⁻¹ * exp (-2πi · i · j / N)`. -/
noncomputable def dftMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun (i j : Fin N) ↦
    ((Real.sqrt N : ℂ)⁻¹) * Complex.exp (-2 * Real.pi * Complex.I * (i : ℂ) * (j : ℂ) / (N : ℂ))

theorem dftMatrix_def (N : ℕ) : dftMatrix N = Matrix.of fun (i j : Fin N) ↦
    ((Real.sqrt N : ℂ)⁻¹) * Complex.exp (-2 * Real.pi * Complex.I * (i : ℂ) * (j : ℂ) / (N : ℂ)) :=
  rfl

@[simp, grind =]
theorem dftMatrix_apply (N : ℕ) (i j : Fin N) : dftMatrix N i j =
    ((Real.sqrt N : ℂ)⁻¹) * Complex.exp (-2 * Real.pi * Complex.I * (i : ℂ) * (j : ℂ) / (N : ℂ)) :=
  rfl

private lemma sum_exp_fin_eq_ite {N : ℕ} [NeZero N] (k : ℤ) :
    ∑ r : Fin N, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (r : ℂ) / (N : ℂ)) =
      if (N : ℤ) ∣ k then (N : ℂ) else 0 := by
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  split_ifs with hk
  · obtain ⟨m, rfl⟩ := hk
    have h1 (r : Fin N) :
        Complex.exp (2 * Real.pi * Complex.I * ((N : ℂ) * (m : ℂ)) * (r : ℂ) / (N : ℂ)) = 1 := by
      rw [show 2 * Real.pi * Complex.I * ((N : ℂ) * (m : ℂ)) * (r : ℂ) / (N : ℂ) =
        ((m * (r : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp [hNne]]
      exact Complex.exp_int_mul_two_pi_mul_I _
    simp [h1]
  · set z : ℂ := Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ))
    have hz_pow (r : ℕ) :
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (r : ℂ) / (N : ℂ)) = z ^ r := by
      rw [← Complex.exp_natCast_mul]; congr 1; ring
    have hz_ne_one : z ≠ 1 := fun hz1 ↦ by
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hz1
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hkm : (k : ℂ) / (N : ℂ) = (m : ℂ) := mul_left_cancel₀ h2piI <| by linear_combination hm
      exact hk ⟨m, by exact_mod_cast (show (k : ℂ) = (N : ℂ) * (m : ℂ) by rw [← hkm]; field_simp)⟩
    have hzN : z ^ N = 1 := by
      rw [← hz_pow N, show 2 * Real.pi * Complex.I * (k : ℂ) * (N : ℂ) / (N : ℂ) =
        (k : ℂ) * (2 * Real.pi * Complex.I) by field_simp [hNne]]
      exact Complex.exp_int_mul_two_pi_mul_I k
    rw [show ∑ r : Fin N, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (r : ℂ) / (N : ℂ)) =
        ∑ r ∈ Finset.range N, z ^ r by
      rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun r _ ↦ hz_pow r.val,
      geom_sum_eq hz_ne_one, hzN, sub_self, zero_div]

/-- Unitarity of the normalized DFT matrix: `(dftMatrix N)ᴴ * dftMatrix N = 1` for `N ≠ 0`. -/
theorem dftMatrix_conjTranspose_mul_self (N : ℕ) [NeZero N] :
    (dftMatrix N)ᴴ * dftMatrix N = 1 := by
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hsqrt_sq : ((Real.sqrt N : ℂ)⁻¹) * ((Real.sqrt N : ℂ)⁻¹) = (N : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg N),
      Complex.ofReal_natCast]
  ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm (r : Fin N) :
      (dftMatrix N)ᴴ i r * dftMatrix N r j = (N : ℂ)⁻¹ * Complex.exp
        (2 * Real.pi * Complex.I * (((i : ℤ) - (j : ℤ) : ℤ) : ℂ) * (r : ℂ) / (N : ℂ)) := by
    simp only [Matrix.conjTranspose_apply, dftMatrix_apply, RCLike.star_def, map_mul, map_inv₀,
      Complex.conj_ofReal, ← Complex.exp_conj]
    rw [show starRingEnd ℂ (-2 * Real.pi * Complex.I * (r : ℂ) * (i : ℂ) / (N : ℂ)) =
        2 * Real.pi * Complex.I * (r : ℂ) * (i : ℂ) / (N : ℂ) by
      simp [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat],
      mul_mul_mul_comm, hsqrt_sq, ← Complex.exp_add]
    congr 2; push_cast; ring
  simp_rw [hterm, ← Finset.mul_sum, sum_exp_fin_eq_ite]
  have hdvd : (N : ℤ) ∣ ((i : ℤ) - (j : ℤ)) ↔ i = j :=
    ⟨fun ⟨m, hm⟩ ↦ Fin.ext <| by
      have hm0 : m = 0 := by nlinarith [Int.ofNat_lt.mpr i.isLt, Int.ofNat_lt.mpr j.isLt]
      rw [hm0, mul_zero] at hm; omega, fun h ↦ by subst h; simp⟩
  by_cases hij : i = j <;> simp [hdvd, hij, hNne]

/-- For `N ≠ 0`, `dftMatrix N` belongs to `Matrix.unitaryGroup (Fin N) ℂ`. -/
theorem dftMatrix_mem_unitaryGroup (N : ℕ) [NeZero N] :
    dftMatrix N ∈ Matrix.unitaryGroup (Fin N) ℂ :=
  (Matrix.mem_unitaryGroup_iff').mpr (dftMatrix_conjTranspose_mul_self N)

/-- The orthonormal DFT basis of `EuclideanSpace ℂ (Fin N)` with columns of `dftMatrix N`. -/
noncomputable def dftBasis (N : ℕ) [NeZero N] :
    OrthonormalBasis (Fin N) ℂ (EuclideanSpace ℂ (Fin N)) :=
  (EuclideanSpace.basisFun (Fin N) ℂ).map
    (Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨dftMatrix N, dftMatrix_mem_unitaryGroup N⟩)

@[simp]
theorem dftBasis_apply (N : ℕ) [NeZero N] (j : Fin N) :
    dftBasis N j = WithLp.toLp 2 ((dftMatrix N).col j) := by
  simp only [dftBasis, OrthonormalBasis.map_apply, EuclideanSpace.basisFun_apply]
  exact Matrix.UnitaryGroup.toLinearIsometryEquiv_single ⟨_, dftMatrix_mem_unitaryGroup N⟩ j

/-- The mutual coherence between the standard basis and `dftBasis N` is `1 / √N`. -/
theorem mutualCoherence_basisFun_dftBasis (N : ℕ) [NeZero N] :
    (EuclideanSpace.basisFun (Fin N) ℂ).mutualCoherence (dftBasis N) = 1 / Real.sqrt N := by
  have hinner (i j : Fin N) :
      ‖⟪EuclideanSpace.basisFun (Fin N) ℂ i, dftBasis N j⟫_ℂ‖ = 1 / Real.sqrt N := by
    rw [EuclideanSpace.basisFun_inner, dftBasis_apply]
    change ‖dftMatrix N i j‖ = 1 / Real.sqrt N
    rw [dftMatrix_apply, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg N),
      show -2 * Real.pi * Complex.I * (i : ℂ) * (j : ℂ) / (N : ℂ) =
        ((-2 * Real.pi * (i : ℝ) * (j : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, one_div]
  exact le_antisymm ((OrthonormalBasis.mutualCoherence_le_iff _ _).mpr fun i j ↦ (hinner i j).le) <|
    (hinner ⟨0, NeZero.pos N⟩ ⟨0, NeZero.pos N⟩).symm.trans_le
      ((EuclideanSpace.basisFun (Fin N) ℂ).norm_inner_le_mutualCoherence (dftBasis N) _ _)

/-- The Donoho–Elad identity–DFT dictionary `[I_{q^2} F_{q^2}]` of size `q^2 × 2q^2` over `ℂ`. -/
noncomputable def idDftConcat (q : ℕ) : Matrix (Fin (q ^ 2)) (Fin (q ^ 2) ⊕ Fin (q ^ 2)) ℂ :=
  Matrix.fromCols (1 : Matrix (Fin (q ^ 2)) (Fin (q ^ 2)) ℂ) (dftMatrix (q ^ 2))

theorem idDftConcat_def (q : ℕ) :
    idDftConcat q = Matrix.fromCols (1 : Matrix (Fin (q ^ 2)) _ ℂ) (dftMatrix (q ^ 2)) := rfl

@[simp, grind =]
theorem idDftConcat_apply_inl (q : ℕ) (i j : Fin (q ^ 2)) :
    idDftConcat q i (Sum.inl j) = (1 : Matrix (Fin (q ^ 2)) (Fin (q ^ 2)) ℂ) i j := rfl

@[simp, grind =]
theorem idDftConcat_apply_inr (q : ℕ) (i j : Fin (q ^ 2)) :
    idDftConcat q i (Sum.inr j) = dftMatrix (q ^ 2) i j := rfl

private lemma ncard_support_sum {α β R : Type*} [Finite α] [Finite β] [Zero R] (x : α ⊕ β → R) :
    (Function.support x).ncard =
      (Function.support (x ∘ Sum.inl)).ncard + (Function.support (x ∘ Sum.inr)).ncard := by
  have hdisj : Disjoint (Sum.inl '' Function.support (x ∘ Sum.inl))
      (Sum.inr '' Function.support (x ∘ Sum.inr)) := Set.disjoint_left.mpr fun _ h1 h2 ↦ by
    rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩; exact Sum.inl_ne_inr h.symm
  rw [show Function.support x =
      Sum.inl '' Function.support (x ∘ Sum.inl) ∪ Sum.inr '' Function.support (x ∘ Sum.inr) by
    ext (a | b) <;> simp, Set.ncard_union_eq hdisj,
    Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_image_of_injective _ Sum.inr_injective]

/-- Donoho–Elad spark formula: for every nonzero `q : ℕ`, `[I_{q^2} F_{q^2}]` has spark `2 * q`. -/
theorem spark_idDftConcat (q : ℕ) [NeZero q] : (idDftConcat q).spark = (2 * q : ℕ∞) := by
  have : NeZero (q ^ 2) := ⟨pow_ne_zero 2 (NeZero.ne q)⟩
  have hqne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  refine le_antisymm ?_ ?_
  · let c : Fin (q ^ 2) → ℂ := fun i ↦ if q ∣ i.val then 1 else 0
    let emb : Fin q → Fin (q ^ 2) := fun k ↦ ⟨q * k.val, by nlinarith [k.isLt, sq q]⟩
    have hemb_inj : Function.Injective emb := fun _ _ h ↦
      Fin.ext (mul_left_cancel₀ (NeZero.ne q) (congr_arg Fin.val h))
    have hdvd_emb (j : Fin (q ^ 2)) : q ∣ j.val ↔ j ∈ Set.range emb :=
      ⟨fun ⟨m, hm⟩ ↦ ⟨⟨m, by nlinarith [j.isLt, sq q]⟩, Fin.ext hm.symm⟩,
       fun ⟨k, hk⟩ ↦ ⟨k.val, congr_arg Fin.val hk.symm⟩⟩
    have hmul : (dftMatrix (q ^ 2)).mulVec c = c := funext fun r ↦ by
      rw [mulVec, dotProduct]
      have hsqrt : (Real.sqrt ((q ^ 2 : ℕ) : ℝ) : ℂ) = (q : ℂ) := by
        rw [Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg q), Complex.ofReal_natCast]
      have hfilt : ∑ j : Fin (q ^ 2), dftMatrix (q ^ 2) r j * c j =
          ∑ k : Fin q, (q : ℂ)⁻¹ * Complex.exp
            (2 * Real.pi * Complex.I * (((-(r.val : ℤ)) : ℤ) : ℂ) * (k : ℂ) / (q : ℂ)) := by
        rw [show ∑ j : Fin (q ^ 2), dftMatrix (q ^ 2) r j * c j =
            ∑ j ∈ Finset.univ.filter (fun j : Fin (q ^ 2) ↦ q ∣ j.val), dftMatrix (q ^ 2) r j by
          rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun j _ ↦ by
            by_cases hj : q ∣ j.val <;> simp [c, hj]]
        refine (Finset.sum_nbij emb (fun k _ ↦ by simp [emb]) (fun _ _ _ _ h ↦ hemb_inj h)
          (fun j hj ↦ by
            obtain ⟨k, hk⟩ := (hdvd_emb j).mp (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2
            exact ⟨k, Finset.mem_coe.mpr (Finset.mem_univ _), hk⟩)
          (fun k _ ↦ by
            rw [dftMatrix_apply, hsqrt, show ((emb k : Fin (q ^ 2)) : ℂ) = (q : ℂ) * (k : ℂ) by
              simp [emb]]
            congr 2; push_cast; field_simp [hqne])).symm
      rw [hfilt, ← Finset.mul_sum, sum_exp_fin_eq_ite]
      by_cases hr : q ∣ r.val <;> simp [c, hr, dvd_neg, Int.natCast_dvd_natCast, hqne]
    let x : Fin (q ^ 2) ⊕ Fin (q ^ 2) → ℂ := Sum.elim (-c) c
    have hx : x ≠ 0 := fun h0 ↦ by
      simpa [x, c] using congr_fun h0 (Sum.inr ⟨0, NeZero.pos (q ^ 2)⟩)
    have hAx : (idDftConcat q).mulVec x = 0 := funext fun r ↦ by
      have h1 := congr_fun (Matrix.one_mulVec (-c)) r; have h2 := congr_fun hmul r
      simp only [idDftConcat_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        fromCols_apply_inl, fromCols_apply_inr, x, Sum.elim_inl, Sum.elim_inr] at h1 h2 ⊢
      rw [h1, h2]; simp
    have hsupp_x : (Function.support x).ncard = 2 * q := by
      have hsupp_c : (Function.support c).ncard = q := by
        rw [show Function.support c = Set.range emb by ext j; simp [c, hdvd_emb],
          Set.ncard_range_of_injective hemb_inj]; simp
      rw [ncard_support_sum]; change (Function.support (-c)).ncard + (Function.support c).ncard = _
      rw [Function.support_neg, hsupp_c, two_mul]
    simpa [hsupp_x, Nat.cast_mul] using spark_le_of_mulVec_eq_zero hx hAx
  · rw [show (2 * q : ℕ∞) = ((2 * q : ℕ) : ℕ∞) by simp, le_spark_iff]
    intro x hx hAx
    let x₁ : Fin (q ^ 2) → ℂ := x ∘ Sum.inl; let x₂ : Fin (q ^ 2) → ℂ := x ∘ Sum.inr
    have hrel : x₁ = -((dftMatrix (q ^ 2)).mulVec x₂) := funext fun r ↦ by
      have hr := congr_fun hAx r; have h1 := congr_fun (Matrix.one_mulVec x₁) r
      simp only [idDftConcat_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        fromCols_apply_inl, fromCols_apply_inr] at hr h1
      exact eq_neg_of_add_eq_zero_left (h1 ▸ hr)
    let v : EuclideanSpace ℂ (Fin (q ^ 2)) := WithLp.toLp 2 x₁
    have hv : v ≠ 0 := fun hv0 ↦ by
      have hx1 : x₁ = 0 := funext fun r ↦ congr_fun (congr_arg WithLp.ofLp hv0) r
      have hx2 : x₂ = 0 := by
        have h := congr_arg ((dftMatrix (q ^ 2))ᴴ).mulVec
          (neg_eq_zero.mp (hx1.symm.trans hrel).symm)
        rwa [Matrix.mulVec_mulVec, dftMatrix_conjTranspose_mul_self, Matrix.one_mulVec,
          Matrix.mulVec_zero] at h
      exact hx (funext fun p ↦ p.casesOn (congr_fun hx1) (congr_fun hx2))
    have he_card : (EuclideanSpace.basisFun (Fin (q ^ 2)) ℂ).supportCard v =
        (Function.support x₁).ncard := by rw [OrthonormalBasis.supportCard_eq_ncard_support]; rfl
    have hf_card : (dftBasis (q ^ 2)).supportCard v = (Function.support x₂).ncard := by
      rw [OrthonormalBasis.supportCard_eq_ncard_support]; congr 1; ext j
      let U := Matrix.UnitaryGroup.toLinearIsometryEquiv
        ⟨dftMatrix (q ^ 2), dftMatrix_mem_unitaryGroup (q ^ 2)⟩
      have hv_eq : v = -(U (WithLp.toLp 2 x₂)) := by ext r; simpa [v, U] using congr_fun hrel r
      have hrepr : (dftBasis (q ^ 2)).repr v j = -x₂ j := by
        rw [(dftBasis (q ^ 2)).repr_apply_apply, hv_eq, inner_neg_right, dftBasis,
          OrthonormalBasis.map_apply, U.inner_map_map, EuclideanSpace.basisFun_inner]
      simp [hrepr]
    have hunc := OrthonormalBasis.two_div_mutualCoherence_le_supportCard_add_supportCard
      (EuclideanSpace.basisFun (Fin (q ^ 2)) ℂ) (dftBasis (q ^ 2)) hv
    rw [mutualCoherence_basisFun_dftBasis, Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg q),
      he_card, hf_card] at hunc
    have hreal : (2 * q : ℝ) ≤ ((Function.support x).ncard : ℝ) := by
      rw [ncard_support_sum, Nat.cast_add]; have : 2 / (1 / (q : ℝ)) = 2 * (q : ℝ) := by field_simp
      linarith
    exact_mod_cast (by exact_mod_cast hreal : 2 * q ≤ (Function.support x).ncard)

/-- For every `1 < q`, the identity–DFT dictionary `[I_{q^2} F_{q^2}]` fails GLP. -/
theorem not_inGeneralLinearPosition_idDftConcat_of_one_lt {q : ℕ} (hq : 1 < q) :
    ¬ (idDftConcat q).InGeneralLinearPosition := fun hglp ↦ by
  have : NeZero q := ⟨by omega⟩
  have hle := (inGeneralLinearPosition_iff_card_add_one_le_spark (idDftConcat q)).mp hglp
  rw [spark_idDftConcat q, Fintype.card_fin] at hle
  have : q ^ 2 + 1 ≤ 2 * q := by exact_mod_cast hle
  nlinarith

/-- Boundary sharpness at `q = 1`: `[I_1 F_1]` is in GLP (spark `2 = 1 + 1`). -/
theorem inGeneralLinearPosition_idDftConcat_one : (idDftConcat 1).InGeneralLinearPosition := by
  rw [inGeneralLinearPosition_iff_card_add_one_le_spark, spark_idDftConcat 1]; norm_num

/-- Exact spark `22` of the `121 × 242` identity–DFT dictionary `[I_{121} F_{121}]`. -/
theorem spark_idDftConcat_eleven : (idDftConcat 11).spark = (22 : ℕ∞) := by
  rw [spark_idDftConcat 11]; norm_num

/-- Failure of General Linear Position for the `121 × 242` identity–DFT dictionary. -/
theorem not_inGeneralLinearPosition_idDftConcat_eleven :
    ¬ (idDftConcat 11).InGeneralLinearPosition :=
  not_inGeneralLinearPosition_idDftConcat_of_one_lt (by decide)

/-! ### Section 5: Almost-Sure GLP for Continuous and Gaussian Random Matrices -/

section RandomGLP
open MeasureTheory ProbabilityTheory
variable {m n : Type*} [Fintype m]

/-- Real matrices in General Linear Position form an open subset of `Matrix m n ℝ`. -/
theorem isOpen_setOf_inGeneralLinearPosition [Finite n] :
    IsOpen {A : Matrix m n ℝ | A.InGeneralLinearPosition} := by
  classical
  let _ := Fintype.ofFinite n
  by_cases hmn : Fintype.card m ≤ Fintype.card n
  · rw [show {A : Matrix m n ℝ | A.InGeneralLinearPosition} =
        ⋂ f : m ↪ n, {A : Matrix m n ℝ | (A.submatrix id f).det ≠ 0} by
      ext A; simp [inGeneralLinearPosition_iff_forall_submatrix_det_ne_zero hmn]]
    exact isOpen_iInter_of_finite fun f ↦ isOpen_ne_fun
      (Continuous.matrix_det (continuous_pi fun i ↦ continuous_pi fun j ↦
        (continuous_apply (f j)).comp (continuous_apply i))) continuous_const
  · by_cases hn : IsEmpty n
    · rw [Set.eq_univ_of_forall (s := {A : Matrix m n ℝ | A.InGeneralLinearPosition}) fun _ s _ ↦
        have : IsEmpty s := ⟨fun j ↦ hn.false j.val⟩; linearIndependent_empty_type]
      exact isOpen_univ
    · have hpos : 0 < Fintype.card n := Fintype.card_pos_iff.mpr (not_isEmpty_iff.mp hn)
      rw [show {A : Matrix m n ℝ | A.InGeneralLinearPosition} =
          {A : Matrix m n ℝ | A.rank ≤ Fintype.card n - 1}ᶜ by
        ext A; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
        refine ⟨fun hglp hle ↦ ?_, fun hgt s _ ↦ ?_⟩
        · have hr := rank_eq_min_of_inGeneralLinearPosition hglp
          rw [min_eq_right (not_le.mp hmn).le] at hr; omega
        · have hr : A.rank = Fintype.card n := by have := A.rank_le_card_width; omega
          rw [← finrank_span_range_col] at hr
          exact (linearIndependent_iff_card_eq_finrank_span.mpr
            (by rw [Set.finrank]; exact hr.symm)).comp Subtype.val Subtype.val_injective]
      exact (Matrix.isClosed_setOfPred_rank_le (m := m) (n := n) (K := ℝ) _).isOpen_compl

/-- Real matrices in General Linear Position form a measurable subset of `Matrix m n ℝ`. -/
theorem measurableSet_setOf_inGeneralLinearPosition [Finite n] :
    MeasurableSet {A : Matrix m n ℝ | A.InGeneralLinearPosition} :=
  isOpen_setOf_inGeneralLinearPosition.measurableSet

/-- The set of real matrices failing General Linear Position has Lebesgue measure zero. -/
theorem measure_not_inGeneralLinearPosition_eq_zero [Fintype n] :
    (volume : Measure (Matrix m n ℝ)) {A : Matrix m n ℝ | ¬ A.InGeneralLinearPosition} = 0 := by
  classical
  rw [← ae_iff]
  have hflat : ∀ᵐ A : m → n → ℝ ∂volume, (Matrix.of A).InGeneralLinearPosition := by
    by_cases hmn : Fintype.card m ≤ Fintype.card n
    · filter_upwards [ae_all_iff.mpr fun f : m ↪ n ↦
        Measure.ae_det_submatrix_ne_zero (volume : Measure (m → n → ℝ))
          Measure.AbsolutelyContinuous.rfl (Function.Embedding.refl m) f] with A hA
      exact (inGeneralLinearPosition_iff_forall_submatrix_det_ne_zero hmn).mpr hA
    · obtain ⟨r⟩ : Nonempty (n ↪ m) := Function.Embedding.nonempty_of_card_le (not_le.mp hmn).le
      filter_upwards [Measure.ae_det_submatrix_ne_zero (volume : Measure (m → n → ℝ))
        Measure.AbsolutelyContinuous.rfl r (Function.Embedding.refl n)] with A hdet
      have hli_sub := linearIndependent_cols_of_det_ne_zero hdet
      have hli : LinearIndependent ℝ (Matrix.of A).col :=
        Fintype.linearIndependent_iff.mpr fun g hg ↦
          Fintype.linearIndependent_iff.mp hli_sub g
            (funext fun i ↦ by simpa using congr_fun hg (r i))
      exact fun s _ ↦ hli.comp Subtype.val Subtype.val_injective
  filter_upwards [((Matrix.volume_preserving_ofMeasurableEquiv m n ℝ).symm
    (Matrix.ofMeasurableEquiv m n ℝ)).quasiMeasurePreserving.ae hflat] with A hA
  simpa only [Matrix.ofMeasurableEquiv_symm_apply, Equiv.apply_symm_apply] using hA

/-- Any measure on `Matrix m n ℝ` with `μ ≪ volume` is supported almost surely on GLP matrices. -/
theorem ae_inGeneralLinearPosition_of_absolutelyContinuous_measure [Fintype n]
    {μ : Measure (Matrix m n ℝ)} (hμ : μ ≪ volume) : ∀ᵐ A ∂μ, A.InGeneralLinearPosition :=
  hμ.ae_le (ae_iff.mpr measure_not_inGeneralLinearPosition_eq_zero)

/-- Any random matrix `X : Ω → Matrix m n ℝ` with law `P.map X ≪ volume` is a.s. in GLP. -/
theorem ae_inGeneralLinearPosition_of_map_absolutelyContinuous {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [Fintype n] {X : Ω → Matrix m n ℝ} (hX : AEMeasurable X P)
    (hac : P.map X ≪ volume) : ∀ᵐ ω ∂P, (X ω).InGeneralLinearPosition :=
  ae_of_ae_map hX (ae_inGeneralLinearPosition_of_absolutelyContinuous_measure hac)

/-- Independent real entries with Lebesgue-absolutely-continuous laws give a.s. GLP matrices. -/
theorem ae_inGeneralLinearPosition_of_absolutelyContinuous {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Finite n] {X : Ω → Matrix m n ℝ}
    (hmeas : ∀ i j, Measurable fun ω ↦ X ω i j)
    (hindep : iIndepFun (fun p : m × n ↦ fun ω ↦ X ω p.1 p.2) P)
    (hac : ∀ i j, P.map (fun ω ↦ X ω i j) ≪ volume) : ∀ᵐ ω ∂P, (X ω).InGeneralLinearPosition := by
  let _ := Fintype.ofFinite n
  let eProd : (m × n → ℝ) ≃ᵐ Matrix m n ℝ :=
    ((MeasurableEquiv.piCongrLeft (fun _ : (Σ _ : m, n) ↦ ℝ) (Equiv.sigmaEquivProd m n).symm).trans
      (MeasurableEquiv.piCurry (fun (_ : m) (_ : n) ↦ ℝ))).trans (Matrix.ofMeasurableEquiv m n ℝ)
  have hcomp : (eProd : (m × n → ℝ) → Matrix m n ℝ) ∘ (fun ω (p : m × n) ↦ X ω p.1 p.2) = X := by
    funext ω; ext i j; rfl
  have hmp_vol : MeasurePreserving eProd (Measure.pi fun _ : m × n ↦ (volume : Measure ℝ))
      (volume : Measure (Matrix m n ℝ)) :=
    ((by simpa only [volume_pi] using Matrix.volume_preserving_ofMeasurableEquiv m n ℝ :
        MeasurePreserving (Matrix.ofMeasurableEquiv m n ℝ) _ _).comp
      (TauCeti.measurePreserving_piCurry fun (_ : m) (_ : n) ↦ (volume : Measure ℝ))).comp
      (MeasureTheory.measurePreserving_piCongrLeft (fun _ ↦ (volume : Measure ℝ))
        (Equiv.sigmaEquivProd m n).symm)
  refine ae_inGeneralLinearPosition_of_map_absolutelyContinuous
    (Matrix.measurable_iff.mpr hmeas).aemeasurable ?_
  rw [← hcomp,
    ← Measure.map_map eProd.measurable (measurable_pi_iff.mpr fun p : m × n ↦ hmeas p.1 p.2),
    (iIndepFun_iff_map_fun_eq_pi_map fun p : m × n ↦ (hmeas p.1 p.2).aemeasurable).mp hindep,
    ← hmp_vol.map_eq]
  exact (Measure.AbsolutelyContinuous.pi fun p ↦ hac p.1 p.2).map eProd.measurable

/-- Independent nondegenerate real Gaussian entries yield almost surely GLP matrices. -/
theorem ae_inGeneralLinearPosition_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Finite n] {X : Ω → Matrix m n ℝ}
    {μ : m → n → ℝ} {v : m → n → NNReal}
    (hmeas : ∀ i j, Measurable fun ω ↦ X ω i j)
    (hindep : iIndepFun (fun p : m × n ↦ fun ω ↦ X ω p.1 p.2) P)
    (hlaw : ∀ i j, HasLaw (fun ω ↦ X ω i j) (gaussianReal (μ i j) (v i j)) P)
    (hvar : ∀ i j, v i j ≠ 0) : ∀ᵐ ω ∂P, (X ω).InGeneralLinearPosition :=
  ae_inGeneralLinearPosition_of_absolutelyContinuous hmeas hindep fun i j ↦
    (hlaw i j).map_eq ▸ gaussianReal_absolutelyContinuous (μ i j) (hvar i j)

end RandomGLP

end Matrix
