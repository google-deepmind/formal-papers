module

public import PaperLib.Combinatorics.Additive.BinarySumComplexity
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard

/-!
# Spectrum of Binary-Sum Complexity

This module develops the extremal spectrum, generic behavior, determinant bounds, geometric
progression phenomena, and logarithmic almost-Sidon constructions for binary-sum complexity:

1. **Strictly increasing cone and generic maximal complexity (`Real`)**: the open cone
   `Real.strictMonoCone M` of strictly increasing vectors `Fin M → ℝ` has positive Lebesgue
   measure for every `M`, and for `2 ≤ M` almost every vector in `Real.strictMonoCone M`
   attains the maximal binary-sum complexity `M - 1`, with sharpness at `M = 1`.
2. **Hadamard `{0, 1}` determinant bound (`Matrix` / `Real`)**: the sharp bound
   `Real.zeroOneDetBound t = t ^ (t / 2) / 2 ^ (t - 1)` for `{0, 1}`-matrices of size `t × t`
   having an all-ones column, the corollary `Real.zeroOneDetBound (t + 1)` for arbitrary
   `{0, 1}`-matrices, the `t = 2` equality witness, and the `t = 3` sharpness witness showing
   that the all-ones column hypothesis cannot be dropped.
3. **Geometric progressions (`Finset.geomProgFinset`)**: maximal complexity `M - 1` whenever
   `2 ≤ M`, `a ≠ 0`, and `Real.zeroOneDetBound (M - 1) + 1 ≤ r`; finiteness of exceptional
   ratios for `3 ≤ M` (with infinite failure at `M = 1`); sub-maximal complexity `< M - 1` for
   all `5 ≤ M` at the golden ratio `Real.goldenRatio`; and `M = 4` sharpness (`= 3` for all
   `a ≠ 0` and `r ∉ {0, 1, -1}`).
4. **Logarithmic almost-Sidon constructions (`Finset`)**: for `3 ≤ m`, existence of an
   additive almost-Sidon set `A : Finset ℝ` of cardinality `2 ^ m - 1` with
   `A.binarySumComplexity ≤ 2 * m = 2 * Nat.clog 2 #A` via `(x, x ^ 3)` over `GaloisField 2 m`
   and hyperplane avoidance, achieving `A.binarySumComplexity < #A - 1` for `4 ≤ m` and
   boundary sharpness at `m = 2`.

## Main declarations

* `Real.strictMonoCone`, `Real.strictMonoCone_def`, `Real.mem_strictMonoCone_iff`,
  `Real.isOpen_strictMonoCone`, `Real.nonempty_strictMonoCone`, `Real.volume_strictMonoCone_pos`,
  `Real.measure_strictMonoCone_binarySumComplexity_lt_eq_zero`,
  `Real.ae_strictMonoCone_binarySumComplexity_eq`,
  `Real.forall_strictMonoCone_one_binarySumComplexity_eq`: strictly increasing cone and generic
  maximal complexity.
* `Real.zeroOneDetBound`, `Real.zeroOneDetBound_def`, `Real.zeroOneDetBound_pos`,
  `Real.zeroOneDetBound_one`, `Real.zeroOneDetBound_mono`,
  `Matrix.abs_det_le_zeroOneDetBound_of_allOnesCol`, `Matrix.abs_det_le_zeroOneDetBound_succ`:
  Hadamard determinant bounds for `{0, 1}`-matrices.
* `Finset.geomProgFinset`, `Finset.geomProgFinset_def`, `Finset.mem_geomProgFinset`,
  `Finset.card_geomProgFinset`, `Finset.binarySumComplexity_geomProg_eq_of_ge`,
  `Finset.exists_large_ratio_binarySumComplexity_geomProg`,
  `Finset.finite_geomProg_binarySumComplexity_ne`,
  `Finset.finite_geomProg_binarySumComplexity_ne_one_infinite`,
  `Finset.binarySumComplexity_geomProg_goldenRatio_lt`,
  `Finset.exists_geomProg_binarySumComplexity_lt`,
  `Finset.binarySumComplexity_geomProg_four_eq_three`: geometric progression complexity spectrum.
* `Finset.exists_isAlmostAddSidon_binarySumComplexity_le`,
  `Finset.exists_isAlmostAddSidon_binarySumComplexity_le_clog`,
  `Finset.exists_isAlmostAddSidon_binarySumComplexity_lt_card_sub_one`: logarithmic-complexity
  almost-Sidon sets.

## References

* Vinayak Ramkumar, Netanel Raviv, Itzhak Tamo, *Access-Redundancy Tradeoffs in Quantized Linear
  Computations*, arXiv:2305.06101 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset
open scoped Matrix Pointwise

/-! ### 1. Strictly increasing cone and generic maximal complexity -/

namespace Real

/-- The cone of strictly increasing real `M`-vectors `v : Fin M → ℝ`. -/
def strictMonoCone (M : ℕ) : Set (Fin M → ℝ) :=
  {v | StrictMono v}

/-- Definitional equality unfolding `Real.strictMonoCone`. -/
theorem strictMonoCone_def (M : ℕ) : strictMonoCone M = {v | StrictMono v} :=
  rfl

/-- Membership characterization for `Real.strictMonoCone`. -/
@[simp, grind =]
theorem mem_strictMonoCone_iff {M : ℕ} {v : Fin M → ℝ} :
    v ∈ strictMonoCone M ↔ StrictMono v :=
  Iff.rfl

/-- `Real.strictMonoCone M` is an open subset of `Fin M → ℝ`. -/
theorem isOpen_strictMonoCone (M : ℕ) : IsOpen (strictMonoCone M) := by
  have h_eq : strictMonoCone M =
      ⋂ p ∈ (Finset.univ.filter fun p : Fin M × Fin M ↦ p.1 < p.2),
        {v : Fin M → ℝ | v p.1 < v p.2} := by
    ext v
    simp only [mem_strictMonoCone_iff, Set.mem_iInter, Finset.mem_filter, Finset.mem_univ,
      true_and, Set.mem_ofPred_eq]
    exact ⟨fun hv p hp ↦ hv hp, fun h i j hij ↦ h (i, j) hij⟩
  rw [h_eq]
  refine isOpen_biInter_finset fun p _ ↦ ?_
  have hpre : {v : Fin M → ℝ | v p.1 < v p.2} =
      (fun v : Fin M → ℝ ↦ v p.1 - v p.2) ⁻¹' Set.Iio 0 := by
    ext v; simp
  rw [hpre]
  exact isOpen_Iio.preimage ((continuous_apply p.1).sub (continuous_apply p.2))

/-- `Real.strictMonoCone M` is nonempty for every `M : ℕ`. -/
theorem nonempty_strictMonoCone (M : ℕ) : (strictMonoCone M).Nonempty :=
  ⟨fun i : Fin M ↦ (i.val : ℝ), fun _ _ hij ↦ Nat.cast_lt.mpr hij⟩

/-- `Real.strictMonoCone M` has strictly positive Lebesgue measure for every `M : ℕ`. -/
theorem volume_strictMonoCone_pos (M : ℕ) :
    0 < MeasureTheory.volume (strictMonoCone M) :=
  (isOpen_strictMonoCone M).measure_pos MeasureTheory.volume (nonempty_strictMonoCone M)

private noncomputable def boolMatrix {m n : ℕ} (b : Fin m → Fin n → Bool) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if b i j then 1 else 0

private lemma range_mulVecLin_ne_top {m n : ℕ} (hmn : n < m) (B : Matrix (Fin m) (Fin n) ℝ) :
    LinearMap.range B.mulVecLin ≠ ⊤ := by
  intro htop
  have hle : Module.finrank ℝ (LinearMap.range B.mulVecLin) ≤
      Module.finrank ℝ (Fin n → ℝ) :=
    LinearMap.finrank_range_le B.mulVecLin
  have heq : Module.finrank ℝ (LinearMap.range B.mulVecLin) =
      Module.finrank ℝ (Fin m → ℝ) := by
    rw [htop]
    exact finrank_top ℝ (Fin m → ℝ)
  rw [Module.finrank_fin_fun ℝ] at hle
  rw [Module.finrank_fin_fun ℝ] at heq
  omega

private lemma mem_range_boolMatrix_of_lt {M : ℕ} (hM : 3 ≤ M) {v : Fin M → ℝ}
    (hv : StrictMono v) (hlt : (Finset.univ.image v).binarySumComplexity < M - 1) :
    ∃ b : Fin M → Fin ((M - 2) + 1) → Bool,
      v ∈ LinearMap.range (boolMatrix b).mulVecLin := by
  have hcard : #(Finset.univ.image v) = M := by
    rw [Finset.card_image_of_injective _ hv.injective, Finset.card_univ, Fintype.card_fin]
  let e : Fin M ≃ (Finset.univ.image v : Finset ℝ) := Equiv.ofBijective
    (fun i : Fin M ↦ ⟨v i, mem_image_of_mem v (mem_univ i)⟩)
    ⟨fun i j h ↦ hv.injective (congrArg Subtype.val h), fun ⟨y, hy⟩ ↦ by
      rw [mem_image] at hy; rcases hy with ⟨i, _, rfl⟩; exact ⟨i, rfl⟩⟩
  have hrep : (Finset.univ.image v).HasBinaryMatrixRepAlong e (M - 2) := by
    rw [← Finset.hasBinaryMatrixRep_iff_hasBinaryMatrixRepAlong,
      ← Finset.hasBinarySumDecomp_iff_hasBinaryMatrixRep (by omega : 1 ≤ M - 2),
      ← Finset.binarySumComplexity_le_iff (by omega : 1 ≤ M - 2)]
    omega
  obtain ⟨B, hB01, _, c, hBc⟩ := (Finset.hasBinaryMatrixRepAlong_iff).mp hrep
  refine ⟨fun i j ↦ decide (B i j = 1), c, ?_⟩
  ext i
  have hrow : (boolMatrix (fun i j ↦ decide (B i j = 1)) *ᵥ c) i = (B *ᵥ c) i := by
    simp only [Matrix.mulVec_apply_eq_sum, boolMatrix, Matrix.of_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases hB01 i j with h0 | h1
    · simp [h0]
    · simp [h1]
  rw [Matrix.mulVecLin_apply, hrow, hBc]
  rfl

/-- For `2 ≤ M`, the set of strictly increasing vectors `v ∈ Real.strictMonoCone M` whose
coordinate set `(Finset.univ.image v)` has binary-sum complexity strictly less than `M - 1` has
Lebesgue measure zero. -/
theorem measure_strictMonoCone_binarySumComplexity_lt_eq_zero {M : ℕ} (hM : 2 ≤ M) :
    MeasureTheory.volume
      {v ∈ strictMonoCone M | (Finset.univ.image v).binarySumComplexity < M - 1} = 0 := by
  by_cases hM2 : M = 2
  · subst hM2
    have hempty : {v ∈ strictMonoCone 2 |
        (Finset.univ.image v).binarySumComplexity < 2 - 1} = ∅ := by
      ext v
      simp only [Set.mem_empty_iff_false, iff_false, Set.mem_ofPred_eq, not_and, not_lt]
      intro _
      exact Finset.one_le_binarySumComplexity _
    rw [hempty, MeasureTheory.measure_empty]
  · have hM3 : 3 ≤ M := by omega
    have hsub : {v ∈ strictMonoCone M |
        (Finset.univ.image v).binarySumComplexity < M - 1} ⊆
        ⋃ b : Fin M → Fin ((M - 2) + 1) → Bool,
          (LinearMap.range (boolMatrix b).mulVecLin : Set (Fin M → ℝ)) := by
      intro v ⟨hv, hlt⟩
      exact Set.mem_iUnion.mpr (mem_range_boolMatrix_of_lt hM3 hv hlt)
    refine MeasureTheory.measure_mono_null hsub (MeasureTheory.measure_iUnion_null fun b ↦ ?_)
    exact MeasureTheory.Measure.addHaar_submodule MeasureTheory.volume _
      (range_mulVecLin_ne_top (by omega : (M - 2) + 1 < M) (boolMatrix b))

/-- For `2 ≤ M`, almost every vector `v` in `Real.strictMonoCone M` with respect to Lebesgue
measure achieves the maximal binary-sum complexity `M - 1`. -/
theorem ae_strictMonoCone_binarySumComplexity_eq {M : ℕ} (hM : 2 ≤ M) :
    ∀ᵐ v ∂(MeasureTheory.volume.restrict (strictMonoCone M)),
      (Finset.univ.image v).binarySumComplexity = M - 1 := by
  have hae : ∀ᵐ v ∂(MeasureTheory.volume.restrict (strictMonoCone M)),
      ¬ (Finset.univ.image v).binarySumComplexity < M - 1 := by
    rw [MeasureTheory.ae_iff, MeasureTheory.Measure.restrict_apply₀'
      (isOpen_strictMonoCone M).measurableSet.nullMeasurableSet]
    have heq : {v : Fin M → ℝ | ¬ ¬ (Finset.univ.image v).binarySumComplexity < M - 1} ∩
        strictMonoCone M =
        {v ∈ strictMonoCone M | (Finset.univ.image v).binarySumComplexity < M - 1} := by
      ext v
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, not_not, and_comm]
    rw [heq]
    exact measure_strictMonoCone_binarySumComplexity_lt_eq_zero hM
  filter_upwards [MeasureTheory.ae_restrict_mem (isOpen_strictMonoCone M).measurableSet, hae]
    with v hv hnotlt
  have hcard : #(Finset.univ.image v) = M := by
    rw [Finset.card_image_of_injective _ hv.injective, Finset.card_univ, Fintype.card_fin]
  have hle : (Finset.univ.image v).binarySumComplexity ≤ M - 1 := by
    simpa [hcard] using
      Finset.binarySumComplexity_le_card_sub_one (by omega : 2 ≤ #(Finset.univ.image v))
  omega

/-- Sharpness at `M = 1`: every vector in `Real.strictMonoCone 1` has binary-sum complexity `1`
(not `1 - 1 = 0`), while `Real.strictMonoCone 1` has strictly positive Lebesgue measure. -/
theorem forall_strictMonoCone_one_binarySumComplexity_eq :
    ∀ v ∈ strictMonoCone 1, (Finset.univ.image v).binarySumComplexity = 1 := by
  intro v _
  have himg : Finset.univ.image v = {v 0} := by ext x; simp [Fin.eq_zero]
  rw [himg, Finset.binarySumComplexity_singleton]

/-- At `M = 1`, the set of vectors in `Real.strictMonoCone 1` with complexity different from
`1 - 1` has strictly positive Lebesgue measure. -/
theorem measure_strictMonoCone_one_binarySumComplexity_ne_zero_pos :
    0 < MeasureTheory.volume
      {v ∈ strictMonoCone 1 | (Finset.univ.image v).binarySumComplexity ≠ 1 - 1} := by
  have heq : {v ∈ strictMonoCone 1 |
      (Finset.univ.image v).binarySumComplexity ≠ 1 - 1} = strictMonoCone 1 := by
    ext v
    refine ⟨fun h ↦ h.1, fun hv ↦ ⟨hv, ?_⟩⟩
    rw [forall_strictMonoCone_one_binarySumComplexity_eq v hv]
    decide
  rw [heq]
  exact volume_strictMonoCone_pos 1

end Real

/-! ### 2. Hadamard determinant bound for `{0, 1}`-matrices -/

namespace Real

/-- The Hadamard determinant upper bound `t ^ (t / 2) / 2 ^ (t - 1)` for `{0, 1}`-matrices of
order `t` possessing an all-ones column. -/
noncomputable def zeroOneDetBound (t : ℕ) : ℝ :=
  (t : ℝ) ^ ((t : ℝ) / 2) / 2 ^ (t - 1)

/-- Definitional equality unfolding `Real.zeroOneDetBound`. -/
theorem zeroOneDetBound_def (t : ℕ) :
    zeroOneDetBound t = (t : ℝ) ^ ((t : ℝ) / 2) / 2 ^ (t - 1) :=
  rfl

/-- Value of `Real.zeroOneDetBound` at `t = 0`. -/
@[simp]
theorem zeroOneDetBound_zero : zeroOneDetBound 0 = 1 := by
  simp [zeroOneDetBound]

/-- Value of `Real.zeroOneDetBound` at `t = 1`. -/
@[simp]
theorem zeroOneDetBound_one : zeroOneDetBound 1 = 1 := by
  simp [zeroOneDetBound]

/-- Value of `Real.zeroOneDetBound` at `t = 2`. -/
@[simp]
theorem zeroOneDetBound_two : zeroOneDetBound 2 = 1 := by
  rw [zeroOneDetBound_def]
  norm_num

/-- `Real.zeroOneDetBound t` is strictly positive for all `t : ℕ`. -/
theorem zeroOneDetBound_pos (t : ℕ) : 0 < zeroOneDetBound t := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  · rw [zeroOneDetBound_def]; positivity

private lemma zeroOneDetBound_sq (t : ℕ) :
    (zeroOneDetBound t) ^ 2 = (t : ℝ) ^ t / 4 ^ (t - 1) := by
  rw [zeroOneDetBound_def, div_pow, ← Real.rpow_natCast ((t : ℝ) ^ ((t : ℝ) / 2)) 2,
    ← Real.rpow_mul (Nat.cast_nonneg t)]
  have h2 : ((t : ℝ) / 2) * (2 : ℕ) = (t : ℝ) := by push_cast; ring
  rw [h2, Real.rpow_natCast, ← pow_mul, mul_comm (t - 1) 2, pow_mul]
  norm_num

private lemma zeroOneDetBound_le_succ (t : ℕ) :
    zeroOneDetBound t ≤ zeroOneDetBound (t + 1) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  · have hle_sq : (zeroOneDetBound t) ^ 2 ≤ (zeroOneDetBound (t + 1)) ^ 2 := by
      rw [zeroOneDetBound_sq t, zeroOneDetBound_sq (t + 1)]
      have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
      have hbern : (2 : ℝ) ≤ (1 + 1 / (t : ℝ)) ^ t := by
        have h1 : (1 : ℝ) + (t : ℝ) * (1 / (t : ℝ)) ≤ (1 + 1 / (t : ℝ)) ^ t :=
          one_add_mul_le_pow (by linarith [show (0 : ℝ) ≤ 1 / (t : ℝ) by positivity]) t
        rw [mul_one_div_cancel ht_pos.ne'] at h1
        linarith
      have h4 : (4 : ℝ) ≤ ((t : ℝ) + 1) * (1 + 1 / (t : ℝ)) ^ t := by
        have ht2 : (2 : ℝ) ≤ (t : ℝ) + 1 := by exact_mod_cast (by omega : 2 ≤ t + 1)
        nlinarith
      have hpow_eq : ((t : ℝ) + 1) * (1 + 1 / (t : ℝ)) ^ t * (t : ℝ) ^ t =
          ((t + 1 : ℕ) : ℝ) ^ (t + 1) := by
        have hbase : (1 + 1 / (t : ℝ)) * (t : ℝ) = (t : ℝ) + 1 := by
          field_simp [ht_pos.ne']
        calc
          ((t : ℝ) + 1) * (1 + 1 / (t : ℝ)) ^ t * (t : ℝ) ^ t
              = ((t : ℝ) + 1) * ((1 + 1 / (t : ℝ)) * (t : ℝ)) ^ t := by rw [mul_assoc, ← mul_pow]
          _ = ((t : ℝ) + 1) * ((t : ℝ) + 1) ^ t := by rw [hbase]
          _ = ((t + 1 : ℕ) : ℝ) ^ (t + 1) := by push_cast; rw [pow_succ']
      have hnum : (4 : ℝ) * (t : ℝ) ^ t ≤ ((t + 1 : ℕ) : ℝ) ^ (t + 1) := by
        rw [← hpow_eq]; exact mul_le_mul_of_nonneg_right h4 (by positivity)
      have h4pow : (4 : ℝ) ^ (t + 1 - 1) = 4 * (4 : ℝ) ^ (t - 1) := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
        simp [pow_succ']
      rw [h4pow, div_le_div_iff₀ (by positivity) (by positivity)]
      calc
        (t : ℝ) ^ t * (4 * (4 : ℝ) ^ (t - 1)) = (4 * (t : ℝ) ^ t) * (4 : ℝ) ^ (t - 1) := by ring
        _ ≤ ((t + 1 : ℕ) : ℝ) ^ (t + 1) * (4 : ℝ) ^ (t - 1) :=
            mul_le_mul_of_nonneg_right hnum (by positivity)
    exact (abs_le_of_sq_le_sq' hle_sq (zeroOneDetBound_pos (t + 1)).le).2

/-- Monotonicity of `Real.zeroOneDetBound`. -/
theorem zeroOneDetBound_mono : Monotone zeroOneDetBound :=
  monotone_nat_of_le_succ zeroOneDetBound_le_succ

/-- `1 ≤ Real.zeroOneDetBound t` for every `t : ℕ`. -/
theorem one_le_zeroOneDetBound (t : ℕ) : 1 ≤ zeroOneDetBound t :=
  zeroOneDetBound_zero ▸ zeroOneDetBound_mono (Nat.zero_le t)

end Real

namespace Matrix

/-- **Hadamard `{0, 1}` determinant bound**: for `1 ≤ t`, every `t × t` real `{0, 1}`-matrix
with at least one all-ones column satisfies `|B.det| ≤ Real.zeroOneDetBound t`. -/
theorem abs_det_le_zeroOneDetBound_of_allOnesCol {t : ℕ} (ht : 1 ≤ t)
    (B : Matrix (Fin t) (Fin t) ℝ) (hB01 : ∀ i j, B i j = 0 ∨ B i j = 1)
    (hj₀ : ∃ j₀, ∀ i, B i j₀ = 1) :
    |B.det| ≤ Real.zeroOneDetBound t := by
  obtain ⟨j₀, hj₀⟩ := hj₀
  let B' : Matrix (Fin t) (Fin t) ℝ :=
    Matrix.of fun i j ↦ if j = j₀ then B i j else B i j - (1 / 2) * B i j₀
  let U : Matrix (Fin t) (Fin t) ℝ :=
    Matrix.of fun k j ↦ (if k = j then 1 else 0) + (if k = j₀ ∧ j ≠ j₀ then -(1 / 2) else 0)
  have hBU : B' = B * U := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [B', U, Matrix.of_apply, mul_add]
    rw [Finset.sum_add_distrib]
    have h1 : (∑ k : Fin t, B i k * if k = j then (1 : ℝ) else 0) = B i j := by simp
    have h2 : (∑ k : Fin t, B i k * if k = j₀ ∧ j ≠ j₀ then -(1 / 2 : ℝ) else 0) =
        if j = j₀ then 0 else -(1 / 2) * B i j₀ := by
      by_cases hjj : j = j₀
      · simp [hjj]
      · rw [Finset.sum_eq_single j₀ (fun k _ hk ↦ by simp [hk]) (by simp)]
        simp [hjj, mul_comm]
    rw [h1, h2]
    split_ifs <;> ring
  have hUdet : U.det = 1 := by
    let zeroFin : Fin t := ⟨0, ht⟩
    let σ : Equiv.Perm (Fin t) := Equiv.swap zeroFin j₀
    have hsub : (U.submatrix σ σ).IsUpperTriangular := by
      intro i j hij
      have hi0 : i ≠ zeroFin := fun h ↦ by
        subst h
        have : j.val < 0 := hij
        omega
      have hσi : σ i ≠ j₀ := fun h ↦
        hi0 (σ.injective (h.trans (Equiv.swap_apply_left zeroFin j₀).symm))
      have hσij : σ i ≠ σ j := σ.injective.ne hij.ne'
      simp [U, hσij, hσi]
    rw [← Matrix.det_submatrix_equiv_self σ U, Matrix.det_of_isUpperTriangular hsub]
    simp [U]
  have hBdet : B'.det = B.det := by rw [hBU, Matrix.det_mul, hUdet, mul_one]
  let b := EuclideanSpace.basisFun (Fin t) ℝ
  let v : Fin t → EuclideanSpace ℝ (Fin t) := fun j ↦ WithLp.toLp 2 (fun i ↦ B' i j)
  have hdet_eq : b.toBasis.det v = B'.det := by
    rw [Module.Basis.det_apply]
    congr 1
  have hhad := b.norm_det_le_prod_norm v
  rw [hdet_eq, hBdet, Real.norm_eq_abs] at hhad
  have hnorm_j0 : ‖v j₀‖ = √(t : ℝ) := by
    rw [PiLp.norm_eq_of_L2]
    have hsum : (∑ i : Fin t, ‖v j₀ i‖ ^ 2) = ∑ _i : Fin t, (1 : ℝ) :=
      Finset.sum_congr rfl fun i _ ↦ by simp [v, B', hj₀ i]
    rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hnorm_ne : ∀ j : Fin t, j ≠ j₀ → ‖v j‖ = √(t : ℝ) / 2 := by
    intro j hj
    rw [PiLp.norm_eq_of_L2]
    have hsum : (∑ i : Fin t, ‖v j i‖ ^ 2) = ∑ _i : Fin t, (1 / 4 : ℝ) :=
      Finset.sum_congr rfl fun i _ ↦ by
        simp only [v, B', Matrix.of_apply, hj, ↓reduceIte, hj₀ i, mul_one, Real.norm_eq_abs,
          sq_abs]
        rcases hB01 i j with h0 | h1
        · rw [h0]; norm_num
        · rw [h1]; norm_num
    rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one_div, Real.sqrt_div (Nat.cast_nonneg t),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hprod : (∏ j : Fin t, ‖v j‖) = Real.zeroOneDetBound t := by
    rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ ‖v j‖) (Finset.mem_univ j₀), hnorm_j0]
    have hprod_rest : (∏ j ∈ Finset.univ.erase j₀, ‖v j‖) = (√(t : ℝ) / 2) ^ (t - 1) := by
      have hcongr : (∏ j ∈ Finset.univ.erase j₀, ‖v j‖) =
          ∏ _j ∈ Finset.univ.erase j₀, (√(t : ℝ) / 2) :=
        Finset.prod_congr rfl fun j hj ↦ hnorm_ne j (Finset.ne_of_mem_erase hj)
      rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j₀),
        Finset.card_univ, Fintype.card_fin]
    rw [hprod_rest, div_pow, ← mul_div_assoc, ← pow_succ', Nat.sub_add_cancel ht,
      Real.sqrt_eq_rpow, ← Real.rpow_natCast ((t : ℝ) ^ (1 / 2 : ℝ)) t,
      ← Real.rpow_mul (Nat.cast_nonneg t), Real.zeroOneDetBound_def]
    congr 2; ring
  exact hhad.trans_eq hprod

/-- **Hadamard `{0, 1}` determinant bound (general case)**: every `t × t` real `{0, 1}`-matrix
satisfies `|B.det| ≤ Real.zeroOneDetBound (t + 1)`. -/
theorem abs_det_le_zeroOneDetBound_succ {t : ℕ} (B : Matrix (Fin t) (Fin t) ℝ)
    (hB01 : ∀ i j, B i j = 0 ∨ B i j = 1) :
    |B.det| ≤ Real.zeroOneDetBound (t + 1) := by
  let B' : Matrix (Fin (t + 1)) (Fin (t + 1)) ℝ :=
    Matrix.of fun i j ↦ Fin.cases (Fin.cases 1 (fun _ ↦ 0) j)
      (fun i' ↦ Fin.cases 1 (fun j' ↦ B i' j') j) i
  have hB'01 : ∀ i j, B' i j = 0 ∨ B' i j = 1 := fun i j ↦ by
    cases i using Fin.cases with
    | zero => cases j using Fin.cases with | zero => simp [B'] | succ => simp [B']
    | succ i' => cases j using Fin.cases with
      | zero => simp [B'] | succ j' => simpa [B'] using hB01 i' j'
  have hj0 : ∃ j₀ : Fin (t + 1), ∀ i, B' i j₀ = 1 := ⟨0, fun i ↦ by
    cases i using Fin.cases with | zero => simp [B'] | succ => simp [B']⟩
  have hdet : B'.det = B.det := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    have hzero : (∑ j : Fin t, (-1 : ℝ) ^ (j.succ : ℕ) * B' 0 j.succ *
        (B'.submatrix Fin.succ j.succ.succAbove).det) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp [B']
    have hsub : B'.submatrix Fin.succ (0 : Fin (t + 1)).succAbove = B := by ext i j; simp [B']
    rw [hzero, add_zero, Fin.val_zero, pow_zero, one_mul, hsub]
    simp [B']
  rw [← hdet]
  exact abs_det_le_zeroOneDetBound_of_allOnesCol (by omega) B' hB'01 hj0

/-- Sharpness witness at `t = 3`: the `3 × 3` `{0, 1}`-matrix `J - I` (which has no all-ones
column) has `|B.det| = 2 > Real.zeroOneDetBound 3`. -/
theorem abs_det_three_zero_one_gt_zeroOneDetBound :
    let B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
    (∀ i j, B i j = 0 ∨ B i j = 1) ∧ Real.zeroOneDetBound 3 < |B.det| := by
  intro B
  refine ⟨fun i j ↦ by dsimp [B]; split_ifs <;> simp, ?_⟩
  have hdet : B.det = 2 := by rw [Matrix.det_fin_three]; norm_num [B]
  rw [hdet, show |(2 : ℝ)| = 2 by norm_num, Real.zeroOneDetBound_def]
  have hsq : ((3 : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 < 8 ^ 2 := by
    rw [← Real.rpow_natCast ((3 : ℝ) ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hlt : (3 : ℝ) ^ ((3 : ℝ) / 2) < 8 := by
    nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) ((3 : ℝ) / 2)]
  norm_num at *
  linarith

/-- Equality witness at `t = 2`: the lower-triangular `{0, 1}`-matrix `[[1, 0], [1, 1]]` has an
all-ones column and attains `|B.det| = Real.zeroOneDetBound 2`. -/
theorem abs_det_two_allOnesCol_eq_zeroOneDetBound :
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if j = 0 ∨ i = j then 1 else 0
    (∀ i j, B i j = 0 ∨ B i j = 1) ∧ (∀ i, B i 0 = 1) ∧
      |B.det| = Real.zeroOneDetBound 2 := by
  intro B
  refine ⟨fun i j ↦ by dsimp [B]; split_ifs <;> simp, fun i ↦ by simp [B], ?_⟩
  have hdet : B.det = 1 := by rw [Matrix.det_fin_two]; norm_num [B]
  rw [hdet, abs_one, Real.zeroOneDetBound_two]

end Matrix

/-! ### 3. Geometric progressions: rigidity, generic complexity, and the golden ratio -/

namespace Finset

section GeomProgDefs

/-- The finite `M`-term real geometric progression `{a * r ^ i | 0 ≤ i < M}`. -/
noncomputable def geomProgFinset (a r : ℝ) (M : ℕ) : Finset ℝ :=
  (Finset.range M).image fun i : ℕ ↦ a * r ^ i

/-- Definitional equality unfolding `Finset.geomProgFinset`. -/
theorem geomProgFinset_def (a r : ℝ) (M : ℕ) :
    geomProgFinset a r M = (Finset.range M).image fun i : ℕ ↦ a * r ^ i :=
  rfl

/-- Membership characterization for `Finset.geomProgFinset`. -/
@[simp, grind =]
theorem mem_geomProgFinset {a r x : ℝ} {M : ℕ} :
    x ∈ geomProgFinset a r M ↔ ∃ i < M, a * r ^ i = x := by
  simp [geomProgFinset]

/-- Scaling invariance identity `geomProgFinset a r M = a • geomProgFinset 1 r M`. -/
theorem geomProgFinset_eq_smul (a r : ℝ) (M : ℕ) :
    geomProgFinset a r M = a • geomProgFinset 1 r M := by
  ext x
  simp only [mem_geomProgFinset, mem_smul_finset, smul_eq_mul, one_mul]
  refine ⟨fun ⟨i, hi, hix⟩ ↦ ⟨r ^ i, ⟨i, hi, rfl⟩, hix⟩, ?_⟩
  rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
  exact ⟨i, hi, rfl⟩

private lemma geomProg_pow_inj {r : ℝ} (hr0 : r ≠ 0) (hr1 : r ≠ 1) (hrn1 : r ≠ -1) :
    Function.Injective (fun i : ℕ ↦ r ^ i) := by
  have habs_ne : |r| ≠ 1 := fun h ↦ by
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp h with h1 | hn1
    · exact hr1 h1
    · exact hrn1 hn1
  have habs_pos : 0 < |r| := abs_pos.mpr hr0
  intro i j hij
  wlog hle : i ≤ j generalizing i j
  · exact (this hij.symm (le_of_not_ge hle)).symm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  have hrd : r ^ d = 1 := by
    apply mul_left_cancel₀ (pow_ne_zero i hr0)
    calc
      r ^ i * r ^ d = r ^ (i + d) := (pow_add r i d).symm
      _ = r ^ i := hij.symm
      _ = r ^ i * 1 := (mul_one _).symm
  have habs_pow : |r| ^ d = 1 := by rw [← abs_pow, hrd, abs_one]
  rcases lt_trichotomy |r| 1 with hlt | heq | hgt
  · by_contra hd0
    have hd : d ≠ 0 := fun h ↦ hd0 (by omega)
    linarith [pow_lt_one₀ habs_pos.le hlt hd]
  · exact (habs_ne heq).elim
  · by_contra hd0
    have hd : d ≠ 0 := fun h ↦ hd0 (by omega)
    linarith [one_lt_pow₀ hgt hd]

/-- Cardinality of an `M`-term real geometric progression `{a * r ^ i | 0 ≤ i < M}` when
`a ≠ 0` and `r ∉ {0, 1, -1}`. -/
theorem card_geomProgFinset {a r : ℝ} (ha : a ≠ 0) (hr0 : r ≠ 0) (hr1 : r ≠ 1) (hrn1 : r ≠ -1)
    (M : ℕ) : #(geomProgFinset a r M) = M := by
  rw [geomProgFinset_def, card_image_of_injOn, card_range]
  intro i _ j _ hij
  exact geomProg_pow_inj hr0 hr1 hrn1 (mul_left_cancel₀ ha hij)

end GeomProgDefs

section GeomProgLarge

private noncomputable def geomProgEquiv {r : ℝ} (hr0 : r ≠ 0) (hr1 : r ≠ 1) (hrn1 : r ≠ -1)
    (M : ℕ) : Fin M ≃ geomProgFinset 1 r M :=
  Equiv.ofBijective
    (fun i : Fin M ↦ ⟨r ^ i.val, mem_geomProgFinset.mpr ⟨i.val, i.isLt, one_mul _⟩⟩)
    ⟨fun i j h ↦ Fin.ext (geomProg_pow_inj hr0 hr1 hrn1 (congrArg Subtype.val h)),
      fun ⟨y, hy⟩ ↦ by
        rw [mem_geomProgFinset] at hy
        rcases hy with ⟨i, hi, rfl⟩
        exact ⟨⟨i, hi⟩, by simp⟩⟩

private lemma exists_allOnes_col_zero_rep {M θ : ℕ} {r : ℝ} (hr0 : r ≠ 0) (hr1 : r ≠ 1)
    (hrn1 : r ≠ -1) (hM : 1 ≤ M) (hθ : 1 ≤ θ) (hθM : θ + 1 = M)
    (hle : (geomProgFinset 1 r (M + 1)).binarySumComplexity ≤ θ) :
    ∃ (B : Matrix (Fin (M + 1)) (Fin M) ℝ) (c : Fin M → ℝ),
      (∀ i j, B i j = 0 ∨ B i j = 1) ∧
      (∀ i, B i ⟨0, hM⟩ = 1) ∧
      B *ᵥ c = fun i ↦ r ^ i.val := by
  let e := geomProgEquiv hr0 hr1 hrn1 (M + 1)
  have hrep : (geomProgFinset 1 r (M + 1)).HasBinaryMatrixRepAlong e θ := by
    rw [← hasBinaryMatrixRep_iff_hasBinaryMatrixRepAlong,
      ← hasBinarySumDecomp_iff_hasBinaryMatrixRep hθ, ← binarySumComplexity_le_iff hθ]
    exact hle
  obtain ⟨B₀, hB01, ⟨j₀, hj₀⟩, c₀, hBc₀⟩ := (hasBinaryMatrixRepAlong_iff).mp hrep
  let zeroFin : Fin (θ + 1) := ⟨0, Nat.succ_pos θ⟩
  let σ : Fin M ≃ Fin (θ + 1) := (finCongr hθM.symm).trans (Equiv.swap zeroFin j₀)
  refine ⟨Matrix.of fun i j ↦ B₀ i (σ j), fun j ↦ c₀ (σ j),
    fun i j ↦ hB01 i (σ j), fun i ↦ ?_, ?_⟩
  · have hσ0 : σ ⟨0, hM⟩ = j₀ := by
      change Equiv.swap zeroFin j₀ (finCongr hθM.symm ⟨0, hM⟩) = j₀
      rw [show finCongr hθM.symm ⟨0, hM⟩ = zeroFin from Fin.ext rfl, Equiv.swap_apply_left]
    change B₀ i (σ ⟨0, hM⟩) = 1
    rw [hσ0]
    exact hj₀ i
  · ext i
    have hmul : (Matrix.of (fun i j ↦ B₀ i (σ j)) *ᵥ fun j ↦ c₀ (σ j)) i = (B₀ *ᵥ c₀) i := by
      simp only [Matrix.mulVec_apply_eq_sum, Matrix.of_apply]
      exact Equiv.sum_comp σ fun k ↦ B₀ i k * c₀ k
    rw [hmul, hBc₀]
    rfl

private lemma det_last_minor_ne_zero {M : ℕ} (hM : 2 ≤ M) {r : ℝ} (hr1 : 1 < r)
    (hIH : (geomProgFinset 1 r M).binarySumComplexity = M - 1)
    (B : Matrix (Fin (M + 1)) (Fin M) ℝ) (c : Fin M → ℝ)
    (hB01 : ∀ i j, B i j = 0 ∨ B i j = 1) (hB0 : ∀ i, B i ⟨0, by omega⟩ = 1)
    (hBc : B *ᵥ c = fun i : Fin (M + 1) ↦ r ^ i.val) :
    (B.submatrix (Fin.last M).succAbove id).det ≠ 0 := by
  have hr0 : r ≠ 0 := by linarith
  have hr_ne1 : r ≠ 1 := by linarith
  have hrn1 : r ≠ -1 := by linarith
  let B_last : Matrix (Fin M) (Fin M) ℝ := B.submatrix (Fin.last M).succAbove id
  intro hdet0
  obtain ⟨α, hα_ne, hBα⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  have hα_nonzero_off : ∃ u : Fin M, u ≠ ⟨0, by omega⟩ ∧ α u ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have hα0 : α ⟨0, by omega⟩ = 0 := by
      have hrow0 : (B_last *ᵥ α) ⟨0, by omega⟩ = 0 := congrFun hBα ⟨0, by omega⟩
      rw [Matrix.mulVec_apply_eq_sum, Finset.sum_eq_single ⟨0, by omega⟩
        (fun k _ hk ↦ by simp [hnone k hk]) (by simp)] at hrow0
      have h00 : B_last ⟨0, by omega⟩ ⟨0, by omega⟩ = 1 := hB0 _
      rw [h00, one_mul] at hrow0
      exact hrow0
    apply hα_ne
    ext k
    by_cases hk0 : k = ⟨0, by omega⟩
    · subst hk0; exact hα0
    · exact hnone k hk0
  obtain ⟨u, hu0, hαu⟩ := hα_nonzero_off
  let c' : Fin M → ℝ := fun k ↦ c k - (c u / α u) * α k
  have hc'u : c' u = 0 := by dsimp [c']; rw [div_mul_cancel₀ _ hαu, sub_self]
  have hBc' : B_last *ᵥ c' = fun i : Fin M ↦ r ^ i.val := by
    ext i
    have hrow_c : (B_last *ᵥ c) i = r ^ i.val := by
      simpa [B_last, Matrix.mulVec_apply_eq_sum] using congrFun hBc i.castSucc
    have hrow_α : (B_last *ᵥ α) i = 0 := congrFun hBα i
    rw [Matrix.mulVec_apply_eq_sum]
    calc
      (∑ k : Fin M, B_last i k * (c k - (c u / α u) * α k))
          = (∑ k : Fin M, B_last i k * c k) -
              (c u / α u) * (∑ k : Fin M, B_last i k * α k) := by
            simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
            congr 1; refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = r ^ i.val - (c u / α u) * 0 := by
            rw [← Matrix.mulVec_apply_eq_sum, ← Matrix.mulVec_apply_eq_sum, hrow_c, hrow_α]
      _ = r ^ i.val := by ring
  obtain ⟨m, hm⟩ : ∃ m : ℕ, M = m + 1 := ⟨M - 1, by omega⟩
  subst hm
  have hm1 : 1 ≤ m := by omega
  have hsucc0 : u.succAbove ⟨0, hm1⟩ = 0 :=
    Fin.succAbove_of_castSucc_lt u ⟨0, hm1⟩ (Fin.pos_of_ne_zero hu0)
  let B' : Matrix (Fin (m + 1)) (Fin m) ℝ := B_last.submatrix id u.succAbove
  let d' : Fin m → ℝ := fun j ↦ c' (u.succAbove j)
  have hB'd' : B' *ᵥ d' = fun i : Fin (m + 1) ↦ r ^ i.val := by
    ext i
    have hi : (B' *ᵥ d') i = (B_last *ᵥ c') i := by
      simp only [Matrix.mulVec_apply_eq_sum, B', d', Matrix.submatrix_apply, id_eq]
      rw [Fin.sum_univ_succAbove (fun k ↦ B_last i k * c' k) u, hc'u, mul_zero, zero_add]
    rw [hi, hBc']
  by_cases hm_eq : m = 1
  · subst hm_eq
    have h00 : B' 0 0 = 1 := by
      change B_last 0 (u.succAbove ⟨0, hm1⟩) = 1
      rw [hsucc0]
      exact hB0 0
    have h10 : B' 1 0 = 1 := by
      change B_last 1 (u.succAbove ⟨0, hm1⟩) = 1
      rw [hsucc0]
      exact hB0 1
    have h0 : r ^ 0 = d' 0 := by
      have h := congrFun hB'd' 0
      simp only [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_one, h00, one_mul, Fin.val_zero] at h
      exact h.symm
    have h1 : r ^ 1 = d' 0 := by
      have h := congrFun hB'd' 1
      simp only [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_one, h10, one_mul, Fin.val_one] at h
      exact h.symm
    linarith [show r ^ 0 = 1 by simp, show r ^ 1 = r by simp]
  · have hm_succ : (m - 1) + 1 = m := by omega
    let eM := geomProgEquiv hr0 hr_ne1 hrn1 (m + 1)
    have hrepM : (geomProgFinset 1 r (m + 1)).HasBinaryMatrixRepAlong eM (m - 1) := by
      rw [hasBinaryMatrixRepAlong_iff]
      refine ⟨Matrix.of fun i j ↦ B' i (Fin.cast hm_succ j), fun i j ↦ hB01 _ _,
        ⟨0, fun i ↦ ?_⟩, fun j ↦ d' (Fin.cast hm_succ j), ?_⟩
      · change B_last i (u.succAbove ⟨0, hm1⟩) = 1
        rw [hsucc0]; exact hB0 _
      · ext i
        have hsum : (Matrix.of (fun i j ↦ B' i (Fin.cast hm_succ j)) *ᵥ
            fun j ↦ d' (Fin.cast hm_succ j)) i = (B' *ᵥ d') i := by
          simp only [Matrix.mulVec_apply_eq_sum, Matrix.of_apply]
          exact Equiv.sum_comp (finCongr hm_succ) fun j ↦ B' i j * d' j
        rw [hsum, hB'd']; rfl
    have hle : (geomProgFinset 1 r (m + 1)).binarySumComplexity ≤ m - 1 := by
      rw [binarySumComplexity_le_iff (by omega : 1 ≤ m - 1),
        hasBinarySumDecomp_iff_hasBinaryMatrixRep (by omega : 1 ≤ m - 1),
        hasBinaryMatrixRep_iff_hasBinaryMatrixRepAlong eM]
      exact hrepM
    omega

private lemma abs_det_ge_one_of_zeroOne_ne_zero {M : ℕ} (B : Matrix (Fin M) (Fin M) ℝ)
    (hB01 : ∀ i j, B i j = 0 ∨ B i j = 1) (hdet : B.det ≠ 0) :
    1 ≤ |B.det| := by
  let Z : Matrix (Fin M) (Fin M) ℤ := Matrix.of fun i j ↦ if B i j = 1 then 1 else 0
  have hBZ : B = Z.map (Int.castRingHom ℝ) := by
    ext i j
    rcases hB01 i j with h0 | h1
    · simp [Z, h0]
    · simp [Z, h1]
  have hdet_cast : B.det = ((Z.det : ℤ) : ℝ) := by
    change B.det = (Int.castRingHom ℝ) Z.det
    rw [hBZ, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  rw [hdet_cast, ← Int.cast_abs]
  have hZne : Z.det ≠ 0 := fun h0 ↦ by apply hdet; rw [hdet_cast, h0, Int.cast_zero]
  exact_mod_cast Int.one_le_abs hZne

private lemma binarySumComplexity_geomProg_one_eq_of_ge {M : ℕ} (hM : 2 ≤ M) {r : ℝ}
    (hr : Real.zeroOneDetBound (M - 1) + 1 ≤ r) :
    (geomProgFinset 1 r M).binarySumComplexity = M - 1 := by
  induction M, hM using Nat.le_induction generalizing r with
  | base =>
    have hr1 : 1 < r := by linarith [Real.one_le_zeroOneDetBound 1]
    have hcard : #(geomProgFinset 1 r 2) = 2 :=
      card_geomProgFinset one_ne_zero (by linarith) (by linarith) (by linarith) 2
    have hle := binarySumComplexity_le_card_sub_one (by omega : 2 ≤ #(geomProgFinset 1 r 2))
    have hge := one_le_binarySumComplexity (geomProgFinset 1 r 2)
    omega
  | succ M hM ih =>
    have hM_ge1 : 1 ≤ M := by omega
    have hmono : Real.zeroOneDetBound (M - 1) ≤ Real.zeroOneDetBound M :=
      Real.zeroOneDetBound_mono (by omega)
    have hr_prev : Real.zeroOneDetBound (M - 1) + 1 ≤ r := by
      have : Real.zeroOneDetBound (M + 1 - 1) = Real.zeroOneDetBound M := by simp
      linarith
    have hIH : (geomProgFinset 1 r M).binarySumComplexity = M - 1 := ih hr_prev
    have hr_bound : Real.zeroOneDetBound M + 1 ≤ r := by simpa [Nat.add_sub_cancel] using hr
    have hr1 : 1 < r := by linarith [Real.one_le_zeroOneDetBound M]
    have hr0 : r ≠ 0 := by linarith
    have hr_ne1 : r ≠ 1 := by linarith
    have hrn1 : r ≠ -1 := by linarith
    have hcard : #(geomProgFinset 1 r (M + 1)) = M + 1 :=
      card_geomProgFinset one_ne_zero hr0 hr_ne1 hrn1 (M + 1)
    have hle : (geomProgFinset 1 r (M + 1)).binarySumComplexity ≤ M := by
      have := binarySumComplexity_le_card_sub_one (by omega : 2 ≤ #(geomProgFinset 1 r (M + 1)))
      omega
    by_contra hne
    have hlt : (geomProgFinset 1 r (M + 1)).binarySumComplexity ≤ M - 1 := by omega
    obtain ⟨B, c, hB01, hB0, hBc⟩ := exists_allOnes_col_zero_rep hr0 hr_ne1 hrn1 hM_ge1
      (by omega : 1 ≤ M - 1) (by omega : (M - 1) + 1 = M) hlt
    let Bhat : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ :=
      Matrix.of fun i j ↦ Fin.snoc (α := fun _ ↦ ℝ) (fun j' ↦ B i j') (r ^ i.val) j
    have hBhat_det : Bhat.det = 0 := by
      rw [← Matrix.exists_mulVec_eq_zero_iff]
      refine ⟨Fin.snoc (α := fun _ ↦ ℝ) c (-1), fun h0 ↦ by
        simpa using congrFun h0 (Fin.last M), ?_⟩
      ext i
      rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_castSucc]
      have h1 : (∑ j : Fin M, Bhat i j.castSucc *
          Fin.snoc (α := fun _ ↦ ℝ) c (-1) j.castSucc) = (B *ᵥ c) i := by
        rw [Matrix.mulVec_apply_eq_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [Bhat]
      rw [h1, hBc]; simp [Bhat]
    have hexpand : ∑ i : Fin (M + 1), (-1 : ℝ) ^ (i.val + M) * r ^ i.val *
        (B.submatrix i.succAbove id).det = 0 := by
      rw [← hBhat_det, Matrix.det_succ_column Bhat (Fin.last M)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hcol : Bhat i (Fin.last M) = r ^ i.val := by simp [Bhat]
      have hsub : Bhat.submatrix i.succAbove (Fin.last M).succAbove =
          B.submatrix i.succAbove id := by ext p q; simp [Bhat, Fin.succAbove_last]
      rw [hcol, hsub, Fin.val_last]
    rw [Fin.sum_univ_castSucc] at hexpand
    have hlast_sign : (-1 : ℝ) ^ ((Fin.last M).val + M) = 1 := by
      rw [Fin.val_last, ← two_mul, pow_mul]; norm_num
    rw [hlast_sign, one_mul, Fin.val_last] at hexpand
    simp only [Fin.val_castSucc] at hexpand
    have hisol : r ^ M * (B.submatrix (Fin.last M).succAbove id).det =
        -∑ i : Fin M, (-1 : ℝ) ^ (i.val + M) * r ^ i.val *
          (B.submatrix i.castSucc.succAbove id).det := by linarith
    have habs_eq : r ^ M * |(B.submatrix (Fin.last M).succAbove id).det| =
        |∑ i : Fin M, (-1 : ℝ) ^ (i.val + M) * r ^ i.val *
          (B.submatrix i.castSucc.succAbove id).det| := by
      rw [← abs_of_pos (pow_pos (by linarith : 0 < r) M), ← abs_mul, hisol, abs_neg]
    have hminor_bound : ∀ i : Fin (M + 1),
        |(B.submatrix i.succAbove id).det| ≤ Real.zeroOneDetBound M := fun i ↦
      Matrix.abs_det_le_zeroOneDetBound_of_allOnesCol hM_ge1 _ (fun p q ↦ hB01 _ _)
        ⟨⟨0, hM_ge1⟩, fun p ↦ hB0 _⟩
    have hlast_ge1 : 1 ≤ |(B.submatrix (Fin.last M).succAbove id).det| :=
      abs_det_ge_one_of_zeroOne_ne_zero _ (fun p q ↦ hB01 _ _)
        (det_last_minor_ne_zero hM hr1 hIH B c hB01 hB0 hBc)
    have htri : r ^ M ≤ Real.zeroOneDetBound M * ∑ i : Fin M, r ^ i.val := by
      calc
        r ^ M ≤ r ^ M * |(B.submatrix (Fin.last M).succAbove id).det| :=
          le_mul_of_one_le_right (by positivity) hlast_ge1
        _ = |∑ i : Fin M, (-1 : ℝ) ^ (i.val + M) * r ^ i.val *
              (B.submatrix i.castSucc.succAbove id).det| := habs_eq
        _ ≤ ∑ i : Fin M, |(-1 : ℝ) ^ (i.val + M) * r ^ i.val *
              (B.submatrix i.castSucc.succAbove id).det| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin M, r ^ i.val * |(B.submatrix i.castSucc.succAbove id).det| := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
              abs_of_pos (pow_pos (by linarith : 0 < r) i.val)]
        _ ≤ ∑ i : Fin M, r ^ i.val * Real.zeroOneDetBound M := by
            gcongr with i; exact hminor_bound i.castSucc
        _ = Real.zeroOneDetBound M * ∑ i : Fin M, r ^ i.val := by
            rw [← Finset.sum_mul, mul_comm]
    have hgeom : (∑ i : Fin M, r ^ i.val) * (r - 1) = r ^ M - 1 := by
      have h := mul_geom_sum r M
      rw [← Fin.sum_univ_eq_sum_range (fun k ↦ r ^ k)] at h
      linarith
    have hmul : r ^ M * (r - 1) ≤ Real.zeroOneDetBound M * (r ^ M - 1) := by
      calc
        r ^ M * (r - 1) ≤ (Real.zeroOneDetBound M * ∑ i : Fin M, r ^ i.val) * (r - 1) :=
          mul_le_mul_of_nonneg_right htri (sub_pos.mpr hr1).le
        _ = Real.zeroOneDetBound M * ((∑ i : Fin M, r ^ i.val) * (r - 1)) := by ring
        _ = Real.zeroOneDetBound M * (r ^ M - 1) := by rw [hgeom]
    have hlt_strict : Real.zeroOneDetBound M * (r ^ M - 1) < Real.zeroOneDetBound M * r ^ M :=
      mul_lt_mul_of_pos_left (by linarith) (Real.zeroOneDetBound_pos M)
    have hr_lt : r - 1 < Real.zeroOneDetBound M :=
      lt_of_mul_lt_mul_left (by linarith) (pow_pos (by linarith : 0 < r) M).le
    linarith

/-- For `2 ≤ M`, `a ≠ 0`, and `Real.zeroOneDetBound (M - 1) + 1 ≤ r`, the geometric progression
`Finset.geomProgFinset a r M` achieves the maximal binary-sum complexity `M - 1`. -/
theorem binarySumComplexity_geomProg_eq_of_ge {M : ℕ} (hM : 2 ≤ M) {a r : ℝ} (ha : a ≠ 0)
    (hr : Real.zeroOneDetBound (M - 1) + 1 ≤ r) :
    (geomProgFinset a r M).binarySumComplexity = M - 1 := by
  rw [geomProgFinset_eq_smul, binarySumComplexity_smul ha]
  exact binarySumComplexity_geomProg_one_eq_of_ge hM hr

/-- For every `M ≥ 2` and `a ≠ 0`, there exists a threshold `R > 1` such that every geometric
progression with base `a` and ratio `r ≥ R` achieves maximal complexity `M - 1`. -/
theorem exists_large_ratio_binarySumComplexity_geomProg {M : ℕ} (hM : 2 ≤ M) {a : ℝ}
    (ha : a ≠ 0) :
    ∃ R > 1, ∀ r ≥ R, (geomProgFinset a r M).binarySumComplexity = M - 1 :=
  ⟨Real.zeroOneDetBound (M - 1) + 1, by linarith [Real.one_le_zeroOneDetBound (M - 1)],
    fun _ hr ↦ binarySumComplexity_geomProg_eq_of_ge hM ha hr⟩

end GeomProgLarge

section GeomProgFiniteAndGolden

private lemma exists_nonzeroKerVec {m n : ℕ} (hnm : n < m) (B : Matrix (Fin m) (Fin n) ℝ) :
    ∃ u : Fin m → ℝ, u ≠ 0 ∧ Bᵀ *ᵥ u = 0 := by
  have hnotinj : ¬ Function.Injective Bᵀ.mulVecLin := fun hinj ↦ by
    have hle : Module.finrank ℝ (Fin m → ℝ) ≤ Module.finrank ℝ (Fin n → ℝ) :=
      LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_fin_fun ℝ] at hle
    rw [Module.finrank_fin_fun ℝ] at hle
    omega
  rw [injective_iff_map_eq_zero] at hnotinj
  push Not at hnotinj
  obtain ⟨u, hu0, hune⟩ := hnotinj
  exact ⟨u, hune, hu0⟩

private noncomputable def nonzeroKerVec {m n : ℕ} (hnm : n < m)
    (B : Matrix (Fin m) (Fin n) ℝ) : Fin m → ℝ :=
  Classical.choose (exists_nonzeroKerVec hnm B)

private lemma nonzeroKerVec_ne_zero {m n : ℕ} (hnm : n < m) (B : Matrix (Fin m) (Fin n) ℝ) :
    nonzeroKerVec hnm B ≠ 0 :=
  (Classical.choose_spec (exists_nonzeroKerVec hnm B)).1

private lemma transpose_mulVec_nonzeroKerVec {m n : ℕ} (hnm : n < m)
    (B : Matrix (Fin m) (Fin n) ℝ) :
    Bᵀ *ᵥ nonzeroKerVec hnm B = 0 :=
  (Classical.choose_spec (exists_nonzeroKerVec hnm B)).2

private noncomputable def geomProgPoly {M : ℕ} (u : Fin M → ℝ) : Polynomial ℝ :=
  ∑ i : Fin M, Polynomial.C (u i) * Polynomial.X ^ i.val

private lemma geomProgPoly_ne_zero {M : ℕ} {u : Fin M → ℝ} (hu : u ≠ 0) :
    geomProgPoly u ≠ 0 := by
  have hex : ∃ i : Fin M, u i ≠ 0 := by
    by_contra h; push Not at h; exact hu (funext h)
  obtain ⟨i₀, hi₀⟩ := hex
  intro hp
  have hcoeff : (geomProgPoly u).coeff i₀.val = u i₀ := by
    change (Polynomial.lcoeff ℝ i₀.val)
      (∑ i : Fin M, Polynomial.C (u i) * Polynomial.X ^ i.val) = u i₀
    rw [map_sum]
    rw [Finset.sum_eq_single i₀]
    · simp [Polynomial.lcoeff_apply]
    · intro i _ hi
      have hval : i₀.val ≠ i.val := Fin.val_ne_of_ne hi.symm
      simp [Polynomial.lcoeff_apply, hval]
    · simp
  rw [hp, Polynomial.coeff_zero] at hcoeff
  exact hi₀ hcoeff.symm

private lemma geomProgPoly_eval_eq_dot {M : ℕ} (u : Fin M → ℝ) (r : ℝ) :
    (geomProgPoly u).eval r = u ⬝ᵥ fun i : Fin M ↦ r ^ i.val := by
  change (Polynomial.evalRingHom r) (∑ i : Fin M, Polynomial.C (u i) * Polynomial.X ^ i.val) = _
  rw [map_sum]
  simp [dotProduct]

/-- For `3 ≤ M` and `a ≠ 0`, only finitely many ratios `r : ℝ` fail to give maximal binary-sum
complexity `M - 1` for `Finset.geomProgFinset a r M`. -/
theorem finite_geomProg_binarySumComplexity_ne {M : ℕ} (hM : 3 ≤ M) {a : ℝ} (ha : a ≠ 0) :
    {r : ℝ | (geomProgFinset a r M).binarySumComplexity ≠ M - 1}.Finite := by
  let S₀ : Set ℝ := {0, 1, -1}
  let boolMat (b : Fin M → Fin ((M - 2) + 1) → Bool) :
      Matrix (Fin M) (Fin ((M - 2) + 1)) ℝ :=
    Matrix.of fun i j ↦ if b i j then 1 else 0
  have hnm : (M - 2) + 1 < M := by omega
  let S₁ : Set ℝ := ⋃ b : Fin M → Fin ((M - 2) + 1) → Bool,
    {r : ℝ | (geomProgPoly (nonzeroKerVec hnm (boolMat b))).IsRoot r}
  have hfin : (S₀ ∪ S₁).Finite :=
    Set.Finite.union (by simp [S₀]) (Set.finite_iUnion fun b ↦
      Polynomial.finite_setOfPred_isRoot
        (geomProgPoly_ne_zero (nonzeroKerVec_ne_zero hnm (boolMat b))))
  refine hfin.subset fun r hr ↦ ?_
  rw [Set.mem_ofPred_eq, geomProgFinset_eq_smul, binarySumComplexity_smul ha] at hr
  by_cases hrS0 : r ∈ S₀
  · exact Or.inl hrS0
  · refine Or.inr ?_
    simp only [S₀, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hrS0
    obtain ⟨hr0, hr1, hrn1⟩ := hrS0
    have hcard : #(geomProgFinset 1 r M) = M := card_geomProgFinset one_ne_zero hr0 hr1 hrn1 M
    have hle_top : (geomProgFinset 1 r M).binarySumComplexity ≤ M - 1 := by
      simpa [hcard] using
        binarySumComplexity_le_card_sub_one (by omega : 2 ≤ #(geomProgFinset 1 r M))
    have hle : (geomProgFinset 1 r M).binarySumComplexity ≤ M - 2 := by omega
    let e := geomProgEquiv hr0 hr1 hrn1 M
    have hrep : (geomProgFinset 1 r M).HasBinaryMatrixRepAlong e (M - 2) := by
      rw [← hasBinaryMatrixRep_iff_hasBinaryMatrixRepAlong,
        ← hasBinarySumDecomp_iff_hasBinaryMatrixRep (by omega : 1 ≤ M - 2),
        ← binarySumComplexity_le_iff (by omega : 1 ≤ M - 2)]
      exact hle
    obtain ⟨B, hB01, _, c, hBc⟩ := (hasBinaryMatrixRepAlong_iff).mp hrep
    let b : Fin M → Fin ((M - 2) + 1) → Bool := fun i j ↦ decide (B i j = 1)
    have hB_eq : boolMat b = B := by
      ext i j; dsimp [boolMat, b]
      rcases hB01 i j with h0 | h1
      · simp [h0]
      · simp [h1]
    refine Set.mem_iUnion.mpr ⟨b, ?_⟩
    rw [Set.mem_ofPred_eq, Polynomial.IsRoot.def, geomProgPoly_eval_eq_dot]
    have hpow : (fun i : Fin M ↦ r ^ i.val) = boolMat b *ᵥ c := by rw [hB_eq, hBc]; rfl
    rw [hpow, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      transpose_mulVec_nonzeroKerVec hnm (boolMat b), zero_dotProduct]

/-- At `M = 1`, every ratio `r : ℝ` yields complexity `1 ≠ 0`, so the non-zero-complexity set is
all of `ℝ`. -/
theorem geomProg_one_binarySumComplexity_ne_zero_eq_univ (a : ℝ) :
    {r : ℝ | (geomProgFinset a r 1).binarySumComplexity ≠ 0} = Set.univ := by
  ext r
  have himg : geomProgFinset a r 1 = {a} := by ext x; simp [eq_comm]
  simp [himg]

/-- Sharpness at `M = 1`: infinitely many ratios `r : ℝ` fail to achieve `1 - 1 = 0`. -/
theorem finite_geomProg_binarySumComplexity_ne_one_infinite (a : ℝ) :
    {r : ℝ | (geomProgFinset a r 1).binarySumComplexity ≠ 0}.Infinite := by
  rw [geomProg_one_binarySumComplexity_ne_zero_eq_univ a]
  exact Set.infinite_univ

/-- Cardinality of an `M`-term golden-ratio geometric progression `{φ ^ i | 0 ≤ i < M}`. -/
theorem card_geomProgFinset_goldenRatio (M : ℕ) :
    #(geomProgFinset 1 Real.goldenRatio M) = M := by
  have h1 : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
  exact card_geomProgFinset one_ne_zero (by linarith) (by linarith) (by linarith) M

private def goldenRow5 : Fin 5 → Fin 4 → ℝ
  | 0, 0 => 1 | 0, 1 => 1 | 0, 2 => 1 | 0, 3 => 0
  | 1, 0 => 1 | 1, 1 => 1 | 1, 2 => 0 | 1, 3 => 1
  | 2, 0 => 1 | 2, 1 => 1 | 2, 2 => 0 | 2, 3 => 0
  | 3, 0 => 1 | 3, 1 => 0 | 3, 2 => 1 | 3, 3 => 1
  | 4, 0 => 1 | 4, 1 => 0 | 4, 2 => 0 | 4, 3 => 0

private lemma goldenRow5_zero_or_one (i : Fin 5) (j : Fin 4) :
    goldenRow5 i j = 0 ∨ goldenRow5 i j = 1 := by
  fin_cases i <;> fin_cases j <;> simp [goldenRow5]

private lemma goldenRow5_col0 (i : Fin 5) : goldenRow5 i 0 = 1 := by
  fin_cases i <;> rfl

private lemma goldenRow5_eval (i : Fin 5) :
    goldenRow5 i 0 * Real.goldenRatio ^ 4 + goldenRow5 i 1 * (-Real.goldenRatio ^ 3) +
      goldenRow5 i 2 * (-Real.goldenRatio) + goldenRow5 i 3 * (-1) =
    Real.goldenRatio ^ i.val := by
  have h2 : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
  have h3 : Real.goldenRatio ^ 3 = 2 * Real.goldenRatio + 1 := by
    calc Real.goldenRatio ^ 3 = Real.goldenRatio * Real.goldenRatio ^ 2 := by ring
      _ = Real.goldenRatio * (Real.goldenRatio + 1) := by rw [h2]
      _ = Real.goldenRatio ^ 2 + Real.goldenRatio := by ring
      _ = 2 * Real.goldenRatio + 1 := by rw [h2]; ring
  have h4 : Real.goldenRatio ^ 4 = 3 * Real.goldenRatio + 2 := by
    calc Real.goldenRatio ^ 4 = Real.goldenRatio * Real.goldenRatio ^ 3 := by ring
      _ = Real.goldenRatio * (2 * Real.goldenRatio + 1) := by rw [h3]
      _ = 2 * Real.goldenRatio ^ 2 + Real.goldenRatio := by ring
      _ = 3 * Real.goldenRatio + 2 := by rw [h2]; ring
  fin_cases i <;> simp [goldenRow5, h3, h4] <;> ring

/-- For every `5 ≤ M`, the golden-ratio geometric progression `Finset.geomProgFinset 1 φ M` has
strictly sub-maximal binary-sum complexity (`< M - 1`). -/
theorem binarySumComplexity_geomProg_goldenRatio_lt {M : ℕ} (hM : 5 ≤ M) :
    (geomProgFinset 1 Real.goldenRatio M).binarySumComplexity < M - 1 := by
  let φ : ℝ := Real.goldenRatio
  have hφ1 : 1 < φ := Real.one_lt_goldenRatio
  have hφ0 : φ ≠ 0 := by linarith [hφ1]
  have hφ_ne1 : φ ≠ 1 := by linarith [hφ1]
  have hφ_nen1 : φ ≠ -1 := by linarith [hφ1]
  let e := geomProgEquiv hφ0 hφ_ne1 hφ_nen1 M
  let B : Matrix (Fin M) (Fin ((M - 2) + 1)) ℝ := Matrix.of fun i j ↦
    if hi : i.val < 5 then
      if hj : j.val < 4 then goldenRow5 ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else if j.val = 0 ∨ j.val + 1 = i.val then 1 else 0
  let c : Fin ((M - 2) + 1) → ℝ := fun j ↦
    if j.val = 0 then φ ^ 4
    else if j.val = 1 then -φ ^ 3
    else if j.val = 2 then -φ
    else if j.val = 3 then -1
    else φ ^ (j.val + 1) - φ ^ 4
  have hrep : (geomProgFinset 1 φ M).HasBinaryMatrixRepAlong e (M - 2) := by
    rw [hasBinaryMatrixRepAlong_iff]
    refine ⟨B, fun i j ↦ ?_, ⟨0, fun i ↦ ?_⟩, c, ?_⟩
    · dsimp [B]
      split_ifs with hi hj
      · exact goldenRow5_zero_or_one ⟨i.val, hi⟩ ⟨j.val, hj⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inl rfl
    · dsimp [B]
      by_cases hi : i.val < 5
      · simp [hi, goldenRow5_col0]
      · simp [hi]
    · ext i
      change (B *ᵥ c) i = φ ^ i.val
      rw [Matrix.mulVec_apply_eq_sum]
      by_cases hi : i.val < 5
      · have hsplit : (∑ j : Fin ((M - 2) + 1), B i j * c j) =
            ∑ k : Fin 4, goldenRow5 ⟨i.val, hi⟩ k * c ⟨k.val, by omega⟩ := by
          have hsub : (∑ j : Fin ((M - 2) + 1), B i j * c j) =
              ∑ j ∈ Finset.univ.filter (fun j : Fin ((M - 2) + 1) ↦ j.val < 4),
                B i j * c j :=
            (Finset.sum_subset (Finset.filter_subset _ _) fun j _ hjf ↦ by
              have hge4 : ¬ j.val < 4 := fun hlt ↦ hjf (Finset.mem_filter.mpr ⟨mem_univ j, hlt⟩)
              simp [B, hi, hge4]).symm
          rw [hsub]
          refine Finset.sum_bij (fun j hj ↦ ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun j₁ _ j₂ _ h ↦ Fin.ext (congrArg (Fin.val : Fin 4 → ℕ) h))
            (fun k _ ↦ ⟨⟨k.val, by omega⟩, Finset.mem_filter.mpr ⟨mem_univ _, k.isLt⟩, rfl⟩)
            (fun j hj ↦ ?_)
          have hj4 : j.val < 4 := (Finset.mem_filter.mp hj).2
          simp [B, hi, hj4]
        rw [hsplit, Fin.sum_univ_four]
        have hc0 : c ⟨(0 : Fin 4).val, by omega⟩ = φ ^ 4 := by simp [c]
        have hc1 : c ⟨(1 : Fin 4).val, by omega⟩ = -φ ^ 3 := by simp [c]
        have hc2 : c ⟨(2 : Fin 4).val, by omega⟩ = -φ := by simp [c]
        have hc3 : c ⟨(3 : Fin 4).val, by omega⟩ = -1 := by simp [c]
        rw [hc0, hc1, hc2, hc3]
        exact goldenRow5_eval ⟨i.val, hi⟩
      · have hi5 : 5 ≤ i.val := Nat.le_of_not_lt hi
        let j₁ : Fin ((M - 2) + 1) := ⟨i.val - 1, by omega⟩
        have hj01 : (0 : Fin ((M - 2) + 1)) ≠ j₁ := fun h ↦ by
          have : (0 : ℕ) = i.val - 1 := congrArg Fin.val h; omega
        have hzero : ∀ j : Fin ((M - 2) + 1), j ≠ 0 → j ≠ j₁ → B i j * c j = 0 := by
          intro j hj0 hj1
          have hv1 : j.val + 1 ≠ i.val := fun h ↦ hj1 (Fin.ext (by dsimp [j₁]; omega))
          have hBij : B i j = 0 := by simp [B, hi, hv1, hj0]
          rw [hBij, zero_mul]
        have hsum : (∑ j : Fin ((M - 2) + 1), B i j * c j) =
            B i 0 * c 0 + B i j₁ * c j₁ := by
          rw [← Finset.add_sum_erase Finset.univ _ (mem_univ 0),
            ← Finset.add_sum_erase (Finset.univ.erase 0) _
              (Finset.mem_erase.mpr ⟨hj01.symm, mem_univ j₁⟩)]
          have hrest : (∑ j ∈ (Finset.univ.erase 0).erase j₁, B i j * c j) = 0 :=
            Finset.sum_eq_zero fun j hj ↦
              hzero j (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj))
                (Finset.ne_of_mem_erase hj)
          rw [hrest, add_zero]
        have hBj0 : B i 0 = 1 := by simp [B, hi]
        have hBj1 : B i j₁ = 1 := by
          have : j₁.val + 1 = i.val := by dsimp [j₁]; omega
          simp [B, hi, this]
        have hcj0 : c 0 = φ ^ 4 := by simp [c]
        have hcj1 : c j₁ = φ ^ i.val - φ ^ 4 := by
          dsimp [c]
          split_ifs with h0 h1 h2 h3 <;> try (exfalso; dsimp [j₁] at *; omega)
          rw [show j₁.val + 1 = i.val by dsimp [j₁]; omega]
        rw [hsum, hBj0, hBj1, hcj0, hcj1]; ring
  have hle : (geomProgFinset 1 Real.goldenRatio M).binarySumComplexity ≤ M - 2 := by
    change (geomProgFinset 1 φ M).binarySumComplexity ≤ M - 2
    rw [binarySumComplexity_le_iff (by omega : 1 ≤ M - 2),
      hasBinarySumDecomp_iff_hasBinaryMatrixRep (by omega : 1 ≤ M - 2),
      hasBinaryMatrixRep_iff_hasBinaryMatrixRepAlong e]
    exact hrep
  omega

/-- For every `M ≥ 5`, there exists an `M`-element geometric progression `A` with `a ≠ 0` and
`1 < r` having strictly sub-maximal binary-sum complexity `A.binarySumComplexity < M - 1`. -/
theorem exists_geomProg_binarySumComplexity_lt {M : ℕ} (hM : 5 ≤ M) :
    ∃ A : Finset ℝ, #A = M ∧
      (∃ a r : ℝ, a ≠ 0 ∧ 1 < r ∧ A = geomProgFinset a r M) ∧
      A.binarySumComplexity < M - 1 :=
  ⟨geomProgFinset 1 Real.goldenRatio M, card_geomProgFinset_goldenRatio M,
    ⟨1, Real.goldenRatio, one_ne_zero, Real.one_lt_goldenRatio, rfl⟩,
    binarySumComplexity_geomProg_goldenRatio_lt hM⟩

private lemma geomProg_four_eq_of_perm {r a b c d : ℝ}
    (ha : a ∈ ({1, r, r ^ 2, r ^ 3} : Finset ℝ))
    (hb : b ∈ ({1, r, r ^ 2, r ^ 3} : Finset ℝ))
    (hc : c ∈ ({1, r, r ^ 2, r ^ 3} : Finset ℝ))
    (hd : d ∈ ({1, r, r ^ 2, r ^ 3} : Finset ℝ))
    (hab : a < b) (hbc : b < c) (hcd : c < d) :
    geomProgFinset 1 r 4 = {a, b, c, d} := by
  have hset : geomProgFinset 1 r 4 = {1, r, r ^ 2, r ^ 3} := by
    ext x
    simp only [mem_geomProgFinset, one_mul, mem_insert, mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨i, hi, rfl⟩
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> simp
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, by decide, by simp⟩
      · exact ⟨1, by decide, by simp⟩
      · exact ⟨2, by decide, by simp⟩
      · exact ⟨3, by decide, by simp⟩
  rw [hset]
  have hsub : ({a, b, c, d} : Finset ℝ) ⊆ {1, r, r ^ 2, r ^ 3} := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hcard1 : #({a, b, c, d} : Finset ℝ) = 4 := by
    rw [card_insert_of_notMem (by simp [hab.ne, (hab.trans hbc).ne,
        (hab.trans (hbc.trans hcd)).ne]),
      card_insert_of_notMem (by simp [hbc.ne, (hbc.trans hcd).ne]), card_pair hcd.ne]
  have hcard2 : #({1, r, r ^ 2, r ^ 3} : Finset ℝ) ≤ 4 := by
    refine (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans ?_))
    exact Nat.succ_le_succ ((card_insert_le _ _).trans (by simp))
  exact (eq_of_subset_of_card_le hsub (by omega)).symm

private lemma r_sub_one_sq_mul_add_one_ne_zero {r : ℝ} (hr1 : r ≠ 1) (hrn1 : r ≠ -1) :
    (r - 1) ^ 2 * (r + 1) ≠ 0 :=
  mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr hr1)) (fun h ↦ hrn1 (eq_neg_of_add_eq_zero_left h))

private lemma r_sub_one_mul_add_one_sq_ne_zero {r : ℝ} (hr1 : r ≠ 1) (hrn1 : r ≠ -1) :
    (r - 1) * (r + 1) ^ 2 ≠ 0 :=
  mul_ne_zero (sub_ne_zero.mpr hr1) (pow_ne_zero 2 fun h ↦ hrn1 (eq_neg_of_add_eq_zero_left h))

/-- Sharpness at `M = 4`: for any `a ≠ 0` and `r ∉ {0, 1, -1}`, the 4-term geometric
progression `Finset.geomProgFinset a r 4` always achieves maximal complexity `3`. -/
theorem binarySumComplexity_geomProg_four_eq_three {a r : ℝ} (ha : a ≠ 0)
    (hr : r ∉ ({0, 1, -1} : Set ℝ)) :
    (geomProgFinset a r 4).binarySumComplexity = 3 := by
  rw [geomProgFinset_eq_smul, binarySumComplexity_smul ha]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hr
  obtain ⟨hr0, hr1, hrn1⟩ := hr
  have hf1 := r_sub_one_sq_mul_add_one_ne_zero hr1 hrn1
  have hf2 := r_sub_one_mul_add_one_sq_ne_zero hr1 hrn1
  rcases lt_or_gt_of_ne hr0 with hr_neg | hr_pos
  · rcases lt_or_gt_of_ne hrn1 with hr_lt_n1 | hr_gt_n1
    · have h1 : r ^ 3 < r := by nlinarith [sq_pos_of_ne_zero hr0]
      have h2 : r < 1 := by linarith
      have h3 : 1 < r ^ 2 := by nlinarith
      rw [geomProg_four_eq_of_perm (by simp) (by simp) (by simp) (by simp) h1 h2 h3,
        binarySumComplexity_four_eq_three_iff h1 h2 h3]
      intro heq; exact hf2 (by linarith)
    · have hr_sq : r ^ 2 < 1 := by nlinarith
      have h1 : r < r ^ 3 := by nlinarith
      have h3 : r ^ 3 < 0 := by
        rw [pow_succ']
        exact mul_neg_of_neg_of_pos hr_neg (sq_pos_of_ne_zero hr0)
      have h2 : r ^ 3 < r ^ 2 := by linarith [sq_pos_of_ne_zero hr0]
      rw [geomProg_four_eq_of_perm (by simp) (by simp) (by simp) (by simp) h1 h2 hr_sq,
        binarySumComplexity_four_eq_three_iff h1 h2 hr_sq]
      intro heq; exact hf2 (by linarith)
  · rcases lt_or_gt_of_ne hr1 with hr_lt_1 | hr_gt_1
    · have h1 : r ^ 3 < r ^ 2 := by nlinarith [sq_pos_of_ne_zero hr0]
      have h2 : r ^ 2 < r := by nlinarith
      rw [geomProg_four_eq_of_perm (by simp) (by simp) (by simp) (by simp) h1 h2 hr_lt_1,
        binarySumComplexity_four_eq_three_iff h1 h2 hr_lt_1]
      intro heq; exact hf1 (by linarith)
    · have h2 : r < r ^ 2 := by nlinarith
      have h3 : r ^ 2 < r ^ 3 := by nlinarith [sq_pos_of_ne_zero hr0]
      rw [geomProg_four_eq_of_perm (by simp) (by simp) (by simp) (by simp) hr_gt_1 h2 h3,
        binarySumComplexity_four_eq_three_iff hr_gt_1 h2 h3]
      intro heq; exact hf1 (by linarith)

end GeomProgFiniteAndGolden

/-! ### 4. Logarithmic complexity almost-Sidon construction -/

section LogAlmostSidon

private lemma charTwo_add_cube_eq {K : Type*} [CommRing K] [CharP K 2] (a b : K) :
    a ^ 3 + b ^ 3 = (a + b) ^ 3 + (a + b) * a * b := by
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  calc
    a ^ 3 + b ^ 3 = a ^ 3 + b ^ 3 + 2 * (2 * (a ^ 2 * b + a * b ^ 2)) := by
      rw [h2, zero_mul, add_zero]
    _ = (a + b) ^ 3 + (a + b) * a * b := by ring

private lemma zmod_two_val_cast_zero_or_one (z : ZMod 2) :
    (z.val : ℝ) = 0 ∨ (z.val : ℝ) = 1 := by
  rcases (by have := ZMod.val_lt z; omega : z.val = 0 ∨ z.val = 1) with h | h <;> simp [h]

private lemma zmod_two_val_add_eq_iff {x₁ x₂ y₁ y₂ : ZMod 2} :
    (x₁.val : ℝ) + (x₂.val : ℝ) = (y₁.val : ℝ) + (y₂.val : ℝ) →
      x₁ + x₂ = y₁ + y₂ := by
  intro h
  have hnat : x₁.val + x₂.val = y₁.val + y₂.val := by exact_mod_cast h
  simpa using congrArg (Nat.cast : ℕ → ZMod 2) hnat

private lemma zmod_two_val_eq_iff {x y : ZMod 2} :
    (x.val : ℝ) = (y.val : ℝ) → x = y := by
  intro h
  have hnat : x.val = y.val := by exact_mod_cast h
  simpa using congrArg (Nat.cast : ℕ → ZMod 2) hnat

private lemma charTwo_cube_sum_rigidity {K : Type*} [Field K] [CharP K 2]
    {u₁ u₂ u₃ u₄ : Kˣ} (hsum : (u₁ : K) + u₂ = u₃ + u₄)
    (hcube : (u₁ : K) ^ 3 + u₂ ^ 3 = u₃ ^ 3 + u₄ ^ 3) (h12 : u₁ ≠ u₂) :
    (u₁ = u₃ ∧ u₂ = u₄) ∨ (u₁ = u₄ ∧ u₂ = u₃) := by
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have hs_ne : (u₁ : K) + u₂ ≠ 0 := fun hs0 ↦ by
    apply h12; apply Units.ext
    calc
      (u₁ : K) = u₁ + (2 : K) * u₂ := by rw [h2, zero_mul, add_zero]
      _ = u₁ + u₂ + u₂ := by ring
      _ = 0 + u₂ := by rw [hs0]
      _ = u₂ := zero_add _
  have hmul : (u₁ : K) * u₂ = u₃ * u₄ := by
    have h1 := charTwo_add_cube_eq (u₁ : K) u₂
    have h3 := charTwo_add_cube_eq (u₃ : K) u₄
    rw [hsum] at h1
    have heq : ((u₃ : K) + u₄) * ((u₁ : K) * u₂) = ((u₃ : K) + u₄) * ((u₃ : K) * u₄) := by
      have : ((u₃ : K) + u₄) ^ 3 + ((u₃ : K) + u₄) * u₁ * u₂ =
          ((u₃ : K) + u₄) ^ 3 + ((u₃ : K) + u₄) * u₃ * u₄ := by rw [← h1, hcube, h3]
      simpa [mul_assoc] using add_left_cancel this
    exact mul_left_cancel₀ (hsum ▸ hs_ne) heq
  have hquad : ((u₁ : K) - u₃) * ((u₁ : K) - u₄) = 0 := by
    calc
      ((u₁ : K) - u₃) * ((u₁ : K) - u₄) =
          (u₁ : K) ^ 2 - (u₁ : K) * (u₃ + u₄) + u₃ * u₄ := by ring
      _ = (u₁ : K) ^ 2 - (u₁ : K) * (u₁ + u₂) + u₁ * u₂ := by rw [← hsum, ← hmul]
      _ = 0 := by ring
  rcases mul_eq_zero.mp hquad with h13 | h14
  · have hu13 : u₁ = u₃ := Units.ext (sub_eq_zero.mp h13)
    exact Or.inl ⟨hu13, Units.ext (add_left_cancel (by rwa [hu13] at hsum))⟩
  · have hu14 : u₁ = u₄ := Units.ext (sub_eq_zero.mp h14)
    exact Or.inr ⟨hu14, Units.ext (add_left_cancel (by
      rwa [hu14, add_comm (u₃ : K) u₄] at hsum))⟩

private lemma exists_dotProduct_ne_zero_of_finset {n : ℕ}
    (S : Finset (Fin n → ℝ)) (hS : ∀ v ∈ S, v ≠ 0) :
    ∃ x : Fin n → ℝ, ∀ v ∈ S, v ⬝ᵥ x ≠ 0 := by
  let H (v : Fin n → ℝ) : Submodule ℝ (Fin n → ℝ) :=
    { carrier := {x | v ⬝ᵥ x = 0}
      zero_mem' := by simp
      add_mem' := fun {x y} hx hy ↦ by
        simp only [Set.mem_ofPred_eq] at hx hy ⊢; rw [dotProduct_add, hx, hy, add_zero]
      smul_mem' := fun c {x} hx ↦ by
        simp only [Set.mem_ofPred_eq] at hx ⊢; rw [dotProduct_smul, smul_eq_mul, hx, mul_zero] }
  have hH_ne : ∀ v ∈ S, H v ≠ ⊤ := fun v hv htop ↦ by
    apply hS v hv; ext i
    have hi : Pi.single i (1 : ℝ) ∈ H v := htop ▸ Submodule.mem_top
    simpa [H, dotProduct, Pi.single_apply] using hi
  have hnull : MeasureTheory.volume (⋃ v ∈ S, (H v : Set (Fin n → ℝ))) = 0 :=
    (MeasureTheory.measure_biUnion_null_iff S.countable_toSet).mpr fun v hv ↦
      MeasureTheory.Measure.addHaar_submodule MeasureTheory.volume (H v) (hH_ne v hv)
  have hne : ∃ x : Fin n → ℝ, x ∉ ⋃ v ∈ S, (H v : Set (Fin n → ℝ)) := by
    by_contra hnone
    push Not at hnone
    have huniv : (⋃ v ∈ S, (H v : Set (Fin n → ℝ))) = Set.univ := by ext x; simp [hnone x]
    have hpos : 0 < MeasureTheory.volume (Set.univ : Set (Fin n → ℝ)) :=
      isOpen_univ.measure_pos MeasureTheory.volume Set.univ_nonempty
    rw [← huniv, hnull] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨x, hx⟩ := hne
  exact ⟨x, fun v hv hdot ↦ hx (Set.mem_biUnion hv (by simpa [H] using hdot))⟩

/-- **Logarithmic-complexity almost-Sidon construction**: for every `3 ≤ m`, there exists an
additive almost-Sidon finset `A : Finset ℝ` with `#A = 2 ^ m - 1` and
`A.binarySumComplexity ≤ 2 * m`. -/
theorem exists_isAlmostAddSidon_binarySumComplexity_le {m : ℕ} (hm : 3 ≤ m) :
    ∃ A : Finset ℝ, #A = 2 ^ m - 1 ∧
      Set.IsAlmostAddSidon (A : Set ℝ) ∧
      A.binarySumComplexity ≤ 2 * m := by
  classical
  let K := GaloisField 2 m
  have hm0 : m ≠ 0 := by omega
  have : Fintype K := Fintype.ofFinite K
  have hcardK : Fintype.card K = 2 ^ m := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 m hm0
  let b : Module.Basis (Fin m) (ZMod 2) K :=
    (Module.finBasis (ZMod 2) K).reindex (finCongr (GaloisField.finrank 2 hm0))
  let row (u : Kˣ) : Fin (2 * m + 1) → ℝ := fun k ↦
    if k.val = 0 then 1
    else if hk : k.val ≤ m then ((b.repr (u : K) ⟨k.val - 1, by omega⟩).val : ℝ)
    else ((b.repr ((u : K) ^ 3) ⟨k.val - 1 - m, by omega⟩).val : ℝ)
  have hrow01 : ∀ u k, row u k = 0 ∨ row u k = 1 := fun u k ↦ by
    dsimp [row]
    split_ifs
    · exact Or.inr rfl
    · exact zmod_two_val_cast_zero_or_one _
    · exact zmod_two_val_cast_zero_or_one _
  have hrow0 : ∀ u, row u 0 = 1 := fun u ↦ by simp [row]
  have hrow_inj : ∀ {u₁ u₂ : Kˣ}, u₁ ≠ u₂ → row u₁ - row u₂ ≠ 0 := by
    intro u₁ u₂ hne h0
    have heq : row u₁ = row u₂ := sub_eq_zero.mp h0
    apply hne; apply Units.ext; apply b.repr.injective; ext i
    have hk := congrFun heq ⟨1 + i.val, by omega⟩
    have h1 : (1 + i.val : ℕ) ≠ 0 := by omega
    have h2 : (1 + i.val : ℕ) ≤ m := by omega
    simp only [row, h1, ↓reduceIte, h2, Nat.add_sub_cancel_left] at hk
    exact zmod_two_val_eq_iff hk
  have hrow_sidon : ∀ {u₁ u₂ u₃ u₄ : Kˣ}, u₁ ≠ u₂ → u₃ ≠ u₄ →
      ¬ ((u₁ = u₃ ∧ u₂ = u₄) ∨ (u₁ = u₄ ∧ u₂ = u₃)) →
      (row u₁ + row u₂) - (row u₃ + row u₄) ≠ 0 := by
    intro u₁ u₂ u₃ u₄ h12 h34 hnot h0
    have heq : row u₁ + row u₂ = row u₃ + row u₄ := sub_eq_zero.mp h0
    have hsum : (u₁ : K) + u₂ = u₃ + u₄ := by
      apply b.repr.injective; ext i
      have hk := congrFun heq ⟨1 + i.val, by omega⟩
      have h1 : (1 + i.val : ℕ) ≠ 0 := by omega
      have h2 : (1 + i.val : ℕ) ≤ m := by omega
      simp only [Pi.add_apply, row, h1, ↓reduceIte, h2, Nat.add_sub_cancel_left] at hk
      simpa using zmod_two_val_add_eq_iff hk
    have hcube : (u₁ : K) ^ 3 + u₂ ^ 3 = u₃ ^ 3 + u₄ ^ 3 := by
      apply b.repr.injective; ext i
      have hk := congrFun heq ⟨1 + m + i.val, by omega⟩
      have h1 : (1 + m + i.val : ℕ) ≠ 0 := by omega
      have h2 : ¬ (1 + m + i.val : ℕ) ≤ m := by omega
      have hidx : 1 + m + i.val - 1 - m = i.val := by omega
      simp only [Pi.add_apply, row, h1, ↓reduceIte, h2, hidx] at hk
      simpa using zmod_two_val_add_eq_iff hk
    exact hnot (charTwo_cube_sum_rigidity hsum hcube h12)
  let Sdiff : Finset (Fin (2 * m + 1) → ℝ) :=
    ((Finset.univ : Finset (Kˣ × Kˣ)).filter fun p ↦ p.1 ≠ p.2).image
      fun p ↦ row p.1 - row p.2
  let Ssum : Finset (Fin (2 * m + 1) → ℝ) :=
    ((Finset.univ : Finset ((Kˣ × Kˣ) × (Kˣ × Kˣ))).filter fun q ↦
      q.1.1 ≠ q.1.2 ∧ q.2.1 ≠ q.2.2 ∧
        ¬ ((q.1.1 = q.2.1 ∧ q.1.2 = q.2.2) ∨ (q.1.1 = q.2.2 ∧ q.1.2 = q.2.1))).image
      fun q ↦ (row q.1.1 + row q.1.2) - (row q.2.1 + row q.2.2)
  let S := Sdiff ∪ Ssum
  have hS_ne : ∀ v ∈ S, v ≠ 0 := fun v hv ↦ by
    rcases Finset.mem_union.mp hv with hv1 | hv2
    · rw [mem_image] at hv1; rcases hv1 with ⟨p, hp, rfl⟩
      exact hrow_inj (Finset.mem_filter.mp hp).2
    · rw [mem_image] at hv2; rcases hv2 with ⟨q, hq, rfl⟩
      obtain ⟨h12, h34, hnot⟩ := (Finset.mem_filter.mp hq).2
      exact hrow_sidon h12 h34 hnot
  obtain ⟨x, hx⟩ := exists_dotProduct_ne_zero_of_finset S hS_ne
  let a : Kˣ → ℝ := fun u ↦ row u ⬝ᵥ x
  have ha_inj : Function.Injective a := fun u₁ u₂ heq ↦ by
    by_contra hne
    apply hx _ (Finset.mem_union_left Ssum
      (mem_image.mpr ⟨(u₁, u₂), mem_filter.mpr ⟨mem_univ _, hne⟩, rfl⟩))
    dsimp [a] at heq; rw [sub_dotProduct, heq, sub_self]
  let A : Finset ℝ := Finset.univ.image a
  refine ⟨A, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ ha_inj, Finset.card_univ, Fintype.card_units, hcardK]
  · rw [Set.isAlmostAddSidon_iff]
    rintro a₁ ha₁ a₂ ha₂ h12 a₃ ha₃ a₄ ha₄ h34 hsum
    rw [Finset.mem_coe, mem_image] at ha₁ ha₂ ha₃ ha₄
    rcases ha₁ with ⟨u₁, _, rfl⟩
    rcases ha₂ with ⟨u₂, _, rfl⟩
    rcases ha₃ with ⟨u₃, _, rfl⟩
    rcases ha₄ with ⟨u₄, _, rfl⟩
    by_contra hnot
    have hnot_u : ¬ ((u₁ = u₃ ∧ u₂ = u₄) ∨ (u₁ = u₄ ∧ u₂ = u₃)) := by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp at hnot
    apply hx _ (Finset.mem_union_right Sdiff (mem_image.mpr ⟨((u₁, u₂), (u₃, u₄)),
      mem_filter.mpr ⟨mem_univ _, fun h ↦ h12 (congrArg a h),
        fun h ↦ h34 (congrArg a h), hnot_u⟩, rfl⟩))
    rw [sub_dotProduct, add_dotProduct, add_dotProduct]
    change (a u₁ + a u₂) - (a u₃ + a u₄) = 0
    rw [hsum, sub_self]
  · let e : Kˣ ≃ A := Equiv.ofBijective
      (fun u : Kˣ ↦ ⟨a u, mem_image_of_mem a (mem_univ u)⟩)
      ⟨fun u₁ u₂ h ↦ ha_inj (congrArg Subtype.val h), fun ⟨y, hy⟩ ↦ by
        rw [mem_image] at hy; rcases hy with ⟨u, _, rfl⟩; exact ⟨u, rfl⟩⟩
    have hrep : A.HasBinaryMatrixRepAlong e (2 * m) := by
      rw [hasBinaryMatrixRepAlong_iff]
      refine ⟨Matrix.of fun u k ↦ row u k, fun u k ↦ hrow01 u k, ⟨0, fun u ↦ hrow0 u⟩, x, ?_⟩
      ext u; rfl
    rw [binarySumComplexity_le_iff (by omega : 1 ≤ 2 * m),
      hasBinarySumDecomp_iff_hasBinaryMatrixRep (by omega : 1 ≤ 2 * m),
      hasBinaryMatrixRep_iff_hasBinaryMatrixRepAlong e]
    exact hrep

private lemma clog_two_pow_sub_one {m : ℕ} (hm : 2 ≤ m) :
    Nat.clog 2 (2 ^ m - 1) = m := by
  have h1 : 2 ^ (m - 1) < 2 ^ m - 1 := by
    have h2 : 2 ≤ 2 ^ (m - 1) :=
      (by norm_num : 2 = 2 ^ 1) ▸ Nat.pow_le_pow_right (by decide) (by omega)
    have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ m)
      simp [pow_succ']
    omega
  have hlt : m - 1 < Nat.clog 2 (2 ^ m - 1) := (Nat.lt_clog_iff_pow_lt (by decide)).mpr h1
  have hle : Nat.clog 2 (2 ^ m - 1) ≤ m := (Nat.clog_le_iff_le_pow (by decide)).mpr (Nat.sub_le _ _)
  omega

/-- Logarithmic-bound form of the BCH almost-Sidon construction: for `3 ≤ m`, there exists an
additive almost-Sidon finset `A : Finset ℝ` with `#A = 2 ^ m - 1` and
`A.binarySumComplexity ≤ 2 * Nat.clog 2 #A`. -/
theorem exists_isAlmostAddSidon_binarySumComplexity_le_clog {m : ℕ} (hm : 3 ≤ m) :
    ∃ A : Finset ℝ, #A = 2 ^ m - 1 ∧
      Set.IsAlmostAddSidon (A : Set ℝ) ∧
      A.binarySumComplexity ≤ 2 * Nat.clog 2 #A := by
  obtain ⟨A, hcard, hsidon, hcomp⟩ := exists_isAlmostAddSidon_binarySumComplexity_le hm
  refine ⟨A, hcard, hsidon, ?_⟩
  rw [hcard, clog_two_pow_sub_one (by omega)]
  exact hcomp

private lemma two_mul_add_two_lt_two_pow {m : ℕ} (hm : 4 ≤ m) : 2 * m + 2 < 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ k hk ih => rw [pow_succ']; omega

/-- Separation from the maximal complexity `#A - 1`: for `4 ≤ m`, the `2 ^ m - 1`-element
almost-Sidon set satisfies `A.binarySumComplexity ≤ 2 * m` and `A.binarySumComplexity < #A - 1`. -/
theorem exists_isAlmostAddSidon_binarySumComplexity_lt_card_sub_one {m : ℕ} (hm : 4 ≤ m) :
    ∃ A : Finset ℝ, #A = 2 ^ m - 1 ∧
      Set.IsAlmostAddSidon (A : Set ℝ) ∧
      A.binarySumComplexity ≤ 2 * m ∧
      A.binarySumComplexity < #A - 1 := by
  obtain ⟨A, hcard, hsidon, hcomp⟩ :=
    exists_isAlmostAddSidon_binarySumComplexity_le (by omega : 3 ≤ m)
  refine ⟨A, hcard, hsidon, hcomp, ?_⟩
  have hlt := two_mul_add_two_lt_two_pow hm
  omega

/-- Boundary sharpness at `m = 2`: no `3`-element subset `A : Finset ℝ` (`#A = 2 ^ 2 - 1`) can
satisfy `A.binarySumComplexity < #A - 1`, since every `3`-element set has complexity `2`. -/
theorem not_exists_card_three_binarySumComplexity_lt :
    ¬ ∃ A : Finset ℝ, #A = 2 ^ 2 - 1 ∧ A.binarySumComplexity < #A - 1 := by
  rintro ⟨A, hcard, hlt⟩
  have h2 := binarySumComplexity_eq_two_of_card_eq_three (by omega : #A = 3)
  omega

end LogAlmostSidon

end Finset
