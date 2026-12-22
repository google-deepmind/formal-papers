module

public import PaperLib.Geometry.Metric.AspectRatio
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Basic

import PaperLib.Geometry.Metric.AuerbachPacking
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Choose.Basic

/-!
# Optimality of Johnson–Lindenstrauss Dimension Reduction

This module proves the Larsen–Nelson optimality theorem for Euclidean dimension reduction under
standard Lean axioms (following Larsen and Nelson, 2017): for all integers `n, d ≥ 2` and every
distortion parameter `0 < ε < 1 / 2` satisfying `2 ≤ ε ^ 2 * min n d` and
`(Real.log n) ^ (51 / 50) ≤ ε ^ 2 * min n d`, there exists an `n`-point subset
`X ⊆ EuclideanSpace ℝ (Fin d)` with `Metric.aspectRatio X ≤ 16 * ε⁻¹` such that every map
`f : X → EuclideanSpace ℝ (Fin m)` of scale-invariant bi-Lipschitz distortion at most `1 + ε`
forces `c₀ * ε⁻¹ ^ 2 * Real.log (ε ^ 2 * min n d) ≤ m` for an explicit universal constant `c₀ > 0`.

The proof combines three self-contained ingredients:
1. **Orthonormal sparse indicator vectors** (`Metric.sparseUnitVec`): normalized uniform indicator
   vectors `(1 / √|B|) • ∑ i ∈ B, e_i` in `EuclideanSpace ℝ (Fin d)`, their exact inner products,
   unit norms, separation from standard basis vectors, and `√(2 / k)` separation across distinct
   `k`-element subsets.
2. **Polarization inner-product stability** (`Metric.abs_inner_sub_le_of_norm_expansion`): any
   non-contracting `(1 + ε)`-expansion (`0 ≤ ε ≤ 1`) on vectors in the closed unit ball of a real
   inner product space preserves pairwise inner products within `6 * ε`.
3. **Pigeonhole counting against quantized Auerbach subspace-cube codes**: combining the volumetric
   unit-ball packing lower bound (`Metric.exists_volumetric_jl_lower_bound`) in small-parameter
   regimes with double counting over `r`-tuples of `k`-sparse unit vectors against the quantized
   `ℓ_∞` subspace-cube covering code (`Metric.exists_linf_subspace_cube_code`) in the asymptotic
   regime.

## Main declarations

- `Metric.sparseUnitVec`, `Metric.sparseUnitVec_def`, `Metric.sparseUnitVec_apply`,
  `Metric.sparseUnitVec_empty`, `Metric.inner_single_sparseUnitVec`, `Metric.inner_sparseUnitVec`,
  `Metric.norm_sparseUnitVec`, `Metric.one_le_dist_single_sparseUnitVec`,
  `Metric.dist_sparseUnitVec_ge_of_card_eq`: normalized sparse indicator vectors and their metric
  and inner-product invariants.
- `Metric.abs_inner_sub_le_of_norm_expansion`: polarization stability of inner products under
  normalized `(1 + ε)`-bi-Lipschitz maps between real inner product spaces.
- `Metric.larsen_nelson_jl_lower_bound`, `Metric.exists_larsen_nelson_hard_subset`: universal
  `Ω(ε⁻² log(ε² min(n, d)))` Euclidean dimension lower bound for `(1 + ε)`-distortion embeddings.
- `Metric.dist_sparseUnitVec_fin4_sharp`, `Metric.exists_larsen_nelson_hard_subset_pow_two`,
  `Metric.exists_hard_subset_not_embeddable_fin`: concrete sharpness and non-vacuity witnesses,
  including unboundedness of the target dimension across arbitrary `M : ℕ`.

## References

* Vishesh Jain, Duan Tu, *On graphically local versions of metric embeddings*, arXiv:2608.15779
  (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped RealInnerProductSpace

namespace Metric

/-! ### 1. Normalized Sparse Indicator Vectors in Euclidean Space -/

section SparseUnitVectors

/-- The normalized uniform indicator vector `(1 / √|B|) • ∑ i ∈ B, e_i` of a finite coordinate
subset `B : Finset (Fin d)` in `EuclideanSpace ℝ (Fin d)` (equal to `0` when `B = ∅`). -/
noncomputable def sparseUnitVec {d : ℕ} (B : Finset (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∑ i ∈ B, (1 / Real.sqrt (B.card : ℝ)) • EuclideanSpace.single i (1 : ℝ)

/-- Unapplied definitional unfolding of `Metric.sparseUnitVec`. -/
theorem sparseUnitVec_def (d : ℕ) :
    sparseUnitVec (d := d) =
      fun B : Finset (Fin d) ↦
        ∑ i ∈ B, (1 / Real.sqrt (B.card : ℝ)) • EuclideanSpace.single i (1 : ℝ) := by
  rfl

/-- Coordinate evaluation of `Metric.sparseUnitVec`. -/
@[simp, grind =]
theorem sparseUnitVec_apply {d : ℕ} (B : Finset (Fin d)) (j : Fin d) :
    sparseUnitVec B j = if j ∈ B then 1 / Real.sqrt (B.card : ℝ) else 0 := by
  rw [sparseUnitVec]
  simp [EuclideanSpace.single, Pi.single_apply]

/-- On the empty coordinate subset, `Metric.sparseUnitVec` is `0`. -/
@[simp]
theorem sparseUnitVec_empty {d : ℕ} : sparseUnitVec (∅ : Finset (Fin d)) = 0 := by
  simp [sparseUnitVec]

/-- Inner product of a standard basis vector `EuclideanSpace.single i 1` with
`Metric.sparseUnitVec B`. -/
theorem inner_single_sparseUnitVec {d : ℕ} (i : Fin d) (B : Finset (Fin d)) :
    ⟪(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin d)), sparseUnitVec B⟫ =
      if i ∈ B then 1 / Real.sqrt (B.card : ℝ) else 0 := by
  rw [EuclideanSpace.inner_single_left]
  simp [sparseUnitVec_apply]

/-- Inner product of two sparse indicator vectors `Metric.sparseUnitVec B₁` and
`Metric.sparseUnitVec B₂` in `EuclideanSpace ℝ (Fin d)`. -/
theorem inner_sparseUnitVec {d : ℕ} (B₁ B₂ : Finset (Fin d)) :
    ⟪sparseUnitVec B₁, sparseUnitVec B₂⟫ =
      ((B₁ ∩ B₂).card : ℝ) / (Real.sqrt (B₁.card : ℝ) * Real.sqrt (B₂.card : ℝ)) := by
  classical
  rw [sparseUnitVec, sum_inner]
  have hterm : ∀ i ∈ B₁,
      ⟪(1 / Real.sqrt (B₁.card : ℝ)) •
        (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin d)), sparseUnitVec B₂⟫ =
        if i ∈ B₂ then 1 / (Real.sqrt (B₁.card : ℝ) * Real.sqrt (B₂.card : ℝ)) else 0 := by
    intro i _
    rw [inner_smul_left, RCLike.conj_to_real, inner_single_sparseUnitVec]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.sum_const, nsmul_eq_mul]
  ring

/-- For any nonempty subset `B : Finset (Fin d)`, `Metric.sparseUnitVec B` has unit Euclidean
norm. -/
theorem norm_sparseUnitVec {d : ℕ} {B : Finset (Fin d)} (hB : B.Nonempty) :
    ‖sparseUnitVec B‖ = 1 := by
  have hpos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB.card_pos
  have hsq : ‖sparseUnitVec B‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_sparseUnitVec, Finset.inter_self,
      Real.mul_self_sqrt hpos.le, div_self hpos.ne']
  have h1 : ‖sparseUnitVec B‖ = Real.sqrt (‖sparseUnitVec B‖ ^ 2) :=
    (Real.sqrt_sq (norm_nonneg _)).symm
  rw [h1, hsq, Real.sqrt_one]

/-- Every standard basis vector `EuclideanSpace.single i 1` has Euclidean distance at least `1`
from `Metric.sparseUnitVec B` whenever `4 ≤ B.card`. -/
theorem one_le_dist_single_sparseUnitVec {d : ℕ} (i : Fin d) {B : Finset (Fin d)}
    (hB : 4 ≤ B.card) :
    1 ≤ dist (EuclideanSpace.single i (1 : ℝ)) (sparseUnitVec B) := by
  have hne : B.Nonempty := Finset.card_pos.mp (by omega)
  have hsqrt_ge : (2 : ℝ) ≤ Real.sqrt (B.card : ℝ) := by
    have h4 : (4 : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hB
    have hs4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    exact hs4 ▸ Real.sqrt_le_sqrt h4
  have hinv_le : 1 / Real.sqrt (B.card : ℝ) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) hsqrt_ge
  have hinner_le :
      ⟪(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin d)), sparseUnitVec B⟫ ≤
        1 / 2 := by
    rw [inner_single_sparseUnitVec]
    split_ifs
    · exact hinv_le
    · norm_num
  have hnorm_single : ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin d))‖ = 1 := by
    simp [PiLp.norm_single]
  have hsq : 1 ≤ dist (EuclideanSpace.single i (1 : ℝ)) (sparseUnitVec B) ^ 2 := by
    rw [dist_eq_norm, norm_sub_sq_real, hnorm_single, norm_sparseUnitVec hne]
    linarith
  nlinarith [dist_nonneg (x := (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin d)))
    (y := sparseUnitVec B)]

/-- Any two distinct `k`-element subsets `B₁ ≠ B₂` (`1 ≤ k`) in `Fin d` determine sparse unit
vectors at Euclidean distance at least `Real.sqrt (2 / k)`. -/
theorem dist_sparseUnitVec_ge_of_card_eq {d k : ℕ} {B₁ B₂ : Finset (Fin d)}
    (hk : 1 ≤ k) (h₁ : B₁.card = k) (h₂ : B₂.card = k) (hne : B₁ ≠ B₂) :
    Real.sqrt (2 / (k : ℝ)) ≤ dist (sparseUnitVec B₁) (sparseUnitVec B₂) := by
  classical
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hB₁_ne : B₁.Nonempty := Finset.card_pos.mp (by omega)
  have hB₂_ne : B₂.Nonempty := Finset.card_pos.mp (by omega)
  have hnot_sub : ¬ B₁ ⊆ B₂ := fun hsub ↦
    hne (Finset.eq_of_subset_of_card_le hsub (by omega))
  obtain ⟨x, hx₁, hx₂⟩ := Finset.not_subset.mp hnot_sub
  have hinter_sub : B₁ ∩ B₂ ⊆ B₁.erase x :=
    Finset.subset_erase.mpr ⟨Finset.inter_subset_left, fun hx ↦ hx₂ (Finset.mem_inter.mp hx).2⟩
  have hinter_card : (B₁ ∩ B₂).card ≤ k - 1 := by
    calc (B₁ ∩ B₂).card ≤ (B₁.erase x).card := Finset.card_le_card hinter_sub
      _ = B₁.card - 1 := Finset.card_erase_of_mem hx₁
      _ = k - 1 := by rw [h₁]
  have hinter_real : ((B₁ ∩ B₂).card : ℝ) ≤ (k : ℝ) - 1 := by
    have hnat : (B₁ ∩ B₂).card + 1 ≤ k := by omega
    have hcast : ((B₁ ∩ B₂).card : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hnat
    linarith
  have hinner : ⟪sparseUnitVec B₁, sparseUnitVec B₂⟫ ≤ 1 - 1 / (k : ℝ) := by
    rw [inner_sparseUnitVec, h₁, h₂, Real.mul_self_sqrt hk_pos.le]
    calc ((B₁ ∩ B₂).card : ℝ) / (k : ℝ)
        ≤ ((k : ℝ) - 1) / (k : ℝ) := div_le_div_of_nonneg_right hinter_real hk_pos.le
      _ = 1 - 1 / (k : ℝ) := by field_simp
  have hdist_sq : 2 / (k : ℝ) ≤ dist (sparseUnitVec B₁) (sparseUnitVec B₂) ^ 2 := by
    rw [dist_eq_norm, norm_sub_sq_real, norm_sparseUnitVec hB₁_ne, norm_sparseUnitVec hB₂_ne]
    ring_nf at hinner ⊢
    linarith
  rw [← Real.sqrt_sq dist_nonneg]
  exact Real.sqrt_le_sqrt hdist_sq

end SparseUnitVectors

/-! ### 2. Polarization Inner-Product Stability Under `(1 + ε)`-Expansion -/

section PolarizationStability

/-- Polarization inner-product stability: if `u, v` lie in the closed unit ball of a real inner
product space `E`, `0 ≤ ε ≤ 1`, and `u', v'` in a real inner product space `F` satisfy
`‖u‖ ≤ ‖u'‖ ≤ (1 + ε) * ‖u‖`, `‖v‖ ≤ ‖v'‖ ≤ (1 + ε) * ‖v‖`, and
`‖u - v‖ ≤ ‖u' - v'‖ ≤ (1 + ε) * ‖u - v‖`, then `|⟪u', v'⟫ - ⟪u, v⟫| ≤ 6 * ε`. -/
theorem abs_inner_sub_le_of_norm_expansion
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {u v : E} {u' v' : F} {ε : ℝ}
    (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (hu' : ‖u‖ ≤ ‖u'‖ ∧ ‖u'‖ ≤ (1 + ε) * ‖u‖)
    (hv' : ‖v‖ ≤ ‖v'‖ ∧ ‖v'‖ ≤ (1 + ε) * ‖v‖)
    (huv' : ‖u - v‖ ≤ ‖u' - v'‖ ∧ ‖u' - v'‖ ≤ (1 + ε) * ‖u - v‖) :
    |⟪u', v'⟫ - ⟪u, v⟫| ≤ 6 * ε := by
  have hpol_E : 2 * ⟪u, v⟫ = ‖u‖ ^ 2 + ‖v‖ ^ 2 - ‖u - v‖ ^ 2 := by
    linarith [norm_sub_sq_real u v]
  have hpol_F : 2 * ⟪u', v'⟫ = ‖u'‖ ^ 2 + ‖v'‖ ^ 2 - ‖u' - v'‖ ^ 2 := by
    linarith [norm_sub_sq_real u' v']
  have hfac : (1 + ε) ^ 2 - 1 ≤ 3 * ε := by nlinarith
  have hu_sq0 : 0 ≤ ‖u'‖ ^ 2 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u, norm_nonneg u', hu'.1]
  have hv_sq0 : 0 ≤ ‖v'‖ ^ 2 - ‖v‖ ^ 2 := by nlinarith [norm_nonneg v, norm_nonneg v', hv'.1]
  have huv_sq0 : 0 ≤ ‖u' - v'‖ ^ 2 - ‖u - v‖ ^ 2 := by
    nlinarith [norm_nonneg (u - v), norm_nonneg (u' - v'), huv'.1]
  have hu_sq1 : ‖u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u]
  have hv_sq1 : ‖v‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg v]
  have huv_le2 : ‖u - v‖ ≤ 2 := (norm_sub_le u v).trans (by linarith)
  have huv_sq4 : ‖u - v‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (u - v)]
  have hu_diff : ‖u'‖ ^ 2 - ‖u‖ ^ 2 ≤ 3 * ε := by
    have h1 : ‖u'‖ ^ 2 ≤ ((1 + ε) * ‖u‖) ^ 2 := by
      nlinarith [norm_nonneg u', norm_nonneg u, hu'.2]
    calc ‖u'‖ ^ 2 - ‖u‖ ^ 2
        ≤ ((1 + ε) ^ 2 - 1) * ‖u‖ ^ 2 := by linarith
      _ ≤ (3 * ε) * 1 := mul_le_mul hfac hu_sq1 (sq_nonneg _) (by positivity)
      _ = 3 * ε := mul_one _
  have hv_diff : ‖v'‖ ^ 2 - ‖v‖ ^ 2 ≤ 3 * ε := by
    have h1 : ‖v'‖ ^ 2 ≤ ((1 + ε) * ‖v‖) ^ 2 := by
      nlinarith [norm_nonneg v', norm_nonneg v, hv'.2]
    calc ‖v'‖ ^ 2 - ‖v‖ ^ 2
        ≤ ((1 + ε) ^ 2 - 1) * ‖v‖ ^ 2 := by linarith
      _ ≤ (3 * ε) * 1 := mul_le_mul hfac hv_sq1 (sq_nonneg _) (by positivity)
      _ = 3 * ε := mul_one _
  have huv_diff : ‖u' - v'‖ ^ 2 - ‖u - v‖ ^ 2 ≤ 12 * ε := by
    have h1 : ‖u' - v'‖ ^ 2 ≤ ((1 + ε) * ‖u - v‖) ^ 2 := by
      nlinarith [norm_nonneg (u' - v'), norm_nonneg (u - v), huv'.2]
    calc ‖u' - v'‖ ^ 2 - ‖u - v‖ ^ 2
        ≤ ((1 + ε) ^ 2 - 1) * ‖u - v‖ ^ 2 := by linarith
      _ ≤ (3 * ε) * 4 := mul_le_mul hfac huv_sq4 (sq_nonneg _) (by positivity)
      _ = 12 * ε := by ring
  rw [abs_le]
  constructor <;> linarith

end PolarizationStability

/-! ### 3. Elementary Exponential, Binomial, and Falling-Factorial Estimates -/

section ElementaryEstimates

private lemma exp_one_lt_three : Real.exp 1 < 3 := by
  have hb := Real.exp_bound (x := 1) (n := 3) (by norm_num) (by norm_num)
  have hsum : (∑ m ∈ Finset.range 3, (1 : ℝ) ^ m / (m.factorial : ℝ)) = 5 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  rw [hsum] at hb
  norm_num [Nat.factorial] at hb
  linarith [(abs_le.mp hb).2]

private lemma exp_two_lt_nine : Real.exp 2 < 9 := by
  have h1 : Real.exp 1 < 3 := exp_one_lt_three
  have hpos : 0 < Real.exp 1 := Real.exp_pos 1
  calc Real.exp 2 = Real.exp (1 + 1) := by norm_num
    _ = Real.exp 1 * Real.exp 1 := Real.exp_add 1 1
    _ < 3 * 3 := mul_lt_mul'' h1 h1 hpos.le hpos.le
    _ = 9 := by norm_num

private lemma forty_one_le_exp_four : (41 : ℝ) ≤ Real.exp 4 := by
  have hsum : (∑ i ∈ Finset.range 5, (2 : ℝ) ^ i / (i.factorial : ℝ)) ≤ Real.exp 2 :=
    Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 5
  have heval : (∑ i ∈ Finset.range 5, (2 : ℝ) ^ i / (i.factorial : ℝ)) = 7 := by
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  rw [heval] at hsum
  have h49 : (49 : ℝ) ≤ Real.exp 4 := by
    calc (49 : ℝ) = 7 * 7 := by norm_num
      _ ≤ Real.exp 2 * Real.exp 2 := mul_le_mul hsum hsum (by norm_num) (Real.exp_pos 2).le
      _ = Real.exp (2 + 2) := (Real.exp_add 2 2).symm
      _ = Real.exp 4 := by norm_num
  linarith

private lemma log_two_le_one : Real.log 2 ≤ 1 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h := Real.add_one_le_exp 1
  linarith

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have hpos : 0 ≤ Real.exp (1 / 2) := (Real.exp_pos _).le
  have hsq : Real.exp (1 / 2) * Real.exp (1 / 2) < 2 * 2 := by
    calc Real.exp (1 / 2) * Real.exp (1 / 2)
        = Real.exp (1 / 2 + 1 / 2) := (Real.exp_add _ _).symm
      _ = Real.exp 1 := by norm_num
      _ < 3 := exp_one_lt_three
      _ < 4 := by norm_num
      _ = 2 * 2 := by norm_num
  nlinarith

private lemma quarter_le_log_four : (1 / 4 : ℝ) ≤ Real.log 4 := by
  have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := half_le_log_two
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    ring
  linarith

private lemma rpow_gt_1024_of_threshold_lt {S : ℝ} (h : (1024 : ℝ) ^ (51 : ℕ) < S) :
    1 < S ∧ 1024 < S ^ ((1 : ℝ) / 51) := by
  have hgt1 : 1 < (1024 : ℝ) ^ (51 : ℕ) := one_lt_pow₀ (by norm_num) (by omega)
  have hS1 : 1 < S := hgt1.trans h
  have hrp := Real.rpow_lt_rpow (by positivity) h (by norm_num : (0 : ℝ) < 1 / 51)
  have h1024 : ((1024 : ℝ) ^ (51 : ℕ)) ^ ((1 : ℝ) / 51) = 1024 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1024),
      show ((51 : ℕ) : ℝ) * (1 / 51) = 1 by norm_num, Real.rpow_one]
  rw [h1024] at hrp
  exact ⟨hS1, hrp⟩

private lemma pow_mul_descFactorial_le {p k : ℕ} (hkp : k ≤ p) :
    ∀ j ≤ k, p ^ j * k.descFactorial j ≤ p.descFactorial j * k ^ j := by
  intro j hj
  induction j with
  | zero => simp
  | succ j ih =>
    have hjk : j ≤ k := Nat.le_of_succ_le hj
    have hjp : j ≤ p := hjk.trans hkp
    have hih := ih hjk
    have hstep : p * (k - j) ≤ (p - j) * k := by
      zify [hjk, hjp]
      nlinarith
    calc p ^ (j + 1) * k.descFactorial (j + 1)
        = (p * (k - j)) * (p ^ j * k.descFactorial j) := by
            rw [pow_succ, Nat.descFactorial_succ]
            ring
      _ ≤ ((p - j) * k) * (p.descFactorial j * k ^ j) := Nat.mul_le_mul hstep hih
      _ = p.descFactorial (j + 1) * k ^ (j + 1) := by
            rw [pow_succ, Nat.descFactorial_succ]
            ring

private lemma pow_le_choose_mul_pow {p k : ℕ} (hkp : k ≤ p) :
    p ^ k ≤ p.choose k * k ^ k := by
  have h := pow_mul_descFactorial_le hkp k le_rfl
  rw [Nat.descFactorial_self, Nat.descFactorial_eq_factorial_mul_choose] at h
  have h' : k.factorial * p ^ k ≤ k.factorial * (p.choose k * k ^ k) := by linarith
  exact Nat.le_of_mul_le_mul_left h' (Nat.factorial_pos k)

private lemma div_pow_le_choose {p k : ℕ} (hk : 1 ≤ k) (hkp : k ≤ p) :
    ((p : ℝ) / (k : ℝ)) ^ k ≤ (p.choose k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hnat : (p : ℝ) ^ k ≤ (p.choose k : ℝ) * (k : ℝ) ^ k := by
    exact_mod_cast pow_le_choose_mul_pow hkp
  rw [div_pow]
  exact (div_le_iff₀ (pow_pos hk_pos k)).mpr hnat

private lemma sub_pow_le_descFactorial (C r : ℕ) :
    (C - r) ^ r ≤ C.descFactorial r := by
  induction r with
  | zero => simp
  | succ j ih =>
    have hsub : C - (j + 1) ≤ C - j := by omega
    have hpow : (C - (j + 1)) ^ j ≤ (C - j) ^ j := Nat.pow_le_pow_left hsub j
    calc (C - (j + 1)) ^ (j + 1)
        = (C - (j + 1)) * (C - (j + 1)) ^ j := by rw [pow_succ']
      _ ≤ (C - j) * C.descFactorial j := Nat.mul_le_mul hsub (hpow.trans ih)
      _ = C.descFactorial (j + 1) := (Nat.descFactorial_succ C j).symm

end ElementaryEstimates

/-! ### 4. Hard Point-Set Family and Asymptotic Counting Contradiction -/

section HardFamily

private noncomputable def lnBasisVec {d p : ℕ} (hpd : p ≤ d) (i : Fin p) :
    EuclideanSpace ℝ (Fin d) :=
  EuclideanSpace.single (Fin.castLE hpd i) (1 : ℝ)

private noncomputable def lnSparseVec {d p : ℕ} (hpd : p ≤ d) (B : Finset (Fin p)) :
    EuclideanSpace ℝ (Fin d) :=
  sparseUnitVec (B.map (Fin.castLEEmb hpd))

private noncomputable def lnPoint {d p r : ℕ} (hpd : p ≤ d) (A : Fin r → Finset (Fin p)) :
    Unit ⊕ Fin p ⊕ Fin r → EuclideanSpace ℝ (Fin d)
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl i) => lnBasisVec hpd i
  | Sum.inr (Sum.inr j) => lnSparseVec hpd (A j)

private lemma norm_lnBasisVec {d p : ℕ} (hpd : p ≤ d) (i : Fin p) :
    ‖lnBasisVec hpd i‖ = 1 := by
  simp [lnBasisVec, PiLp.norm_single]

private lemma norm_lnSparseVec {d p : ℕ} (hpd : p ≤ d) {B : Finset (Fin p)} (hB : B.Nonempty) :
    ‖lnSparseVec hpd B‖ = 1 := by
  rw [lnSparseVec]
  exact norm_sparseUnitVec hB.map

private lemma inner_lnBasisVec_lnSparseVec {d p : ℕ} (hpd : p ≤ d) (i : Fin p)
    (B : Finset (Fin p)) :
    ⟪lnBasisVec hpd i, lnSparseVec hpd B⟫ =
      if i ∈ B then 1 / Real.sqrt (B.card : ℝ) else 0 := by
  rw [lnBasisVec, lnSparseVec, inner_single_sparseUnitVec, Finset.card_map]
  have hmem : Fin.castLE hpd i ∈ B.map (Fin.castLEEmb hpd) ↔ i ∈ B := by
    simp [Fin.castLEEmb]
  simp [hmem]

private lemma lnPoint_norm_le_one {d p r k : ℕ} (hpd : p ≤ d) (hk : 1 ≤ k)
    (A : Fin r → Finset (Fin p)) (hcard : ∀ j, (A j).card = k)
    (u : Unit ⊕ Fin p ⊕ Fin r) :
    ‖lnPoint hpd A u‖ ≤ 1 := by
  rcases u with _ | (i | j)
  · simp [lnPoint]
  · simp [lnPoint, norm_lnBasisVec]
  · have hne : (A j).Nonempty := Finset.card_pos.mp (by rw [hcard j]; omega)
    simp [lnPoint, norm_lnSparseVec hpd hne]

private lemma lnPoint_dist_bounds {d p r k : ℕ} (hpd : p ≤ d) (hk : 4 ≤ k) {ε : ℝ}
    (hε_small : 50 * ε ≤ 1)
    (hsqrt : 50 * ε ≤ Real.sqrt (2 / (k : ℝ)))
    (A : Fin r → Finset (Fin p)) (hcard : ∀ j, (A j).card = k)
    (hinjA : Function.Injective A)
    {u v : Unit ⊕ Fin p ⊕ Fin r} (huv : u ≠ v) :
    50 * ε ≤ dist (lnPoint hpd A u) (lnPoint hpd A v) ∧
      dist (lnPoint hpd A u) (lnPoint hpd A v) ≤ 2 := by
  have hk1 : 1 ≤ k := by omega
  have hhi : dist (lnPoint hpd A u) (lnPoint hpd A v) ≤ 2 := by
    rw [dist_eq_norm]
    calc ‖lnPoint hpd A u - lnPoint hpd A v‖
        ≤ ‖lnPoint hpd A u‖ + ‖lnPoint hpd A v‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add (lnPoint_norm_le_one hpd hk1 A hcard u)
          (lnPoint_norm_le_one hpd hk1 A hcard v)
      _ = 2 := by norm_num
  refine ⟨?_, hhi⟩
  rcases u with ⟨⟩ | (i₁ | j₁) <;> rcases v with ⟨⟩ | (i₂ | j₂)
  · exact False.elim (huv rfl)
  · simp [lnPoint, dist_zero_left, norm_lnBasisVec, hε_small]
  · have hne : (A j₂).Nonempty := Finset.card_pos.mp (by rw [hcard j₂]; omega)
    simp [lnPoint, dist_zero_left, norm_lnSparseVec hpd hne, hε_small]
  · simp [lnPoint, dist_zero_right, norm_lnBasisVec, hε_small]
  · have hi_ne : i₁ ≠ i₂ := fun h ↦ huv (by subst h; rfl)
    have hcast_ne : Fin.castLE hpd i₁ ≠ Fin.castLE hpd i₂ :=
      (Fin.castLE_injective hpd).ne hi_ne
    have hd : dist (lnPoint hpd A (Sum.inr (Sum.inl i₁)))
        (lnPoint hpd A (Sum.inr (Sum.inl i₂))) = Real.sqrt 2 := by
      simpa [lnPoint, lnBasisVec, equilateralBasis_def] using dist_equilateralBasis_of_ne hcast_ne
    rw [hd]
    have h1_le_s2 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  · have hcard_map : 4 ≤ ((A j₂).map (Fin.castLEEmb hpd)).card := by
      rw [Finset.card_map, hcard j₂]; exact hk
    have h1 : 1 ≤ dist (lnPoint hpd A (Sum.inr (Sum.inl i₁)))
        (lnPoint hpd A (Sum.inr (Sum.inr j₂))) :=
      one_le_dist_single_sparseUnitVec (Fin.castLE hpd i₁) hcard_map
    linarith
  · have hne : (A j₁).Nonempty := Finset.card_pos.mp (by rw [hcard j₁]; omega)
    simp [lnPoint, dist_zero_right, norm_lnSparseVec hpd hne, hε_small]
  · rw [dist_comm]
    have hcard_map : 4 ≤ ((A j₁).map (Fin.castLEEmb hpd)).card := by
      rw [Finset.card_map, hcard j₁]; exact hk
    have h1 : 1 ≤ dist (lnPoint hpd A (Sum.inr (Sum.inl i₂)))
        (lnPoint hpd A (Sum.inr (Sum.inr j₁))) :=
      one_le_dist_single_sparseUnitVec (Fin.castLE hpd i₂) hcard_map
    linarith
  · have hj_ne : j₁ ≠ j₂ := fun h ↦ huv (by subst h; rfl)
    have hA_ne : A j₁ ≠ A j₂ := hinjA.ne hj_ne
    have hmap_ne :
        (A j₁).map (Fin.castLEEmb hpd) ≠ (A j₂).map (Fin.castLEEmb hpd) := by
      intro hEq
      apply hA_ne
      ext x
      have hx := Finset.ext_iff.mp hEq (Fin.castLE hpd x)
      simpa [Fin.castLEEmb] using hx
    have hsep := dist_sparseUnitVec_ge_of_card_eq hk1
      (by rw [Finset.card_map, hcard j₁])
      (by rw [Finset.card_map, hcard j₂]) hmap_ne
    exact hsqrt.trans hsep

private noncomputable def lnFinset {d p r : ℕ} (hpd : p ≤ d) (A : Fin r → Finset (Fin p)) :
    Finset (EuclideanSpace ℝ (Fin d)) :=
  Finset.univ.image (lnPoint hpd A)

private lemma lnFinset_card_and_aspectRatio
    {n d p r k : ℕ} (hn : 2 ≤ n) (hn_sum : 1 + p + r = n)
    (hpd : p ≤ d) (hk : 4 ≤ k) {ε : ℝ}
    (hε_pos : 0 < ε) (hε_small : 50 * ε ≤ 1)
    (hsqrt : 50 * ε ≤ Real.sqrt (2 / (k : ℝ)))
    (A : Fin r → Finset (Fin p)) (hcard : ∀ j, (A j).card = k)
    (hinjA : Function.Injective A) :
    (lnFinset hpd A).card = n ∧ aspectRatio (lnFinset hpd A) ≤ 16 * ε⁻¹ := by
  have hpt_inj : Function.Injective (lnPoint hpd A) := by
    intro u v huv_eq
    by_contra huv
    have hlo := (lnPoint_dist_bounds hpd hk hε_small hsqrt A hcard hinjA huv).1
    rw [huv_eq, dist_self] at hlo
    linarith
  have hcardX : (lnFinset hpd A).card = n := by
    rw [lnFinset, Finset.card_image_of_injective _ hpt_inj, Finset.card_univ,
      Fintype.card_sum, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, Fintype.card_fin]
    omega
  have hnt : Nontrivial (lnFinset hpd A) := by
    refine Fintype.one_lt_card_iff_nontrivial.mp ?_
    rw [Fintype.card_coe, hcardX]
    omega
  have hasp : aspectRatio (lnFinset hpd A) ≤ 2 / (50 * ε) := by
    refine aspectRatio_le_of_bounds (X := lnFinset hpd A) (by positivity) ?_ ?_
    · intro x y hxy
      obtain ⟨u, _, hu⟩ := Finset.mem_image.mp x.property
      obtain ⟨v, _, hv⟩ := Finset.mem_image.mp y.property
      have huv : u ≠ v := fun h ↦ hxy (Subtype.ext (by rw [← hu, ← hv, h]))
      change 50 * ε ≤ dist x.val y.val
      rw [← hu, ← hv]
      exact (lnPoint_dist_bounds hpd hk hε_small hsqrt A hcard hinjA huv).1
    · intro x y hxy
      obtain ⟨u, _, hu⟩ := Finset.mem_image.mp x.property
      obtain ⟨v, _, hv⟩ := Finset.mem_image.mp y.property
      have huv : u ≠ v := fun h ↦ hxy (Subtype.ext (by rw [← hu, ← hv, h]))
      change dist x.val y.val ≤ 2
      rw [← hu, ← hv]
      exact (lnPoint_dist_bounds hpd hk hε_small hsqrt A hcard hinjA huv).2
  have hdiv : 2 / (50 * ε) ≤ 16 * ε⁻¹ := by
    have hinv_pos : 0 < ε⁻¹ := inv_pos.mpr hε_pos
    have h1 : 2 / (50 * ε) = (1 / 25 : ℝ) * ε⁻¹ := by field_simp; ring
    rw [h1]
    linarith
  exact ⟨hcardX, hasp.trans hdiv⟩

private noncomputable def innerDecodeMap {p m : ℕ}
    (gBasis : Fin p → EuclideanSpace ℝ (Fin m)) :
    (Fin m → ℝ) →ₗ[ℝ] (Fin p → ℝ) where
  toFun w i := ⟪gBasis i, WithLp.toLp 2 w⟫
  map_add' w₁ w₂ := by
    ext i
    change ⟪gBasis i, WithLp.toLp 2 w₁ + WithLp.toLp 2 w₂⟫ = _
    exact inner_add_right _ _ _
  map_smul' c w := by
    ext i
    change ⟪gBasis i, c • WithLp.toLp 2 w⟫ = _
    rw [inner_smul_right]
    rfl

private lemma asymptotic_sparsity_calibration
    {ε : ℝ} (hε₀ : 0 < ε) (hinv_sq_gt : 1000000 < ε⁻¹ ^ 2) :
    ∃ k : ℕ,
      400 ≤ k ∧
      50 * ε ≤ 1 ∧
      (1 / 5000 : ℝ) * ε⁻¹ ^ 2 ≤ (k : ℝ) ∧
      (k : ℝ) ≤ (1 / 2500 : ℝ) * ε⁻¹ ^ 2 ∧
      ε * Real.sqrt (k : ℝ) ≤ 1 / 50 ∧
      50 * ε ≤ Real.sqrt (2 / (k : ℝ)) := by
  have hε_inv_gt : 1000 < ε⁻¹ := by
    by_contra! hle
    linarith [show ε⁻¹ ^ 2 ≤ 1000 ^ 2 by nlinarith [inv_pos.mpr hε₀]]
  have hε_lt_1000 : 1000 * ε < 1 := by
    simpa [inv_mul_cancel₀ hε₀.ne'] using mul_lt_mul_of_pos_right hε_inv_gt hε₀
  have h50ε_le1 : 50 * ε ≤ 1 := by linarith
  let k : ℕ := ⌊(50 * ε)⁻¹ ^ 2⌋₊
  have h50_inv_gt : 20 < (50 * ε)⁻¹ := by
    have h50 : 0 < 50 * ε := by positivity
    have hmul := mul_lt_mul_of_pos_right (show 20 * (50 * ε) < 1 by linarith) (inv_pos.mpr h50)
    rwa [mul_assoc, mul_inv_cancel₀ h50.ne', mul_one, one_mul] at hmul
  have hk_ge_400 : 400 ≤ k := Nat.le_floor (by nlinarith)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_fl : (k : ℝ) ≤ (50 * ε)⁻¹ ^ 2 := Nat.floor_le (by positivity)
  have hid : (50 * ε)⁻¹ ^ 2 = (1 / 2500 : ℝ) * ε⁻¹ ^ 2 := by rw [mul_inv]; ring
  have hk_hi : (k : ℝ) ≤ (1 / 2500 : ℝ) * ε⁻¹ ^ 2 := by linarith
  have hk_lo : (1 / 5000 : ℝ) * ε⁻¹ ^ 2 ≤ (k : ℝ) := by
    linarith [Nat.sub_one_lt_floor ((50 * ε)⁻¹ ^ 2), show 400 < (50 * ε)⁻¹ ^ 2 by nlinarith]
  have hε_sqrt_k : ε * Real.sqrt (k : ℝ) ≤ 1 / 50 := by
    have hsq := (Real.sqrt_le_sqrt hk_fl).trans_eq (Real.sqrt_sq (by positivity))
    calc ε * Real.sqrt (k : ℝ) ≤ ε * (50 * ε)⁻¹ := mul_le_mul_of_nonneg_left hsq hε₀.le
      _ = 1 / 50 := by have hne : ε ≠ 0 := hε₀.ne'; field_simp
  have hsqrt_sep : 50 * ε ≤ Real.sqrt (2 / (k : ℝ)) := by
    have hprod : (50 * ε) ^ 2 * (k : ℝ) ≤ 2 := by
      calc (50 * ε) ^ 2 * (k : ℝ)
          ≤ (50 * ε) ^ 2 * (50 * ε)⁻¹ ^ 2 := mul_le_mul_of_nonneg_left hk_fl (by positivity)
        _ = 1 := by rw [inv_pow]; exact mul_inv_cancel₀ (pow_ne_zero 2 (by positivity))
        _ ≤ 2 := by norm_num
    exact (Real.sqrt_sq (by positivity : 0 ≤ 50 * ε)).symm.trans_le
      (Real.sqrt_le_sqrt ((le_div_iff₀ hk_pos).mpr hprod))
  exact ⟨k, hk_ge_400, h50ε_le1, hk_lo, hk_hi, hε_sqrt_k, hsqrt_sep⟩

/-- Parameter calibration in the asymptotic Larsen–Nelson regime. -/
private lemma asymptotic_param_calibration
    {n d : ℕ} (hn9 : 9 ≤ n) (hd9 : 9 ≤ d) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2)
    (hlog_gt2 : 2 < Real.log (n : ℝ))
    (hlog : (Real.log (n : ℝ)) ^ ((51 : ℝ) / 50) ≤ ε ^ 2 * (min n d : ℝ))
    (hregime_log : 1000000 * Real.log (n : ℝ) <
      ε⁻¹ ^ 2 * Real.log (ε ^ 2 * (min n d : ℝ)))
    (hS_gt1 : 1 < ε ^ 2 * (min n d : ℝ))
    (hS_rpow_gt : 1024 < (ε ^ 2 * (min n d : ℝ)) ^ ((1 : ℝ) / 51)) :
    ∃ (k p r : ℕ),
      400 ≤ k ∧ 50 * ε ≤ 1 ∧ ε * Real.sqrt (k : ℝ) ≤ 1 / 50 ∧
      50 * ε ≤ Real.sqrt (2 / (k : ℝ)) ∧ p ≤ d ∧ 1 + p + r = n ∧ 1 ≤ r ∧
      3 * (p : ℝ) * Real.log (n : ℝ) ≤ (r : ℝ) ∧ 78000 < (p : ℝ) / (k : ℝ) ∧
      k ≤ p ∧ 2 * r ≤ p.choose k ∧
      (1 / 255000 : ℝ) * (ε⁻¹ ^ 2 * Real.log (ε ^ 2 * (min n d : ℝ))) ≤
        (k : ℝ) * Real.log ((p : ℝ) / (k : ℝ)) := by
  set S : ℝ := ε ^ 2 * (min n d : ℝ)
  have hS_pos : 0 < S := zero_lt_one.trans hS_gt1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmin_le_n : (min n d : ℝ) ≤ (n : ℝ) := min_le_left _ _
  have hmin_le_d : (min n d : ℝ) ≤ (d : ℝ) := min_le_right _ _
  have hmin_pos : 0 < (min n d : ℝ) := lt_min (by exact_mod_cast (by omega : 0 < n))
    (by exact_mod_cast (by omega : 0 < d))
  have hε_sq_lt : ε ^ 2 < 1 / 4 := by nlinarith
  have h4S_le_n : 4 * S ≤ (n : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hε_sq_lt.le hmin_pos.le
    linarith [mul_le_mul_of_nonneg_left hmin_le_n (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  have hlogS_lt_logn : Real.log S < Real.log (n : ℝ) := Real.log_lt_log hS_pos (by linarith)
  have hinv_sq_gt : 1000000 < ε⁻¹ ^ 2 :=
    lt_of_mul_lt_mul_right
      (hregime_log.trans (mul_lt_mul_of_pos_left hlogS_lt_logn (pow_pos (inv_pos.mpr hε₀) 2)))
      (by linarith)
  obtain ⟨k, hk_ge_400, h50ε_le1, hk_lo, hk_hi, hε_sqrt_k, hsqrt_sep⟩ :=
    asymptotic_sparsity_calibration hε₀ hinv_sq_gt
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  let L : ℕ := ⌈Real.log (n : ℝ)⌉₊
  have hL_ge_log : Real.log (n : ℝ) ≤ (L : ℝ) := Nat.le_ceil _
  have hL_ge3 : 3 ≤ L := by
    have h2 : (2 : ℕ) < L := Nat.lt_ceil.mpr (by simpa using hlog_gt2)
    omega
  have hL_le_2log : (L : ℝ) ≤ 2 * Real.log (n : ℝ) := by
    linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ Real.log (n : ℝ))]
  let p : ℕ := min d (n / (8 * L))
  let r : ℕ := n - 1 - p
  have hpd : p ≤ d := Nat.min_le_left d _
  have hp_le_div : p ≤ n / (8 * L) := Nat.min_le_right d _
  have hp8L : p * (8 * L) ≤ n :=
    (Nat.mul_le_mul_right (8 * L) hp_le_div).trans (Nat.div_mul_le_self n (8 * L))
  have hp24 : 24 * p ≤ n := (by nlinarith : 24 * p ≤ p * (8 * L)).trans hp8L
  have hn_sum : 1 + p + r = n := by dsimp [r]; omega
  have hr_ge1 : 1 ≤ r := by dsimp [r]; omega
  have hr_le_n : r ≤ n := by dsimp [r]; omega
  have h3n_le_8r : 3 * n ≤ 8 * r := by dsimp [r]; omega
  have h3p_log_le_r : 3 * (p : ℝ) * Real.log (n : ℝ) ≤ (r : ℝ) := by
    have hp8L_real : 8 * (p : ℝ) * (L : ℝ) ≤ (n : ℝ) := by
      have hcast : (p : ℝ) * (8 * (L : ℝ)) ≤ (n : ℝ) := by exact_mod_cast hp8L
      linarith
    have hp_log : 8 * (p : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) :=
      (mul_le_mul_of_nonneg_left hL_ge_log (by positivity)).trans hp8L_real
    have hr_real : 3 * (n : ℝ) ≤ 8 * (r : ℝ) := by exact_mod_cast h3n_le_8r
    linarith
  have hlog_le_rpow : Real.log (n : ℝ) ≤ S ^ ((50 : ℝ) / 51) := by
    have hrp := Real.rpow_le_rpow (by positivity) hlog (by norm_num : (0 : ℝ) ≤ 50 / 51)
    rwa [← Real.rpow_mul (by linarith), show ((51 : ℝ) / 50) * (50 / 51) = 1 by norm_num,
      Real.rpow_one] at hrp
  have hS_div_log : S ^ ((1 : ℝ) / 51) ≤ S / Real.log (n : ℝ) := by
    have hsplit : S ^ ((50 : ℝ) / 51) * S ^ ((1 : ℝ) / 51) = S := by
      rw [← Real.rpow_add hS_pos, show (50 : ℝ) / 51 + 1 / 51 = 1 by norm_num, Real.rpow_one]
    have hpos_rp : 0 < S ^ ((1 : ℝ) / 51) := Real.rpow_pos_of_pos hS_pos _
    rw [le_div_iff₀ (by linarith)]
    calc S ^ ((1 : ℝ) / 51) * Real.log (n : ℝ)
        ≤ S ^ ((1 : ℝ) / 51) * S ^ ((50 : ℝ) / 51) :=
          mul_le_mul_of_nonneg_left hlog_le_rpow hpos_rp.le
      _ = S := by rw [mul_comm, hsplit]
  have hS_div_log_gt : 1024 < S / Real.log (n : ℝ) := hS_rpow_gt.trans_le hS_div_log
  have hp_real_lo : (min n d : ℝ) / (32 * Real.log (n : ℝ)) ≤ (p : ℝ) := by
    have h8L_pos : (0 : ℝ) < 8 * (L : ℝ) := by exact_mod_cast (by omega : 0 < 8 * L)
    have hn_div_8L_big : 256 < (n : ℝ) / (8 * (L : ℝ)) := by
      have h16 : 8 * (L : ℝ) ≤ 16 * Real.log (n : ℝ) := by linarith
      calc (256 : ℝ) = (4 * 1024) / 16 := by norm_num
        _ < (4 * S) / (16 * Real.log (n : ℝ)) := by
            have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
            rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
            linarith [(lt_div_iff₀ hlog_pos).mp hS_div_log_gt]
        _ ≤ (n : ℝ) / (16 * Real.log (n : ℝ)) := div_le_div_of_nonneg_right h4S_le_n (by linarith)
        _ ≤ (n : ℝ) / (8 * (L : ℝ)) := div_le_div_of_nonneg_left hn_pos.le h8L_pos h16
    have hdiv_nat_lo : (n : ℝ) / (32 * Real.log (n : ℝ)) ≤ ((n / (8 * L) : ℕ) : ℝ) := by
      have hmod : n % (8 * L) < 8 * L := Nat.mod_lt n (by omega)
      have hdiv_eq : (8 * L) * (n / (8 * L)) + n % (8 * L) = n := Nat.div_add_mod n (8 * L)
      have hcast_lt : (n : ℝ) < (8 * (L : ℝ)) * ((n / (8 * L) : ℕ) : ℝ) + 8 * (L : ℝ) := by
        have h1 : (n : ℝ) =
            ((8 * L : ℕ) : ℝ) * ((n / (8 * L) : ℕ) : ℝ) + ((n % (8 * L) : ℕ) : ℝ) :=
          by exact_mod_cast hdiv_eq.symm
        have h2 : ((n % (8 * L) : ℕ) : ℝ) < ((8 * L : ℕ) : ℝ) := by exact_mod_cast hmod
        push_cast at h1 h2; linarith
      have hsub1 : (n : ℝ) / (8 * (L : ℝ)) - 1 < ((n / (8 * L) : ℕ) : ℝ) := by
        rw [div_sub_one h8L_pos.ne', div_lt_iff₀ h8L_pos]; linarith
      have hhalf : (n : ℝ) / (16 * (L : ℝ)) ≤ ((n / (8 * L) : ℕ) : ℝ) := by
        have h2 : (n : ℝ) / (16 * (L : ℝ)) = (1 / 2 : ℝ) * ((n : ℝ) / (8 * (L : ℝ))) := by ring
        linarith
      exact (div_le_div_of_nonneg_left hn_pos.le (by positivity) (by linarith)).trans hhalf
    have hd_lo : (min n d : ℝ) / (32 * Real.log (n : ℝ)) ≤ (d : ℝ) := by
      calc (min n d : ℝ) / (32 * Real.log (n : ℝ))
          ≤ (d : ℝ) / (32 * Real.log (n : ℝ)) :=
            div_le_div_of_nonneg_right hmin_le_d (by linarith)
        _ ≤ (d : ℝ) / 1 := div_le_div_of_nonneg_left (Nat.cast_nonneg d) zero_lt_one (by linarith)
        _ = (d : ℝ) := div_one _
    have hn_lo : (min n d : ℝ) / (32 * Real.log (n : ℝ)) ≤ ((n / (8 * L) : ℕ) : ℝ) :=
      (div_le_div_of_nonneg_right hmin_le_n (by linarith)).trans hdiv_nat_lo
    change (min n d : ℝ) / (32 * Real.log (n : ℝ)) ≤ ((min d (n / (8 * L)) : ℕ) : ℝ)
    rw [Nat.cast_min]
    exact le_min hd_lo hn_lo
  have hpk_ratio : 78 * S ^ ((1 : ℝ) / 51) ≤ (p : ℝ) / (k : ℝ) := by
    have hmin_eq : (min n d : ℝ) = ε⁻¹ ^ 2 * S := by
      dsimp [S]; have hne : ε ≠ 0 := hε₀.ne'; field_simp
    have hp_lo' : ε⁻¹ ^ 2 * S / (32 * Real.log (n : ℝ)) ≤ (p : ℝ) := hmin_eq ▸ hp_real_lo
    calc 78 * S ^ ((1 : ℝ) / 51)
        ≤ (2500 / 32 : ℝ) * (S / Real.log (n : ℝ)) := by
            have hpos_rp : 0 < S ^ ((1 : ℝ) / 51) := Real.rpow_pos_of_pos hS_pos _
            exact (mul_le_mul_of_nonneg_right (by norm_num) hpos_rp.le).trans
              (mul_le_mul_of_nonneg_left hS_div_log (by norm_num))
      _ = (ε⁻¹ ^ 2 * S / (32 * Real.log (n : ℝ))) / ((1 / 2500 : ℝ) * ε⁻¹ ^ 2) := by
            have hne : ε ≠ 0 := hε₀.ne'; field_simp
      _ ≤ (p : ℝ) / (k : ℝ) := div_le_div₀ (Nat.cast_nonneg p) hp_lo' hk_pos hk_hi
  have hpk_gt_78000 : 78000 < (p : ℝ) / (k : ℝ) := by linarith only [hS_rpow_gt, hpk_ratio]
  have hkp : k ≤ p := by
    have h1 : 1 < (p : ℝ) / (k : ℝ) := by linarith only [hpk_gt_78000]
    exact Nat.le_of_lt (Nat.cast_lt.mp ((one_lt_div hk_pos).mp h1))
  have hlog_pk : (1 / 51 : ℝ) * Real.log S ≤ Real.log ((p : ℝ) / (k : ℝ)) := by
    have hpos_rp : 0 < S ^ ((1 : ℝ) / 51) := Real.rpow_pos_of_pos hS_pos _
    have hge : S ^ ((1 : ℝ) / 51) ≤ (p : ℝ) / (k : ℝ) := by linarith only [hpos_rp, hpk_ratio]
    simpa [Real.log_rpow hS_pos] using Real.log_le_log hpos_rp hge
  have hk_log_pk : (1 / 255000 : ℝ) * (ε⁻¹ ^ 2 * Real.log S) ≤
      (k : ℝ) * Real.log ((p : ℝ) / (k : ℝ)) := by
    have hlogS_pos : 0 < Real.log S := Real.log_pos hS_gt1
    calc (1 / 255000 : ℝ) * (ε⁻¹ ^ 2 * Real.log S)
        = ((1 / 5000 : ℝ) * ε⁻¹ ^ 2) * ((1 / 51 : ℝ) * Real.log S) := by ring
      _ ≤ (k : ℝ) * Real.log ((p : ℝ) / (k : ℝ)) :=
          mul_le_mul hk_lo hlog_pk (by positivity) hk_pos.le
  have h2r_le_choose : 2 * r ≤ p.choose k := by
    have h3log : 3 * Real.log (n : ℝ) < (k : ℝ) * Real.log ((p : ℝ) / (k : ℝ)) := by
      have hgt : (1 / 255000 : ℝ) * (1000000 * Real.log (n : ℝ)) <
          (1 / 255000 : ℝ) * (ε⁻¹ ^ 2 * Real.log S) :=
        mul_lt_mul_of_pos_left hregime_log (by norm_num)
      have h3 : 3 * Real.log (n : ℝ) ≤ (1 / 255000 : ℝ) * (1000000 * Real.log (n : ℝ)) := by
        have hcoeff : (3 : ℝ) ≤ (1 / 255000 : ℝ) * 1000000 := by norm_num
        calc 3 * Real.log (n : ℝ)
            ≤ ((1 / 255000 : ℝ) * 1000000) * Real.log (n : ℝ) :=
              mul_le_mul_of_nonneg_right hcoeff (by linarith only [hlog_gt2])
          _ = (1 / 255000 : ℝ) * (1000000 * Real.log (n : ℝ)) := by ring
      exact (h3.trans_lt hgt).trans_le hk_log_pk
    have hexp_lt := Real.exp_lt_exp.mpr h3log
    have hlhs : Real.exp (3 * Real.log (n : ℝ)) = (n : ℝ) ^ 3 := by
      rw [show (3 : ℝ) * Real.log (n : ℝ) = ((3 : ℕ) : ℝ) * Real.log (n : ℝ) by norm_num,
        Real.exp_natCast_mul, Real.exp_log hn_pos]
    have hrhs : Real.exp ((k : ℝ) * Real.log ((p : ℝ) / (k : ℝ))) =
        ((p : ℝ) / (k : ℝ)) ^ k := by
      have hpk_pos : 0 < (p : ℝ) / (k : ℝ) := by linarith only [hpk_gt_78000]
      rw [Real.exp_natCast_mul, Real.exp_log hpk_pos]
    rw [hlhs, hrhs] at hexp_lt
    have hchoose_ge : ((p : ℝ) / (k : ℝ)) ^ k ≤ (p.choose k : ℝ) :=
      div_pow_le_choose (by omega) hkp
    have h2n_nat : 2 * r ≤ n ^ 3 := by
      have hn_sq : 81 ≤ n ^ 2 := by nlinarith only [hn9]
      calc 2 * r ≤ 2 * n := by omega
        _ ≤ n ^ 2 * n := by nlinarith only [hn_sq]
        _ = n ^ 3 := by ring
    have h2n_le : (2 : ℝ) * (r : ℝ) ≤ (n : ℝ) ^ 3 := by exact_mod_cast h2n_nat
    have h2r_lt : ((2 * r : ℕ) : ℝ) < (p.choose k : ℝ) := by
      push_cast
      exact h2n_le.trans_lt (hexp_lt.trans_le hchoose_ge)
    exact (Nat.cast_lt.mp h2r_lt).le
  exact ⟨k, p, r, hk_ge_400, h50ε_le1, hε_sqrt_k, hsqrt_sep, hpd, hn_sum, hr_ge1,
    h3p_log_le_r, hpk_gt_78000, hkp, h2r_le_choose, hk_log_pk⟩

/-- Encoding a `(1 + ε)`-distortion map `lnFinset → ℝ^m` into a threshold-separating codeword of
the quantized `ℓ_∞` subspace-cube code. -/
private lemma exists_separating_codeword_of_distortion
    {d p r k m K : ℕ} (hpd : p ≤ d) (hk : 1 ≤ k) {ε : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (hε_sqrt_k : ε * Real.sqrt (k : ℝ) ≤ 1 / 50)
    (decode : Fin K → Fin r → Fin p → ℝ)
    (hcode : ∀ (T : (Fin m → ℝ) →ₗ[ℝ] (Fin p → ℝ)) (u : Fin r → Fin p → ℝ),
      (∀ j : Fin r, u j ∈ LinearMap.range T ∧ ∀ i : Fin p, |u j i| ≤ 1) →
      ∃ code : Fin K, ∀ j : Fin r, ∀ i : Fin p, |u j i - decode code j i| ≤ 3 / 20)
    (A : Fin r → Finset (Fin p)) (hcard : ∀ j, (A j).card = k)
    {f : lnFinset hpd A → EuclideanSpace ℝ (Fin m)}
    (hf : IsBiLipschitzDistortion (1 + ε) f) :
    ∃ code : Fin K, ∀ j : Fin r, ∀ i : Fin p,
      (i ∈ A j → (1 / 4 : ℝ) < decode code j i) ∧
      (i ∉ A j → decode code j i < 1 / 4) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  obtain ⟨g₀, hg₀⟩ := hf.exists_normalized
  let X_A := lnFinset hpd A
  have hz₀_mem : (0 : EuclideanSpace ℝ (Fin d)) ∈ X_A :=
    Finset.mem_image.mpr ⟨Sum.inl (), Finset.mem_univ _, rfl⟩
  let z₀ : X_A := ⟨0, hz₀_mem⟩
  let g : X_A → EuclideanSpace ℝ (Fin m) := fun x ↦ g₀ x - g₀ z₀
  have hg_dist : ∀ x y : X_A,
      ‖x.val - y.val‖ ≤ ‖g x - g y‖ ∧ ‖g x - g y‖ ≤ (1 + ε) * ‖x.val - y.val‖ := by
    intro x y
    have hsub : g x - g y = g₀ x - g₀ y := sub_sub_sub_cancel_right (g₀ x) (g₀ y) (g₀ z₀)
    rw [hsub, ← dist_eq_norm, ← dist_eq_norm]
    exact hg₀ x y
  have hg_norm : ∀ x : X_A, ‖x.val‖ ≤ ‖g x‖ ∧ ‖g x‖ ≤ (1 + ε) * ‖x.val‖ := fun x ↦ by
    simpa [g, z₀] using hg_dist x z₀
  let bPt : Fin p → X_A := fun i ↦
    ⟨lnBasisVec hpd i, Finset.mem_image.mpr ⟨Sum.inr (Sum.inl i), Finset.mem_univ _, rfl⟩⟩
  let sPt : Fin r → X_A := fun j ↦
    ⟨lnSparseVec hpd (A j), Finset.mem_image.mpr ⟨Sum.inr (Sum.inr j), Finset.mem_univ _, rfl⟩⟩
  have hinner_approx : ∀ (j : Fin r) (i : Fin p),
      |⟪g (bPt i), g (sPt j)⟫ -
        (if i ∈ A j then 1 / Real.sqrt (k : ℝ) else 0)| ≤ 6 * ε := by
    intro j i
    have hne_j : (A j).Nonempty := Finset.card_pos.mp (by rw [hcard j]; omega)
    have hpol := abs_inner_sub_le_of_norm_expansion hε₀.le hε₁
      (by rw [norm_lnBasisVec]) (by rw [norm_lnSparseVec hpd hne_j])
      (hg_norm (bPt i)) (hg_norm (sPt j)) (hg_dist (bPt i) (sPt j))
    rwa [inner_lnBasisVec_lnSparseVec, hcard j] at hpol
  let T : (Fin m → ℝ) →ₗ[ℝ] (Fin p → ℝ) := innerDecodeMap (fun i ↦ g (bPt i))
  let w : Fin r → (Fin m → ℝ) := fun j ↦ ((Real.sqrt (k : ℝ) / 2) • g (sPt j)).ofLp
  let u : Fin r → Fin p → ℝ := fun j ↦ T (w j)
  have hu_err : ∀ (j : Fin r) (i : Fin p),
      |u j i - (if i ∈ A j then (1 / 2 : ℝ) else 0)| ≤ 3 / 50 := by
    intro j i
    have hsqrt_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
    have hu_eq : u j i = (Real.sqrt (k : ℝ) / 2) * ⟪g (bPt i), g (sPt j)⟫ := by
      change ⟪g (bPt i), (Real.sqrt (k : ℝ) / 2) • g (sPt j)⟫ = _
      rw [inner_smul_right]
    have htarget_eq :
        (if i ∈ A j then (1 / 2 : ℝ) else 0) =
          (Real.sqrt (k : ℝ) / 2) * (if i ∈ A j then 1 / Real.sqrt (k : ℝ) else 0) := by
      split_ifs
      · have hne : Real.sqrt (k : ℝ) ≠ 0 := hsqrt_pos.ne'; field_simp
      · ring
    rw [hu_eq, htarget_eq, ← mul_sub, abs_mul, abs_of_pos (half_pos hsqrt_pos)]
    calc (Real.sqrt (k : ℝ) / 2) *
          |⟪g (bPt i), g (sPt j)⟫ - (if i ∈ A j then 1 / Real.sqrt (k : ℝ) else 0)|
        ≤ (Real.sqrt (k : ℝ) / 2) * (6 * ε) :=
          mul_le_mul_of_nonneg_left (hinner_approx j i) (half_pos hsqrt_pos).le
      _ = 3 * (ε * Real.sqrt (k : ℝ)) := by ring
      _ ≤ 3 * (1 / 50) := mul_le_mul_of_nonneg_left hε_sqrt_k (by norm_num)
      _ = 3 / 50 := by norm_num
  have hu_adm : ∀ j : Fin r, u j ∈ LinearMap.range T ∧ ∀ i : Fin p, |u j i| ≤ 1 := by
    intro j
    refine ⟨⟨w j, rfl⟩, fun i ↦ abs_le.mpr ?_⟩
    have herr := hu_err j i
    split_ifs at herr <;> constructor <;> linarith [abs_le.mp herr]
  obtain ⟨code, hdec⟩ := hcode T u hu_adm
  refine ⟨code, fun j i ↦ ⟨fun hi_mem ↦ ?_, fun hi_not ↦ ?_⟩⟩
  · have h1 := hu_err j i; simp only [hi_mem, ↓reduceIte] at h1
    linarith [(abs_le.mp h1).1, (abs_le.mp (hdec j i)).2]
  · have h1 := hu_err j i; simp only [hi_not, ↓reduceIte] at h1
    linarith [(abs_le.mp h1).2, (abs_le.mp (hdec j i)).1]

private lemma mStar_ge_tenth_k_log_of_descFactorial_le
    {n p r k mStar K : ℕ} (hn9 : 9 ≤ n) (hr_ge1 : 1 ≤ r) (hk_ge_400 : 400 ≤ k)
    (hkp : k ≤ p) (h2r_le_choose : 2 * r ≤ p.choose k) (hmStar_le_n : mStar ≤ n)
    (h3p_log_le_r : 3 * (p : ℝ) * Real.log (n : ℝ) ≤ (r : ℝ))
    (hpk_gt_78000 : 78000 < (p : ℝ) / (k : ℝ))
    (hcard_le_K : (p.choose k).descFactorial r ≤ K)
    (hK_real : (K : ℝ) ≤ ((40 * mStar + 1 : ℕ) : ℝ) ^ (p * mStar) * (41 : ℝ) ^ (r * mStar)) :
    (1 / 10 : ℝ) * ((k : ℝ) * Real.log ((p : ℝ) / (k : ℝ))) ≤ (mStar : ℝ) := by
  let C : ℕ := p.choose k
  have hpk_pos : 0 < (p : ℝ) / (k : ℝ) := by linarith only [hpk_gt_78000]
  have hdesc_real : (((p : ℝ) / (k : ℝ)) ^ k / 2) ^ r ≤ (K : ℝ) := by
    have hnat_lo : (C - r) ^ r ≤ K := (sub_pow_le_descFactorial C r).trans hcard_le_K
    have hC_sub : (C : ℝ) / 2 ≤ ((C - r : ℕ) : ℝ) := by
      have hcast : (C : ℝ) ≤ 2 * ((C - r : ℕ) : ℝ) := by exact_mod_cast (by omega : C ≤ 2 * (C - r))
      linarith
    have hpk_le_C : ((p : ℝ) / (k : ℝ)) ^ k / 2 ≤ ((C - r : ℕ) : ℝ) := by
      linarith [div_pow_le_choose (by omega) hkp]
    have hpow_le : (((p : ℝ) / (k : ℝ)) ^ k / 2) ^ r ≤ (((C - r) ^ r : ℕ) : ℝ) := by
      rw [Nat.cast_pow]
      exact pow_le_pow_left₀ (by positivity) hpk_le_C r
    exact hpow_le.trans (by exact_mod_cast hnat_lo)
  have hK_le_exp : (K : ℝ) ≤ Real.exp (5 * (r : ℝ) * (mStar : ℝ)) := by
    have h40_le_n3 : 40 * mStar + 1 ≤ n ^ 3 := by
      have hn_sq : 81 ≤ n ^ 2 := by nlinarith only [hn9]
      calc 40 * mStar + 1 ≤ 41 * n := by omega
        _ ≤ n ^ 2 * n := by nlinarith only [hn_sq]
        _ = n ^ 3 := by ring
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have h40_exp : ((40 * mStar + 1 : ℕ) : ℝ) ≤ Real.exp (3 * Real.log (n : ℝ)) := by
      have hcast : ((40 * mStar + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ 3 := by exact_mod_cast h40_le_n3
      refine hcast.trans_eq ?_
      rw [show (3 : ℝ) * Real.log (n : ℝ) = ((3 : ℕ) : ℝ) * Real.log (n : ℝ) by norm_num,
        Real.exp_natCast_mul, Real.exp_log hn_pos]
    have hterm1 : ((40 * mStar + 1 : ℕ) : ℝ) ^ (p * mStar) ≤ Real.exp ((r : ℝ) * (mStar : ℝ)) := by
      calc ((40 * mStar + 1 : ℕ) : ℝ) ^ (p * mStar)
          ≤ (Real.exp (3 * Real.log (n : ℝ))) ^ (p * mStar) :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) h40_exp _
        _ = Real.exp ((3 * (p : ℝ) * Real.log (n : ℝ)) * (mStar : ℝ)) := by
            rw [← Real.exp_natCast_mul]; push_cast; ring_nf
        _ ≤ Real.exp ((r : ℝ) * (mStar : ℝ)) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h3p_log_le_r (Nat.cast_nonneg mStar))
    have hterm2 : (41 : ℝ) ^ (r * mStar) ≤ Real.exp (4 * (r : ℝ) * (mStar : ℝ)) := by
      calc (41 : ℝ) ^ (r * mStar)
          ≤ (Real.exp 4) ^ (r * mStar) := pow_le_pow_left₀ (by norm_num) forty_one_le_exp_four _
        _ = Real.exp (4 * (r : ℝ) * (mStar : ℝ)) := by
            rw [← Real.exp_natCast_mul]; push_cast; ring_nf
    calc (K : ℝ)
        ≤ ((40 * mStar + 1 : ℕ) : ℝ) ^ (p * mStar) * (41 : ℝ) ^ (r * mStar) := hK_real
      _ ≤ Real.exp ((r : ℝ) * (mStar : ℝ)) * Real.exp (4 * (r : ℝ) * (mStar : ℝ)) :=
          mul_le_mul hterm1 hterm2 (by positivity) (Real.exp_pos _).le
      _ = Real.exp (5 * (r : ℝ) * (mStar : ℝ)) := by rw [← Real.exp_add]; ring_nf
  have hlog_cmp :
      Real.log ((((p : ℝ) / (k : ℝ)) ^ k / 2) ^ r) ≤ 5 * (r : ℝ) * (mStar : ℝ) :=
    (Real.log_le_iff_le_exp (by positivity)).mpr (hdesc_real.trans hK_le_exp)
  rw [Real.log_pow] at hlog_cmp
  have hlog_base :
      (1 / 2 : ℝ) * (k : ℝ) * Real.log ((p : ℝ) / (k : ℝ)) ≤
        Real.log (((p : ℝ) / (k : ℝ)) ^ k / 2) := by
    rw [Real.log_div (pow_pos hpk_pos k).ne' (by norm_num), Real.log_pow]
    have hlog_pk_ge1 : 1 ≤ Real.log ((p : ℝ) / (k : ℝ)) := by
      rw [Real.le_log_iff_exp_le hpk_pos]
      linarith only [hpk_gt_78000, exp_one_lt_three]
    have hk400 : (400 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge_400
    nlinarith only [log_two_le_one, hlog_pk_ge1, hk400]
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_ge1
  have hmul_r := (mul_le_mul_of_nonneg_left hlog_base hr_pos.le).trans hlog_cmp
  nlinarith only [hr_pos, hmul_r]

/-- Core combinatorial counting contradiction in the asymptotic Larsen–Nelson regime. -/
private lemma exists_hard_subset_asymptotic
    {n d : ℕ} (hn9 : 9 ≤ n) (hd9 : 9 ≤ d) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2)
    (hlog_gt2 : 2 < Real.log (n : ℝ))
    (hlog : (Real.log (n : ℝ)) ^ ((51 : ℝ) / 50) ≤ ε ^ 2 * (min n d : ℝ))
    (hregime_log : 1000000 * Real.log (n : ℝ) <
      ε⁻¹ ^ 2 * Real.log (ε ^ 2 * (min n d : ℝ)))
    (hS_gt1 : 1 < ε ^ 2 * (min n d : ℝ))
    (hS_rpow_gt : 1024 < (ε ^ 2 * (min n d : ℝ)) ^ ((1 : ℝ) / 51))
    {c₀ : ℝ} (hc₀_le : c₀ ≤ 1 / 4000000) :
    ∃ X : Finset (EuclideanSpace ℝ (Fin d)),
      X.card = n ∧
      aspectRatio X ≤ 16 * ε⁻¹ ∧
      ∀ ⦃m : ℕ⦄ (f : X → EuclideanSpace ℝ (Fin m)),
        IsBiLipschitzDistortion (1 + ε) f →
          c₀ * ε⁻¹ ^ 2 * Real.log (ε ^ 2 * (min n d : ℝ)) ≤ (m : ℝ) := by
  classical
  set S : ℝ := ε ^ 2 * (min n d : ℝ)
  have hS_pos : 0 < S := zero_lt_one.trans hS_gt1
  have hlogS_pos : 0 < Real.log S := Real.log_pos hS_gt1
  obtain ⟨k, p, r, hk_ge_400, h50ε_le1, hε_sqrt_k, hsqrt_sep, hpd, hn_sum, hr_ge1,
    h3p_log_le_r, hpk_gt_78000, hkp, h2r_le_choose, hk_log_pk⟩ :=
    asymptotic_param_calibration hn9 hd9 hε₀ hε₁ hlog_gt2 hlog hregime_log hS_gt1 hS_rpow_gt
  let Subsets : Type := {B : Finset (Fin p) // B ∈ (Finset.univ : Finset (Fin p)).powersetCard k}
  have hcard_Emb : Fintype.card (Fin r ↪ Subsets) = (p.choose k).descFactorial r := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin]
  have hEmb_nonempty : Nonempty (Fin r ↪ Subsets) := by
    refine Fintype.card_pos_iff.mp ?_
    rw [hcard_Emb]
    exact Nat.descFactorial_pos.mpr (by omega)
  let B_target : ℝ := c₀ * ε⁻¹ ^ 2 * Real.log S
  by_cases hB1 : B_target ≤ 1
  · obtain ⟨A₀⟩ := hEmb_nonempty
    have hcardA₀ : ∀ j : Fin r, ((A₀ j).val).card = k := fun j ↦
      (Finset.mem_powersetCard.mp (A₀ j).property).2
    have hinjA₀ : Function.Injective (fun j : Fin r ↦ (A₀ j).val) := fun j₁ j₂ h ↦
      A₀.injective (Subtype.ext h)
    obtain ⟨hX_card, hX_asp⟩ :=
      lnFinset_card_and_aspectRatio (by omega) hn_sum hpd (by omega) hε₀ h50ε_le1 hsqrt_sep
        (fun j ↦ (A₀ j).val) hcardA₀ hinjA₀
    refine ⟨lnFinset hpd (fun j ↦ (A₀ j).val), hX_card, hX_asp, ?_⟩
    intro m f hf
    have hntX : Nontrivial (lnFinset hpd (fun j ↦ (A₀ j).val)) := by
      refine Fintype.one_lt_card_iff_nontrivial.mp ?_
      rw [Fintype.card_coe, hX_card]; omega
    obtain ⟨x₁, x₂, hx_ne⟩ := exists_pair_ne (lnFinset hpd (fun j ↦ (A₀ j).val))
    have hfx_ne : f x₁ ≠ f x₂ := hf.injective.ne hx_ne
    have hm_pos : 1 ≤ m := by
      by_contra! hm0
      interval_cases m
      exact hfx_ne (Subsingleton.elim _ _)
    exact hB1.trans (by exact_mod_cast hm_pos)
  · push Not at hB1
    let mStar : ℕ := ⌈B_target⌉₊ - 1
    have hceil_gt1 : 1 < ⌈B_target⌉₊ := Nat.lt_ceil.mpr (by simpa using hB1)
    have hmStar_ge1 : 1 ≤ mStar := by omega
    have hmStar_lt_B : (mStar : ℝ) < B_target := Nat.lt_ceil.mp (by omega : mStar < ⌈B_target⌉₊)
    have hmStar_le_n : mStar ≤ n := by
      have hS_le_eps_n : S ≤ ε ^ 2 * (n : ℝ) :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
      have hinv_S_le_n : ε⁻¹ ^ 2 * S ≤ (n : ℝ) := by
        calc ε⁻¹ ^ 2 * S ≤ ε⁻¹ ^ 2 * (ε ^ 2 * (n : ℝ)) :=
              mul_le_mul_of_nonneg_left hS_le_eps_n (by positivity)
          _ = (n : ℝ) := by have hne : ε ≠ 0 := hε₀.ne'; field_simp
      have hlogS_le_S : Real.log S ≤ S :=
        (Real.log_le_sub_one_of_pos hS_pos).trans (by linarith only [hS_pos])
      have hB_le_n : B_target ≤ (n : ℝ) := by
        calc B_target = c₀ * (ε⁻¹ ^ 2 * Real.log S) := by ring
          _ ≤ 1 * (ε⁻¹ ^ 2 * S) :=
              mul_le_mul (hc₀_le.trans (by norm_num))
                (mul_le_mul_of_nonneg_left hlogS_le_S (by positivity))
                (by positivity) zero_le_one
          _ ≤ (n : ℝ) := by linarith only [hinv_S_le_n]
      exact (Nat.cast_lt.mp (hmStar_lt_B.trans_le hB_le_n)).le
    have hexists_hard_A :
        ∃ A : Fin r ↪ Subsets,
          ¬ ∃ f : lnFinset hpd (fun j ↦ (A j).val) → EuclideanSpace ℝ (Fin mStar),
              IsBiLipschitzDistortion (1 + ε) f := by
      by_contra! hall_embed
      obtain ⟨K, decode, -, hK_real, hcode⟩ :=
        exists_linf_subspace_cube_code (p := p) (m := mStar) (r := r) hmStar_ge1
      have hexists_code :
          ∀ A : Fin r ↪ Subsets,
            ∃ code : Fin K, ∀ j : Fin r, ∀ i : Fin p,
              (i ∈ (A j).val → (1 / 4 : ℝ) < decode code j i) ∧
              (i ∉ (A j).val → decode code j i < 1 / 4) := fun A ↦ by
        obtain ⟨f, hf⟩ := hall_embed A
        exact exists_separating_codeword_of_distortion hpd (by omega) hε₀ (by linarith) hε_sqrt_k
          decode hcode (fun j ↦ (A j).val)
          (fun j ↦ (Finset.mem_powersetCard.mp (A j).property).2) hf
      choose codeOf hcodeOf using hexists_code
      have hcode_inj : Function.Injective codeOf := by
        intro A₁ A₂ hEq; ext j : 1; apply Subtype.ext; ext i; constructor <;> intro hi
        · by_contra hi₂
          linarith [(hcodeOf A₁ j i).1 hi, hEq ▸ (hcodeOf A₂ j i).2 hi₂]
        · by_contra hi₁
          linarith [hEq ▸ (hcodeOf A₁ j i).2 hi₁, (hcodeOf A₂ j i).1 hi]
      have hcard_le_K : (p.choose k).descFactorial r ≤ K := by
        rw [← hcard_Emb]
        simpa [Fintype.card_fin] using Fintype.card_le_of_injective codeOf hcode_inj
      have hmStar_ge := mStar_ge_tenth_k_log_of_descFactorial_le hn9 hr_ge1 hk_ge_400 hkp
        h2r_le_choose hmStar_le_n h3p_log_le_r hpk_gt_78000 hcard_le_K hK_real
      have hmStar_ge_B : B_target ≤ (mStar : ℝ) := by
        calc B_target = c₀ * (ε⁻¹ ^ 2 * Real.log S) := by ring
          _ ≤ (1 / 4000000 : ℝ) * (ε⁻¹ ^ 2 * Real.log S) :=
              mul_le_mul_of_nonneg_right hc₀_le (by positivity)
          _ ≤ (1 / 2550000 : ℝ) * (ε⁻¹ ^ 2 * Real.log S) :=
              mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
          _ = (1 / 10 : ℝ) * ((1 / 255000 : ℝ) * (ε⁻¹ ^ 2 * Real.log S)) := by ring
          _ ≤ (1 / 10 : ℝ) * ((k : ℝ) * Real.log ((p : ℝ) / (k : ℝ))) :=
              mul_le_mul_of_nonneg_left hk_log_pk (by norm_num)
          _ ≤ (mStar : ℝ) := hmStar_ge
      linarith only [hmStar_lt_B, hmStar_ge_B]
    obtain ⟨A, hA_hard⟩ := hexists_hard_A
    have hcardA : ∀ j : Fin r, ((A j).val).card = k := fun j ↦
      (Finset.mem_powersetCard.mp (A j).property).2
    have hinjA : Function.Injective (fun j : Fin r ↦ (A j).val) := fun j₁ j₂ h ↦
      A.injective (Subtype.ext h)
    obtain ⟨hX_card, hX_asp⟩ :=
      lnFinset_card_and_aspectRatio (by omega) hn_sum hpd (by omega) hε₀ h50ε_le1 hsqrt_sep
        (fun j ↦ (A j).val) hcardA hinjA
    refine ⟨lnFinset hpd (fun j ↦ (A j).val), hX_card, hX_asp, ?_⟩
    intro m f hf
    by_contra! hm_lt
    have hm_lt_ceil : m < ⌈B_target⌉₊ := Nat.lt_ceil.mpr hm_lt
    have hm_le_mStar : m ≤ mStar := by omega
    let pad := euclideanZeroPad hm_le_mStar
    obtain ⟨c, hc, hbounds⟩ := hf
    refine hA_hard ⟨fun x ↦ pad (f x), c, hc, fun x y ↦ ?_⟩
    simpa [pad, LinearIsometry.dist_map] using hbounds x y

end HardFamily

/-! ### 5. Larsen–Nelson Optimality Theorem -/

section MainTheorems

/-- **Larsen–Nelson Optimality Theorem for Johnson–Lindenstrauss Dimension Reduction**:
there exists an explicit universal constant `c₀ > 0` such that for all integers `n, d ≥ 2` and
every distortion parameter `0 < ε < 1 / 2` satisfying `2 ≤ ε ^ 2 * min n d` and
`(Real.log n) ^ (51 / 50) ≤ ε ^ 2 * min n d`, there exists an `n`-point subset
`X ⊆ EuclideanSpace ℝ (Fin d)` of aspect ratio at most `16 * ε⁻¹` for which every map
`f : X → EuclideanSpace ℝ (Fin m)` of bi-Lipschitz distortion at most `1 + ε` satisfies
`c₀ * ε⁻¹ ^ 2 * Real.log (ε ^ 2 * min n d) ≤ m`. -/
theorem larsen_nelson_jl_lower_bound :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ ⦃n d : ℕ⦄, 2 ≤ n → 2 ≤ d →
      ∀ ⦃ε : ℝ⦄, 0 < ε → ε < 1 / 2 →
        2 ≤ ε ^ 2 * (min n d : ℝ) →
        (Real.log (n : ℝ)) ^ ((51 : ℝ) / 50) ≤ ε ^ 2 * (min n d : ℝ) →
          ∃ (X : Finset (EuclideanSpace ℝ (Fin d))),
            X.card = n ∧
            aspectRatio X ≤ 16 * ε⁻¹ ∧
            ∀ ⦃m : ℕ⦄ (f : X → EuclideanSpace ℝ (Fin m)),
              IsBiLipschitzDistortion (1 + ε) f →
                c₀ * ε⁻¹ ^ 2 * Real.log (ε ^ 2 * (min n d : ℝ)) ≤ (m : ℝ) := by
  let M_thr : ℝ := (1024 : ℝ) ^ (51 : ℕ)
  let c₁ : ℝ := 1 / 4000000
  let c₂ : ℝ := 1 / (Real.exp M_thr * 510 + 1)
  let c₀ : ℝ := min c₁ c₂
  have hc₁_pos : 0 < c₁ := by positivity
  have hc₂_pos : 0 < c₂ := by positivity
  have hc₀_pos : 0 < c₀ := lt_min hc₁_pos hc₂_pos
  refine ⟨c₀, hc₀_pos, ?_⟩
  intro n d hn hd ε hε₀ hε₁ hmin hlog
  set S : ℝ := ε ^ 2 * (min n d : ℝ)
  have hε_sq_lt : ε ^ 2 < 1 / 4 := by nlinarith
  have hmin_pos : 0 < (min n d : ℝ) := lt_min (by exact_mod_cast (by omega : 0 < n))
    (by exact_mod_cast (by omega : 0 < d))
  have h8_lt : 8 < (min n d : ℝ) := by
    have hlt : 2 < (1 / 4 : ℝ) * (min n d : ℝ) :=
      hmin.trans_lt (mul_lt_mul_of_pos_right hε_sq_lt hmin_pos)
    linarith only [hlt]
  obtain ⟨h8_n, h8_d⟩ := lt_min_iff.mp h8_lt
  have hn9 : 9 ≤ n := Nat.succ_le_of_lt (Nat.cast_lt.mp (by exact_mod_cast h8_n))
  have hd9 : 9 ≤ d := Nat.succ_le_of_lt (Nat.cast_lt.mp (by exact_mod_cast h8_d))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_gt2 : 2 < Real.log (n : ℝ) := by
    rw [Real.lt_log_iff_exp_lt hn_pos]
    have hn9_real : (9 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn9
    exact exp_two_lt_nine.trans_le hn9_real
  have hlog_le_S : Real.log (n : ℝ) ≤ S := by
    have h1 : (Real.log (n : ℝ)) ^ (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ ((51 : ℝ) / 50) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hlog_gt2]) (by norm_num)
    rw [Real.rpow_one] at h1
    exact h1.trans hlog
  have hnd_pow4 : (n : ℝ) ≤ (4 : ℝ) ^ d := by
    have hS_le_d : S ≤ (1 / 4 : ℝ) * (d : ℝ) := by
      have hmin_d : (min n d : ℝ) ≤ (d : ℝ) := min_le_right _ _
      calc S = ε ^ 2 * (min n d : ℝ) := rfl
        _ ≤ (1 / 4 : ℝ) * (min n d : ℝ) := mul_le_mul_of_nonneg_right hε_sq_lt.le hmin_pos.le
        _ ≤ (1 / 4 : ℝ) * (d : ℝ) := mul_le_mul_of_nonneg_left hmin_d (by norm_num)
    have hlog_le_4d : Real.log (n : ℝ) ≤ Real.log ((4 : ℝ) ^ d) := by
      rw [Real.log_pow]
      calc Real.log (n : ℝ) ≤ S := hlog_le_S
        _ ≤ (1 / 4 : ℝ) * (d : ℝ) := hS_le_d
        _ = (d : ℝ) * (1 / 4) := by ring
        _ ≤ (d : ℝ) * Real.log 4 :=
            mul_le_mul_of_nonneg_left quarter_le_log_four (Nat.cast_nonneg d)
    have hexp := Real.exp_le_exp.mpr hlog_le_4d
    rwa [Real.exp_log hn_pos, Real.exp_log (by positivity)] at hexp
  obtain ⟨X_vol, hXvol_card, -, hXvol_dist, hXvol_lb⟩ :=
    exists_volumetric_jl_lower_bound (by omega : 1 ≤ n) hnd_pow4
  have hXvol_asp : aspectRatio X_vol ≤ 16 * ε⁻¹ := by
    have hnt : Nontrivial X_vol := by
      refine Fintype.one_lt_card_iff_nontrivial.mp ?_
      rw [Fintype.card_coe, hXvol_card]; omega
    have h8 : aspectRatio X_vol ≤ 2 / (1 / 4 : ℝ) := by
      refine aspectRatio_le_of_bounds (X := X_vol) (by norm_num) ?_ ?_
      · intro x y hxy
        exact (hXvol_dist x.val x.property y.val y.property (Subtype.coe_ne_coe.mpr hxy)).1
      · intro x y hxy
        exact (hXvol_dist x.val x.property y.val y.property (Subtype.coe_ne_coe.mpr hxy)).2
    have h8' : aspectRatio X_vol ≤ 8 := h8.trans_eq (by norm_num)
    have hinv_gt2 : 2 < ε⁻¹ := by
      have hmul := mul_lt_mul_of_pos_right (show 2 * ε < 1 by linarith only [hε₁]) (inv_pos.mpr hε₀)
      rwa [mul_assoc, mul_inv_cancel₀ hε₀.ne', mul_one, one_mul] at hmul
    linarith only [h8', hinv_gt2]
  by_cases hcase1 : ε⁻¹ ^ 2 * Real.log S ≤ 1000000 * Real.log (n : ℝ)
  · refine ⟨X_vol, hXvol_card, hXvol_asp, ?_⟩
    intro m f hf
    have hvol : (1 / 4 : ℝ) * Real.log (n : ℝ) ≤ (m : ℝ) := hXvol_lb f hε₁.le hf
    have hc₀_c₁ : c₀ ≤ c₁ := min_le_left c₁ c₂
    have hlogS_nonneg : 0 ≤ Real.log S := Real.log_nonneg (by linarith only [hmin])
    calc c₀ * ε⁻¹ ^ 2 * Real.log S
        = c₀ * (ε⁻¹ ^ 2 * Real.log S) := by ring
      _ ≤ c₁ * (1000000 * Real.log (n : ℝ)) :=
          mul_le_mul hc₀_c₁ hcase1 (by positivity) hc₁_pos.le
      _ = (1 / 4 : ℝ) * Real.log (n : ℝ) := by dsimp [c₁]; ring
      _ ≤ (m : ℝ) := hvol
  · by_cases hcase2 : S ≤ M_thr
    · refine ⟨X_vol, hXvol_card, hXvol_asp, ?_⟩
      intro m f hf
      have hvol : (1 / 4 : ℝ) * Real.log (n : ℝ) ≤ (m : ℝ) := hXvol_lb f hε₁.le hf
      have hm_gt_half : (1 / 2 : ℝ) < (m : ℝ) := by linarith only [hvol, hlog_gt2]
      have hn_le_exp : (n : ℝ) ≤ Real.exp M_thr :=
        (Real.log_le_iff_le_exp hn_pos).mp (hlog_le_S.trans hcase2)
      have hinv_le : ε⁻¹ ^ 2 ≤ Real.exp M_thr / 2 := by
        have h2_le_eps_n : 2 ≤ ε ^ 2 * (n : ℝ) :=
          hmin.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity))
        have h2_inv : 2 * ε⁻¹ ^ 2 ≤ (n : ℝ) := by
          calc 2 * ε⁻¹ ^ 2 ≤ (ε ^ 2 * (n : ℝ)) * ε⁻¹ ^ 2 :=
                mul_le_mul_of_nonneg_right h2_le_eps_n (by positivity)
            _ = (n : ℝ) := by have hne : ε ≠ 0 := hε₀.ne'; field_simp
        rw [le_div_iff₀ (by norm_num), mul_comm]
        exact h2_inv.trans hn_le_exp
      have hlogS_le : Real.log S ≤ 510 := by
        have h1 : Real.log S ≤ Real.log M_thr :=
          Real.log_le_log (by linarith only [hmin]) hcase2
        have hM_eq : M_thr = ((2 : ℝ) ^ (10 : ℕ)) ^ (51 : ℕ) := by dsimp [M_thr]; norm_num
        rw [hM_eq, Real.log_pow, Real.log_pow] at h1
        push_cast at h1
        linarith only [h1, log_two_le_one]
      have hlogS_nonneg : 0 ≤ Real.log S := Real.log_nonneg (by linarith only [hmin])
      have hprod_le : ε⁻¹ ^ 2 * Real.log S ≤ (Real.exp M_thr / 2) * 510 :=
        mul_le_mul hinv_le hlogS_le hlogS_nonneg (by positivity)
      have hlhs_le_half : c₀ * ε⁻¹ ^ 2 * Real.log S ≤ 1 / 2 := by
        calc c₀ * ε⁻¹ ^ 2 * Real.log S
            = c₀ * (ε⁻¹ ^ 2 * Real.log S) := by ring
          _ ≤ c₂ * ((Real.exp M_thr / 2) * 510) :=
              mul_le_mul (min_le_right c₁ c₂) hprod_le
                (mul_nonneg (by positivity) hlogS_nonneg) hc₂_pos.le
          _ ≤ 1 / 2 := by
              dsimp [c₂]
              rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num)]
              have hring : (Real.exp M_thr / 2) * 510 * 2 = Real.exp M_thr * 510 := by ring
              rw [hring, one_mul]
              exact le_add_of_nonneg_right zero_le_one
      exact hlhs_le_half.trans hm_gt_half.le
    · push Not at hcase1 hcase2
      obtain ⟨hS_gt1, hS_rpow_gt⟩ := rpow_gt_1024_of_threshold_lt hcase2
      exact exists_hard_subset_asymptotic hn9 hd9 hε₀ hε₁ hlog_gt2 hlog hcase1
        hS_gt1 hS_rpow_gt (min_le_left c₁ c₂)

/-- Pointwise parameter specialization of `Metric.larsen_nelson_jl_lower_bound`: for any
`n, d ≥ 2` and `0 < ε < 1 / 2` with `2 ≤ ε ^ 2 * min n d` and
`(Real.log n) ^ (51 / 50) ≤ ε ^ 2 * min n d`, there exist `c₀ > 0` and an `n`-point subset
`X ⊆ EuclideanSpace ℝ (Fin d)` of aspect ratio at most `16 * ε⁻¹` forcing
`c₀ * ε⁻¹ ^ 2 * Real.log (ε ^ 2 * min n d) ≤ m` for every `(1 + ε)`-distortion Euclidean
embedding. -/
theorem exists_larsen_nelson_hard_subset
    {n d : ℕ} (hn : 2 ≤ n) (hd : 2 ≤ d) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2)
    (hmin : 2 ≤ ε ^ 2 * (min n d : ℝ))
    (hlog : (Real.log (n : ℝ)) ^ ((51 : ℝ) / 50) ≤ ε ^ 2 * (min n d : ℝ)) :
    ∃ (c₀ : ℝ) (X : Finset (EuclideanSpace ℝ (Fin d))),
      0 < c₀ ∧
      X.card = n ∧
      aspectRatio X ≤ 16 * ε⁻¹ ∧
      ∀ ⦃m : ℕ⦄ (f : X → EuclideanSpace ℝ (Fin m)),
        IsBiLipschitzDistortion (1 + ε) f →
          c₀ * ε⁻¹ ^ 2 * Real.log (ε ^ 2 * (min n d : ℝ)) ≤ (m : ℝ) := by
  obtain ⟨c₀, hc₀, H⟩ := larsen_nelson_jl_lower_bound
  obtain ⟨X, hcard, hasp, hlb⟩ := H hn hd hε₀ hε₁ hmin hlog
  exact ⟨c₀, X, hc₀, hcard, hasp, hlb⟩

end MainTheorems

/-! ### 6. Concrete Sharpness and Non-Vacuity Witnesses -/

section ConcreteWitnesses

/-- Sharpness of `Metric.dist_sparseUnitVec_ge_of_card_eq` in `EuclideanSpace ℝ (Fin 4)`: the two
distinct `2`-element coordinate subsets `{0, 1}` and `{0, 2}` achieve exact Euclidean separation
`dist (sparseUnitVec {0, 1}) (sparseUnitVec {0, 2}) = Real.sqrt (2 / 2) = 1`. -/
theorem dist_sparseUnitVec_fin4_sharp :
    let B₁ : Finset (Fin 4) := {0, 1}
    let B₂ : Finset (Fin 4) := {0, 2}
    B₁ ≠ B₂ ∧ B₁.card = 2 ∧ B₂.card = 2 ∧
      dist (sparseUnitVec B₁) (sparseUnitVec B₂) = Real.sqrt (2 / (2 : ℝ)) := by
  intro B₁ B₂
  have hne : B₁ ≠ B₂ := by decide
  have hc₁ : B₁.card = 2 := by decide
  have hc₂ : B₂.card = 2 := by decide
  refine ⟨hne, hc₁, hc₂, ?_⟩
  have hB₁_ne : B₁.Nonempty := ⟨0, by decide⟩
  have hB₂_ne : B₂.Nonempty := ⟨0, by decide⟩
  have hinter : (B₁ ∩ B₂).card = 1 := by decide
  have hsq : dist (sparseUnitVec B₁) (sparseUnitVec B₂) ^ 2 = 1 := by
    rw [dist_eq_norm, norm_sub_sq_real, norm_sparseUnitVec hB₁_ne, norm_sparseUnitVec hB₂_ne,
      inner_sparseUnitVec, hc₁, hc₂, hinter]
    have hs2 : Real.sqrt (2 : ℝ) * Real.sqrt (2 : ℝ) = 2 := Real.mul_self_sqrt (by norm_num)
    push_cast
    rw [hs2]
    norm_num
  have hd : dist (sparseUnitVec B₁) (sparseUnitVec B₂) = 1 := by
    rw [← Real.sqrt_sq dist_nonneg, hsq, Real.sqrt_one]
  rw [hd]
  norm_num

private lemma nine_mul_sq_le_two_pow : ∀ K : ℕ, 10 ≤ K → 9 * K ^ 2 ≤ 2 ^ K := by
  intro K hK
  induction K, hK using Nat.le_induction with
  | base => norm_num
  | succ K hK ih =>
    have hstep : 9 * (K + 1) ^ 2 ≤ 2 * (9 * K ^ 2) := by nlinarith
    calc 9 * (K + 1) ^ 2 ≤ 2 * (9 * K ^ 2) := hstep
      _ ≤ 2 * 2 ^ K := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (K + 1) := by rw [pow_succ']

private lemma dyadic_larsen_nelson_bounds {K : ℕ} (hK : 10 ≤ K) :
    2 ≤ 2 ^ K ∧
    2 ≤ (1 / 3 : ℝ) ^ 2 * (min (2 ^ K : ℕ) (2 ^ K : ℕ) : ℝ) ∧
    (Real.log ((2 ^ K : ℕ) : ℝ)) ^ ((51 : ℝ) / 50) ≤
      (1 / 3 : ℝ) ^ 2 * (min (2 ^ K : ℕ) (2 ^ K : ℕ) : ℝ) := by
  set N : ℕ := 2 ^ K
  have h9K : 9 * K ^ 2 ≤ N := nine_mul_sq_le_two_pow K hK
  have h1024 : 1024 ≤ N := by
    calc 1024 = 2 ^ 10 := by norm_num
      _ ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hK
  have hn2 : 2 ≤ N := by omega
  have hmin_bound : 2 ≤ (1 / 3 : ℝ) ^ 2 * (min N N : ℝ) := by
    rw [min_self]
    have hcast : (1024 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h1024
    have hsq : (1 / 3 : ℝ) ^ 2 = 1 / 9 := by norm_num
    rw [hsq]
    linarith
  have hlog_bound :
      (Real.log (N : ℝ)) ^ ((51 : ℝ) / 50) ≤ (1 / 3 : ℝ) ^ 2 * (min N N : ℝ) := by
    rw [min_self]
    have hN_eq : (N : ℝ) = (2 : ℝ) ^ K := by dsimp [N]; push_cast; rfl
    rw [hN_eq, Real.log_pow]
    have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by
      have h10 : (10 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      linarith
    have hlog_nonneg : 0 ≤ (K : ℝ) * Real.log 2 :=
      mul_nonneg (by positivity) (Real.log_nonneg (by norm_num))
    have hrp1 : ((K : ℝ) * Real.log 2) ^ ((51 : ℝ) / 50) ≤ (K : ℝ) ^ ((51 : ℝ) / 50) := by
      refine Real.rpow_le_rpow hlog_nonneg ?_ (by norm_num)
      nlinarith [log_two_le_one, hK_ge1]
    have hrp2 : (K : ℝ) ^ ((51 : ℝ) / 50) ≤ (K : ℝ) ^ (2 : ℕ) := by
      rw [← Real.rpow_ofNat (K : ℝ) 2]
      exact Real.rpow_le_rpow_of_exponent_le hK_ge1 (by norm_num)
    have h9K_real : 9 * (K : ℝ) ^ (2 : ℕ) ≤ (2 : ℝ) ^ K := by
      have hc : 9 * (K : ℝ) ^ (2 : ℕ) ≤ (N : ℝ) := by exact_mod_cast h9K
      rwa [hN_eq] at hc
    rw [show (1 / 3 : ℝ) ^ 2 = 1 / 9 by norm_num]
    linarith only [hrp1, hrp2, h9K_real]
  exact ⟨hn2, hmin_bound, hlog_bound⟩

/-- Explicit infinite dyadic family witnessing joint satisfiability of the hypotheses of
`Metric.larsen_nelson_jl_lower_bound`: for every `K ≥ 10`, `(n = 2 ^ K, d = 2 ^ K, ε = 1 / 3)`
satisfies all hypotheses and yields a `(2 ^ K)`-point subset of `EuclideanSpace ℝ (Fin (2 ^ K))`
with aspect ratio at most `48`. -/
theorem exists_larsen_nelson_hard_subset_pow_two {K : ℕ} (hK : 10 ≤ K) :
    ∃ (c₀ : ℝ) (X : Finset (EuclideanSpace ℝ (Fin (2 ^ K)))),
      0 < c₀ ∧
      X.card = 2 ^ K ∧
      aspectRatio X ≤ 48 ∧
      ∀ ⦃m : ℕ⦄ (f : X → EuclideanSpace ℝ (Fin m)),
        IsBiLipschitzDistortion (4 / 3) f →
          c₀ * 9 * Real.log ((1 / 9 : ℝ) * ((2 ^ K : ℕ) : ℝ)) ≤ (m : ℝ) := by
  obtain ⟨hn2, hmin_bound, hlog_bound⟩ := dyadic_larsen_nelson_bounds hK
  obtain ⟨c₀, X, hc₀, hcard, hasp, hlb⟩ :=
    exists_larsen_nelson_hard_subset hn2 hn2 (ε := 1 / 3) (by norm_num) (by norm_num)
      hmin_bound hlog_bound
  refine ⟨c₀, X, hc₀, hcard, hasp.trans_eq (by norm_num), fun m f hf ↦ ?_⟩
  have hf' : IsBiLipschitzDistortion (1 + (1 / 3 : ℝ)) f := by convert hf using 1; norm_num
  have h := hlb f hf'
  rwa [min_self, show (1 / 3 : ℝ)⁻¹ ^ 2 = 9 by norm_num,
    show (1 / 3 : ℝ) ^ 2 = 1 / 9 by norm_num] at h

/-- Arbitrarily high target-dimension obstruction from `Metric.larsen_nelson_jl_lower_bound`:
for every target dimension `M : ℕ`, there exist `n ≥ 2` and an `n`-point subset
`X ⊆ EuclideanSpace ℝ (Fin n)` with `Metric.aspectRatio X ≤ 48` admitting no `(4 / 3)`-distortion
embedding into `EuclideanSpace ℝ (Fin M)`. -/
theorem exists_hard_subset_not_embeddable_fin (M : ℕ) :
    ∃ (n : ℕ) (X : Finset (EuclideanSpace ℝ (Fin n))),
      2 ≤ n ∧
      X.card = n ∧
      aspectRatio X ≤ 48 ∧
      ∀ f : X → EuclideanSpace ℝ (Fin M), ¬ IsBiLipschitzDistortion (4 / 3) f := by
  obtain ⟨c₀, hc₀, H⟩ := larsen_nelson_jl_lower_bound
  let K : ℕ := max 10 (⌈2 * ((M : ℝ) + 1) / (9 * c₀)⌉₊ + 4)
  have hK10 : 10 ≤ K := le_max_left _ _
  have hK_ceil : ⌈2 * ((M : ℝ) + 1) / (9 * c₀)⌉₊ + 4 ≤ K := le_max_right _ _
  obtain ⟨hn2, hmin_bound, hlog_bound⟩ := dyadic_larsen_nelson_bounds hK10
  obtain ⟨X, hcard, hasp, hlb⟩ :=
    H hn2 hn2 (ε := 1 / 3) (by norm_num) (by norm_num) hmin_bound hlog_bound
  refine ⟨2 ^ K, X, hn2, hcard, hasp.trans_eq (by norm_num), fun f hf ↦ ?_⟩
  have hf' : IsBiLipschitzDistortion (1 + (1 / 3 : ℝ)) f := by convert hf using 1; norm_num
  have hle_M := hlb f hf'
  rw [min_self] at hle_M
  have hpow_ge : (2 : ℝ) ^ (K - 4) ≤ (1 / 3 : ℝ) ^ 2 * ((2 ^ K : ℕ) : ℝ) := by
    have hsplit : K = (K - 4) + 4 := by omega
    rw [Nat.cast_pow, Nat.cast_ofNat, show (1 / 3 : ℝ) ^ 2 = 1 / 9 by norm_num]
    conv_rhs => rw [hsplit, pow_add]
    nlinarith [show (9 : ℝ) ≤ (2 : ℝ) ^ 4 by norm_num,
      show 0 ≤ (2 : ℝ) ^ (K - 4) by positivity]
  have hlog_ge : ((K - 4 : ℕ) : ℝ) / 2 ≤ Real.log ((1 / 3 : ℝ) ^ 2 * ((2 ^ K : ℕ) : ℝ)) := by
    have h1 := Real.log_le_log (by positivity) hpow_ge
    rw [Real.log_pow] at h1
    nlinarith [half_le_log_two, (Nat.cast_nonneg (K - 4) : (0 : ℝ) ≤ (K - 4 : ℕ))]
  have hK4_ge : 2 * ((M : ℝ) + 1) / (9 * c₀) ≤ ((K - 4 : ℕ) : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈2 * ((M : ℝ) + 1) / (9 * c₀)⌉₊ ≤ K - 4))
  have h9c₀ : 0 < 9 * c₀ := by positivity
  have hmul1 : (M : ℝ) + 1 ≤ (9 * c₀) * (((K - 4 : ℕ) : ℝ) / 2) := by
    linarith [(div_le_iff₀ h9c₀).mp hK4_ge]
  have hmul2 := mul_le_mul_of_nonneg_left hlog_ge h9c₀.le
  rw [show c₀ * (1 / 3 : ℝ)⁻¹ ^ 2 = 9 * c₀ by ring_nf] at hle_M
  linarith [hmul1.trans hmul2]

end ConcreteWitnesses

end Metric
