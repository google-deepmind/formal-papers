module

public import PaperLib.Analysis.UnconditionalBasisRigidity.Equivalence
public import Mathlib.Analysis.InnerProductSpace.l2Space

import TauCeti.Analysis.Normed.Module.RademacherSum.Basic

/-!
# Rademacher Orthogonality and Köthe–Toeplitz Rigidity of Hilbert Spaces

This module proves the Köthe–Toeplitz (1934) and Bari–Orlicz rigidity theorem for Hilbert spaces:
1. **Rademacher–Bessel and Rademacher–Riesz bounds**: Rademacher sign averaging via
   `TauCeti.expect_norm_sum_units_smul_sq` gives `√(∑ i ∈ A, ‖b.coord i x‖ ^ 2 * ‖b i‖ ^ 2) ≤
   2 * C * ‖x‖` and `‖∑ i ∈ A, a i • b i‖ ≤ 2 * C * √(∑ i ∈ A, ‖a i‖ ^ 2 * ‖b i‖ ^ 2)` in any
   inner product space over `ℝ` or `ℂ` with `∀ A, ‖b.proj A‖ ≤ C`.
2. **Köthe–Toeplitz `ℓ^2` coordinate isomorphism**: On a Hilbert space `H`, semi-normalized
   unconditional bases satisfy `b.hilbertCoordEquiv hb : H ≃L[𝕜] ℓ^2(β, 𝕜)` (`x ↦ (b.coord i x)`,
   inverse `a ↦ ∑' i, a i • b i`) and `b.IsEquivalent (lp.unconditionalBasis ENNReal.ofNat_ne_top)`.
3. **Hilbert and `ℓ^2` uniqueness and planar witness**: Any two semi-normalized unconditional bases
   of `H` are equivalent (with no `[DecidableEq β]` hypothesis), giving uniqueness and permutative
   uniqueness on `H` and `ℓ^2(β, 𝕜)` alongside the non-orthogonal normalized basis `!₂[1, 0]`,
   `!₂[3 / 5, 4 / 5]` on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `GeneralSchauderBasis.sum_norm_coord_sq_mul_norm_sq_le`,
  `GeneralSchauderBasis.sqrt_sum_norm_coord_sq_mul_norm_sq_le`,
  `GeneralSchauderBasis.norm_sum_smul_sq_le_four_mul_sum`,
  `GeneralSchauderBasis.norm_sum_smul_le_two_mul_sqrt_sum`
- `UnconditionalSchauderBasis.memℓp_coord_two_of_le_norm`,
  `UnconditionalSchauderBasis.norm_coord_lp_two_le_of_le_norm`,
  `UnconditionalSchauderBasis.IsSeminormalized.memℓp_coord_two`,
  `UnconditionalSchauderBasis.summable_smul_of_memℓp_two`,
  `UnconditionalSchauderBasis.norm_tsum_smul_le_of_norm_le`,
  `UnconditionalSchauderBasis.IsSeminormalized.summable_smul_of_memℓp_two`,
  `UnconditionalSchauderBasis.hilbertCoordEquivOfBounds`,
  `UnconditionalSchauderBasis.hilbertCoordEquiv`,
  `UnconditionalSchauderBasis.IsSeminormalized.isEquivalent_lp_two`
- `UnconditionalSchauderBasis.isEquivalent_of_isSeminormalized_hilbert`,
  `NormedSpace.hasUniqueUnconditionalBasis_of_hilbert`,
  `NormedSpace.hasPermutativelyUniqueUnconditionalBasis_of_hilbert`,
  `lp.hasUniqueUnconditionalBasis_two`, `lp.hasPermutativelyUniqueUnconditionalBasis_two`,
  `EuclideanSpace.planarSkewUnconditionalBasis`,
  `EuclideanSpace.isNormalized_planarSkewUnconditionalBasis`,
  `EuclideanSpace.inner_planarSkewUnconditionalBasis_zero_one`,
  `EuclideanSpace.inner_planarSkewUnconditionalBasis_zero_one_ne_zero`,
  `EuclideanSpace.isEquivalent_planarSkewUnconditionalBasis`,
  `exists_nontrivial_hasUniqueUnconditionalBasis_lp_two`
-/

public section

open Finset
open scoped BigOperators ENNReal InnerProductSpace NNReal lp

namespace GeneralSchauderBasis

section HilbertRademacher

variable {β 𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  {L : SummationFilter β}

private lemma sum_attach_norm_smul_sq (A : Finset β) (a : β → 𝕜) (v : β → H) :
    ∑ i : A, ‖a i • v i‖ ^ 2 = ∑ i ∈ A, ‖a i‖ ^ 2 * ‖v i‖ ^ 2 := by
  rw [Finset.univ_eq_attach, ← Finset.sum_attach A (fun i ↦ ‖a i‖ ^ 2 * ‖v i‖ ^ 2)]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [norm_smul, mul_pow]

/-- **Rademacher–Bessel coordinate inequality (squared form).** In an inner product space over `ℝ`
or `ℂ`, `∀ A, ‖b.proj A‖ ≤ C` gives `∑ i ∈ A, ‖b.coord i x‖ ^ 2 * ‖b i‖ ^ 2 ≤ (2 * C * ‖x‖) ^ 2`. -/
theorem sum_norm_coord_sq_mul_norm_sq_le (b : GeneralSchauderBasis β 𝕜 H L) {C : ℝ}
    (hC : ∀ A : Finset β, ‖b.proj A‖ ≤ C) (A : Finset β) (x : H) :
    ∑ i ∈ A, ‖b.coord i x‖ ^ 2 * ‖b i‖ ^ 2 ≤ (2 * C * ‖x‖) ^ 2 := by
  classical
  rw [← sum_attach_norm_smul_sq A (fun i ↦ b.coord i x) b,
    ← TauCeti.expect_norm_sum_units_smul_sq (ι := A) 𝕜 (fun i ↦ b.coord i x • b i)]
  refine Finset.expect_le Finset.univ_nonempty fun ε _ ↦ ?_
  let s : β → ℝ := fun i ↦ if hi : i ∈ A then ((ε ⟨i, hi⟩ : ℤ) : ℝ) else 0
  have hsum : ∑ i : A, ε i • (b.coord i x • b i) = ∑ i ∈ A, (s i : 𝕜) • b.coord i x • b i := by
    rw [Finset.univ_eq_attach, ← Finset.sum_attach A (fun i ↦ (s i : 𝕜) • b.coord i x • b i)]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp [s, i.property, Units.smul_def, ← Int.cast_smul_eq_zsmul 𝕜]
  have hle : ‖∑ i : A, ε i • (b.coord i x • b i)‖ ≤ 2 * C * ‖x‖ := by
    rw [hsum]
    simpa only [mul_one] using b.norm_sum_ofReal_smul_coord_smul_le hC A zero_le_one
      (fun i hi ↦ by
        simp [s, hi, ← Int.cast_abs, Int.isUnit_iff_abs_eq.1 (ε ⟨i, hi⟩).isUnit]) x
  exact pow_le_pow_left₀ (norm_nonneg _) hle 2

/-- **Rademacher–Bessel upper coordinate inequality.** In an inner product space over `ℝ` or `ℂ`,
if `∀ A, ‖b.proj A‖ ≤ C`, then `√(∑ i ∈ A, ‖b.coord i x‖ ^ 2 * ‖b i‖ ^ 2) ≤ 2 * C * ‖x‖`. -/
theorem sqrt_sum_norm_coord_sq_mul_norm_sq_le (b : GeneralSchauderBasis β 𝕜 H L) {C : ℝ}
    (hC : ∀ A : Finset β, ‖b.proj A‖ ≤ C) (A : Finset β) (x : H) :
    √(∑ i ∈ A, ‖b.coord i x‖ ^ 2 * ‖b i‖ ^ 2) ≤ 2 * C * ‖x‖ := by
  have hC0 : 0 ≤ C := by simpa [b.proj_empty] using hC ∅
  exact Real.sqrt_le_iff.mpr ⟨by positivity, b.sum_norm_coord_sq_mul_norm_sq_le hC A x⟩

/-- **Rademacher–Riesz synthesis inequality (squared form).** In an inner product space over `ℝ`
or `ℂ`, `∀ A, ‖b.proj A‖ ≤ C` implies
`‖∑ i ∈ A, a i • b i‖ ^ 2 ≤ (2 * C) ^ 2 * ∑ i ∈ A, ‖a i‖ ^ 2 * ‖b i‖ ^ 2`. -/
theorem norm_sum_smul_sq_le_four_mul_sum (b : GeneralSchauderBasis β 𝕜 H L) {C : ℝ}
    (hC : ∀ A : Finset β, ‖b.proj A‖ ≤ C) (A : Finset β) (a : β → 𝕜) :
    ‖∑ i ∈ A, a i • b i‖ ^ 2 ≤ (2 * C) ^ 2 * ∑ i ∈ A, ‖a i‖ ^ 2 * ‖b i‖ ^ 2 := by
  classical
  rw [← sum_attach_norm_smul_sq A a b,
    ← TauCeti.expect_norm_sum_units_smul_sq (ι := A) 𝕜 (fun i ↦ a i • b i), mul_expect]
  refine Finset.le_expect Finset.univ_nonempty fun ε _ ↦ ?_
  let s : β → ℝ := fun i ↦ if hi : i ∈ A then ((ε ⟨i, hi⟩ : ℤ) : ℝ) else 0
  let y : H := ∑ j : A, ε j • (a j • b j)
  have hy : y = ∑ j ∈ A, ((s j : 𝕜) * a j) • b j := by
    dsimp only [y]
    rw [Finset.univ_eq_attach, ← Finset.sum_attach A (fun j ↦ ((s j : 𝕜) * a j) • b j)]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp [s, j.property, Units.smul_def, ← Int.cast_smul_eq_zsmul 𝕜, mul_smul]
  have hrec : ∑ i ∈ A, a i • b i = ∑ i ∈ A, (s i : 𝕜) • b.coord i y • b i :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [hy, b.coord_sum (fun j ↦ (s j : 𝕜) * a j) hi, smul_smul, ← mul_assoc]
      have hsq : (s i : 𝕜) * (s i : 𝕜) = 1 := by
        simp [s, hi, ← Int.cast_mul]
      rw [hsq, one_mul]
  have hle : ‖∑ i ∈ A, a i • b i‖ ≤ 2 * C * ‖y‖ := by
    rw [hrec]
    simpa only [mul_one] using b.norm_sum_ofReal_smul_coord_smul_le hC A zero_le_one
      (fun i hi ↦ by
        simp [s, hi, ← Int.cast_abs, Int.isUnit_iff_abs_eq.1 (ε ⟨i, hi⟩).isUnit]) y
  exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans_eq (mul_pow _ _ 2)

/-- **Rademacher–Riesz lower synthesis inequality.** In an inner product space over `ℝ` or `ℂ`, if
`∀ A, ‖b.proj A‖ ≤ C`, then `‖∑ i ∈ A, a i • b i‖ ≤ 2 * C * √(∑ i ∈ A, ‖a i‖ ^ 2 * ‖b i‖ ^ 2)`. -/
theorem norm_sum_smul_le_two_mul_sqrt_sum (b : GeneralSchauderBasis β 𝕜 H L) {C : ℝ}
    (hC : ∀ A : Finset β, ‖b.proj A‖ ≤ C) (A : Finset β) (a : β → 𝕜) :
    ‖∑ i ∈ A, a i • b i‖ ≤ 2 * C * √(∑ i ∈ A, ‖a i‖ ^ 2 * ‖b i‖ ^ 2) := by
  have hC0 : 0 ≤ C := by simpa [b.proj_empty] using hC ∅
  have hnonneg : 0 ≤ ∑ i ∈ A, ‖a i‖ ^ 2 * ‖b i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ by positivity
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, Real.sq_sqrt hnonneg]
  exact b.norm_sum_smul_sq_le_four_mul_sum hC A a

end HilbertRademacher

end GeneralSchauderBasis

namespace UnconditionalSchauderBasis

section SynthesisBound

variable {β 𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

private lemma sum_norm_sq_mul_norm_sq_le (b : UnconditionalSchauderBasis β 𝕜 H) {M : ℝ}
    (hupp : ∀ i, ‖b i‖ ≤ M) (A : Finset β) (a : β → 𝕜) :
    ∑ i ∈ A, ‖a i‖ ^ 2 * ‖b i‖ ^ 2 ≤ (∑ i ∈ A, ‖a i‖ ^ 2) * M ^ 2 := by
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hupp i) 2) (sq_nonneg _)

end SynthesisBound

section HilbertRigidity

variable {β 𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

private lemma sum_norm_coord_sq_le_of_le_norm (b : UnconditionalSchauderBasis β 𝕜 H) {δ : ℝ}
    (hδ : 0 < δ) (hlow : ∀ i, δ ≤ ‖b i‖) (A : Finset β) (x : H) :
    ∑ i ∈ A, ‖b.coord i x‖ ^ 2 ≤ (2 * b.nnNormProjBound * δ⁻¹ * ‖x‖) ^ 2 := by
  have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
  rw [← mul_le_mul_iff_left₀ hδ2]
  calc (∑ i ∈ A, ‖b.coord i x‖ ^ 2) * δ ^ 2
      = ∑ i ∈ A, ‖b.coord i x‖ ^ 2 * δ ^ 2 := Finset.sum_mul _ _ _
    _ ≤ ∑ i ∈ A, ‖b.coord i x‖ ^ 2 * ‖b i‖ ^ 2 := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le (hlow i) 2) (sq_nonneg _)
    _ ≤ (2 * b.nnNormProjBound * ‖x‖) ^ 2 :=
        b.sum_norm_coord_sq_mul_norm_sq_le b.norm_proj_le_nnNormProjBound A x
    _ = (2 * b.nnNormProjBound * δ⁻¹ * ‖x‖) ^ 2 * δ ^ 2 := by
        have hne : δ ≠ 0 := hδ.ne'; field_simp

/-- **Köthe–Toeplitz Bessel coordinate membership.** If `0 < δ ≤ ‖b i‖` on a Hilbert space `H`,
then `i ↦ b.coord i x` lies in `ℓ^2(β, 𝕜)` for every `x : H`. -/
theorem memℓp_coord_two_of_le_norm (b : UnconditionalSchauderBasis β 𝕜 H) {δ : ℝ}
    (hδ : 0 < δ) (hlow : ∀ i, δ ≤ ‖b i‖) (x : H) : Memℓp (fun i ↦ b.coord i x) 2 := by
  refine memℓp_gen' (C := (2 * b.nnNormProjBound * δ⁻¹ * ‖x‖) ^ 2) fun A ↦ ?_
  simpa [Real.rpow_two] using b.sum_norm_coord_sq_le_of_le_norm hδ hlow A x

/-- **Köthe–Toeplitz Bessel coordinate norm bound.** Under `0 < δ ≤ ‖b i‖`, the coordinate family
`(b.coord i x)` in `ℓ^2(β, 𝕜)` has norm at most `2 * b.nnnormProjBound * δ⁻¹ * ‖x‖`. -/
theorem norm_coord_lp_two_le_of_le_norm (b : UnconditionalSchauderBasis β 𝕜 H) {δ : ℝ}
    (hδ : 0 < δ) (hlow : ∀ i, δ ≤ ‖b i‖) (x : H) :
    ‖(⟨fun i ↦ b.coord i x, b.memℓp_coord_two_of_le_norm hδ hlow x⟩ : ℓ^2(β, 𝕜))‖ ≤
      2 * b.nnNormProjBound * δ⁻¹ * ‖x‖ := by
  refine lp.norm_le_of_forall_sum_le (by norm_num) (by positivity) fun A ↦ ?_
  simpa [Real.rpow_two] using b.sum_norm_coord_sq_le_of_le_norm hδ hlow A x

/-- For a semi-normalized unconditional Schauder basis `b` of a Hilbert space `H`, every `x : H`
has square-summable basis coordinates `Memℓp (fun i ↦ b.coord i x) 2`. -/
theorem IsSeminormalized.memℓp_coord_two {b : UnconditionalSchauderBasis β 𝕜 H}
    (hb : b.IsSeminormalized) (x : H) : Memℓp (fun i ↦ b.coord i x) 2 := by
  obtain ⟨⟨_, hδ, hlow⟩, _⟩ := GeneralSchauderBasis.isSeminormalized_iff.mp hb
  exact b.memℓp_coord_two_of_le_norm hδ hlow x

/-- **Köthe–Toeplitz Riesz synthesis summability.** If `‖b i‖ ≤ M` on a Hilbert space `H`, then
`∑ i, a i • b i` converges unconditionally in `H` for every `ha : Memℓp a 2`. -/
theorem summable_smul_of_memℓp_two (b : UnconditionalSchauderBasis β 𝕜 H) {M : ℝ}
    (hupp : ∀ i, ‖b i‖ ≤ M) {a : β → 𝕜} (ha : Memℓp a 2) : Summable fun i ↦ a i • b i := by
  rcases isEmpty_or_nonempty β with hβ | ⟨⟨i₀⟩⟩
  · exact Subsingleton.elim (fun i ↦ a i • b i) 0 ▸ summable_zero
  · have hM0 : 0 ≤ M := (b.norm_pos i₀).le.trans (hupp i₀)
    have hsum_a : Summable fun i ↦ ‖a i‖ ^ 2 := by
      simpa [Real.rpow_two] using ha.summable (by norm_num)
    set K : ℝ := 2 * b.nnNormProjBound * M + 1
    have hK : 0 < K := by positivity
    refine summable_iff_vanishing_norm.mpr fun ε hε ↦ ?_
    obtain ⟨A₀, hA₀⟩ :=
      summable_iff_vanishing_norm.mp hsum_a ((ε / K) ^ 2) (sq_pos_of_pos (div_pos hε hK))
    refine ⟨A₀, fun B hB ↦ ?_⟩
    have hB_sum : ∑ i ∈ B, ‖a i‖ ^ 2 < (ε / K) ^ 2 := by
      simpa [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] using hA₀ B hB
    have hB_sqrt : √(∑ i ∈ B, ‖a i‖ ^ 2 * ‖b i‖ ^ 2) ≤ M * √(∑ i ∈ B, ‖a i‖ ^ 2) := by
      rw [← Real.sqrt_sq hM0, ← Real.sqrt_mul (sq_nonneg M), mul_comm (M ^ 2)]
      exact Real.sqrt_le_sqrt (b.sum_norm_sq_mul_norm_sq_le hupp B a)
    calc ‖∑ i ∈ B, a i • b i‖
        ≤ 2 * b.nnNormProjBound * √(∑ i ∈ B, ‖a i‖ ^ 2 * ‖b i‖ ^ 2) :=
          b.norm_sum_smul_le_two_mul_sqrt_sum b.norm_proj_le_nnNormProjBound B a
      _ ≤ 2 * b.nnNormProjBound * (M * √(∑ i ∈ B, ‖a i‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hB_sqrt (by positivity)
      _ ≤ K * √(∑ i ∈ B, ‖a i‖ ^ 2) := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
      _ < K * (ε / K) :=
          mul_lt_mul_of_pos_left ((Real.sqrt_lt' (div_pos hε hK)).mpr hB_sum) hK
      _ = ε := mul_div_cancel₀ ε hK.ne'

/-- **Köthe–Toeplitz Riesz synthesis norm bound.** Under `‖b i‖ ≤ M`, the unconditionally
convergent series `∑' i, a i • b i` has norm at most `2 * b.nnnormProjBound * M * ‖a‖` for every
`a : ℓ^2(β, 𝕜)`. -/
theorem norm_tsum_smul_le_of_norm_le (b : UnconditionalSchauderBasis β 𝕜 H) {M : ℝ}
    (hupp : ∀ i, ‖b i‖ ≤ M) (a : ℓ^2(β, 𝕜)) :
    ‖∑' i, a i • b i‖ ≤ 2 * b.nnNormProjBound * M * ‖a‖ := by
  rcases isEmpty_or_nonempty β with hβ | ⟨⟨i₀⟩⟩
  · simp [lp.eq_zero' a]
  · have hM0 : 0 ≤ M := (b.norm_pos i₀).le.trans (hupp i₀)
    refine le_of_tendsto' (b.summable_smul_of_memℓp_two hupp (lp.memℓp a)).hasSum.norm fun A ↦ ?_
    have ha_le : ∑ i ∈ A, ‖a i‖ ^ 2 ≤ ‖a‖ ^ 2 := by
      simpa [Real.rpow_two] using lp.sum_rpow_le_norm_rpow (by norm_num) a A
    have hA_sqrt : √(∑ i ∈ A, ‖a i‖ ^ 2 * ‖b i‖ ^ 2) ≤ M * ‖a‖ :=
      Real.sqrt_le_iff.mpr ⟨by positivity, (b.sum_norm_sq_mul_norm_sq_le hupp A a).trans
        ((mul_le_mul_of_nonneg_right ha_le (sq_nonneg M)).trans_eq (by ring))⟩
    exact (b.norm_sum_smul_le_two_mul_sqrt_sum b.norm_proj_le_nnNormProjBound A a).trans
      ((mul_le_mul_of_nonneg_left hA_sqrt (by positivity)).trans_eq (by ring))

/-- For a semi-normalized unconditional Schauder basis `b` of a Hilbert space `H`, every
`ha : Memℓp a 2` yields `Summable (fun i ↦ a i • b i)`. -/
theorem IsSeminormalized.summable_smul_of_memℓp_two {b : UnconditionalSchauderBasis β 𝕜 H}
    (hb : b.IsSeminormalized) {a : β → 𝕜} (ha : Memℓp a 2) : Summable fun i ↦ a i • b i := by
  obtain ⟨_, ⟨_, hupp⟩⟩ := GeneralSchauderBasis.isSeminormalized_iff.mp hb
  exact b.summable_smul_of_memℓp_two hupp ha

private noncomputable def hilbertCoordCLM (b : UnconditionalSchauderBasis β 𝕜 H) {δ : ℝ}
    (hδ : 0 < δ) (hlow : ∀ i, δ ≤ ‖b i‖) : H →L[𝕜] ℓ^2(β, 𝕜) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun i ↦ b.coord i x, b.memℓp_coord_two_of_le_norm hδ hlow x⟩
      map_add' := fun x y ↦ by ext i; exact map_add (b.coord i) x y
      map_smul' := fun c x ↦ by ext i; exact map_smul (b.coord i) c x }
    (2 * b.nnNormProjBound * δ⁻¹) (b.norm_coord_lp_two_le_of_le_norm hδ hlow)

private noncomputable def hilbertSynthesisCLM (b : UnconditionalSchauderBasis β 𝕜 H) {M : ℝ}
    (hupp : ∀ i, ‖b i‖ ≤ M) : ℓ^2(β, 𝕜) →L[𝕜] H :=
  LinearMap.mkContinuous
    { toFun := fun a ↦ ∑' i, a i • b i
      map_add' := fun a a' ↦ by
        simp only [FunLike.coe_add, Pi.add_apply, add_smul]
        exact (b.summable_smul_of_memℓp_two hupp (lp.memℓp a)).tsum_add
          (b.summable_smul_of_memℓp_two hupp (lp.memℓp a'))
      map_smul' := fun c a ↦ by
        simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply]
        exact (b.summable_smul_of_memℓp_two hupp (lp.memℓp a)).tsum_const_smul c }
    (max (2 * b.nnNormProjBound * M) 0) fun a ↦
      (b.norm_tsum_smul_le_of_norm_le hupp a).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg a))

/-- **Köthe–Toeplitz coordinate isomorphism (explicit bounds).** Given `0 < δ ≤ ‖b i‖ ≤ M` on an
unconditional Schauder basis `b` of a Hilbert space `H`, `x ↦ (b.coord i x)` is a topological
`𝕜`-linear isomorphism `H ≃L[𝕜] ℓ^2(β, 𝕜)` with inverse `a ↦ ∑' i, a i • b i`. -/
noncomputable def hilbertCoordEquivOfBounds (b : UnconditionalSchauderBasis β 𝕜 H) {δ M : ℝ}
    (hδ : 0 < δ) (hlow : ∀ i, δ ≤ ‖b i‖) (hupp : ∀ i, ‖b i‖ ≤ M) : H ≃L[𝕜] ℓ^2(β, 𝕜) :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    (b.hilbertCoordCLM hδ hlow) (b.hilbertSynthesisCLM hupp)
    (ContinuousLinearMap.ext fun a ↦ by
      ext j
      exact b.coord_eq_of_hasSum (b.summable_smul_of_memℓp_two hupp (lp.memℓp a)).hasSum j
        (by simp))
    (ContinuousLinearMap.ext fun x ↦ (b.expansion x).tsum_eq)

/-- The `i`-th coordinate of `b.hilbertCoordEquivOfBounds hδ hlow hupp x` equals `b.coord i x`. -/
@[simp, grind =] theorem hilbertCoordEquivOfBounds_apply (b : UnconditionalSchauderBasis β 𝕜 H)
    {δ M : ℝ} (hδ : 0 < δ) (hlow : ∀ i, δ ≤ ‖b i‖) (hupp : ∀ i, ‖b i‖ ≤ M) (x : H) (i : β) :
    b.hilbertCoordEquivOfBounds hδ hlow hupp x i = b.coord i x := (rfl)

/-- The inverse of `b.hilbertCoordEquivOfBounds hδ hlow hupp` sends `a : ℓ^2(β, 𝕜)` to
`∑' i, a i • b i`. -/
@[simp, grind =] theorem hilbertCoordEquivOfBounds_symm_apply
    (b : UnconditionalSchauderBasis β 𝕜 H) {δ M : ℝ}
    (hδ : 0 < δ) (hlow : ∀ i, δ ≤ ‖b i‖) (hupp : ∀ i, ‖b i‖ ≤ M) (a : ℓ^2(β, 𝕜)) :
    (b.hilbertCoordEquivOfBounds hδ hlow hupp).symm a = ∑' i, a i • b i := (rfl)

/-- `b.hilbertCoordEquivOfBounds hδ hlow hupp` maps each basis vector `b i` to
`lp.single 2 i 1`. -/
@[simp, grind =] theorem hilbertCoordEquivOfBounds_apply_basis [DecidableEq β]
    (b : UnconditionalSchauderBasis β 𝕜 H) {δ M : ℝ}
    (hδ : 0 < δ) (hlow : ∀ i, δ ≤ ‖b i‖) (hupp : ∀ i, ‖b i‖ ≤ M) (i : β) :
    b.hilbertCoordEquivOfBounds hδ hlow hupp (b i) = lp.single 2 i 1 := by
  ext j; simp [b.ortho, lp.single_apply, Pi.single_apply]

/-- **Köthe–Toeplitz / Bari–Orlicz coordinate isomorphism.** For any semi-normalized unconditional
Schauder basis `b` of a Hilbert space `H` over `ℝ` or `ℂ`, `x ↦ (b.coord i x)` is a topological
`𝕜`-linear isomorphism `H ≃L[𝕜] ℓ^2(β, 𝕜)` with inverse `a ↦ ∑' i, a i • b i`. -/
noncomputable def hilbertCoordEquiv (b : UnconditionalSchauderBasis β 𝕜 H)
    (hb : b.IsSeminormalized) : H ≃L[𝕜] ℓ^2(β, 𝕜) :=
  let h := GeneralSchauderBasis.isSeminormalized_iff.mp hb
  b.hilbertCoordEquivOfBounds h.1.choose_spec.1 h.1.choose_spec.2 h.2.choose_spec

/-- The `i`-th coordinate of `b.hilbertCoordEquiv hb x` equals `b.coord i x`. -/
@[simp, grind =] theorem hilbertCoordEquiv_apply (b : UnconditionalSchauderBasis β 𝕜 H)
    (hb : b.IsSeminormalized) (x : H) (i : β) :
    b.hilbertCoordEquiv hb x i = b.coord i x := (rfl)

/-- The inverse of `b.hilbertCoordEquiv hb` sends `a : ℓ^2(β, 𝕜)` to `∑' i, a i • b i`. -/
@[simp, grind =] theorem hilbertCoordEquiv_symm_apply (b : UnconditionalSchauderBasis β 𝕜 H)
    (hb : b.IsSeminormalized) (a : ℓ^2(β, 𝕜)) :
    (b.hilbertCoordEquiv hb).symm a = ∑' i, a i • b i := (rfl)

/-- `b.hilbertCoordEquiv hb` maps each basis vector `b i` to `lp.single 2 i 1`. -/
@[simp, grind =] theorem hilbertCoordEquiv_apply_basis [DecidableEq β]
    (b : UnconditionalSchauderBasis β 𝕜 H) (hb : b.IsSeminormalized) (i : β) :
    b.hilbertCoordEquiv hb (b i) = lp.single 2 i 1 :=
  b.hilbertCoordEquivOfBounds_apply_basis _ _ _ i

/-- **Köthe–Toeplitz / Bari–Orlicz equivalence with `ℓ^2`.** Every semi-normalized unconditional
Schauder basis of a Hilbert space `H` over `ℝ` or `ℂ` is equivalent to the canonical orthonormal
coordinate basis of `ℓ^2(β, 𝕜)`. -/
theorem IsSeminormalized.isEquivalent_lp_two [DecidableEq β]
    {b : UnconditionalSchauderBasis β 𝕜 H} (hb : b.IsSeminormalized) :
    b.IsEquivalent (lp.unconditionalBasis (ι := β) (𝕜 := 𝕜) (p := 2) ENNReal.ofNat_ne_top) :=
  GeneralSchauderBasis.isEquivalent_def _ _ |>.mpr ⟨b.hilbertCoordEquiv hb, fun i ↦ by simp⟩

/-- **Uniqueness of semi-normalized unconditional bases in Hilbert spaces.** Any two
semi-normalized unconditional Schauder bases `b₁, b₂` of a Hilbert space `H` over `ℝ` or `ℂ`
indexed by `β` are equivalent (requiring no decidable equality on `β`). -/
theorem isEquivalent_of_isSeminormalized_hilbert {b₁ b₂ : UnconditionalSchauderBasis β 𝕜 H}
    (hb₁ : b₁.IsSeminormalized) (hb₂ : b₂.IsSeminormalized) : b₁.IsEquivalent b₂ := by
  classical
  exact (IsSeminormalized.isEquivalent_lp_two hb₁).trans
    (IsSeminormalized.isEquivalent_lp_two hb₂).symm

end HilbertRigidity

end UnconditionalSchauderBasis

namespace NormedSpace

section HilbertUniqueness

variable {β 𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

/-- Every Hilbert space over `ℝ` or `ℂ` has a unique normalized unconditional Schauder basis
indexed by `β` for any index type `β`. -/
theorem hasUniqueUnconditionalBasis_of_hilbert : HasUniqueUnconditionalBasis β 𝕜 H :=
  hasUniqueUnconditionalBasis_def.mpr fun _ _ hb₁ hb₂ ↦
    UnconditionalSchauderBasis.isEquivalent_of_isSeminormalized_hilbert
      hb₁.isSeminormalized hb₂.isSeminormalized

/-- Every Hilbert space over `ℝ` or `ℂ` has a permutatively unique normalized unconditional
Schauder basis indexed by `β` for any index type `β`. -/
theorem hasPermutativelyUniqueUnconditionalBasis_of_hilbert :
    HasPermutativelyUniqueUnconditionalBasis β 𝕜 H :=
  hasUniqueUnconditionalBasis_of_hilbert.hasPermutativelyUniqueUnconditionalBasis

end HilbertUniqueness

end NormedSpace

namespace lp

section TwoUniqueness

variable {β 𝕜 : Type*} [RCLike 𝕜]

/-- `ℓ^2(β, 𝕜)` has a unique normalized unconditional Schauder basis indexed by `β`. -/
theorem hasUniqueUnconditionalBasis_two :
    NormedSpace.HasUniqueUnconditionalBasis β 𝕜 ℓ^2(β, 𝕜) :=
  NormedSpace.hasUniqueUnconditionalBasis_of_hilbert

/-- `ℓ^2(β, 𝕜)` has a permutatively unique normalized unconditional basis indexed by `β`. -/
theorem hasPermutativelyUniqueUnconditionalBasis_two :
    NormedSpace.HasPermutativelyUniqueUnconditionalBasis β 𝕜 ℓ^2(β, 𝕜) :=
  NormedSpace.hasPermutativelyUniqueUnconditionalBasis_of_hilbert

end TwoUniqueness

end lp

namespace EuclideanSpace

/-- Concrete non-orthogonal normalized unconditional Schauder basis of `EuclideanSpace ℝ (Fin 2)`
with `v₀ = (1, 0)` and `v₁ = (3 / 5, 4 / 5)` and biorthogonal coordinates `x 0 - (3 / 4) * x 1`,
`(5 / 4) * x 1`. -/
noncomputable def planarSkewUnconditionalBasis :
    UnconditionalSchauderBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) where
  basis := ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![3 / 5, 4 / 5]]
  coord := ![EuclideanSpace.proj 0 - (3 / 4 : ℝ) • EuclideanSpace.proj 1,
    (5 / 4 : ℝ) • EuclideanSpace.proj 1]
  ortho i j := by fin_cases i <;> fin_cases j <;> norm_num [Pi.single_apply]
  expansion x := by
    set f : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦
      (![EuclideanSpace.proj (𝕜 := ℝ) 0 - (3 / 4 : ℝ) • EuclideanSpace.proj 1,
        (5 / 4 : ℝ) • EuclideanSpace.proj 1] i) x •
      ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![3 / 5, 4 / 5]] i
    have hsum : ∑ i : Fin 2, f i = x := by
      ext k; fin_cases k <;> simp [f, Fin.sum_univ_two] <;> ring
    exact hsum ▸ hasSum_fintype f

/-- Evaluation formula for `planarSkewUnconditionalBasis` on `Fin 2`. -/
theorem planarSkewUnconditionalBasis_def (i : Fin 2) :
    planarSkewUnconditionalBasis i = ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![3 / 5, 4 / 5]] i :=
  (rfl)

/-- The zeroth vector of `planarSkewUnconditionalBasis` is `WithLp.toLp 2 ![1, 0]`. -/
@[simp, grind =] theorem planarSkewUnconditionalBasis_zero :
    planarSkewUnconditionalBasis 0 = WithLp.toLp 2 ![1, 0] := (rfl)

/-- The first vector of `planarSkewUnconditionalBasis` is `WithLp.toLp 2 ![3 / 5, 4 / 5]`. -/
@[simp, grind =] theorem planarSkewUnconditionalBasis_one :
    planarSkewUnconditionalBasis 1 = WithLp.toLp 2 ![3 / 5, 4 / 5] := (rfl)

/-- The zeroth coordinate functional of `planarSkewUnconditionalBasis` evaluates to
`x 0 - (3 / 4) * x 1`. -/
@[simp, grind =] theorem planarSkewUnconditionalBasis_coord_zero (x : EuclideanSpace ℝ (Fin 2)) :
    planarSkewUnconditionalBasis.coord 0 x = x 0 - (3 / 4) * x 1 := (rfl)

/-- The first coordinate functional of `planarSkewUnconditionalBasis` evaluates to
`(5 / 4) * x 1`. -/
@[simp, grind =] theorem planarSkewUnconditionalBasis_coord_one (x : EuclideanSpace ℝ (Fin 2)) :
    planarSkewUnconditionalBasis.coord 1 x = (5 / 4) * x 1 := (rfl)

/-- The planar skew basis `(1, 0)`, `(3 / 5, 4 / 5)` of `EuclideanSpace ℝ (Fin 2)` is normalized. -/
theorem isNormalized_planarSkewUnconditionalBasis : planarSkewUnconditionalBasis.IsNormalized :=
  GeneralSchauderBasis.isNormalized_iff.mpr (Fin.forall_fin_two.mpr
    ⟨by rw [planarSkewUnconditionalBasis_zero, EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num,
      by rw [planarSkewUnconditionalBasis_one, EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num⟩)

/-- The inner product of the two vectors of `planarSkewUnconditionalBasis` equals `3 / 5`. -/
theorem inner_planarSkewUnconditionalBasis_zero_one :
    ⟪planarSkewUnconditionalBasis 0, planarSkewUnconditionalBasis 1⟫_ℝ = 3 / 5 := by
  rw [planarSkewUnconditionalBasis_zero, planarSkewUnconditionalBasis_one, PiLp.inner_apply,
    Fin.sum_univ_two]; norm_num

/-- `planarSkewUnconditionalBasis` is non-orthogonal: `⟪v₀, v₁⟫_ℝ ≠ 0`. -/
theorem inner_planarSkewUnconditionalBasis_zero_one_ne_zero :
    ⟪planarSkewUnconditionalBasis 0, planarSkewUnconditionalBasis 1⟫_ℝ ≠ 0 := by
  rw [inner_planarSkewUnconditionalBasis_zero_one]; norm_num

/-- `planarSkewUnconditionalBasis` is equivalent to the canonical orthonormal unconditional basis
of `EuclideanSpace ℝ (Fin 2)`. -/
theorem isEquivalent_planarSkewUnconditionalBasis :
    planarSkewUnconditionalBasis.IsEquivalent
      (EuclideanSpace.basisFun (Fin 2) ℝ).toHilbertBasis.toUnconditionalSchauderBasis :=
  NormedSpace.hasUniqueUnconditionalBasis_def.mp NormedSpace.hasUniqueUnconditionalBasis_of_hilbert
    _ _ isNormalized_planarSkewUnconditionalBasis
    (GeneralSchauderBasis.isNormalized_iff.mpr fun i ↦ by simp)

end EuclideanSpace

section Witnesses

/-- **Positive non-vacuity witness.** `ℓ^2(ℕ, ℝ)` is nontrivial, admits a normalized unconditional
basis, and satisfies `NormedSpace.HasUniqueUnconditionalBasis ℕ ℝ ℓ^2(ℕ, ℝ)`. -/
theorem exists_nontrivial_hasUniqueUnconditionalBasis_lp_two :
    Nontrivial ℓ^2(ℕ, ℝ) ∧ (∃ b : UnconditionalSchauderBasis ℕ ℝ ℓ^2(ℕ, ℝ), b.IsNormalized) ∧
      NormedSpace.HasUniqueUnconditionalBasis ℕ ℝ ℓ^2(ℕ, ℝ) :=
  ⟨(lp.unconditionalBasis (ι := ℕ) (𝕜 := ℝ) (p := 2) ENNReal.ofNat_ne_top).nontrivial_of_nonempty,
    exists_isNormalized_unconditionalBasis_lp_two, lp.hasUniqueUnconditionalBasis_two⟩

end Witnesses
