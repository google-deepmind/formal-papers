/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.Analysis.Normed.Lp.Basis

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Normed.Module.Bases.Map

/-!
# Monotone Unconditional Schauder Bases, Hilbert Orthogonality, and Choi's Asymptotic Constants

Standard Lean axioms theory for monotone `ℕ`-indexed unconditional Schauder bases, contractive
projections on real inner product spaces, hypothesis-sharpness witnesses, and Choi's exact
asymptotic suppression constants.

## Main definitions

Under `namespace PaperLib.Analysis.Normed.MonotoneBasisSuppression`:
- `IsMonotone`: monotonicity predicate `∀ n : ℕ, ‖b.proj (Finset.range n)‖ ≤ 1` for an
  `ℕ`-indexed unconditional Schauder basis `b`.
- `lpUnconditionalSchauderBasis`: canonical unit-vector unconditional Schauder basis of
  `ℓ^p(ℕ, ℝ)` for `1 ≤ p < ∞`.
- `choiAlpha1`, `choiAlpha2`, `choiSuppressionApprox`: exact asymptotic correction coefficients
  `α₁ = (1 / 2) * log ((1 + exp (-2)) / 2)` and
  `α₂ = α₁² + 1 / 2 - 3 * q + 2 * q²` (`q = exp (-2) / (1 + exp (-2))`) together with the
  three-term suppression approximation `p* / 2 + α₁ + α₂ / p*`.

## Main results

Under `namespace PaperLib.Analysis.Normed.MonotoneBasisSuppression`:
- `one_le_nnnormProjBound`, `one_le_coe_nnnormProjBound`, `norm_id_sub_proj_le_nnnormProjBound`,
  `iSup_nnnorm_id_sub_proj_eq_nnnormProjBound`: universal lower bound `1 ≤ b.nnNormProjBound` and
  complementary suppression duality `⨆ A, ‖id - b.proj A‖₊ = b.nnNormProjBound`.
- `IsMonotone.monotone_norm_proj_range`, `isMonotone_iff_monotone_norm_proj_range`,
  `IsMonotone.norm_proj_range_eq_one`: monotone partial-sum characterization.
- `contractive_idempotent_inner_apply_sub_eq_zero`, `contractive_idempotent_norm_sq_eq`,
  `IsMonotone.pairwise_inner_eq_zero`, `IsMonotone.norm_proj_le_one`,
  `IsMonotone.nnnormProjBound_eq_one`, `IsMonotone.coe_nnnormProjBound_eq_one`: orthogonality and
  unit suppression constant `b.nnNormProjBound = 1` on real Hilbert spaces (`p = 2`).
- `exists_unconditionalSchauderBasis_nnnormProjBound_gt`: rank-one shearing yields unconditional
  bases with arbitrarily large suppression constants.
- `isMonotone_lpUnconditionalSchauderBasis`, `nnnormProjBound_lpUnconditionalSchauderBasis`,
  `coe_nnnormProjBound_lpUnconditionalSchauderBasis`: monotonicity and `nnNormProjBound = 1` on
  atomic `ℓ^p(ℕ, ℝ)`.
- `choiAlpha1_neg`, `neg_half_lt_choiAlpha1`, `choiAlpha1_lt_neg_quarter`, `choiAlpha2_eq_rational`,
  `choiAlpha2_pos`, `choiAlpha2_lt_half`, `two_mul_choiSuppressionApprox_sub_one`,
  `choiSuppressionApprox_lt_half_max`, `choiSuppressionApprox_conj`: sharp bounds, sign-multiplier
  expansion, and conjugate symmetry for Choi's exact three-term asymptotic approximation.

## References

* F. Albiac and N. J. Kalton, *Topics in Banach Space Theory*, 2nd ed., Graduate Texts in
  Mathematics 233, Springer, 2016, Ch. 1 and Ch. 3.
* J. Lindenstrauss and L. Tzafriri, *Classical Banach Spaces I: Sequence Spaces*, Ergebnisse der
  Mathematik und ihrer Grenzgebiete 92, Springer, 1977.
* K. P. Choi, *A sharp inequality for martingale transforms and the unconditional basis constant
  of a monotone basis in $L^p(0, 1)$*, Trans. Amer. Math. Soc. **330** (1992), no. 2, 509–529,
  doi:10.1090/S0002-9947-1992-1034661-3.
-/

public section

noncomputable section

open Filter Finset Function Topology
open scoped BigOperators ENNReal NNReal lp InnerProductSpace

namespace PaperLib.Analysis.Normed.MonotoneBasisSuppression

/-! ### Section 1: Monotonicity and universal suppression bounds -/

section GeneralField

variable {β 𝕜 X : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma basis_ne_zero {L : SummationFilter β}
    (b : GeneralSchauderBasis β 𝕜 X L) (i : β) : b i ≠ 0 := by
  classical
  intro h0
  have h1 := b.ortho i i
  rw [h0, map_zero, Pi.single_eq_same] at h1
  exact zero_ne_one h1

/-- An `ℕ`-indexed unconditional Schauder basis `b` of a normed `𝕜`-vector space `X` is
**monotone** if every initial-segment coordinate projection `b.proj (Finset.range n)` is a
contraction (`‖b.proj (Finset.range n)‖ ≤ 1`). -/
@[expose] def IsMonotone (b : UnconditionalSchauderBasis ℕ 𝕜 X) : Prop :=
  ∀ n : ℕ, ‖b.proj (Finset.range n)‖ ≤ 1

/-- Unfolding equivalence for `IsMonotone`. -/
@[grind =]
theorem isMonotone_iff {b : UnconditionalSchauderBasis ℕ 𝕜 X} :
    IsMonotone b ↔ ∀ n : ℕ, ‖b.proj (Finset.range n)‖ ≤ 1 :=
  Iff.rfl

/-- Every initial-segment coordinate projection of a monotone unconditional Schauder basis has
operator norm at most `1`. -/
theorem IsMonotone.norm_proj_range_le_one {b : UnconditionalSchauderBasis ℕ 𝕜 X}
    (hb : IsMonotone b) (n : ℕ) : ‖b.proj (Finset.range n)‖ ≤ 1 :=
  hb n

/-- Every initial-segment coordinate projection of a monotone unconditional Schauder basis does
not increase vector norms. -/
theorem IsMonotone.norm_proj_range_apply_le {b : UnconditionalSchauderBasis ℕ 𝕜 X}
    (hb : IsMonotone b) (n : ℕ) (x : X) : ‖b.proj (Finset.range n) x‖ ≤ ‖x‖ := by
  simpa only [one_mul] using (b.proj (Finset.range n)).le_of_opNorm_le (hb n) x

/-- For a monotone unconditional Schauder basis, the initial partial-sum norms
`n ↦ ‖b.proj (Finset.range n) x‖` form a nondecreasing sequence for every `x`. -/
theorem IsMonotone.monotone_norm_proj_range {b : UnconditionalSchauderBasis ℕ 𝕜 X}
    (hb : IsMonotone b) (x : X) : Monotone fun n ↦ ‖b.proj (Finset.range n) x‖ := by
  intro m n hmn
  have hcomp : b.proj (Finset.range m) (b.proj (Finset.range n) x) =
      b.proj (Finset.range m) x := by
    rw [b.proj_comp]
    congr 2
    ext k
    simp only [Finset.mem_inter, Finset.mem_range]
    exact and_iff_left_of_imp fun hk ↦ lt_of_lt_of_le hk hmn
  dsimp only
  rw [← hcomp]
  exact hb.norm_proj_range_apply_le m (b.proj (Finset.range n) x)

/-- An `ℕ`-indexed unconditional Schauder basis is monotone if and only if the norms of its
initial partial sums `b.proj (Finset.range n) x` are nondecreasing for every vector `x`. -/
theorem isMonotone_iff_monotone_norm_proj_range {b : UnconditionalSchauderBasis ℕ 𝕜 X} :
    IsMonotone b ↔ ∀ x : X, Monotone fun n ↦ ‖b.proj (Finset.range n) x‖ := by
  refine ⟨fun hb ↦ hb.monotone_norm_proj_range, fun hmono n ↦ ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  have hrange : Tendsto (fun m ↦ Finset.range m) atTop (SummationFilter.unconditional ℕ).filter :=
    Filter.tendsto_atTop_atTop.2 fun s ↦ ⟨s.sup id + 1, fun m hm k hk ↦
      Finset.mem_range.2 (lt_of_le_of_lt (Finset.le_sup (f := id) hk) hm)⟩
  have htend : Tendsto (fun m ↦ ‖b.proj (Finset.range m) x‖) atTop (𝓝 ‖x‖) :=
    ((b.tendsto_proj x).comp hrange).norm
  exact ge_of_tendsto htend (eventually_atTop.2 ⟨n, fun m hm ↦ hmono x hm⟩)

/-- Every nonempty initial-segment projection (`0 < n`) of a monotone unconditional Schauder
basis has operator norm equal to `1`. -/
theorem IsMonotone.norm_proj_range_eq_one {b : UnconditionalSchauderBasis ℕ 𝕜 X}
    (hb : IsMonotone b) {n : ℕ} (hn : 0 < n) : ‖b.proj (Finset.range n)‖ = 1 := by
  refine le_antisymm (hb n) ?_
  have hpos : 0 < ‖b 0‖ := norm_pos_iff.2 (basis_ne_zero b 0)
  have hproj : b.proj (Finset.range n) (b 0) = b 0 := by
    rw [GeneralSchauderBasis.proj_apply_basis_mem]
    exact ite_eq_left (Finset.mem_range.2 hn)
  have hle : ‖b 0‖ ≤ ‖b.proj (Finset.range n)‖ * ‖b 0‖ := by
    calc ‖b 0‖ = ‖b.proj (Finset.range n) (b 0)‖ := by rw [hproj]
      _ ≤ ‖b.proj (Finset.range n)‖ * ‖b 0‖ := (b.proj (Finset.range n)).le_opNorm (b 0)
  exact (le_mul_iff_one_le_left hpos).1 hle

/-- If every finite coordinate projection of `b` has norm at most `C` (`0 ≤ C`), then
`b.nnNormProjBound ≤ Real.toNNReal C`. -/
theorem nnnormProjBound_le_of_forall_norm_proj_le (b : UnconditionalSchauderBasis β 𝕜 X)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ A : Finset β, ‖b.proj A‖ ≤ C) :
    b.nnNormProjBound ≤ Real.toNNReal C := by
  rw [UnconditionalSchauderBasis.nnNormProjBound]
  refine ciSup_le fun A ↦ ?_
  rw [← NNReal.coe_le_coe, Real.coe_toNNReal C hC0, coe_nnNorm]
  exact hC A

/-- Every unconditional Schauder basis `b` of a Banach space indexed by a nonempty type `β`
satisfies `(1 : ℝ≥0) ≤ b.nnNormProjBound`. -/
theorem one_le_nnnormProjBound [Nonempty β] [CompleteSpace X]
    (b : UnconditionalSchauderBasis β 𝕜 X) : (1 : ℝ≥0) ≤ b.nnNormProjBound := by
  classical
  obtain ⟨i⟩ := ‹Nonempty β›
  have hpos : 0 < ‖b i‖ := norm_pos_iff.2 (basis_ne_zero b i)
  have hproj : b.proj {i} (b i) = b i := by
    rw [GeneralSchauderBasis.proj_apply_basis_mem]
    exact ite_eq_left (Finset.mem_singleton_self i)
  have hle : ‖b i‖ ≤ (b.nnNormProjBound : ℝ) * ‖b i‖ := by
    calc ‖b i‖ = ‖b.proj {i} (b i)‖ := by rw [hproj]
      _ ≤ ‖b.proj {i}‖ * ‖b i‖ := (b.proj {i}).le_opNorm (b i)
      _ ≤ (b.nnNormProjBound : ℝ) * ‖b i‖ :=
          mul_le_mul_of_nonneg_right (b.norm_proj_le_nnNormProjBound {i}) hpos.le
  exact mod_cast (le_mul_iff_one_le_left hpos).1 hle

/-- Real-cast lower bound `(1 : ℝ) ≤ b.nnNormProjBound` for any unconditional Schauder basis of a
Banach space with nonempty index type. -/
theorem one_le_coe_nnnormProjBound [Nonempty β] [CompleteSpace X]
    (b : UnconditionalSchauderBasis β 𝕜 X) : (1 : ℝ) ≤ (b.nnNormProjBound : ℝ) :=
  mod_cast one_le_nnnormProjBound b

/-- Suppressing any finite coordinate subset `A` has operator norm bounded by `b.nnNormProjBound`:
`‖ContinuousLinearMap.id 𝕜 X - b.proj A‖ ≤ b.nnNormProjBound`. -/
theorem norm_id_sub_proj_le_nnnormProjBound [CompleteSpace X]
    (b : UnconditionalSchauderBasis β 𝕜 X) (A : Finset β) :
    ‖ContinuousLinearMap.id 𝕜 X - b.proj A‖ ≤ b.nnNormProjBound := by
  classical
  refine ContinuousLinearMap.opNorm_le_bound _ b.nnNormProjBound.coe_nonneg fun x ↦ ?_
  have htend : Tendsto (fun B : Finset β ↦ ‖b.proj B x - b.proj A x‖)
      (SummationFilter.unconditional β).filter (𝓝 ‖x - b.proj A x‖) :=
    ((b.tendsto_proj x).sub_const (b.proj A x)).norm
  have hev : ∀ᶠ B in (SummationFilter.unconditional β).filter,
      ‖b.proj B x - b.proj A x‖ ≤ (b.nnNormProjBound : ℝ) * ‖x‖ := by
    rw [SummationFilter.unconditional_filter, Filter.eventually_atTop]
    refine ⟨A, fun B hAB ↦ ?_⟩
    have hdiff : b.proj B x - b.proj A x = b.proj (B \ A) x := by
      simp only [GeneralSchauderBasis.proj_apply]
      rw [← Finset.sum_sdiff hAB, add_sub_cancel_right]
    rw [hdiff]
    exact (b.proj (B \ A)).le_of_opNorm_le (b.norm_proj_le_nnNormProjBound (B \ A)) x
  simpa only [sub_apply, ContinuousLinearMap.id_apply] using le_of_tendsto htend hev

/-- The supremum of operator norms of complementary coordinate suppressions `id - b.proj A` equals
`b.nnNormProjBound`. -/
theorem iSup_nnnorm_id_sub_proj_eq_nnnormProjBound [CompleteSpace X]
    (b : UnconditionalSchauderBasis β 𝕜 X) :
    (⨆ A : Finset β, ‖ContinuousLinearMap.id 𝕜 X - b.proj A‖₊) = b.nnNormProjBound := by
  classical
  set S : ℝ≥0 := ⨆ A : Finset β, ‖ContinuousLinearMap.id 𝕜 X - b.proj A‖₊
  have hBdd : BddAbove (Set.range fun A : Finset β ↦
      ‖ContinuousLinearMap.id 𝕜 X - b.proj A‖₊) := by
    refine ⟨b.nnNormProjBound, ?_⟩
    rintro _ ⟨A, rfl⟩
    exact NNReal.coe_le_coe.1 (norm_id_sub_proj_le_nnnormProjBound b A)
  refine le_antisymm (ciSup_le fun A ↦ NNReal.coe_le_coe.1
    (norm_id_sub_proj_le_nnnormProjBound b A)) ?_
  rw [← Real.toNNReal_coe (r := S)]
  refine nnnormProjBound_le_of_forall_norm_proj_le b S.coe_nonneg fun F ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ S.coe_nonneg fun x ↦ ?_
  have htend : Tendsto (fun B : Finset β ↦ (S : ℝ) * ‖x‖ + ‖b.proj B x - x‖)
      (SummationFilter.unconditional β).filter (𝓝 ((S : ℝ) * ‖x‖ + ‖x - x‖)) :=
    tendsto_const_nhds.add ((b.tendsto_proj x).sub_const x).norm
  have hev : ∀ᶠ B in (SummationFilter.unconditional β).filter,
      ‖b.proj F x‖ ≤ (S : ℝ) * ‖x‖ + ‖b.proj B x - x‖ := by
    rw [SummationFilter.unconditional_filter, Filter.eventually_atTop]
    refine ⟨F, fun B hFB ↦ ?_⟩
    have hdecomp : b.proj F x =
        (ContinuousLinearMap.id 𝕜 X - b.proj (B \ F)) x + (b.proj B x - x) := by
      have hsum : b.proj F x + b.proj (B \ F) x = b.proj B x := by
        simp only [GeneralSchauderBasis.proj_apply]
        rw [add_comm, Finset.sum_sdiff hFB]
      rw [sub_apply, ContinuousLinearMap.id_apply, ← hsum]
      abel
    have hsub : ‖(ContinuousLinearMap.id 𝕜 X - b.proj (B \ F)) x‖ ≤ (S : ℝ) * ‖x‖ := by
      have hle : ‖ContinuousLinearMap.id 𝕜 X - b.proj (B \ F)‖ ≤ (S : ℝ) :=
        NNReal.coe_le_coe.2 (le_ciSup hBdd (B \ F))
      exact (ContinuousLinearMap.id 𝕜 X - b.proj (B \ F)).le_of_opNorm_le hle x
    calc ‖b.proj F x‖
        = ‖(ContinuousLinearMap.id 𝕜 X - b.proj (B \ F)) x + (b.proj B x - x)‖ :=
          congrArg norm hdecomp
      _ ≤ ‖(ContinuousLinearMap.id 𝕜 X - b.proj (B \ F)) x‖ + ‖b.proj B x - x‖ :=
          norm_add_le _ _
      _ ≤ (S : ℝ) * ‖x‖ + ‖b.proj B x - x‖ := add_le_add hsub le_rfl
  simpa using ge_of_tendsto htend hev

end GeneralField

/-! ### Section 2: Contractive idempotents and Hilbert-space rigidity (`p = 2`) -/

section RealInnerProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Contractive idempotent orthogonality**: any bounded idempotent linear operator `P` on a
real inner product space with `‖P‖ ≤ 1` satisfies `inner ℝ (P x) (y - P y) = 0` for all
`x, y`. -/
theorem contractive_idempotent_inner_apply_sub_eq_zero {P : H →L[ℝ] H}
    (hP_idem : ∀ x, P (P x) = P x) (hP_norm : ‖P‖ ≤ 1) (x y : H) :
    inner ℝ (P x) (y - P y) = 0 := by
  set u : H := P x
  set v : H := y - P y
  have hPu : P u = u := hP_idem x
  have hPv : P v = 0 := by
    dsimp [v]
    rw [map_sub, hP_idem y, sub_self]
  have hquad (t : ℝ) : 0 ≤ 2 * t * inner ℝ u v + t ^ 2 * ‖v‖ ^ 2 := by
    have hPt : P (u + t • v) = u := by
      rw [map_add, map_smul, hPu, hPv, smul_zero, add_zero]
    have hnorm : ‖u‖ ≤ ‖u + t • v‖ := by
      calc ‖u‖ = ‖P (u + t • v)‖ := by rw [hPt]
        _ ≤ ‖P‖ * ‖u + t • v‖ := P.le_opNorm (u + t • v)
        _ ≤ 1 * ‖u + t • v‖ := mul_le_mul_of_nonneg_right hP_norm (norm_nonneg _)
        _ = ‖u + t • v‖ := one_mul _
    have hsq : ‖u‖ ^ 2 ≤ ‖u + t • v‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs] at hsq
    linarith
  by_cases hv : v = 0
  · simp [v, hv]
  · have hv2 : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hv)
    have hmin := hquad (-inner ℝ u v / ‖v‖ ^ 2)
    have hsimp : 2 * (-inner ℝ u v / ‖v‖ ^ 2) * inner ℝ u v +
        (-inner ℝ u v / ‖v‖ ^ 2) ^ 2 * ‖v‖ ^ 2 = -(inner ℝ u v ^ 2 / ‖v‖ ^ 2) := by
      field_simp [hv2.ne']
      ring
    rw [hsimp] at hmin
    have hle0 : inner ℝ u v ^ 2 ≤ 0 := by
      by_contra! hpos
      exact absurd hmin (not_le.2 (neg_lt_zero.2 (div_pos hpos hv2)))
    exact sq_eq_zero_iff.1 (le_antisymm hle0 (sq_nonneg _))

/-- Pythagorean decomposition for any contractive idempotent bounded linear operator `P` on a
real inner product space: `‖x‖ ^ 2 = ‖P x‖ ^ 2 + ‖x - P x‖ ^ 2`. -/
theorem contractive_idempotent_norm_sq_eq {P : H →L[ℝ] H}
    (hP_idem : ∀ x, P (P x) = P x) (hP_norm : ‖P‖ ≤ 1) (x : H) :
    ‖x‖ ^ 2 = ‖P x‖ ^ 2 + ‖x - P x‖ ^ 2 := by
  have horth : inner ℝ (P x) (x - P x) = 0 :=
    contractive_idempotent_inner_apply_sub_eq_zero hP_idem hP_norm x x
  have hsum : P x + (x - P x) = x := add_sub_cancel _ _
  calc ‖x‖ ^ 2 = ‖P x + (x - P x)‖ ^ 2 := by rw [hsum]
    _ = ‖P x‖ ^ 2 + 2 * inner ℝ (P x) (x - P x) + ‖x - P x‖ ^ 2 :=
        norm_add_sq_real (P x) (x - P x)
    _ = ‖P x‖ ^ 2 + ‖x - P x‖ ^ 2 := by rw [horth]; ring

/-- Every monotone `ℕ`-indexed unconditional Schauder basis `b` of a real inner product space is
pairwise orthogonal: `inner ℝ (b i) (b j) = 0` for `i ≠ j`. -/
theorem IsMonotone.pairwise_inner_eq_zero {b : UnconditionalSchauderBasis ℕ ℝ H}
    (hb : IsMonotone b) : Pairwise fun i j ↦ inner ℝ (b i) (b j) = 0 := by
  intro i j hij
  wlog hlt : i < j generalizing i j
  · have hji : j < i := lt_of_le_of_ne (Nat.le_of_not_lt hlt) hij.symm
    rw [real_inner_comm]
    exact this hij.symm hji
  let P : H →L[ℝ] H := b.proj (Finset.range (i + 1))
  have hP_idem : ∀ x, P (P x) = P x := fun x ↦ by
    dsimp [P]
    rw [b.proj_comp]
    congr 2
    ext k
    simp only [Finset.mem_inter, and_self]
  have hP_norm : ‖P‖ ≤ 1 := hb (i + 1)
  have hPi : P (b i) = b i := by
    dsimp [P]
    rw [GeneralSchauderBasis.proj_apply_basis_mem]
    exact ite_eq_left (Finset.mem_range.2 (Nat.lt_succ_self i))
  have hPj : P (b j) = 0 := by
    dsimp [P]
    rw [GeneralSchauderBasis.proj_apply_basis_mem]
    exact ite_eq_right (fun hm ↦ Nat.not_lt_of_ge hlt (Finset.mem_range.1 hm))
  have horth :=
    contractive_idempotent_inner_apply_sub_eq_zero hP_idem hP_norm (b i) (b j)
  simpa [hPi, hPj] using horth

/-- Every finite coordinate projection of a monotone unconditional Schauder basis on a real inner
product space is a contraction (`‖b.proj A‖ ≤ 1`). -/
theorem IsMonotone.norm_proj_le_one {b : UnconditionalSchauderBasis ℕ ℝ H}
    (hb : IsMonotone b) (A : Finset ℕ) : ‖b.proj A‖ ≤ 1 := by
  classical
  have horth := hb.pairwise_inner_eq_zero
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  let N : ℕ := A.sup id + 1
  have hAN : A ⊆ Finset.range N := fun k hk ↦
    Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
  let B : Finset ℕ := Finset.range N \ A
  have hdisj : Disjoint A B := disjoint_sdiff_self_right
  have hunion : A ∪ B = Finset.range N := Finset.union_sdiff_of_subset hAN
  have hsum : b.proj A x + b.proj B x = b.proj (Finset.range N) x := by
    simp only [GeneralSchauderBasis.proj_apply]
    rw [← Finset.sum_union hdisj, hunion]
  have hinner : inner ℝ (b.proj A x) (b.proj B x) = 0 := by
    simp only [GeneralSchauderBasis.proj_apply, sum_inner, inner_sum,
      real_inner_smul_left, real_inner_smul_right]
    refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ ?_
    have hji : j ≠ i := by rintro rfl; exact Finset.disjoint_left.1 hdisj hj hi
    rw [horth hji, mul_zero, mul_zero]
  have hpyth : ‖b.proj A x‖ ^ 2 + ‖b.proj B x‖ ^ 2 = ‖b.proj (Finset.range N) x‖ ^ 2 := by
    rw [← hsum]
    simpa only [sq] using (norm_add_sq_eq_norm_sq_add_norm_sq_real hinner).symm
  have hsq : ‖b.proj A x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    have hN : ‖b.proj (Finset.range N) x‖ ≤ ‖x‖ := hb.norm_proj_range_apply_le N x
    have hNsq : ‖b.proj (Finset.range N) x‖ ^ 2 ≤ ‖x‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hN 2
    linarith [sq_nonneg ‖b.proj B x‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

/-- Every monotone `ℕ`-indexed unconditional Schauder basis of a real Hilbert space has exact
suppression constant `b.nnNormProjBound = 1`. -/
theorem IsMonotone.nnnormProjBound_eq_one [CompleteSpace H]
    {b : UnconditionalSchauderBasis ℕ ℝ H} (hb : IsMonotone b) :
    b.nnNormProjBound = 1 := by
  refine le_antisymm ?_ (one_le_nnnormProjBound b)
  simpa only [Real.toNNReal_one] using
    nnnormProjBound_le_of_forall_norm_proj_le b zero_le_one hb.norm_proj_le_one

/-- Real-cast unit suppression constant `(b.nnNormProjBound : ℝ) = 1` for a monotone
unconditional Schauder basis of a real Hilbert space. -/
theorem IsMonotone.coe_nnnormProjBound_eq_one [CompleteSpace H]
    {b : UnconditionalSchauderBasis ℕ ℝ H} (hb : IsMonotone b) :
    (b.nnNormProjBound : ℝ) = 1 := by
  rw [hb.nnnormProjBound_eq_one, NNReal.coe_one]

end RealInnerProduct

/-! ### Section 3: Sharpness witnesses -/

section Sharpness

/-- **Hypothesis sharpness #1 (necessity of monotonicity)**: on any real Banach space admitting an
`ℕ`-indexed unconditional Schauder basis `b`, there exist unconditional Schauder bases `b'` with
arbitrarily large suppression constant (`M < b'.nnNormProjBound`). -/
theorem exists_unconditionalSchauderBasis_nnnormProjBound_gt
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (b : UnconditionalSchauderBasis ℕ ℝ X) (M : ℝ) :
    ∃ b' : UnconditionalSchauderBasis ℕ ℝ X, M < (b'.nnNormProjBound : ℝ) := by
  have hb0 : 0 < ‖b 0‖ := norm_pos_iff.2 (basis_ne_zero b 0)
  have hb1 : 0 < ‖b 1‖ := norm_pos_iff.2 (basis_ne_zero b 1)
  let t : ℝ := (max M 0 * ‖b 1‖ + ‖b 1‖ + 1) / ‖b 0‖
  have ht_pos : 0 < t := by positivity
  let T : X →L[ℝ] X := ContinuousLinearMap.id ℝ X + (t • b.coord 1).smulRight (b 0)
  let S : X →L[ℝ] X := ContinuousLinearMap.id ℝ X - (t • b.coord 1).smulRight (b 0)
  have hcoord10 : b.coord 1 (b 0) = 0 := by
    have h := b.ortho 1 0
    simpa [Pi.single_apply] using h
  have hcoord11 : b.coord 1 (b 1) = 1 := by
    have h := b.ortho 1 1
    simpa [Pi.single_apply] using h
  have hcoord_T (x : X) : b.coord 1 (T x) = b.coord 1 x := by
    simp [T, map_add, map_smul, hcoord10]
  have hcoord_S (x : X) : b.coord 1 (S x) = b.coord 1 x := by
    simp [S, map_sub, map_smul, hcoord10]
  have hST : Function.LeftInverse S T := fun x ↦ by
    dsimp [S]
    rw [sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, smul_apply, hcoord_T x]
    dsimp [T]
    simp only [add_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]
    abel
  have hTS : Function.RightInverse S T := fun x ↦ by
    dsimp [T]
    rw [add_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, smul_apply, hcoord_S x]
    dsimp [S]
    simp only [sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]
    abel
  let e : X ≃L[ℝ] X := ContinuousLinearEquiv.ofContinuousLinearMap T S
    (ContinuousLinearMap.ext hTS) (ContinuousLinearMap.ext hST)
  let b' : UnconditionalSchauderBasis ℕ ℝ X := b.map e
  refine ⟨b', ?_⟩
  have hb'_1 : b' 1 = b 1 + t • b 0 := by
    rw [show b' 1 = e (b 1) from GeneralSchauderBasis.map_apply b e 1]
    simp [e, T, hcoord11]
  have hb'_coord_1 : b'.coord 1 (b 1) = 1 := by
    rw [show b'.coord 1 (b 1) = b.coord 1 (e.symm (b 1)) from
      GeneralSchauderBasis.map_coord_apply b e 1 (b 1)]
    have hesymm : e.symm (b 1) = S (b 1) := rfl
    rw [hesymm, hcoord_S, hcoord11]
  have hproj_eval : b'.proj {1} (b 1) = b 1 + t • b 0 := by
    rw [GeneralSchauderBasis.proj_apply, Finset.sum_singleton, hb'_coord_1, one_smul, hb'_1]
  have hlow : max M 0 * ‖b 1‖ + 1 ≤ ‖b'.proj {1} (b 1)‖ := by
    rw [hproj_eval]
    have hsub : t • b 0 = (b 1 + t • b 0) - b 1 := (add_sub_cancel_left (b 1) (t • b 0)).symm
    have htri : t * ‖b 0‖ ≤ ‖b 1 + t • b 0‖ + ‖b 1‖ := by
      calc t * ‖b 0‖ = ‖t • b 0‖ := by rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
        _ = ‖(b 1 + t • b 0) - b 1‖ := congrArg norm hsub
        _ ≤ ‖b 1 + t • b 0‖ + ‖b 1‖ := norm_sub_le _ _
    have hcalc : t * ‖b 0‖ - ‖b 1‖ = max M 0 * ‖b 1‖ + 1 := by
      dsimp [t]
      rw [div_mul_cancel₀ _ hb0.ne']
      ring
    linarith
  have hupp : ‖b'.proj {1} (b 1)‖ ≤ (b'.nnNormProjBound : ℝ) * ‖b 1‖ :=
    (b'.proj {1}).le_of_opNorm_le (b'.norm_proj_le_nnNormProjBound {1}) (b 1)
  have hmul : M * ‖b 1‖ < (b'.nnNormProjBound : ℝ) * ‖b 1‖ := by
    have hle : M * ‖b 1‖ ≤ max M 0 * ‖b 1‖ :=
      mul_le_mul_of_nonneg_right (le_max_left M 0) hb1.le
    linarith
  exact lt_of_mul_lt_mul_right hmul hb1.le

/-- **Hypothesis sharpness #2 (`lpUnconditionalSchauderBasis`)**: the canonical unit-vector
unconditional Schauder basis of `ℓ^p(ℕ, ℝ)` for `1 ≤ p < ∞`. -/
@[expose] noncomputable def lpUnconditionalSchauderBasis (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    UnconditionalSchauderBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) p) :=
  lp.unconditionalBasis hp

/-- Basis vectors of `lpUnconditionalSchauderBasis p hp` are the unit coordinate vectors
`lp.single p n 1`. -/
@[simp, grind =]
theorem lpUnconditionalSchauderBasis_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) (n : ℕ) :
    lpUnconditionalSchauderBasis p hp n = lp.single p n 1 := by
  exact lp.unconditionalBasis_apply hp n

/-- Coordinate functionals of `lpUnconditionalSchauderBasis p hp` are coordinate evaluations
`lp.evalCLM`. -/
@[simp, grind =]
theorem lpUnconditionalSchauderBasis_coord (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) (n : ℕ) :
    (lpUnconditionalSchauderBasis p hp).coord n = lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) p n := by
  exact lp.unconditionalBasis_coord hp n

/-- Finite coordinate projections of `lpUnconditionalSchauderBasis p hp` retain precisely the
selected coordinates. -/
theorem lpUnconditionalSchauderBasis_proj_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (s : Finset ℕ) (x : lp (fun _ : ℕ ↦ ℝ) p) (n : ℕ) :
    (lpUnconditionalSchauderBasis p hp).proj s x n = if n ∈ s then x n else 0 := by
  exact lp.unconditionalBasis_proj_apply hp s x n

/-- The canonical unit-vector basis of `ℓ^p(ℕ, ℝ)` (`1 ≤ p < ∞`) is monotone. -/
theorem isMonotone_lpUnconditionalSchauderBasis (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    IsMonotone (lpUnconditionalSchauderBasis p hp) := fun n ↦ by
  exact lp.norm_unconditionalBasis_proj_le hp (Finset.range n)

/-- The canonical unit-vector basis of `ℓ^p(ℕ, ℝ)` (`1 ≤ p < ∞`) has exact suppression constant
`nnNormProjBound = 1`. -/
theorem nnnormProjBound_lpUnconditionalSchauderBasis (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    (lpUnconditionalSchauderBasis p hp).nnNormProjBound = 1 := by
  refine le_antisymm ?_ (one_le_nnnormProjBound (lpUnconditionalSchauderBasis p hp))
  simpa only [Real.toNNReal_one] using
    nnnormProjBound_le_of_forall_norm_proj_le (lpUnconditionalSchauderBasis p hp) zero_le_one
      fun A ↦ lp.norm_unconditionalBasis_proj_le hp A

/-- Real-cast unit suppression constant for the canonical unit-vector basis of `ℓ^p(ℕ, ℝ)`
(`1 ≤ p < ∞`). -/
theorem coe_nnnormProjBound_lpUnconditionalSchauderBasis (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) : ((lpUnconditionalSchauderBasis p hp).nnNormProjBound : ℝ) = 1 := by
  rw [nnnormProjBound_lpUnconditionalSchauderBasis, NNReal.coe_one]

-- Non-vacuity and sharpness witnesses on atomic `ℓ²(ℕ, ℝ)` and non-Hilbert `ℓ³(ℕ, ℝ)`.
example : IsMonotone (lpUnconditionalSchauderBasis 2 (by simp)) ∧
    (lpUnconditionalSchauderBasis 2 (by simp)).nnNormProjBound = 1 :=
  ⟨isMonotone_lpUnconditionalSchauderBasis 2 (by simp),
    nnnormProjBound_lpUnconditionalSchauderBasis 2 (by simp)⟩

example : have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
    IsMonotone (lpUnconditionalSchauderBasis 3 (by simp)) ∧
      (lpUnconditionalSchauderBasis 3 (by simp)).nnNormProjBound = 1 := by
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  exact ⟨isMonotone_lpUnconditionalSchauderBasis 3 (by simp),
    nnnormProjBound_lpUnconditionalSchauderBasis 3 (by simp)⟩

end Sharpness

/-! ### Section 4: Choi's exact asymptotic constants -/

section ChoiAsymptotics

/-- Leading sublinear asymptotic correction `α₁ = (1/2) * log ((1 + exp (-2)) / 2)` in Choi's
monotone basis suppression expansion. -/
@[expose] def choiAlpha1 : ℝ := 2⁻¹ * Real.log ((1 + Real.exp (-2)) / 2)

/-- Exact second-order asymptotic correction
`α₂ = α₁² + 1 / 2 - 3 * q + 2 * q²` (`q = exp (-2) / (1 + exp (-2))`) in Choi's monotone basis
suppression expansion `C_p = p* / 2 + α₁ + α₂ / p* + O((p*)⁻²)` (Choi 1992, Theorem 4.1). -/
@[expose] def choiAlpha2 : ℝ :=
  choiAlpha1 ^ 2 + 2⁻¹ - 3 * (Real.exp (-2) / (1 + Real.exp (-2))) +
    2 * (Real.exp (-2) / (1 + Real.exp (-2))) ^ 2

/-- Three-term asymptotic approximation
`p* / 2 + α₁ + α₂ / p*` (`p* = max p (p / (p - 1))`) to Choi's monotone basis suppression
constant. -/
@[expose] def choiSuppressionApprox (p : ℝ) : ℝ :=
  max p (p / (p - 1)) / 2 + choiAlpha1 + choiAlpha2 / max p (p / (p - 1))

private lemma exp_neg_two_lt : Real.exp (-2) < 1 / 7 := by
  have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he2 : (7 : ℝ) < Real.exp 2 := by
    have hsq : (2.7182818283 : ℝ) ^ 2 < (Real.exp 1) ^ 2 := by nlinarith
    have hexp2 : Real.exp 2 = (Real.exp 1) ^ 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add, sq]
    linarith [hsq, hexp2]
  rw [Real.exp_neg]
  simpa only [one_div] using inv_strictAnti₀ (by norm_num : (0 : ℝ) < 7) he2

private lemma exp_neg_two_gt : (1 : ℝ) / 8 < Real.exp (-2) := by
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have he2 : Real.exp 2 < 8 := by
    have hsq : (Real.exp 1) ^ 2 < (2.7182818286 : ℝ) ^ 2 := by
      nlinarith [Real.exp_pos 1]
    have hexp2 : Real.exp 2 = (Real.exp 1) ^ 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add, sq]
    linarith [hsq, hexp2]
  rw [Real.exp_neg]
  simpa only [one_div] using inv_strictAnti₀ (Real.exp_pos 2) he2

private lemma choiQ_lt : Real.exp (-2) / (1 + Real.exp (-2)) < 1 / 8 := by
  have hlt := exp_neg_two_lt
  have hpos : 0 < 1 + Real.exp (-2) := by positivity
  rw [div_lt_div_iff₀ hpos (by norm_num : (0 : ℝ) < 8)]
  linarith

private lemma choiQ_gt : (1 : ℝ) / 9 < Real.exp (-2) / (1 + Real.exp (-2)) := by
  have hgt := exp_neg_two_gt
  have hpos : 0 < 1 + Real.exp (-2) := by positivity
  rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 9) hpos]
  linarith

/-- The leading asymptotic correction `choiAlpha1` is strictly negative. -/
theorem choiAlpha1_neg : choiAlpha1 < 0 := by
  rw [choiAlpha1]
  have hexp_pos : 0 < Real.exp (-2) := Real.exp_pos (-2)
  have hexp_lt : Real.exp (-2) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  have hlog : Real.log ((1 + Real.exp (-2)) / 2) < 0 :=
    Real.log_neg (by linarith) (by linarith)
  exact mul_neg_of_pos_of_neg (by norm_num) hlog

/-- The leading asymptotic correction `choiAlpha1` is strictly greater than `-1 / 2`. -/
theorem neg_half_lt_choiAlpha1 : -1 / 2 < choiAlpha1 := by
  rw [choiAlpha1]
  have he : (2 : ℝ) < Real.exp 1 := by
    have h := Real.add_one_lt_exp one_ne_zero
    linarith
  have hexp_neg1 : Real.exp (-1) < (2 : ℝ)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_strictAnti₀ (by norm_num) he
  have hlt : Real.exp (-1) < (1 + Real.exp (-2)) / 2 := by
    have hexp2 : 0 < Real.exp (-2) := Real.exp_pos (-2)
    linarith
  have hlog_gt : -1 < Real.log ((1 + Real.exp (-2)) / 2) := by
    have h := Real.log_lt_log (Real.exp_pos (-1)) hlt
    rwa [Real.log_exp] at h
  linarith

/-- The leading asymptotic correction `choiAlpha1` is strictly less than `-1 / 4`. -/
theorem choiAlpha1_lt_neg_quarter : choiAlpha1 < -1 / 4 := by
  rw [choiAlpha1]
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hhalf_sq : ((1 + Real.exp (-2)) / 2) ^ 2 < Real.exp (-1) := by
    have hlt := exp_neg_two_lt
    have hpos : 0 < Real.exp (-2) := Real.exp_pos (-2)
    have h1 : ((1 + Real.exp (-2)) / 2) ^ 2 < (4 / 7 : ℝ) ^ 2 := by nlinarith
    have h2 : (4 / 7 : ℝ) ^ 2 < Real.exp (-1) := by
      rw [Real.exp_neg, ← one_div, lt_div_iff₀ (Real.exp_pos 1)]
      nlinarith
    linarith
  have hlt : (1 + Real.exp (-2)) / 2 < Real.exp (-1 / 2) := by
    have hsq : (Real.exp (-1 / 2)) ^ 2 = Real.exp (-1) := by
      rw [sq, ← Real.exp_add]
      norm_num
    nlinarith [Real.exp_pos (-1 / 2), Real.exp_pos (-2)]
  have hlog_lt : Real.log ((1 + Real.exp (-2)) / 2) < -1 / 2 := by
    have h := Real.log_lt_log (by positivity) hlt
    rwa [Real.log_exp] at h
  linarith

/-- Equivalent rational-in-`exp (-2)` form of `choiAlpha2`. -/
theorem choiAlpha2_eq_rational :
    choiAlpha2 = choiAlpha1 ^ 2 + (1 - 4 * Real.exp (-2) - Real.exp (-4)) /
      (2 * (1 + Real.exp (-2)) ^ 2) := by
  have hpos : (1 + Real.exp (-2)) ≠ 0 := by positivity
  have hexp4 : Real.exp (-4) = Real.exp (-2) ^ 2 := by
    rw [sq, ← Real.exp_add]
    norm_num
  rw [choiAlpha2, hexp4]
  field_simp [hpos]
  ring

/-- The exact second-order coefficient `choiAlpha2` is strictly positive. -/
theorem choiAlpha2_pos : 0 < choiAlpha2 := by
  rw [choiAlpha2]
  have hq := choiQ_lt
  have hsq1 : 0 ≤ choiAlpha1 ^ 2 := sq_nonneg _
  have hsq2 : 0 ≤ (Real.exp (-2) / (1 + Real.exp (-2))) ^ 2 := sq_nonneg _
  linarith

/-- The exact second-order coefficient `choiAlpha2` is strictly less than `1 / 2`. -/
theorem choiAlpha2_lt_half : choiAlpha2 < 1 / 2 := by
  rw [choiAlpha2]
  have ha1_sq : choiAlpha1 ^ 2 < 1 / 4 := by
    nlinarith [choiAlpha1_neg, neg_half_lt_choiAlpha1]
  have hq_gt := choiQ_gt
  have hq_lt := choiQ_lt
  have hq_sq : (Real.exp (-2) / (1 + Real.exp (-2))) ^ 2 < (1 / 8 : ℝ) ^ 2 := by
    nlinarith
  linarith

/-- Explicit sign-multiplier expansion `2 * choiSuppressionApprox p - 1`. -/
theorem two_mul_choiSuppressionApprox_sub_one (p : ℝ) :
    2 * choiSuppressionApprox p - 1 =
      max p (p / (p - 1)) - 1 + 2 * choiAlpha1 +
        2 * choiAlpha2 / max p (p / (p - 1)) := by
  rw [choiSuppressionApprox]
  ring

/-- For every `p > 1`, Choi's three-term asymptotic approximation lies strictly below the
Burkholder midpoint bound `max p (p / (p - 1)) / 2`. -/
theorem choiSuppressionApprox_lt_half_max {p : ℝ} (hp : 1 < p) :
    choiSuppressionApprox p < max p (p / (p - 1)) / 2 := by
  rw [choiSuppressionApprox]
  have hp1 : 0 < p - 1 := sub_pos.2 hp
  have htwo_le : (2 : ℝ) ≤ max p (p / (p - 1)) := by
    by_cases hp2 : 2 ≤ p
    · exact hp2.trans (le_max_left _ _)
    · have hp2' : p < 2 := not_le.1 hp2
      refine le_trans ?_ (le_max_right _ _)
      rw [le_div_iff₀ hp1]
      linarith [hp2']
  have hdiv : choiAlpha2 / max p (p / (p - 1)) ≤ choiAlpha2 / 2 :=
    div_le_div_of_nonneg_left choiAlpha2_pos.le (by norm_num) htwo_le
  linarith [choiAlpha1_lt_neg_quarter, choiAlpha2_lt_half]

/-- Conjugate-exponent symmetry of `choiSuppressionApprox`: for `p > 1`,
`choiSuppressionApprox (p / (p - 1)) = choiSuppressionApprox p`. -/
theorem choiSuppressionApprox_conj {p : ℝ} (hp : 1 < p) :
    choiSuppressionApprox (p / (p - 1)) = choiSuppressionApprox p := by
  have hp1 : p - 1 ≠ 0 := sub_ne_zero.2 hp.ne'
  have hconj : (p / (p - 1)) / ((p / (p - 1)) - 1) = p := by
    field_simp [hp1]
    ring
  rw [choiSuppressionApprox, choiSuppressionApprox, hconj, max_comm]

end ChoiAsymptotics

end PaperLib.Analysis.Normed.MonotoneBasisSuppression
