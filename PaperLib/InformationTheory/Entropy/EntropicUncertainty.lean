module

public import PaperLib.Analysis.InnerProductSpace.BasisCoherence
public import PaperLib.Analysis.InnerProductSpace.FiniteFrame

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Matrix.Mul
import Mathlib.MeasureTheory.Function.LpSeminorm.Count
import PaperLib.Analysis.InnerProductSpace.NumericalRange
import TauCeti.MeasureTheory.Function.LpSeminorm.Count
import TauCeti.MeasureTheory.Integral.RieszThorin

/-!
# Finite-Frame Shannon Entropy and Entropic Uncertainty Principles

Shannon entropies of frame coefficient distributions, finite-frame mutual coherence, and the
Deutsch, Maassen–Uffink, and Ricaud–Torrésani entropic uncertainty principles over `𝕜`
(`[RCLike 𝕜]`, i.e., `ℝ` or `ℂ`) in arbitrary inner product spaces without finite-dimensionality
assumptions (with private concrete sharpness and non-basis Parseval frame witnesses).

## Main declarations

- `PaperLib.InformationTheory.frameShannonEntropy`: Shannon entropy
  `∑ j, ‖⟪h, τ j⟫_𝕜‖ ^ 2 * Real.log (1 / ‖⟪h, τ j⟫_𝕜‖ ^ 2)` of the coefficient modulus-squares
  of `h : H` with respect to `τ : ι → H`, with `frameShannonEntropy_def`,
  `frameShannonEntropy_nonneg`, `frameShannonEntropy_nonneg_of_isParseval`,
  `frameShannonEntropy_nonneg_orthonormalBasis`, and `frameShannonEntropy_le_log_card`.
- `PaperLib.InformationTheory.frameMutualCoherence`: maximal cross-frame inner-product modulus
  `max_{j, k} ‖⟪τ j, ω k⟫_𝕜‖`, with `frameMutualCoherence_def`,
  `norm_inner_le_frameMutualCoherence`, `frameMutualCoherence_le_iff`,
  `frameMutualCoherence_nonneg`, `frameMutualCoherence_symm`, `frameMutualCoherence_le_one`,
  `frameMutualCoherence_eq_orthonormalBasis_mutualCoherence`, and
  `frameMutualCoherence_pos_of_unit`.
- Parseval frame helpers: `PaperLib.InformationTheory.norm_le_one_of_isParseval`,
  `PaperLib.InformationTheory.sum_inner_smul_eq_of_isParseval`,
  `PaperLib.InformationTheory.nonempty_of_isParseval_of_norm_eq_one`.
- `PaperLib.InformationTheory.deutsch_uncertainty_parseval`,
  `PaperLib.InformationTheory.deutsch_uncertainty_orthonormalBasis`: Deutsch's entropic uncertainty
  principle via Buzano's inequality (`InnerProductSpace.norm_inner_mul_inner_le`).
- `PaperLib.InformationTheory.ricaud_torresani_uncertainty`: Ricaud–Torrésani entropic uncertainty
  principle for arbitrary pairs of Parseval frames via Riesz–Thorin interpolation
  (`TauCeti.eLpNorm_le_rpow_mul_rpow_mul_eLpNorm_of_ne_top`) and differentiation at `t = 0`.
- `PaperLib.InformationTheory.maassen_uffink_uncertainty`: Maassen–Uffink entropic uncertainty
  principle for pairs of orthonormal bases.
- Concrete examples and bounds:
  `PaperLib.InformationTheory.hadamard_maassen_uffink_bound_eq_log_two`,
  `PaperLib.InformationTheory.deutsch_lt_maassen_uffink_hadamard`,
  `PaperLib.InformationTheory.mercedesBenzParsevalFrame`,
  `PaperLib.InformationTheory.isParseval_mercedesBenzParsevalFrame`.

## References

* K. Mahesh Krishna, *Product Entropic Uncertainty Principle*, arXiv:2411.00790 (2024) (source
  licensed under CC BY 4.0).
-/

public section

open scoped InnerProductSpace ENNReal NNReal Real
open MeasureTheory

namespace PaperLib.InformationTheory

section Definitions

variable (𝕜 : Type*) {H ι κ : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- The Shannon entropy (in nats) of the frame coefficient probability distribution
`j ↦ ‖⟪h, τ j⟫_𝕜‖ ^ 2` of a vector `h` relative to a finite family `τ : ι → H`, defined as
`∑ j : ι, ‖⟪h, τ j⟫_𝕜‖ ^ 2 * Real.log (1 / ‖⟪h, τ j⟫_𝕜‖ ^ 2)`. When `‖⟪h, τ j⟫_𝕜‖ = 0`, Mathlib's
convention `0 * Real.log (1 / 0) = 0` matches the continuous limit `0 log (1/0) = 0`. -/
noncomputable def frameShannonEntropy [Fintype ι] (τ : ι → H) (h : H) : ℝ :=
  ∑ j : ι, ‖⟪h, τ j⟫_𝕜‖ ^ 2 * Real.log (1 / ‖⟪h, τ j⟫_𝕜‖ ^ 2)

/-- Definitional formula for `PaperLib.InformationTheory.frameShannonEntropy`. -/
theorem frameShannonEntropy_def [Fintype ι] (τ : ι → H) (h : H) :
    frameShannonEntropy 𝕜 τ h =
      ∑ j : ι, ‖⟪h, τ j⟫_𝕜‖ ^ 2 * Real.log (1 / ‖⟪h, τ j⟫_𝕜‖ ^ 2) := by rfl

/-- The mutual coherence of two finite nonempty families `τ : ι → H` and `ω : κ → H`, defined as
the maximum modulus `max_{j, k} ‖⟪τ j, ω k⟫_𝕜‖`. -/
noncomputable def frameMutualCoherence [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    (τ : ι → H) (ω : κ → H) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun p : ι × κ ↦ ‖⟪τ p.1, ω p.2⟫_𝕜‖

/-- Definitional formula for `PaperLib.InformationTheory.frameMutualCoherence`. -/
theorem frameMutualCoherence_def [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    (τ : ι → H) (ω : κ → H) :
    frameMutualCoherence 𝕜 τ ω =
      Finset.univ.sup' Finset.univ_nonempty fun p : ι × κ ↦ ‖⟪τ p.1, ω p.2⟫_𝕜‖ := by rfl

end Definitions

section BasicCoherenceAndParseval

variable {𝕜 H ι κ : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

section Coherence

variable [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]

/-- Every pairwise inner product `‖⟪τ j, ω k⟫_𝕜‖` is bounded by `frameMutualCoherence 𝕜 τ ω`. -/
theorem norm_inner_le_frameMutualCoherence (τ : ι → H) (ω : κ → H) (j : ι) (k : κ) :
    ‖⟪τ j, ω k⟫_𝕜‖ ≤ frameMutualCoherence 𝕜 τ ω := by
  exact Finset.le_sup' (fun p : ι × κ ↦ ‖⟪τ p.1, ω p.2⟫_𝕜‖) (Finset.mem_univ (j, k))

/-- Upper bounds on `frameMutualCoherence 𝕜 τ ω` are equivalent to uniform pairwise bounds. -/
theorem frameMutualCoherence_le_iff {τ : ι → H} {ω : κ → H} {C : ℝ} :
    frameMutualCoherence 𝕜 τ ω ≤ C ↔ ∀ j k, ‖⟪τ j, ω k⟫_𝕜‖ ≤ C := by
  simp only [frameMutualCoherence_def, Finset.sup'_le_iff, Finset.mem_univ, forall_true_left,
    Prod.forall]

/-- Mutual coherence of two nonempty finite families is nonnegative. -/
theorem frameMutualCoherence_nonneg (τ : ι → H) (ω : κ → H) :
    0 ≤ frameMutualCoherence 𝕜 τ ω := by
  obtain ⟨j⟩ := ‹Nonempty ι›
  obtain ⟨k⟩ := ‹Nonempty κ›
  exact (norm_nonneg ⟪τ j, ω k⟫_𝕜).trans (norm_inner_le_frameMutualCoherence τ ω j k)

/-- Mutual coherence is symmetric in its two families. -/
theorem frameMutualCoherence_symm (τ : ι → H) (ω : κ → H) :
    frameMutualCoherence 𝕜 τ ω = frameMutualCoherence 𝕜 ω τ := by
  refine le_antisymm ?_ ?_ <;> rw [frameMutualCoherence_le_iff] <;> intro j k
  · rw [← inner_conj_symm, RCLike.norm_conj]
    exact norm_inner_le_frameMutualCoherence ω τ k j
  · rw [← inner_conj_symm, RCLike.norm_conj]
    exact norm_inner_le_frameMutualCoherence τ ω k j

/-- If every vector in both families has norm at most `1`, then `frameMutualCoherence 𝕜 τ ω ≤ 1`. -/
theorem frameMutualCoherence_le_one {τ : ι → H} {ω : κ → H}
    (hτ : ∀ j, ‖τ j‖ ≤ 1) (hω : ∀ k, ‖ω k‖ ≤ 1) :
    frameMutualCoherence 𝕜 τ ω ≤ 1 := by
  rw [frameMutualCoherence_le_iff]
  intro j k
  exact (norm_inner_le_norm (τ j) (ω k)).trans <| by
    simpa only [mul_one] using mul_le_mul (hτ j) (hω k) (norm_nonneg _) zero_le_one

/-- On orthonormal bases, `frameMutualCoherence` coincides with
`OrthonormalBasis.mutualCoherence`. -/
theorem frameMutualCoherence_eq_orthonormalBasis_mutualCoherence
    (b₁ : OrthonormalBasis ι 𝕜 H) (b₂ : OrthonormalBasis κ 𝕜 H) :
    frameMutualCoherence 𝕜 b₁ b₂ = b₁.mutualCoherence b₂ := by
  rw [frameMutualCoherence_def, OrthonormalBasis.mutualCoherence_def]

end Coherence

section ParsevalHelpers

variable [Fintype ι]

/-- Every member of a finite Parseval frame has norm at most `1`. -/
theorem norm_le_one_of_isParseval {τ : ι → H} (hτ : FiniteFrame.IsParseval 𝕜 τ) (j : ι) :
    ‖τ j‖ ≤ 1 := by
  rw [FiniteFrame.isParseval_iff] at hτ
  have hspec := hτ (τ j)
  have hsingle : ‖⟪τ j, τ j⟫_𝕜‖ ^ 2 ≤ ∑ i : ι, ‖⟪τ i, τ j⟫_𝕜‖ ^ 2 :=
    Finset.single_le_sum (f := fun i : ι ↦ ‖⟪τ i, τ j⟫_𝕜‖ ^ 2)
      (fun i _ ↦ sq_nonneg _) (Finset.mem_univ j)
  rw [hspec, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm] at hsingle
  have hsq : ‖τ j‖ ^ 4 ≤ ‖τ j‖ ^ 2 := by
    calc ‖τ j‖ ^ 4 = (‖τ j‖ ^ 2) ^ 2 := by ring
      _ ≤ ‖τ j‖ ^ 2 := hsingle
  by_cases h0 : ‖τ j‖ = 0
  · linarith
  · have hpos : 0 < ‖τ j‖ ^ 2 := sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))
    have hsq1 : ‖τ j‖ ^ 2 ≤ 1 := by nlinarith
    exact (sq_le_one_iff₀ (norm_nonneg _)).mp hsq1

/-- Symmetric reconstruction formula `∑ j, ⟪τ j, x⟫_𝕜 • τ j = x` for any finite Parseval frame
`τ : ι → H`, proved without `[FiniteDimensional 𝕜 H]` via polarization. -/
theorem sum_inner_smul_eq_of_isParseval {τ : ι → H} (hτ : FiniteFrame.IsParseval 𝕜 τ) (x : H) :
    ∑ j : ι, ⟪τ j, x⟫_𝕜 • τ j = x := by
  rw [FiniteFrame.isParseval_iff] at hτ
  have hquad : ∀ z : H, RCLike.re ⟪z, ∑ j : ι, ⟪τ j, z⟫_𝕜 • τ j⟫_𝕜 = RCLike.re ⟪z, z⟫_𝕜 := by
    intro z
    rw [inner_sum, map_sum]
    have hterm : ∀ j : ι, RCLike.re ⟪z, ⟪τ j, z⟫_𝕜 • τ j⟫_𝕜 = ‖⟪τ j, z⟫_𝕜‖ ^ 2 := fun j ↦ by
      rw [inner_smul_right, ← inner_conj_symm (τ j) z, RCLike.conj_mul,
        ← RCLike.ofReal_pow, RCLike.ofReal_re, RCLike.norm_conj, norm_inner_symm]
    simp_rw [hterm]
    rw [hτ z, inner_self_eq_norm_sq]
  -- Polarization of `T z := ∑ j, ⟪τ j, z⟫_𝕜 • τ j - z` shows `⟪u, T x⟫_𝕜 = 0` for all `u`.
  let T : H → H := fun z ↦ ∑ j : ι, ⟪τ j, z⟫_𝕜 • τ j - z
  have hT_zero_quad : ∀ z : H, RCLike.re ⟪z, T z⟫_𝕜 = 0 := fun z ↦ by
    simp only [T, inner_sub_right, map_sub, hquad z, sub_self]
  have hT_add : ∀ u v : H, T (u + v) = T u + T v := fun u v ↦ by
    simp only [T, inner_add_right, add_smul, Finset.sum_add_distrib]
    abel
  have hT_symm : ∀ u v : H, ⟪u, T v⟫_𝕜 = ⟪T u, v⟫_𝕜 := fun u v ↦ by
    simp only [T, inner_sub_right, inner_sub_left, inner_sum, sum_inner,
      inner_smul_right, inner_smul_left, inner_conj_symm, mul_comm]
  have hT_smul_I : ∀ u : H, T ((RCLike.I : 𝕜) • u) = (RCLike.I : 𝕜) • T u := fun u ↦ by
    simp only [T, inner_smul_right, smul_smul, smul_sub, Finset.smul_sum]
  have hre_uv : ∀ u v : H, RCLike.re ⟪u, T v⟫_𝕜 = 0 := fun u v ↦ by
    have h0 := hT_zero_quad (u + v)
    rw [hT_add, inner_add_left, inner_add_right, inner_add_right, map_add, map_add, map_add,
      hT_zero_quad u, hT_zero_quad v, zero_add, add_zero] at h0
    have hsymm : RCLike.re ⟪v, T u⟫_𝕜 = RCLike.re ⟪u, T v⟫_𝕜 := by
      rw [hT_symm, inner_re_symm]
    linarith
  have him_uv : ∀ u v : H, RCLike.im ⟪u, T v⟫_𝕜 = 0 := fun u v ↦ by
    rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜) with hI | hImI
    · exact RCLike.im_eq_zero hI _
    · have h0 := hre_uv u ((RCLike.I : 𝕜) • v)
      rw [hT_smul_I, inner_smul_right, RCLike.mul_re, RCLike.I_re, hImI] at h0
      linarith
  have hinner_zero : ∀ u v : H, ⟪u, T v⟫_𝕜 = 0 := fun u v ↦ by
    apply RCLike.ext <;> simp [hre_uv u v, him_uv u v]
  have hTT : T x = 0 := inner_self_eq_zero.mp (hinner_zero (T x) x)
  exact sub_eq_zero.mp hTT

/-- Any finite Parseval frame on a space admitting a unit vector must have a nonempty index type.
-/
theorem nonempty_of_isParseval_of_norm_eq_one {τ : ι → H} (hτ : FiniteFrame.IsParseval 𝕜 τ)
    {h : H} (hh : ‖h‖ = 1) : Nonempty ι := by
  by_contra hempty
  rw [not_nonempty_iff] at hempty
  rw [FiniteFrame.isParseval_iff] at hτ
  have hz := hτ h
  simp [hh] at hz

/-- Mutual coherence of two Parseval frames on a space containing a unit vector is strictly
positive. -/
theorem frameMutualCoherence_pos_of_unit [Fintype κ] [Nonempty ι] [Nonempty κ]
    {τ : ι → H} {ω : κ → H} (hτ : FiniteFrame.IsParseval 𝕜 τ) (hω : FiniteFrame.IsParseval 𝕜 ω)
    (hunit : ∃ h : H, ‖h‖ = 1) :
    0 < frameMutualCoherence 𝕜 τ ω := by
  obtain ⟨h, hh⟩ := hunit
  have h1 : (1 : ℝ) = ∑ j : ι, ‖⟪h, τ j⟫_𝕜‖ ^ 2 := by
    have hp := (FiniteFrame.isParseval_iff.mp hτ) h
    simp_rw [← norm_inner_symm h (τ _)] at hp
    simpa [hh] using hp.symm
  have hpos_j : ∃ j : ι, ‖⟪h, τ j⟫_𝕜‖ ^ 2 ≠ 0 := by
    by_contra hall
    push Not at hall
    simp [hall] at h1
  obtain ⟨j, hj⟩ := hpos_j
  have htj_ne : τ j ≠ 0 := fun h0 ↦ hj (by simp [h0])
  have h2 : 0 < ∑ k : κ, ‖⟪τ j, ω k⟫_𝕜‖ ^ 2 := by
    have hp := (FiniteFrame.isParseval_iff.mp hω) (τ j)
    simp_rw [← norm_inner_symm (τ j) (ω _)] at hp
    rw [hp]
    exact sq_pos_of_pos (norm_pos_iff.mpr htj_ne)
  have hpos_k : ∃ k : κ, ‖⟪τ j, ω k⟫_𝕜‖ ^ 2 ≠ 0 := by
    by_contra hall
    push Not at hall
    simp [hall] at h2
  obtain ⟨k, hk⟩ := hpos_k
  have hjk_pos : 0 < ‖⟪τ j, ω k⟫_𝕜‖ := by
    refine lt_of_le_of_ne (norm_nonneg _) (fun h0 ↦ hk ?_)
    rw [← h0]; ring
  exact hjk_pos.trans_le (norm_inner_le_frameMutualCoherence τ ω j k)

end ParsevalHelpers

section EntropyBounds

variable [Fintype ι]

/-- Nonnegativity of `frameShannonEntropy` whenever `‖h‖ = 1` and all frame vectors have norm at
most `1`. -/
theorem frameShannonEntropy_nonneg {τ : ι → H} (hτ : ∀ j, ‖τ j‖ ≤ 1) {h : H} (hh : ‖h‖ = 1) :
    0 ≤ frameShannonEntropy 𝕜 τ h := by
  rw [frameShannonEntropy_def]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  have hle1 : ‖⟪h, τ j⟫_𝕜‖ ^ 2 ≤ 1 := by
    have hcs : ‖⟪h, τ j⟫_𝕜‖ ≤ 1 :=
      (norm_inner_le_norm h (τ j)).trans (by simpa [hh] using hτ j)
    have : ‖⟪h, τ j⟫_𝕜‖ ^ 2 ≤ 1 ^ 2 := sq_le_sq' (by linarith [norm_nonneg ⟪h, τ j⟫_𝕜]) hcs
    linarith
  by_cases h0 : ‖⟪h, τ j⟫_𝕜‖ ^ 2 = 0
  · simp [h0]
  · have hpos : 0 < ‖⟪h, τ j⟫_𝕜‖ ^ 2 :=
      lt_of_le_of_ne (sq_nonneg _) (Ne.symm h0)
    have hge1 : 1 ≤ 1 / ‖⟪h, τ j⟫_𝕜‖ ^ 2 := (one_le_div hpos).mpr hle1
    exact mul_nonneg (sq_nonneg _) (Real.log_nonneg hge1)

/-- Nonnegativity of `frameShannonEntropy` for any Parseval frame and unit vector `h`. -/
theorem frameShannonEntropy_nonneg_of_isParseval {τ : ι → H} (hτ : FiniteFrame.IsParseval 𝕜 τ)
    {h : H} (hh : ‖h‖ = 1) : 0 ≤ frameShannonEntropy 𝕜 τ h :=
  frameShannonEntropy_nonneg (norm_le_one_of_isParseval hτ) hh

/-- Nonnegativity of `frameShannonEntropy` for any finite orthonormal basis and unit vector `h`. -/
theorem frameShannonEntropy_nonneg_orthonormalBasis (b : OrthonormalBasis ι 𝕜 H) {h : H}
    (hh : ‖h‖ = 1) : 0 ≤ frameShannonEntropy 𝕜 b h :=
  frameShannonEntropy_nonneg (fun j ↦ (b.orthonormal.1 j).le) hh

/-- Maximum-entropy upper bound: for any Parseval frame `τ : ι → H` and unit vector `h`,
`frameShannonEntropy 𝕜 τ h ≤ Real.log (Fintype.card ι)`. -/
theorem frameShannonEntropy_le_log_card {τ : ι → H}
    (hτ : FiniteFrame.IsParseval 𝕜 τ) {h : H} (hh : ‖h‖ = 1) :
    frameShannonEntropy 𝕜 τ h ≤ Real.log (Fintype.card ι) := by
  have : Nonempty ι := nonempty_of_isParseval_of_norm_eq_one hτ hh
  have hn_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_p : ∑ j : ι, ‖⟪h, τ j⟫_𝕜‖ ^ 2 = 1 := by
    have hp := (FiniteFrame.isParseval_iff.mp hτ) h
    simp_rw [← norm_inner_symm h (τ _)] at hp
    simpa [hh] using hp
  have hterm : ∀ j : ι,
      ‖⟪h, τ j⟫_𝕜‖ ^ 2 * Real.log (1 / ‖⟪h, τ j⟫_𝕜‖ ^ 2) ≤
        1 / (Fintype.card ι : ℝ) +
          ‖⟪h, τ j⟫_𝕜‖ ^ 2 * (Real.log (Fintype.card ι) - 1) := by
    intro j
    set p : ℝ := ‖⟪h, τ j⟫_𝕜‖ ^ 2
    by_cases hp0 : p = 0
    · simp only [hp0, zero_mul, add_zero]
      positivity
    · have hp_pos : 0 < p := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hp0)
      have hlog := Real.log_le_sub_one_of_pos (div_pos (one_pos) (mul_pos hn_pos hp_pos))
      have hmul := mul_le_mul_of_nonneg_left hlog hp_pos.le
      have hdiv_eq : p * (1 / ((Fintype.card ι : ℝ) * p) - 1) =
          1 / (Fintype.card ι : ℝ) - p := by
        field_simp [hp_pos.ne', hn_pos.ne']
      have hlog_eq : Real.log (1 / ((Fintype.card ι : ℝ) * p)) =
          Real.log (1 / p) - Real.log (Fintype.card ι) := by
        rw [one_div, Real.log_inv, Real.log_mul hn_pos.ne' hp_pos.ne',
          one_div, Real.log_inv]
        ring
      rw [hlog_eq, hdiv_eq] at hmul
      linarith
  calc frameShannonEntropy 𝕜 τ h
      = ∑ j : ι, ‖⟪h, τ j⟫_𝕜‖ ^ 2 * Real.log (1 / ‖⟪h, τ j⟫_𝕜‖ ^ 2) :=
          frameShannonEntropy_def 𝕜 τ h
    _ ≤ ∑ j : ι, (1 / (Fintype.card ι : ℝ) +
          ‖⟪h, τ j⟫_𝕜‖ ^ 2 * (Real.log (Fintype.card ι) - 1)) :=
          Finset.sum_le_sum fun j _ ↦ hterm j
    _ = ∑ _j : ι, (1 / (Fintype.card ι : ℝ)) +
          (∑ j : ι, ‖⟪h, τ j⟫_𝕜‖ ^ 2) * (Real.log (Fintype.card ι) - 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_mul]
    _ = Real.log (Fintype.card ι) := by
          rw [hsum_p, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            mul_one_div_cancel hn_pos.ne']
          ring

end EntropyBounds

end BasicCoherenceAndParseval

section DeutschUncertainty

variable {𝕜 H ι κ : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]

/-- **Deutsch Entropic Uncertainty Principle** for two finite Parseval frames `τ : ι → H` and
`ω : κ → H`: for any unit vector `h` whose frame coefficients with respect to `τ` and `ω` are
all nonzero,
`0 ≤ -2 * Real.log ((1 + frameMutualCoherence 𝕜 τ ω) / 2) ≤ H_τ(h) + H_ω(h) ≤ log |ι| + log |κ|`. -/
theorem deutsch_uncertainty_parseval {τ : ι → H} {ω : κ → H}
    (hτ : FiniteFrame.IsParseval 𝕜 τ) (hω : FiniteFrame.IsParseval 𝕜 ω)
    {h : H} (hh : ‖h‖ = 1) (hhτ : ∀ j, ⟪h, τ j⟫_𝕜 ≠ 0) (hhω : ∀ k, ⟪h, ω k⟫_𝕜 ≠ 0) :
    0 ≤ -2 * Real.log ((1 + frameMutualCoherence 𝕜 τ ω) / 2) ∧
      -2 * Real.log ((1 + frameMutualCoherence 𝕜 τ ω) / 2) ≤
        frameShannonEntropy 𝕜 τ h + frameShannonEntropy 𝕜 ω h ∧
      frameShannonEntropy 𝕜 τ h + frameShannonEntropy 𝕜 ω h ≤
        Real.log (Fintype.card ι) + Real.log (Fintype.card κ) := by
  set c : ℝ := frameMutualCoherence 𝕜 τ ω
  have hc_nonneg : 0 ≤ c := frameMutualCoherence_nonneg τ ω
  have hc_le_one : c ≤ 1 :=
    frameMutualCoherence_le_one (norm_le_one_of_isParseval hτ) (norm_le_one_of_isParseval hω)
  have hhalf_pos : 0 < (1 + c) / 2 := by linarith
  have hhalf_le : (1 + c) / 2 ≤ 1 := by linarith
  have hlower_nonneg : 0 ≤ -2 * Real.log ((1 + c) / 2) := by
    have hlog_nonpos : Real.log ((1 + c) / 2) ≤ 0 := Real.log_nonpos hhalf_pos.le hhalf_le
    nlinarith
  have hbuzano : ∀ j k,
      ‖⟪τ j, h⟫_𝕜‖ * ‖⟪h, ω k⟫_𝕜‖ ≤ (1 + c) / 2 := fun j k ↦ by
    have hb := InnerProductSpace.norm_inner_mul_inner_le (𝕜 := 𝕜) (τ j) (ω k) h
    have htau_norm : ‖τ j‖ ≤ 1 := norm_le_one_of_isParseval hτ j
    have homega_norm : ‖ω k‖ ≤ 1 := norm_le_one_of_isParseval hω k
    have hinner_le : ‖⟪τ j, ω k⟫_𝕜‖ ≤ c := norm_inner_le_frameMutualCoherence τ ω j k
    have hprod_norm : ‖τ j‖ * ‖ω k‖ ≤ 1 :=
      by simpa only [mul_one] using mul_le_mul htau_norm homega_norm (norm_nonneg _) zero_le_one
    rw [norm_mul, hh, one_pow, mul_one] at hb
    exact hb.trans (by linarith)
  have hsum_tau : ∑ j : ι, ‖⟪h, τ j⟫_𝕜‖ ^ 2 = 1 := by
    have hp := (FiniteFrame.isParseval_iff.mp hτ) h
    simp_rw [← norm_inner_symm h (τ _)] at hp
    simpa [hh] using hp
  have hsum_omega : ∑ k : κ, ‖⟪h, ω k⟫_𝕜‖ ^ 2 = 1 := by
    have hp := (FiniteFrame.isParseval_iff.mp hω) h
    simp_rw [← norm_inner_symm h (ω _)] at hp
    simpa [hh] using hp
  have hpt : ∀ j k, -2 * Real.log ((1 + c) / 2) ≤
      Real.log (1 / ‖⟪h, τ j⟫_𝕜‖ ^ 2) + Real.log (1 / ‖⟪h, ω k⟫_𝕜‖ ^ 2) := by
    intro j k
    have hj_pos : 0 < ‖⟪h, τ j⟫_𝕜‖ := norm_pos_iff.mpr (hhτ j)
    have hk_pos : 0 < ‖⟪h, ω k⟫_𝕜‖ := norm_pos_iff.mpr (hhω k)
    have hb := hbuzano j k
    rw [norm_inner_symm (τ j) h] at hb
    have hlog_le := Real.log_le_log (mul_pos hj_pos hk_pos) hb
    have hlog_eq :
        -2 * Real.log (‖⟪h, τ j⟫_𝕜‖ * ‖⟪h, ω k⟫_𝕜‖) =
          Real.log (1 / ‖⟪h, τ j⟫_𝕜‖ ^ 2) + Real.log (1 / ‖⟪h, ω k⟫_𝕜‖ ^ 2) := by
      rw [Real.log_mul hj_pos.ne' hk_pos.ne', one_div, Real.log_inv, one_div, Real.log_inv,
        Real.log_pow, Real.log_pow]
      push_cast
      ring
    linarith
  have hdouble :
      -2 * Real.log ((1 + c) / 2) ≤
        frameShannonEntropy 𝕜 τ h + frameShannonEntropy 𝕜 ω h := by
    have hsum_weighted :
        ∑ j : ι, ∑ k : κ, ‖⟪h, τ j⟫_𝕜‖ ^ 2 * ‖⟪h, ω k⟫_𝕜‖ ^ 2 *
          (-2 * Real.log ((1 + c) / 2)) ≤
          ∑ j : ι, ∑ k : κ, ‖⟪h, τ j⟫_𝕜‖ ^ 2 * ‖⟪h, ω k⟫_𝕜‖ ^ 2 *
            (Real.log (1 / ‖⟪h, τ j⟫_𝕜‖ ^ 2) + Real.log (1 / ‖⟪h, ω k⟫_𝕜‖ ^ 2)) := by
      refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
      exact mul_le_mul_of_nonneg_left (hpt j k) (by positivity)
    have hlhs :
        ∑ j : ι, ∑ k : κ, ‖⟪h, τ j⟫_𝕜‖ ^ 2 * ‖⟪h, ω k⟫_𝕜‖ ^ 2 *
          (-2 * Real.log ((1 + c) / 2)) = -2 * Real.log ((1 + c) / 2) := by
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum, hsum_omega, mul_one, hsum_tau, one_mul]
    have hrhs :
        ∑ j : ι, ∑ k : κ, ‖⟪h, τ j⟫_𝕜‖ ^ 2 * ‖⟪h, ω k⟫_𝕜‖ ^ 2 *
          (Real.log (1 / ‖⟪h, τ j⟫_𝕜‖ ^ 2) + Real.log (1 / ‖⟪h, ω k⟫_𝕜‖ ^ 2)) =
          frameShannonEntropy 𝕜 τ h + frameShannonEntropy 𝕜 ω h := by
      have hterm_eq : ∀ j : ι, ∀ k : κ,
          ‖⟪h, τ j⟫_𝕜‖ ^ 2 * ‖⟪h, ω k⟫_𝕜‖ ^ 2 *
            (Real.log (1 / ‖⟪h, τ j⟫_𝕜‖ ^ 2) + Real.log (1 / ‖⟪h, ω k⟫_𝕜‖ ^ 2)) =
            (‖⟪h, τ j⟫_𝕜‖ ^ 2 * Real.log (1 / ‖⟪h, τ j⟫_𝕜‖ ^ 2)) * ‖⟪h, ω k⟫_𝕜‖ ^ 2 +
            ‖⟪h, τ j⟫_𝕜‖ ^ 2 * (‖⟪h, ω k⟫_𝕜‖ ^ 2 * Real.log (1 / ‖⟪h, ω k⟫_𝕜‖ ^ 2)) := by
        intro j k; ring
      simp_rw [hterm_eq, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        hsum_tau, hsum_omega, mul_one, one_mul, frameShannonEntropy_def]
    linarith
  have hupper :
      frameShannonEntropy 𝕜 τ h + frameShannonEntropy 𝕜 ω h ≤
        Real.log (Fintype.card ι) + Real.log (Fintype.card κ) :=
    add_le_add (frameShannonEntropy_le_log_card hτ hh) (frameShannonEntropy_le_log_card hω hh)
  exact ⟨hlower_nonneg, hdouble, hupper⟩

/-- **Deutsch Entropic Uncertainty Principle** for two finite orthonormal bases `b₁` and `b₂`:
`0 ≤ -2 * Real.log ((1 + b₁.mutualCoherence b₂) / 2) ≤ H_{b₁}(h) + H_{b₂}(h) ≤ 2 * log |ι|`. -/
theorem deutsch_uncertainty_orthonormalBasis (b₁ b₂ : OrthonormalBasis ι 𝕜 H)
    {h : H} (hh : ‖h‖ = 1) (hh₁ : ∀ j, ⟪h, b₁ j⟫_𝕜 ≠ 0) (hh₂ : ∀ k, ⟪h, b₂ k⟫_𝕜 ≠ 0) :
    0 ≤ -2 * Real.log ((1 + b₁.mutualCoherence b₂) / 2) ∧
      -2 * Real.log ((1 + b₁.mutualCoherence b₂) / 2) ≤
        frameShannonEntropy 𝕜 b₁ h + frameShannonEntropy 𝕜 b₂ h ∧
      frameShannonEntropy 𝕜 b₁ h + frameShannonEntropy 𝕜 b₂ h ≤
        2 * Real.log (Fintype.card ι) := by
  have hd := deutsch_uncertainty_parseval
    (FiniteFrame.isParseval_orthonormalBasis b₁)
    (FiniteFrame.isParseval_orthonormalBasis b₂) hh hh₁ hh₂
  rw [frameMutualCoherence_eq_orthonormalBasis_mutualCoherence] at hd
  simpa [two_mul] using hd

end DeutschUncertainty

section RicaudTorresaniAndMaassenUffink

section PrivateRieszThorinHelpers

variable {𝕜 : Type*} [RCLike 𝕜]

private def rcLikeToComplex : 𝕜 →+* ℂ where
  toFun x := ⟨RCLike.re x, RCLike.im x⟩
  map_one' := by apply Complex.ext <;> simp
  map_mul' x y := by
    apply Complex.ext
    · simp [RCLike.mul_re]
    · simp [RCLike.mul_im]
  map_zero' := by apply Complex.ext <;> simp
  map_add' x y := by apply Complex.ext <;> simp

private lemma norm_rcLikeToComplex (x : 𝕜) : ‖rcLikeToComplex x‖ = ‖x‖ := by
  have hsq : ‖rcLikeToComplex x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, ← RCLike.normSq_eq_def', RCLike.normSq_apply,
      ← sq, ← sq]
    simp only [rcLikeToComplex, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, sq]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma rcLikeToComplex_of_I_eq_zero (hI : (RCLike.I : 𝕜) = 0) (x : 𝕜) :
    rcLikeToComplex x = (RCLike.re x : ℂ) := by
  apply Complex.ext
  · simp [rcLikeToComplex]
  · simp [rcLikeToComplex, RCLike.im_eq_zero hI]

private noncomputable def complexToRCLikeOfINeZero (z : ℂ) : 𝕜 :=
  (z.re : 𝕜) + (z.im : 𝕜) * (RCLike.I : 𝕜)

private lemma rcLikeToComplex_complexToRCLikeOfINeZero (hImI : RCLike.im (RCLike.I : 𝕜) = 1)
    (z : ℂ) :
    rcLikeToComplex (complexToRCLikeOfINeZero (𝕜 := 𝕜) z) = z := by
  apply Complex.ext <;>
    simp [rcLikeToComplex, complexToRCLikeOfINeZero, RCLike.I_re, hImI]

private lemma eLpNorm_count_eq_ofReal_sum_rpow {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    {p : ℝ} (hp : 0 < p) (f : α → ℂ) :
    eLpNorm f (ENNReal.ofReal p) (Measure.count : Measure α) =
      ENNReal.ofReal ((∑ x : α, ‖f x‖ ^ p) ^ (1 / p)) := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hsum : ∑ x : α, ‖f x‖ₑ ^ p = ENNReal.ofReal (∑ x : α, ‖f x‖ ^ p) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun x _ ↦ Real.rpow_nonneg (norm_nonneg (f x)) p]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (f x)) hp.le]
  rw [MeasureTheory.eLpNorm_count_eq_tsum hp0 ENNReal.ofReal_ne_top f,
    ENNReal.toReal_ofReal hp.le, tsum_fintype, hsum,
    ENNReal.ofReal_rpow_of_nonneg
      (Finset.sum_nonneg fun x _ ↦ Real.rpow_nonneg (norm_nonneg (f x)) p) (by positivity)]

private lemma eLpNorm_count_one_eq_ofReal_sum {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (f : α → ℂ) :
    eLpNorm f 1 (Measure.count : Measure α) = ENNReal.ofReal (∑ x : α, ‖f x‖) := by
  have h := eLpNorm_count_eq_ofReal_sum_rpow (α := α) zero_lt_one f
  simpa using h

private lemma eLpNorm_count_two_eq_ofReal_sqrt_sum {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (f : α → ℂ) :
    eLpNorm f 2 (Measure.count : Measure α) =
      ENNReal.ofReal (Real.sqrt (∑ x : α, ‖f x‖ ^ 2)) := by
  have h := eLpNorm_count_eq_ofReal_sum_rpow (α := α) (by norm_num : (0 : ℝ) < 2) f
  have h2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  rw [h2] at h
  rw [h, Real.sqrt_eq_rpow]
  simp_rw [show ∀ x : α, ‖f x‖ ^ (2 : ℝ) = ‖f x‖ ^ (2 : ℕ) from fun x ↦ Real.rpow_two ‖f x‖]

private lemma eLpNorm_count_top_le_ofReal_of_forall {α : Type*}
    [MeasurableSpace α] [DiscreteMeasurableSpace α]
    {f : α → ℂ} {C : ℝ} (hf : ∀ x, ‖f x‖ ≤ C) :
    eLpNorm f ∞ (Measure.count : Measure α) ≤ ENNReal.ofReal C := by
  rw [eLpNorm_exponent_top Measurable.of_discrete.aestronglyMeasurable, eLpNormEssSup_count]
  refine iSup_le fun x ↦ ?_
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hf x)

private lemma overlapMatrix_l2_contraction {H ι κ : Type*}
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [Fintype ι] [Fintype κ]
    {τ : ι → H} {ω : κ → H}
    (hτ : FiniteFrame.IsParseval 𝕜 τ) (hω : FiniteFrame.IsParseval 𝕜 ω)
    (a : ι → ℂ) :
    ∑ k : κ, ‖∑ j : ι, rcLikeToComplex (⟪ω k, τ j⟫_𝕜) * a j‖ ^ 2 ≤
      ∑ j : ι, ‖a j‖ ^ 2 := by
  rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜) with hI | hImI
  · let aRe : ι → 𝕜 := fun j ↦ ((a j).re : 𝕜)
    let aIm : ι → 𝕜 := fun j ↦ ((a j).im : 𝕜)
    let xRe : H := ∑ j : ι, aRe j • τ j
    let xIm : H := ∑ j : ι, aIm j • τ j
    have ha_norm : ∀ j : ι, ‖a j‖ ^ 2 = ‖aRe j‖ ^ 2 + ‖aIm j‖ ^ 2 := fun j ↦ by
      rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq]
      simp [aRe, aIm, sq_abs]
    have hsplit : ∀ k : κ,
        ‖∑ j : ι, rcLikeToComplex (⟪ω k, τ j⟫_𝕜) * a j‖ ^ 2 =
          ‖⟪ω k, xRe⟫_𝕜‖ ^ 2 + ‖⟪ω k, xIm⟫_𝕜‖ ^ 2 := fun k ↦ by
      have hre_sum :
          (∑ j : ι, rcLikeToComplex (⟪ω k, τ j⟫_𝕜) * a j).re =
            RCLike.re ⟪ω k, xRe⟫_𝕜 := by
        simp only [Complex.re_sum, xRe, inner_sum, inner_smul_right, map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [rcLikeToComplex_of_I_eq_zero hI, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, RCLike.mul_re,
          RCLike.im_eq_zero hI (⟪ω k, τ j⟫_𝕜)]
        simp [aRe, mul_comm]
      have him_sum :
          (∑ j : ι, rcLikeToComplex (⟪ω k, τ j⟫_𝕜) * a j).im =
            RCLike.re ⟪ω k, xIm⟫_𝕜 := by
        simp only [Complex.im_sum, xIm, inner_sum, inner_smul_right, map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [rcLikeToComplex_of_I_eq_zero hI, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero, RCLike.mul_re,
          RCLike.im_eq_zero hI (⟪ω k, τ j⟫_𝕜)]
        simp [aIm, mul_comm]
      have him_k_re : RCLike.im ⟪ω k, xRe⟫_𝕜 = 0 := RCLike.im_eq_zero hI _
      have him_k_im : RCLike.im ⟪ω k, xIm⟫_𝕜 = 0 := RCLike.im_eq_zero hI _
      have hnorm_re : ‖⟪ω k, xRe⟫_𝕜‖ ^ 2 = (RCLike.re ⟪ω k, xRe⟫_𝕜) ^ 2 := by
        rw [← RCLike.normSq_eq_def', RCLike.normSq_apply, him_k_re, mul_zero, add_zero, sq]
      have hnorm_im : ‖⟪ω k, xIm⟫_𝕜‖ ^ 2 = (RCLike.re ⟪ω k, xIm⟫_𝕜) ^ 2 := by
        rw [← RCLike.normSq_eq_def', RCLike.normSq_apply, him_k_im, mul_zero, add_zero, sq]
      rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq, hre_sum, him_sum, hnorm_re, hnorm_im]
    have hxRe_norm : ∑ k : κ, ‖⟪ω k, xRe⟫_𝕜‖ ^ 2 = ‖xRe‖ ^ 2 :=
      (FiniteFrame.isParseval_iff.mp hω) xRe
    have hxIm_norm : ∑ k : κ, ‖⟪ω k, xIm⟫_𝕜‖ ^ 2 = ‖xIm‖ ^ 2 :=
      (FiniteFrame.isParseval_iff.mp hω) xIm
    -- Synthesis of a Parseval frame is a contraction.
    have hsynth_le : ∀ (c : ι → 𝕜), ‖∑ j : ι, c j • τ j‖ ^ 2 ≤ ∑ j : ι, ‖c j‖ ^ 2 := by
      intro c
      set y : H := ∑ j : ι, c j • τ j
      have hy_sq : ‖y‖ ^ 2 ≤
          Real.sqrt (∑ j : ι, ‖c j‖ ^ 2) * Real.sqrt (∑ j : ι, ‖⟪τ j, y⟫_𝕜‖ ^ 2) := by
        have hinner : RCLike.re ⟪y, y⟫_𝕜 =
            ∑ j : ι, RCLike.re (starRingEnd 𝕜 (c j) * ⟪τ j, y⟫_𝕜) := by
          simp only [y, sum_inner, inner_smul_left, map_sum]
        calc ‖y‖ ^ 2
            = RCLike.re ⟪y, y⟫_𝕜 := (inner_self_eq_norm_sq y).symm
          _ = ∑ j : ι, RCLike.re (starRingEnd 𝕜 (c j) * ⟪τ j, y⟫_𝕜) := hinner
          _ ≤ ∑ j : ι, ‖starRingEnd 𝕜 (c j) * ⟪τ j, y⟫_𝕜‖ :=
              Finset.sum_le_sum fun j _ ↦ RCLike.re_le_norm _
          _ = ∑ j : ι, ‖c j‖ * ‖⟪τ j, y⟫_𝕜‖ := by simp_rw [norm_mul, RCLike.norm_conj]
          _ ≤ Real.sqrt (∑ j : ι, ‖c j‖ ^ 2) * Real.sqrt (∑ j : ι, ‖⟪τ j, y⟫_𝕜‖ ^ 2) :=
              Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      have hy_pars : ∑ j : ι, ‖⟪τ j, y⟫_𝕜‖ ^ 2 = ‖y‖ ^ 2 :=
        (FiniteFrame.isParseval_iff.mp hτ) y
      rw [hy_pars, Real.sqrt_sq (norm_nonneg y)] at hy_sq
      by_cases hy0 : ‖y‖ = 0
      · rw [hy0, zero_pow two_ne_zero]
        exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      · have hy_pos : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg y) (Ne.symm hy0)
        have hy_le : ‖y‖ ≤ Real.sqrt (∑ j : ι, ‖c j‖ ^ 2) := by nlinarith
        calc ‖y‖ ^ 2 ≤ (Real.sqrt (∑ j : ι, ‖c j‖ ^ 2)) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg y) hy_le 2
          _ = ∑ j : ι, ‖c j‖ ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    calc ∑ k : κ, ‖∑ j : ι, rcLikeToComplex (⟪ω k, τ j⟫_𝕜) * a j‖ ^ 2
        = ∑ k : κ, (‖⟪ω k, xRe⟫_𝕜‖ ^ 2 + ‖⟪ω k, xIm⟫_𝕜‖ ^ 2) :=
            Finset.sum_congr rfl fun k _ ↦ hsplit k
      _ = ∑ k : κ, ‖⟪ω k, xRe⟫_𝕜‖ ^ 2 + ∑ k : κ, ‖⟪ω k, xIm⟫_𝕜‖ ^ 2 :=
            Finset.sum_add_distrib
      _ = ‖xRe‖ ^ 2 + ‖xIm‖ ^ 2 := by rw [hxRe_norm, hxIm_norm]
      _ ≤ ∑ j : ι, ‖aRe j‖ ^ 2 + ∑ j : ι, ‖aIm j‖ ^ 2 :=
            add_le_add (hsynth_le aRe) (hsynth_le aIm)
      _ = ∑ j : ι, (‖aRe j‖ ^ 2 + ‖aIm j‖ ^ 2) := Finset.sum_add_distrib.symm
      _ = ∑ j : ι, ‖a j‖ ^ 2 := Finset.sum_congr rfl fun j _ ↦ (ha_norm j).symm
  · let a' : ι → 𝕜 := fun j ↦ complexToRCLikeOfINeZero (𝕜 := 𝕜) (a j)
    let x : H := ∑ j : ι, a' j • τ j
    have ha'_norm : ∀ j : ι, ‖a' j‖ = ‖a j‖ := fun j ↦ by
      rw [← norm_rcLikeToComplex (a' j),
        rcLikeToComplex_complexToRCLikeOfINeZero hImI (a j)]
    have ha'_eq : ∀ k : κ,
        ‖∑ j : ι, rcLikeToComplex (⟪ω k, τ j⟫_𝕜) * a j‖ = ‖⟪ω k, x⟫_𝕜‖ := fun k ↦ by
      rw [← norm_rcLikeToComplex (⟪ω k, x⟫_𝕜)]
      congr 1
      simp only [x, inner_sum, inner_smul_right, map_sum, map_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [rcLikeToComplex_complexToRCLikeOfINeZero hImI, mul_comm]
    have hx_pars : ∑ k : κ, ‖⟪ω k, x⟫_𝕜‖ ^ 2 = ‖x‖ ^ 2 :=
      (FiniteFrame.isParseval_iff.mp hω) x
    have hy_sq : ‖x‖ ^ 2 ≤
        Real.sqrt (∑ j : ι, ‖a' j‖ ^ 2) * Real.sqrt (∑ j : ι, ‖⟪τ j, x⟫_𝕜‖ ^ 2) := by
      have hinner : RCLike.re ⟪x, x⟫_𝕜 =
          ∑ j : ι, RCLike.re (starRingEnd 𝕜 (a' j) * ⟪τ j, x⟫_𝕜) := by
        simp only [x, sum_inner, inner_smul_left, map_sum]
      calc ‖x‖ ^ 2
          = RCLike.re ⟪x, x⟫_𝕜 := (inner_self_eq_norm_sq x).symm
        _ = ∑ j : ι, RCLike.re (starRingEnd 𝕜 (a' j) * ⟪τ j, x⟫_𝕜) := hinner
        _ ≤ ∑ j : ι, ‖starRingEnd 𝕜 (a' j) * ⟪τ j, x⟫_𝕜‖ :=
            Finset.sum_le_sum fun j _ ↦ RCLike.re_le_norm _
        _ = ∑ j : ι, ‖a' j‖ * ‖⟪τ j, x⟫_𝕜‖ := by simp_rw [norm_mul, RCLike.norm_conj]
        _ ≤ Real.sqrt (∑ j : ι, ‖a' j‖ ^ 2) * Real.sqrt (∑ j : ι, ‖⟪τ j, x⟫_𝕜‖ ^ 2) :=
            Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    have hx_pars_tau : ∑ j : ι, ‖⟪τ j, x⟫_𝕜‖ ^ 2 = ‖x‖ ^ 2 :=
      (FiniteFrame.isParseval_iff.mp hτ) x
    rw [hx_pars_tau, Real.sqrt_sq (norm_nonneg x)] at hy_sq
    have hsynth : ‖x‖ ^ 2 ≤ ∑ j : ι, ‖a' j‖ ^ 2 := by
      by_cases hx0 : ‖x‖ = 0
      · rw [hx0, zero_pow two_ne_zero]
        exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      · have hx_pos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx0)
        have hx_le : ‖x‖ ≤ Real.sqrt (∑ j : ι, ‖a' j‖ ^ 2) := by nlinarith
        calc ‖x‖ ^ 2 ≤ (Real.sqrt (∑ j : ι, ‖a' j‖ ^ 2)) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg x) hx_le 2
          _ = ∑ j : ι, ‖a' j‖ ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    calc ∑ k : κ, ‖∑ j : ι, rcLikeToComplex (⟪ω k, τ j⟫_𝕜) * a j‖ ^ 2
        = ∑ k : κ, ‖⟪ω k, x⟫_𝕜‖ ^ 2 :=
            Finset.sum_congr rfl fun k _ ↦ congrArg (· ^ 2) (ha'_eq k)
      _ = ‖x‖ ^ 2 := hx_pars
      _ ≤ ∑ j : ι, ‖a' j‖ ^ 2 := hsynth
      _ = ∑ j : ι, ‖a j‖ ^ 2 := Finset.sum_congr rfl fun j _ ↦ by rw [ha'_norm j]

private lemma finite_interp_norm_le {H ι κ : Type*}
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    {τ : ι → H} {ω : κ → H}
    (hτ : FiniteFrame.IsParseval 𝕜 τ) (hω : FiniteFrame.IsParseval 𝕜 ω)
    (h : H) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    (∑ k : κ, ‖⟪h, ω k⟫_𝕜‖ ^ (2 / (1 - t))) ^ ((1 - t) / 2) ≤
      frameMutualCoherence 𝕜 τ ω ^ t *
        (∑ j : ι, ‖⟪h, τ j⟫_𝕜‖ ^ (2 / (1 + t))) ^ ((1 + t) / 2) := by
  classical
  let _ : MeasurableSpace ι := ⊤
  let _ : MeasurableSpace κ := ⊤
  have _ : DiscreteMeasurableSpace ι := ⟨fun _ ↦ trivial⟩
  have _ : DiscreteMeasurableSpace κ := ⟨fun _ ↦ trivial⟩
  let A : κ → ι → ℂ := fun k j ↦ rcLikeToComplex (⟪ω k, τ j⟫_𝕜)
  let Tfun : (ι → ℂ) → (κ → ℂ) := fun f k ↦ ∑ j : ι, A k j * f j
  let Tlin : SimpleFunc ι ℂ →ₗ[ℂ] (κ →ₘ[Measure.count] ℂ) :=
    { toFun := fun f ↦ AEEqFun.mk (Tfun f) (Measurable.of_discrete.aestronglyMeasurable)
      map_add' := fun f g ↦ by
        rw [AEEqFun.mk_add_mk]
        congr 1
        ext k
        simp only [Tfun, FunLike.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, AEEqFun.smul_mk]
        congr 1
        ext k
        simp only [Tfun, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring }
  have hT_eq : ∀ f : SimpleFunc ι ℂ, (Tlin f : κ → ℂ) =ᵐ[Measure.count] Tfun f :=
    fun f ↦ AEEqFun.coeFn_mk _ _
  let M₀ : ℝ≥0 := ⟨frameMutualCoherence 𝕜 τ ω, frameMutualCoherence_nonneg τ ω⟩
  have hM₀_coe : (M₀ : ℝ) = frameMutualCoherence 𝕜 τ ω := rfl
  have h0 : ∀ f : SimpleFunc ι ℂ,
      eLpNorm (Tlin f) ∞ Measure.count ≤ M₀ * eLpNorm f 1 Measure.count := by
    intro f
    rw [eLpNorm_congr_ae (hT_eq f), eLpNorm_count_one_eq_ofReal_sum (⇑f),
      ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg M₀)]
    refine eLpNorm_count_top_le_ofReal_of_forall fun k ↦ ?_
    calc ‖Tfun f k‖
        = ‖∑ j : ι, A k j * f j‖ := rfl
      _ ≤ ∑ j : ι, ‖A k j * f j‖ := norm_sum_le _ _
      _ = ∑ j : ι, ‖⟪ω k, τ j⟫_𝕜‖ * ‖f j‖ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [norm_mul, norm_rcLikeToComplex]
      _ ≤ ∑ j : ι, (M₀ : ℝ) * ‖f j‖ := by
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          rw [hM₀_coe, norm_inner_symm (ω k) (τ j)]
          exact norm_inner_le_frameMutualCoherence τ ω j k
      _ = (M₀ : ℝ) * ∑ j : ι, ‖f j‖ := (Finset.mul_sum _ _ _).symm
  have h1 : ∀ f : SimpleFunc ι ℂ,
      eLpNorm (Tlin f) 2 Measure.count ≤ (1 : ℝ≥0) * eLpNorm f 2 Measure.count := by
    intro f
    rw [ENNReal.coe_one, one_mul, eLpNorm_congr_ae (hT_eq f),
      eLpNorm_count_two_eq_ofReal_sqrt_sum, eLpNorm_count_two_eq_ofReal_sqrt_sum]
    refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)
    exact overlapMatrix_l2_contraction hτ hω (⇑f)
  set θ : ℝ := 1 - t
  have hθ : θ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  set pReal : ℝ := 2 / (1 + t)
  set qReal : ℝ := 2 / (1 - t)
  have hpReal_pos : 0 < pReal := by positivity
  have hqReal_pos : 0 < qReal := by
    have : 0 < 1 - t := by linarith
    positivity
  set p : ℝ≥0∞ := ENNReal.ofReal pReal
  set q : ℝ≥0∞ := ENNReal.ofReal qReal
  have hq_ne_top : q ≠ ∞ := ENNReal.ofReal_ne_top
  have hhalf_ofReal : ENNReal.ofReal (2⁻¹ : ℝ) = (2 : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos zero_lt_two]
    norm_num
  have hp_eq : p⁻¹ = ENNReal.ofReal (1 - θ) * (1 : ℝ≥0∞)⁻¹ + ENNReal.ofReal θ * (2 : ℝ≥0∞)⁻¹ := by
    have hpReal_inv : pReal⁻¹ = (1 - θ) * 1 + θ * 2⁻¹ := by
      simp only [pReal, θ, inv_div]
      ring
    rw [← ENNReal.ofReal_inv_of_pos hpReal_pos, hpReal_inv,
      ENNReal.ofReal_add (by nlinarith [hθ.1, hθ.2]) (by nlinarith [hθ.1, hθ.2]),
      ENNReal.ofReal_mul (sub_nonneg.mpr hθ.2.le), ENNReal.ofReal_mul hθ.1.le,
      ENNReal.ofReal_one, inv_one, hhalf_ofReal]
  have hq_eq : q⁻¹ = ENNReal.ofReal (1 - θ) * (∞ : ℝ≥0∞)⁻¹ + ENNReal.ofReal θ * (2 : ℝ≥0∞)⁻¹ := by
    have hqReal_inv : qReal⁻¹ = θ * 2⁻¹ := by
      simp only [qReal, θ, inv_div]
      ring
    rw [← ENNReal.ofReal_inv_of_pos hqReal_pos, hqReal_inv,
      ENNReal.ofReal_mul hθ.1.le, hhalf_ofReal, ENNReal.inv_top, mul_zero, zero_add]
  let fFun : ι → ℂ := fun j ↦ rcLikeToComplex (⟪τ j, h⟫_𝕜)
  let fSimp : SimpleFunc ι ℂ := SimpleFunc.ofFinite fFun
  have hRT := TauCeti.eLpNorm_le_rpow_mul_rpow_mul_eLpNorm_of_ne_top
    (T := Tlin) (μ := (Measure.count : Measure ι)) (ν := (Measure.count : Measure κ))
    (p₀ := 1) (p₁ := 2) (p := p) (q₀ := ∞) (q₁ := 2) (q := q)
    le_top one_le_two hθ hp_eq hq_eq hq_ne_top h0 h1 fSimp
  have hTf_eq : ∀ k : κ, Tfun fSimp k = rcLikeToComplex (⟪ω k, h⟫_𝕜) := fun k ↦ by
    have hrec := sum_inner_smul_eq_of_isParseval hτ h
    have hinner_rec : ⟪ω k, h⟫_𝕜 = ⟪ω k, ∑ j : ι, ⟪τ j, h⟫_𝕜 • τ j⟫_𝕜 := by
      nth_rw 1 [← hrec]
    rw [hinner_rec, inner_sum]
    simp only [inner_smul_right, map_sum, map_mul, Tfun, fSimp, SimpleFunc.ofFinite,
      SimpleFunc.coe_mk, fFun, A]
    refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hnorm_f : ∀ j : ι, ‖fSimp j‖ = ‖⟪h, τ j⟫_𝕜‖ := fun j ↦ by
    change ‖rcLikeToComplex (⟪τ j, h⟫_𝕜)‖ = _
    rw [norm_rcLikeToComplex, norm_inner_symm]
  have hnorm_Tf : ∀ k : κ, ‖Tfun fSimp k‖ = ‖⟪h, ω k⟫_𝕜‖ := fun k ↦ by
    rw [hTf_eq k, norm_rcLikeToComplex, norm_inner_symm]
  rw [eLpNorm_congr_ae (hT_eq fSimp),
    eLpNorm_count_eq_ofReal_sum_rpow hqReal_pos (Tfun fSimp),
    eLpNorm_count_eq_ofReal_sum_rpow hpReal_pos ⇑fSimp] at hRT
  simp_rw [hnorm_Tf, hnorm_f] at hRT
  rw [NNReal.one_rpow, mul_one, show 1 - θ = t by simp [θ],
    ← ENNReal.ofReal_coe_nnreal, NNReal.coe_rpow, hM₀_coe,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (frameMutualCoherence_nonneg τ ω) _)] at hRT
  have hR_nn : 0 ≤ (∑ j : ι, ‖⟪h, τ j⟫_𝕜‖ ^ pReal) ^ (1 / pReal) :=
    Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _
  have hM_nn : 0 ≤ frameMutualCoherence 𝕜 τ ω ^ t :=
    Real.rpow_nonneg (frameMutualCoherence_nonneg τ ω) _
  have hreal := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hM_nn hR_nn)).mp hRT
  simpa [pReal, qReal, one_div] using hreal

end PrivateRieszThorinHelpers

section MainTheorems

variable {𝕜 H ι κ : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]

/-- **Ricaud–Torrésani Entropic Uncertainty Principle**: for any two finite Parseval frames
`τ : ι → H` and `ω : κ → H` and any unit vector `h : H` with nonzero frame coefficients
`⟪h, τ j⟫_𝕜 ≠ 0` and `⟪h, ω k⟫_𝕜 ≠ 0`,
`-2 * Real.log (frameMutualCoherence 𝕜 τ ω) ≤
  frameShannonEntropy 𝕜 τ h + frameShannonEntropy 𝕜 ω h`.
Proved over both `ℝ` and `ℂ` via Riesz–Thorin interpolation (`TauCeti`) and differentiation of
the interpolated `L^p`–`L^q` norms at `t = 0`. -/
theorem ricaud_torresani_uncertainty {τ : ι → H} {ω : κ → H}
    (hτ : FiniteFrame.IsParseval 𝕜 τ) (hω : FiniteFrame.IsParseval 𝕜 ω)
    {h : H} (hh : ‖h‖ = 1) (hhτ : ∀ j, ⟪h, τ j⟫_𝕜 ≠ 0) (hhω : ∀ k, ⟪h, ω k⟫_𝕜 ≠ 0) :
    -2 * Real.log (frameMutualCoherence 𝕜 τ ω) ≤
      frameShannonEntropy 𝕜 τ h + frameShannonEntropy 𝕜 ω h := by
  set c : ℝ := frameMutualCoherence 𝕜 τ ω
  have hc_pos : 0 < c := frameMutualCoherence_pos_of_unit hτ hω ⟨h, hh⟩
  have hsum_tau : ∑ j : ι, ‖⟪h, τ j⟫_𝕜‖ ^ 2 = 1 := by
    have hp := (FiniteFrame.isParseval_iff.mp hτ) h
    simp_rw [← norm_inner_symm h (τ _)] at hp
    simpa [hh] using hp
  have hsum_omega : ∑ k : κ, ‖⟪h, ω k⟫_𝕜‖ ^ 2 = 1 := by
    have hp := (FiniteFrame.isParseval_iff.mp hω) h
    simp_rw [← norm_inner_symm h (ω _)] at hp
    simpa [hh] using hp
  let qExp : ℝ → ℝ := fun t ↦ 2 / (1 - t)
  let pExp : ℝ → ℝ := fun t ↦ 2 / (1 + t)
  let u : ℝ → ℝ := fun t ↦ ∑ k : κ, ‖⟪h, ω k⟫_𝕜‖ ^ qExp t
  let v : ℝ → ℝ := fun t ↦ ∑ j : ι, ‖⟪h, τ j⟫_𝕜‖ ^ pExp t
  let Φ : ℝ → ℝ := fun t ↦
    ((1 - t) / 2) * Real.log (u t) - ((1 + t) / 2) * Real.log (v t) - t * Real.log c
  have hu0 : u 0 = 1 := by
    simp only [u, qExp, sub_zero, div_one]
    simpa [Real.rpow_two] using hsum_omega
  have hv0 : v 0 = 1 := by
    simp only [v, pExp, add_zero, div_one]
    simpa [Real.rpow_two] using hsum_tau
  have hΦ0 : Φ 0 = 0 := by simp [Φ, hu0, hv0]
  have hΦ_le : ∀ t : ℝ, 0 < t → t < 1 → Φ t ≤ 0 := by
    intro t ht0 ht1
    have hnorm := finite_interp_norm_le hτ hω h ht0 ht1
    have hu_pos : 0 < u t := Finset.sum_pos
      (fun k _ ↦ Real.rpow_pos_of_pos (norm_pos_iff.mpr (hhω k)) _) Finset.univ_nonempty
    have hv_pos : 0 < v t := Finset.sum_pos
      (fun j _ ↦ Real.rpow_pos_of_pos (norm_pos_iff.mpr (hhτ j)) _) Finset.univ_nonempty
    have h_lhs_pos : 0 < u t ^ ((1 - t) / 2) := Real.rpow_pos_of_pos hu_pos _
    have hlog := Real.log_le_log h_lhs_pos hnorm
    rw [Real.log_mul (Real.rpow_pos_of_pos hc_pos _).ne' (Real.rpow_pos_of_pos hv_pos _).ne',
      Real.log_rpow hu_pos, Real.log_rpow hv_pos, Real.log_rpow hc_pos] at hlog
    dsimp only [Φ]
    linarith [hlog]
  have hqExp_deriv : HasDerivAt qExp 2 0 := by
    have hden : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) 0 := by
      have hd := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (0 : ℝ))
      change HasDerivAt (fun t : ℝ ↦ 1 - t) (0 - 1) 0 at hd
      exact hd.congr_deriv (by ring)
    have hnum : HasDerivAt (fun _ : ℝ ↦ (2 : ℝ)) 0 0 := hasDerivAt_const 0 2
    have hdiv := hnum.div hden (by norm_num : (1 : ℝ) - 0 ≠ 0)
    change HasDerivAt qExp _ 0 at hdiv
    exact hdiv.congr_deriv (by ring)
  have hpExp_deriv : HasDerivAt pExp (-2) 0 := by
    have hden : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 0 := by
      have hd := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (hasDerivAt_id (0 : ℝ))
      change HasDerivAt (fun t : ℝ ↦ 1 + t) (0 + 1) 0 at hd
      exact hd.congr_deriv (by ring)
    have hnum : HasDerivAt (fun _ : ℝ ↦ (2 : ℝ)) 0 0 := hasDerivAt_const 0 2
    have hdiv := hnum.div hden (by norm_num : (1 : ℝ) + 0 ≠ 0)
    change HasDerivAt pExp _ 0 at hdiv
    exact hdiv.congr_deriv (by ring)
  have hu_deriv : HasDerivAt u
      (∑ k : κ, 2 * ‖⟪h, ω k⟫_𝕜‖ ^ 2 * Real.log ‖⟪h, ω k⟫_𝕜‖) 0 := by
    have hterm : ∀ k : κ, HasDerivAt (fun t ↦ ‖⟪h, ω k⟫_𝕜‖ ^ qExp t)
        (2 * ‖⟪h, ω k⟫_𝕜‖ ^ 2 * Real.log ‖⟪h, ω k⟫_𝕜‖) 0 := fun k ↦ by
      have hk_pos : 0 < ‖⟪h, ω k⟫_𝕜‖ := norm_pos_iff.mpr (hhω k)
      have hd := hqExp_deriv.const_rpow hk_pos
      simpa [qExp, Real.rpow_two, mul_comm, mul_assoc, mul_left_comm] using hd
    exact HasDerivAt.fun_sum fun k _ ↦ hterm k
  have hv_deriv : HasDerivAt v
      (∑ j : ι, -2 * ‖⟪h, τ j⟫_𝕜‖ ^ 2 * Real.log ‖⟪h, τ j⟫_𝕜‖) 0 := by
    have hterm : ∀ j : ι, HasDerivAt (fun t ↦ ‖⟪h, τ j⟫_𝕜‖ ^ pExp t)
        (-2 * ‖⟪h, τ j⟫_𝕜‖ ^ 2 * Real.log ‖⟪h, τ j⟫_𝕜‖) 0 := fun j ↦ by
      have hj_pos : 0 < ‖⟪h, τ j⟫_𝕜‖ := norm_pos_iff.mpr (hhτ j)
      have hd := hpExp_deriv.const_rpow hj_pos
      simpa [pExp, Real.rpow_two, mul_comm, mul_assoc, mul_left_comm] using hd
    exact HasDerivAt.fun_sum fun j _ ↦ hterm j
  have hlog_u_deriv : HasDerivAt (fun t ↦ Real.log (u t))
      (∑ k : κ, 2 * ‖⟪h, ω k⟫_𝕜‖ ^ 2 * Real.log ‖⟪h, ω k⟫_𝕜‖) 0 := by
    have hd := hu_deriv.log (by rw [hu0]; exact one_ne_zero)
    simpa [hu0] using hd
  have hlog_v_deriv : HasDerivAt (fun t ↦ Real.log (v t))
      (∑ j : ι, -2 * ‖⟪h, τ j⟫_𝕜‖ ^ 2 * Real.log ‖⟪h, τ j⟫_𝕜‖) 0 := by
    have hd := hv_deriv.log (by rw [hv0]; exact one_ne_zero)
    simpa [hv0] using hd
  have hleft_factor : HasDerivAt (fun t : ℝ ↦ (1 - t) / 2) (-(1 / 2)) 0 := by
    have hsub := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (0 : ℝ))
    have hd := hsub.div_const 2
    change HasDerivAt (fun t : ℝ ↦ (1 - t) / 2) ((0 - 1) / 2) 0 at hd
    exact hd.congr_deriv (by ring)
  have hright_factor : HasDerivAt (fun t : ℝ ↦ (1 + t) / 2) (1 / 2) 0 := by
    have hadd := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (hasDerivAt_id (0 : ℝ))
    have hd := hadd.div_const 2
    change HasDerivAt (fun t : ℝ ↦ (1 + t) / 2) ((0 + 1) / 2) 0 at hd
    exact hd.congr_deriv (by ring)
  have hprod1 : HasDerivAt (fun t ↦ ((1 - t) / 2) * Real.log (u t))
      (1 / 2 * ∑ k : κ, 2 * ‖⟪h, ω k⟫_𝕜‖ ^ 2 * Real.log ‖⟪h, ω k⟫_𝕜‖) 0 := by
    have hd := hleft_factor.mul hlog_u_deriv
    change HasDerivAt (fun t ↦ ((1 - t) / 2) * Real.log (u t)) _ 0 at hd
    exact hd.congr_deriv (by simp [hu0])
  have hprod2 : HasDerivAt (fun t ↦ ((1 + t) / 2) * Real.log (v t))
      (1 / 2 * ∑ j : ι, -2 * ‖⟪h, τ j⟫_𝕜‖ ^ 2 * Real.log ‖⟪h, τ j⟫_𝕜‖) 0 := by
    have hd := hright_factor.mul hlog_v_deriv
    change HasDerivAt (fun t ↦ ((1 + t) / 2) * Real.log (v t)) _ 0 at hd
    exact hd.congr_deriv (by simp [hv0])
  have hlin : HasDerivAt (fun t ↦ t * Real.log c) (Real.log c) 0 := by
    have hd := (hasDerivAt_id (0 : ℝ)).mul_const (Real.log c)
    simpa using hd
  set D : ℝ :=
    1 / 2 * (∑ k : κ, 2 * ‖⟪h, ω k⟫_𝕜‖ ^ 2 * Real.log ‖⟪h, ω k⟫_𝕜‖) -
      1 / 2 * (∑ j : ι, -2 * ‖⟪h, τ j⟫_𝕜‖ ^ 2 * Real.log ‖⟪h, τ j⟫_𝕜‖) -
      Real.log c
  have hΦ_deriv : HasDerivAt Φ D 0 := (hprod1.sub hprod2).sub hlin
  have hslope := hΦ_deriv.tendsto_slope_zero_right
  have hle_zero_ev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), t⁻¹ • (Φ (0 + t) - Φ 0) ≤ 0 := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    rw [zero_add, hΦ0, sub_zero, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.1.le) (hΦ_le t ht.1 ht.2)
  have hD_nonpos : D ≤ 0 := le_of_tendsto hslope hle_zero_ev
  have hD_eq : D = -Real.log c -
      (frameShannonEntropy 𝕜 τ h + frameShannonEntropy 𝕜 ω h) / 2 := by
    have htau_eq : frameShannonEntropy 𝕜 τ h =
        -(∑ j : ι, 2 * ‖⟪h, τ j⟫_𝕜‖ ^ 2 * Real.log ‖⟪h, τ j⟫_𝕜‖) := by
      rw [frameShannonEntropy_def, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [one_div, Real.log_inv, Real.log_pow]
      push_cast
      ring
    have homega_eq : frameShannonEntropy 𝕜 ω h =
        -(∑ k : κ, 2 * ‖⟪h, ω k⟫_𝕜‖ ^ 2 * Real.log ‖⟪h, ω k⟫_𝕜‖) := by
      rw [frameShannonEntropy_def, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [one_div, Real.log_inv, Real.log_pow]
      push_cast
      ring
    dsimp only [D]
    rw [htau_eq, homega_eq]
    have hneg : ∑ j : ι, -2 * ‖⟪h, τ j⟫_𝕜‖ ^ 2 * Real.log ‖⟪h, τ j⟫_𝕜‖ =
        -(∑ j : ι, 2 * ‖⟪h, τ j⟫_𝕜‖ ^ 2 * Real.log ‖⟪h, τ j⟫_𝕜‖) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hneg]
    ring
  linarith

/-- **Maassen–Uffink Entropic Uncertainty Principle**: for any two finite orthonormal bases `b₁`
and `b₂` with nonempty index types and any unit vector `h` whose expansions in both bases have all
nonzero entries,
`-2 * Real.log (b₁.mutualCoherence b₂) ≤
  frameShannonEntropy 𝕜 b₁ h + frameShannonEntropy 𝕜 b₂ h`. -/
theorem maassen_uffink_uncertainty (b₁ : OrthonormalBasis ι 𝕜 H) (b₂ : OrthonormalBasis κ 𝕜 H)
    {h : H} (hh : ‖h‖ = 1) (hh₁ : ∀ j, ⟪h, b₁ j⟫_𝕜 ≠ 0) (hh₂ : ∀ k, ⟪h, b₂ k⟫_𝕜 ≠ 0) :
    -2 * Real.log (b₁.mutualCoherence b₂) ≤
      frameShannonEntropy 𝕜 b₁ h + frameShannonEntropy 𝕜 b₂ h := by
  have hrt := ricaud_torresani_uncertainty
    (FiniteFrame.isParseval_orthonormalBasis b₁)
    (FiniteFrame.isParseval_orthonormalBasis b₂) hh hh₁ hh₂
  rwa [frameMutualCoherence_eq_orthonormalBasis_mutualCoherence] at hrt

end MainTheorems

end RicaudTorresaniAndMaassenUffink

section Witnesses

/-- For the standard basis and Hadamard basis on `EuclideanSpace ℂ (Fin 2)`, the Maassen–Uffink
uncertainty lower bound `-2 * log μ` equals `log 2`. -/
theorem hadamard_maassen_uffink_bound_eq_log_two :
    -2 * Real.log ((EuclideanSpace.basisFun (Fin 2) ℂ).mutualCoherence
      OrthonormalBasis.hadamardBasisTwo) = Real.log 2 := by
  rw [OrthonormalBasis.mutualCoherence_basisFun_hadamardBasisTwo, one_div, Real.log_inv,
    Real.sqrt_eq_rpow, Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
  ring

/-- The Maassen–Uffink lower bound `log 2` strictly improves on the Deutsch lower bound
`-2 * log ((1 + 1 / √2) / 2)` for the standard/Hadamard pair on `EuclideanSpace ℂ (Fin 2)`. -/
theorem deutsch_lt_maassen_uffink_hadamard :
    -2 * Real.log ((1 + (EuclideanSpace.basisFun (Fin 2) ℂ).mutualCoherence
      OrthonormalBasis.hadamardBasisTwo) / 2) <
      -2 * Real.log ((EuclideanSpace.basisFun (Fin 2) ℂ).mutualCoherence
        OrthonormalBasis.hadamardBasisTwo) := by
  set c : ℝ :=
    (EuclideanSpace.basisFun (Fin 2) ℂ).mutualCoherence OrthonormalBasis.hadamardBasisTwo
  have hc_pos : 0 < c :=
    (EuclideanSpace.basisFun (Fin 2) ℂ).mutualCoherence_pos OrthonormalBasis.hadamardBasisTwo
  have hc_lt : c < 1 := OrthonormalBasis.mutualCoherence_basisFun_hadamardBasisTwo_lt_one
  have hc_lt_avg : c < (1 + c) / 2 := by linarith
  have hlog : Real.log c < Real.log ((1 + c) / 2) := Real.log_lt_log hc_pos hc_lt_avg
  linarith

/-- Concrete intended-domain witness on `EuclideanSpace ℂ (Fin 2)` with the standard and Hadamard
orthonormal bases: `h = (3 / 5, 4 / 5)` is a unit vector with all expansion coefficients nonzero,
satisfying both `deutsch_uncertainty_orthonormalBasis` and `maassen_uffink_uncertainty`. -/
private theorem hadamard_uncertainty_witness :
    let b₁ := EuclideanSpace.basisFun (Fin 2) ℂ
    let b₂ := OrthonormalBasis.hadamardBasisTwo
    let h : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![(3 / 5 : ℂ), (4 / 5 : ℂ)]
    ‖h‖ = 1 ∧ (∀ j, ⟪h, b₁ j⟫_ℂ ≠ 0) ∧ (∀ k, ⟪h, b₂ k⟫_ℂ ≠ 0) ∧
      -2 * Real.log ((1 + b₁.mutualCoherence b₂) / 2) < Real.log 2 ∧
      Real.log 2 ≤ frameShannonEntropy ℂ b₁ h + frameShannonEntropy ℂ b₂ h ∧
      frameShannonEntropy ℂ b₁ h + frameShannonEntropy ℂ b₂ h ≤ 2 * Real.log 2 := by
  intro b₁ b₂ h
  have hh_sq : ‖h‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [h]
    norm_num
  have hh : ‖h‖ = 1 := by
    nlinarith [norm_nonneg h]
  have hh₁ : ∀ j : Fin 2, ⟪h, b₁ j⟫_ℂ ≠ 0 := by
    intro j
    rw [← inner_conj_symm, EuclideanSpace.basisFun_inner]
    fin_cases j
    · simp [h]
    · simp [h]
  have hh₂ : ∀ k : Fin 2, ⟪h, b₂ k⟫_ℂ ≠ 0 := by
    intro k
    have hsqrt_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    fin_cases k
    · rw [← inner_conj_symm, ← b₂.repr_apply_apply]
      have h0 : b₂.repr h 0 = (Real.sqrt 2 : ℂ)⁻¹ * (h 0 + h 1) :=
        OrthonormalBasis.hadamardBasisTwo_repr_apply_zero h
      change starRingEnd ℂ (b₂.repr h 0) ≠ 0
      rw [h0]
      intro hzero
      simp only [Fin.isValue, map_mul, map_inv₀, Complex.conj_ofReal, map_add, mul_eq_zero,
        inv_eq_zero, hsqrt_ne, false_or] at hzero
      have hre := congrArg Complex.re hzero
      simp [h, Complex.div_re] at hre
      norm_num at hre
    · rw [← inner_conj_symm, ← b₂.repr_apply_apply]
      have h1 : b₂.repr h 1 = (Real.sqrt 2 : ℂ)⁻¹ * (h 0 - h 1) :=
        OrthonormalBasis.hadamardBasisTwo_repr_apply_one h
      change starRingEnd ℂ (b₂.repr h 1) ≠ 0
      rw [h1]
      intro hzero
      simp only [Fin.isValue, map_mul, map_inv₀, Complex.conj_ofReal, map_sub, mul_eq_zero,
        inv_eq_zero, hsqrt_ne, false_or] at hzero
      have hre := congrArg Complex.re hzero
      simp [h, Complex.div_re] at hre
      norm_num at hre
  have hdeutsch := deutsch_uncertainty_orthonormalBasis b₁ b₂ hh hh₁ hh₂
  have hmu := maassen_uffink_uncertainty b₁ b₂ hh hh₁ hh₂
  have hlt := deutsch_lt_maassen_uffink_hadamard
  rw [hadamard_maassen_uffink_bound_eq_log_two] at hmu hlt
  refine ⟨hh, hh₁, hh₂, hlt, hmu, ?_⟩
  simpa using hdeutsch.2.2

/-- The 3-element Mercedes–Benz tight Parseval frame in `EuclideanSpace ℝ (Fin 2)`:
`τ 0 = (√(2/3), 0)`, `τ 1 = (-1/√6, 1/√2)`, `τ 2 = (-1/√6, -1/√2)`. -/
noncomputable def mercedesBenzParsevalFrame : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![Real.sqrt (2 / 3), 0]
  | 1 => WithLp.toLp 2 ![-(Real.sqrt 6)⁻¹, (Real.sqrt 2)⁻¹]
  | 2 => WithLp.toLp 2 ![-(Real.sqrt 6)⁻¹, -(Real.sqrt 2)⁻¹]

private lemma mercedesBenzParsevalFrame_zero_apply (j : Fin 2) :
    mercedesBenzParsevalFrame 0 j = ![Real.sqrt (2 / 3), 0] j := by
  fin_cases j <;> rfl

private lemma mercedesBenzParsevalFrame_one_apply (j : Fin 2) :
    mercedesBenzParsevalFrame 1 j = ![-(Real.sqrt 6)⁻¹, (Real.sqrt 2)⁻¹] j := by
  fin_cases j <;> rfl

private lemma mercedesBenzParsevalFrame_two_apply (j : Fin 2) :
    mercedesBenzParsevalFrame 2 j = ![-(Real.sqrt 6)⁻¹, -(Real.sqrt 2)⁻¹] j := by
  fin_cases j <;> rfl

/-- The 3-element Mercedes–Benz family `mercedesBenzParsevalFrame` is a genuine Parseval frame in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem isParseval_mercedesBenzParsevalFrame :
    FiniteFrame.IsParseval ℝ mercedesBenzParsevalFrame := by
  rw [FiniteFrame.isParseval_iff]
  intro x
  rw [Fin.sum_univ_three, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
  change (x 0 * mercedesBenzParsevalFrame 0 0 + x 1 * mercedesBenzParsevalFrame 0 1) ^ 2 +
      (x 0 * mercedesBenzParsevalFrame 1 0 + x 1 * mercedesBenzParsevalFrame 1 1) ^ 2 +
      (x 0 * mercedesBenzParsevalFrame 2 0 + x 1 * mercedesBenzParsevalFrame 2 1) ^ 2 =
    x 0 ^ 2 + x 1 ^ 2
  rw [mercedesBenzParsevalFrame_zero_apply, mercedesBenzParsevalFrame_zero_apply,
    mercedesBenzParsevalFrame_one_apply, mercedesBenzParsevalFrame_one_apply,
    mercedesBenzParsevalFrame_two_apply, mercedesBenzParsevalFrame_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have h23 : Real.sqrt (2 / 3) ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hinv6 : (Real.sqrt 6)⁻¹ ^ 2 = 1 / 6 := by
    rw [inv_pow, h6]; norm_num
  have hinv2 : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by
    rw [inv_pow, h2]; norm_num
  ring_nf
  rw [show (Real.sqrt (2 / 3)) ^ 2 = 2 / 3 from h23,
    show (Real.sqrt 6)⁻¹ ^ 2 = 1 / 6 from hinv6,
    show (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 from hinv2]
  ring

/-- Concrete non-basis Parseval frame witness over `ℝ`: pairing `mercedesBenzParsevalFrame` with
the standard orthonormal basis on `EuclideanSpace ℝ (Fin 2)` at `h = (3 / 5, 4 / 5)` verifies
every hypothesis and conclusion of `ricaud_torresani_uncertainty` on a redundant real Parseval
frame. -/
private theorem mercedesBenz_ricaud_torresani_witness :
    let τ : Fin 3 → EuclideanSpace ℝ (Fin 2) := mercedesBenzParsevalFrame
    let ω : Fin 2 → EuclideanSpace ℝ (Fin 2) := ⇑(EuclideanSpace.basisFun (Fin 2) ℝ)
    let h : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(3 / 5 : ℝ), (4 / 5 : ℝ)]
    FiniteFrame.IsParseval ℝ τ ∧ FiniteFrame.IsParseval ℝ ω ∧
      ‖h‖ = 1 ∧ (∀ j, ⟪h, τ j⟫_ℝ ≠ 0) ∧ (∀ k, ⟪h, ω k⟫_ℝ ≠ 0) ∧
      -2 * Real.log (frameMutualCoherence ℝ τ ω) ≤
        frameShannonEntropy ℝ τ h + frameShannonEntropy ℝ ω h := by
  intro τ ω h
  have hτ : FiniteFrame.IsParseval ℝ τ := isParseval_mercedesBenzParsevalFrame
  have hω : FiniteFrame.IsParseval ℝ ω :=
    FiniteFrame.isParseval_orthonormalBasis (EuclideanSpace.basisFun (Fin 2) ℝ)
  have hh_sq : ‖h‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [h]
    norm_num
  have hh : ‖h‖ = 1 := by
    nlinarith [norm_nonneg h]
  have hsqrt23_pos : 0 < Real.sqrt (2 / 3) := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt6_pos : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hhτ : ∀ j : Fin 3, ⟪h, τ j⟫_ℝ ≠ 0 := by
    intro j
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
    fin_cases j
    · change mercedesBenzParsevalFrame 0 0 * h 0 + mercedesBenzParsevalFrame 0 1 * h 1 ≠ 0
      rw [mercedesBenzParsevalFrame_zero_apply, mercedesBenzParsevalFrame_zero_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero]
      have h0 : h 0 = 3 / 5 := by simp [h]
      rw [h0]
      positivity
    · change mercedesBenzParsevalFrame 1 0 * h 0 + mercedesBenzParsevalFrame 1 1 * h 1 ≠ 0
      rw [mercedesBenzParsevalFrame_one_apply, mercedesBenzParsevalFrame_one_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have h0 : h 0 = 3 / 5 := by simp [h]
      have h1 : h 1 = 4 / 5 := by simp [h]
      rw [h0, h1]
      have hcmp : (Real.sqrt 6)⁻¹ * (3 / 5 : ℝ) < (Real.sqrt 2)⁻¹ * (4 / 5 : ℝ) := by
        have hsqrt26 : Real.sqrt 2 < Real.sqrt 6 :=
          Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        have hinv : (Real.sqrt 6)⁻¹ < (Real.sqrt 2)⁻¹ :=
          inv_strictAnti₀ hsqrt2_pos hsqrt26
        have h34 : (3 / 5 : ℝ) < 4 / 5 := by norm_num
        exact mul_lt_mul'' hinv h34 (inv_nonneg.mpr hsqrt6_pos.le) (by norm_num)
      intro hzero
      linarith
    · change mercedesBenzParsevalFrame 2 0 * h 0 + mercedesBenzParsevalFrame 2 1 * h 1 ≠ 0
      rw [mercedesBenzParsevalFrame_two_apply, mercedesBenzParsevalFrame_two_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have h0 : h 0 = 3 / 5 := by simp [h]
      have h1 : h 1 = 4 / 5 := by simp [h]
      rw [h0, h1]
      have hneg1 : -(Real.sqrt 6)⁻¹ * (3 / 5 : ℝ) < 0 := by
        nlinarith [inv_pos.mpr hsqrt6_pos]
      have hneg2 : -(Real.sqrt 2)⁻¹ * (4 / 5 : ℝ) < 0 := by
        nlinarith [inv_pos.mpr hsqrt2_pos]
      intro hzero
      linarith [hzero, hneg1, hneg2]
  have hhω : ∀ k : Fin 2, ⟪h, ω k⟫_ℝ ≠ 0 := by
    intro k
    rw [real_inner_comm, EuclideanSpace.basisFun_inner]
    fin_cases k
    · simp [h]
    · simp [h]
  exact ⟨hτ, hω, hh, hhτ, hhω, ricaud_torresani_uncertainty hτ hω hh hhτ hhω⟩

end Witnesses

end PaperLib.InformationTheory
