module

public import PaperLib.Statistics.HighDimensional.MinimaxRisk

import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-!
# Yu's Generalized Metric and Semimetric Fano Inequalities

Generalized Fano minimax risk lower bounds (Yu 1997) for extended semimetric losses
`ρ : Θ → Θ → ℝ≥0∞` satisfying symmetry and the triangle inequality, avoiding boundedness
truncations and totalization artifacts on unbounded estimators. Reuses
`InformationTheory.one_sub_avg_klDiv_add_log_two_div_log_le` and
`ProbabilityTheory.fano_minimaxRisk_lower_bound` from
`PaperLib.Statistics.HighDimensional.MinimaxRisk`.

## Main declarations

- `isLossSeparated_of_symm_triangle`, `isPairwiseLossSeparated_of_symm_triangle`,
  `pairwiseDisjoint_openBall_of_symm_triangle`, `isPairwiseLossSeparated_edist`: separation bridges.
- `fano_finset_avg_ball_miss_ge`, `fano_finset_avg_klDiv_minimax_erisk_ge`,
  `fano_finset_anchor_kernel_max_erisk_ge`, `fano_finset_pairwise_kernel_max_erisk_ge_sharp`:
  `Finset`-indexed miss-probability and randomized Markov-kernel Fano lower bounds.
- `fano_fin_anchor_minimax_erisk_ge`, `fano_fin_anchor_kernel_max_erisk_ge`,
  `fano_fin_anchor_kernel_max_erisk_ge_ofReal`, `fano_fin_pairwise_avg_klDiv_kernel_max_erisk_ge`,
  `fano_fin_pairwise_kernel_max_erisk_ge_sharp`, `fano_fin_pairwise_minimax_erisk_ge`,
  `fano_fin_pairwise_kernel_max_erisk_ge`: `Fin r` anchor and pairwise Fano lower bounds.
- `fano_fin_anchor_det_max_erisk_ge`, `fano_fin_pairwise_det_max_erisk_ge`,
  `fano_fin_pairwise_det_minimax_erisk_ge`, `fano_fin_pairwise_pseudoEMetric_kernel_max_erisk_ge`,
  `fano_fin_pairwise_pseudoEMetric_det_max_erisk_ge`,
  `fano_fin_anchor_pseudoMetric_max_risk_ge`, `fano_fin_pairwise_pseudoMetric_max_risk_ge`,
  `fano_fin_pairwise_pseudoMetric_sInf_risk_ge`: deterministic and `(PseudoE)MetricSpace` bounds.
- `fano_fin_three_dirac_minimax_erisk_pos`, `exists_fano_rhs_gt_zero_of_alpha_neg`: witnesses.

## References

* Doron Cohen, Aryeh Kontorovich, Roi Weiss, *The Empirical Mean is Minimax Optimal for Local
  Glivenko-Cantelli*, arXiv:2410.02835 (2024) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal

namespace ProbabilityTheory

private lemma ofReal_mul_max_zero_eq {a b : ℝ} (ha : 0 ≤ a) :
    ENNReal.ofReal (a * max b 0) = ENNReal.ofReal (a * b) := by
  rcases le_or_gt 0 b with hb | hb
  · rw [max_eq_left hb]
  · rw [max_eq_right hb.le, mul_zero, ENNReal.ofReal_zero,
      ENNReal.ofReal_eq_zero.2 (mul_nonpos_of_nonneg_of_nonpos ha hb.le)]

section Separation

variable {ι Θ : Type*} {ρ : Θ → Θ → ℝ≥0∞} {I : Set ι} {θ : ι → Θ} {α : ℝ}

/-- Any symmetric `ρ : Θ → Θ → ℝ≥0∞` satisfying the triangle inequality turns a
`(δ + δ)`-separated pair `(x₀, x₁)` into a `δ`-loss-separated pair (including `δ = ⊤`). -/
theorem isLossSeparated_of_symm_triangle (hsymm : ∀ x y, ρ x y = ρ y x)
    (htri : ∀ x y z, ρ x z ≤ ρ x y + ρ y z) {δ : ℝ≥0∞} {x₀ x₁ : Θ} (hsep : δ + δ ≤ ρ x₀ x₁) :
    IsLossSeparated ρ δ x₀ x₁ := isLossSeparated_iff.2 fun y ↦ by
  by_contra h; push Not at h
  have hadd : ρ x₀ y + ρ x₁ y < δ + δ := by
    rcases eq_or_ne δ ⊤ with rfl | _
    · simpa using ENNReal.add_lt_top.2 ⟨(max_lt_iff.1 h).1, (max_lt_iff.1 h).2⟩
    · exact ENNReal.add_lt_add (max_lt_iff.1 h).1 (max_lt_iff.1 h).2
  exact hadd.not_ge (hsep.trans ((htri x₀ y x₁).trans_eq (by rw [hsymm y x₁])))

/-- Pairwise loss separation for `θ : ι → Θ` under a symmetric `ρ : Θ → Θ → ℝ≥0∞` satisfying the
triangle inequality: `ENNReal.ofReal α ≤ ρ (θ j) (θ k)` implies `ENNReal.ofReal (α / 2)`-loss
separation on `I`. -/
theorem isPairwiseLossSeparated_of_symm_triangle (hsymm : ∀ x y, ρ x y = ρ y x)
    (htri : ∀ x y z, ρ x z ≤ ρ x y + ρ y z)
    (hsep : ∀ j ∈ I, ∀ k ∈ I, j ≠ k → ENNReal.ofReal α ≤ ρ (θ j) (θ k)) :
    IsPairwiseLossSeparated (fun k y ↦ ρ (θ k) y) (ENNReal.ofReal (α / 2)) I := by
  refine isPairwiseLossSeparated_iff.2 fun j hj k hk hne ↦ ?_
  rcases le_or_gt 0 α with hα | hα
  · have h2 : ENNReal.ofReal (α / 2) + ENNReal.ofReal (α / 2) ≤ ρ (θ j) (θ k) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
      exact hsep j hj k hk hne
    exact isLossSeparated_iff.1 (isLossSeparated_of_symm_triangle hsymm htri h2)
  · intro y; rw [ENNReal.ofReal_eq_zero.2 (by linarith)]; exact zero_le

/-- Under a symmetric `ρ : Θ → Θ → ℝ≥0∞` satisfying the triangle inequality, `α`-separated centers
in `I` have pairwise disjoint open balls `{y : Θ | ρ (θ k) y < ENNReal.ofReal (α / 2)}`. -/
theorem pairwiseDisjoint_openBall_of_symm_triangle (hsymm : ∀ x y, ρ x y = ρ y x)
    (htri : ∀ x y z, ρ x z ≤ ρ x y + ρ y z)
    (hsep : ∀ j ∈ I, ∀ k ∈ I, j ≠ k → ENNReal.ofReal α ≤ ρ (θ j) (θ k)) :
    I.PairwiseDisjoint fun k ↦ {y : Θ | ρ (θ k) y < ENNReal.ofReal (α / 2)} :=
  (isPairwiseLossSeparated_of_symm_triangle hsymm htri hsep).pairwiseDisjoint_sublevel

/-- `PseudoEMetricSpace` specialization of `isPairwiseLossSeparated_of_symm_triangle` for
`edist`. -/
theorem isPairwiseLossSeparated_edist [PseudoEMetricSpace Θ]
    (hsep : ∀ j ∈ I, ∀ k ∈ I, j ≠ k → ENNReal.ofReal α ≤ edist (θ j) (θ k)) :
    IsPairwiseLossSeparated (fun k y ↦ edist (θ k) y) (ENNReal.ofReal (α / 2)) I :=
  isPairwiseLossSeparated_of_symm_triangle edist_comm edist_triangle hsep

end Separation

section FinsetFano

variable {ι X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ] {I : Finset ι}
  {ν : ι → Measure X} {θ : ι → Θ} {ρ : Θ → Θ → ℝ≥0∞} {α β : ℝ}

/-- Average miss-probability lower bound outside half-radius open balls for any Markov kernel `κ`
under an extended semimetric `ρ`, reusing `one_sub_avg_klDiv_add_log_two_div_log_le`. -/
theorem fano_finset_avg_ball_miss_ge (hI : 2 ≤ I.card) (hν : ∀ k ∈ I, IsProbabilityMeasure (ν k))
    (hsymm : ∀ x y, ρ x y = ρ y x) (htri : ∀ x y z, ρ x z ≤ ρ x y + ρ y z)
    (hmeas : ∀ k ∈ I, Measurable fun y ↦ ρ (θ k) y)
    (hsep : ∀ j ∈ I, ∀ k ∈ I, j ≠ k → ENNReal.ofReal α ≤ ρ (θ j) (θ k))
    (Q : Measure X) [IsProbabilityMeasure Q] (hkl : ∀ k ∈ I, klDiv (ν k) Q ≠ ⊤)
    (κ : Kernel X Θ) [IsMarkovKernel κ] :
    1 - (((∑ k ∈ I, (klDiv (ν k) Q).toReal) / I.card + Real.log 2) / Real.log I.card) ≤
      1 - (∑ k ∈ I, (κ ∘ₘ ν k).real {y : Θ | ρ (θ k) y < ENNReal.ofReal (α / 2)}) / I.card := by
  have hdisj := pairwiseDisjoint_openBall_of_symm_triangle hsymm htri
    (I := (I : Set ι)) (fun j hj k hk hne ↦ hsep j hj k hk hne)
  have hA : ∀ k ∈ I, MeasurableSet {y : Θ | ρ (θ k) y < ENNReal.ofReal (α / 2)} :=
    fun k hk ↦ measurableSet_lt (hmeas k hk) measurable_const
  have hkl_le : ∀ k ∈ I, klDiv (κ ∘ₘ ν k) (κ ∘ₘ Q) ≤ klDiv (ν k) Q := fun k hk ↦ by
    have _ := hν k hk; exact klDiv_comp_right_le (ν k) Q κ
  have hprob : ∀ k ∈ I, IsProbabilityMeasure (κ ∘ₘ ν k) := fun k hk ↦ by
    have _ := hν k hk; infer_instance
  have hfano := InformationTheory.one_sub_avg_klDiv_add_log_two_div_log_le hI hdisj hA hprob
    (κ ∘ₘ Q) (fun k hk ↦ ne_top_of_le_ne_top (hkl k hk) (hkl_le k hk))
  have hlog : 0 < Real.log I.card := Real.log_pos (by exact_mod_cast (by omega : 1 < I.card))
  have hd_le : (∑ k ∈ I, (klDiv (κ ∘ₘ ν k) (κ ∘ₘ Q)).toReal) / I.card ≤
      (∑ k ∈ I, (klDiv (ν k) Q).toReal) / I.card :=
    div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun k hk ↦ ENNReal.toReal_mono (hkl k hk) (hkl_le k hk))
      (Nat.cast_nonneg _)
  have : ((∑ k ∈ I, (klDiv (κ ∘ₘ ν k) (κ ∘ₘ Q)).toReal) / I.card + Real.log 2) / Real.log I.card ≤
      ((∑ k ∈ I, (klDiv (ν k) Q).toReal) / I.card + Real.log 2) / Real.log I.card := by gcongr
  linarith

/-- Yu's generalized extended-semimetric Fano minimax lower bound over a finite index set `I`
against an anchor probability measure `Q`, reusing `fano_minimaxRisk_lower_bound`. -/
theorem fano_finset_avg_klDiv_minimax_erisk_ge (hI : 2 ≤ I.card)
    (hν : ∀ k ∈ I, IsProbabilityMeasure (ν k))
    (hsymm : ∀ x y, ρ x y = ρ y x) (htri : ∀ x y z, ρ x z ≤ ρ x y + ρ y z)
    (hmeas : ∀ k ∈ I, Measurable fun y ↦ ρ (θ k) y) (hα : 0 ≤ α)
    (hsep : ∀ j ∈ I, ∀ k ∈ I, j ≠ k → ENNReal.ofReal α ≤ ρ (θ j) (θ k))
    (Q : Measure X) [IsProbabilityMeasure Q] (hkl : ∀ k ∈ I, klDiv (ν k) Q ≠ ⊤) :
    ENNReal.ofReal ((α / 2) * max
        (1 - (((∑ k ∈ I, (klDiv (ν k) Q).toReal) / I.card + Real.log 2) / Real.log I.card)) 0) ≤
      ⨅ (κ : Kernel X Θ) (_ : IsMarkovKernel κ),
        ⨆ k ∈ I, ∫⁻ x, (∫⁻ y, ρ (θ k) y ∂(κ x)) ∂(ν k) := by
  let _ : MeasurableSpace {k : ι // k ∈ I} := ⊤
  have _ : DiscreteMeasurableSpace {k : ι // k ∈ I} := ⟨fun _ ↦ trivial⟩
  let P : Kernel {k : ι // k ∈ I} X := ⟨fun k ↦ ν k.val, .of_discrete⟩
  have _ : IsMarkovKernel P := ⟨fun k ↦ hν k.val k.property⟩
  let ℓ : {k : ι // k ∈ I} → Θ → ℝ≥0∞ := fun k y ↦ ρ (θ k.val) y
  let S : Finset {k : ι // k ∈ I} := Finset.univ
  have hScard : S.card = I.card := by simp [S]
  have hsepS : IsPairwiseLossSeparated ℓ (ENNReal.ofReal (α / 2)) (S : Set {k : ι // k ∈ I}) :=
    isPairwiseLossSeparated_of_symm_triangle hsymm htri fun j _ k _ hne ↦
      hsep j.val j.property k.val k.property (fun h ↦ hne (Subtype.ext h))
  have hsum : ∑ k ∈ S, (klDiv (P k) Q).toReal = ∑ k ∈ I, (klDiv (ν k) Q).toReal := by
    simp only [S, P, Kernel.coe_mk]
    exact Finset.sum_coe_sort I fun k ↦ (klDiv (ν k) Q).toReal
  have hfano := fano_minimaxRisk_lower_bound (P := P) (ℓ := ℓ) (S := S) (L := α / 2)
    (by omega) (by positivity) hsepS (fun k _ ↦ hmeas k.val k.property) Q
        (fun k _ ↦ hkl k.val k.property)
  rw [hsum, hScard] at hfano
  refine le_iInf₂ fun κ hκ ↦ hfano.trans <|
    (minimaxRisk_le_iSup_estimatorRisk ℓ P κ).trans (iSup_le fun k ↦ ?_)
  have hrisk : estimatorRisk ℓ P κ k = ∫⁻ x, (∫⁻ y, ρ (θ k.val) y ∂(κ x)) ∂(ν k.val) := by
    rw [estimatorRisk_def, Kernel.lintegral_comp _ _ _ (hmeas k.val k.property)]; rfl
  exact hrisk ▸ le_biSup (fun j ↦ ∫⁻ x, (∫⁻ y, ρ (θ j) y ∂(κ x)) ∂(ν j)) k.property

/-- `Finset`-indexed anchor-measure Fano lower bound under uniform KL bound
`klDiv (ν k) Q ≤ ENNReal.ofReal β`. -/
theorem fano_finset_anchor_kernel_max_erisk_ge (hI : 2 ≤ I.card)
    (hν : ∀ k ∈ I, IsProbabilityMeasure (ν k))
    (hsymm : ∀ x y, ρ x y = ρ y x) (htri : ∀ x y z, ρ x z ≤ ρ x y + ρ y z)
    (hmeas : ∀ k ∈ I, Measurable fun y ↦ ρ (θ k) y) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hsep : ∀ j ∈ I, ∀ k ∈ I, j ≠ k → ENNReal.ofReal α ≤ ρ (θ j) (θ k))
    (Q : Measure X) [IsProbabilityMeasure Q] (hkl : ∀ k ∈ I, klDiv (ν k) Q ≤ ENNReal.ofReal β)
    (κ : Kernel X Θ) [hκ : IsMarkovKernel κ] :
    ENNReal.ofReal ((α / 2) * max (1 - (β + Real.log 2) / Real.log I.card) 0) ≤
      ⨆ k ∈ I, ∫⁻ x, (∫⁻ y, ρ (θ k) y ∂(κ x)) ∂(ν k) := by
  have hcard : (0 : ℝ) < I.card := by exact_mod_cast (by omega : 0 < I.card)
  have hlog : 0 < Real.log I.card := Real.log_pos (by exact_mod_cast (by omega : 1 < I.card))
  have hd_le : (∑ k ∈ I, (klDiv (ν k) Q).toReal) / I.card ≤ β := by
    rw [div_le_iff₀ hcard]
    calc ∑ k ∈ I, (klDiv (ν k) Q).toReal
        ≤ ∑ _k ∈ I, β := Finset.sum_le_sum fun k hk ↦ by
          have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hkl k hk)
          rwa [ENNReal.toReal_ofReal hβ] at this
      _ = β * I.card := by simp [mul_comm]
  refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))).trans <|
    (fano_finset_avg_klDiv_minimax_erisk_ge hI hν hsymm htri hmeas hα hsep Q
      (fun k hk ↦ ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hkl k hk))).trans (iInf₂_le κ hκ)
  gcongr

/-- Sharp `Finset`-indexed pairwise Fano lower bound: picking any anchor `k₀ ∈ I` yields
`klDiv (ν k₀) (ν k₀) = 0`, sharpening the KL budget from `β` to `(I.card - 1) / I.card * β`. -/
theorem fano_finset_pairwise_kernel_max_erisk_ge_sharp (hI : 2 ≤ I.card)
    (hν : ∀ k ∈ I, IsProbabilityMeasure (ν k))
    (hsymm : ∀ x y, ρ x y = ρ y x) (htri : ∀ x y z, ρ x z ≤ ρ x y + ρ y z)
    (hmeas : ∀ k ∈ I, Measurable fun y ↦ ρ (θ k) y) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hsep : ∀ j ∈ I, ∀ k ∈ I, j ≠ k → ENNReal.ofReal α ≤ ρ (θ j) (θ k))
    (hkl : ∀ j ∈ I, ∀ k ∈ I, j ≠ k → klDiv (ν j) (ν k) ≤ ENNReal.ofReal β)
    (κ : Kernel X Θ) [hκ : IsMarkovKernel κ] :
    ENNReal.ofReal ((α / 2) * max
        (1 - ((I.card - 1 : ℝ) / I.card * β + Real.log 2) / Real.log I.card) 0) ≤
      ⨆ k ∈ I, ∫⁻ x, (∫⁻ y, ρ (θ k) y ∂(κ x)) ∂(ν k) := by
  classical
  obtain ⟨k₀, hk₀⟩ := Finset.card_pos.1 (by omega : 0 < I.card)
  have _ : IsProbabilityMeasure (ν k₀) := hν k₀ hk₀
  have hkl_fin : ∀ k ∈ I, klDiv (ν k) (ν k₀) ≠ ⊤ := fun k hk ↦ by
    by_cases h : k = k₀
    · subst h; rw [klDiv_self]; exact ENNReal.zero_ne_top
    · exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hkl k hk k₀ hk₀ h)
  have hcard : (0 : ℝ) < I.card := by exact_mod_cast (by omega : 0 < I.card)
  have hlog : 0 < Real.log I.card := Real.log_pos (by exact_mod_cast (by omega : 1 < I.card))
  have hsum_le : ∑ k ∈ I, (klDiv (ν k) (ν k₀)).toReal ≤ (I.card - 1 : ℝ) * β := by
    rw [← Finset.add_sum_erase I _ hk₀, klDiv_self, ENNReal.toReal_zero, zero_add]
    calc ∑ k ∈ I.erase k₀, (klDiv (ν k) (ν k₀)).toReal
        ≤ ∑ _k ∈ I.erase k₀, β := Finset.sum_le_sum fun k hk ↦ by
          have := ENNReal.toReal_mono ENNReal.ofReal_ne_top
            (hkl k (Finset.mem_of_mem_erase hk) k₀ hk₀ (Finset.ne_of_mem_erase hk))
          rwa [ENNReal.toReal_ofReal hβ] at this
      _ = ((I.erase k₀).card : ℝ) * β := by simp
      _ = (I.card - 1 : ℝ) * β := by
          rw [Finset.card_erase_of_mem hk₀, Nat.cast_sub (by omega : 1 ≤ I.card), Nat.cast_one]
  have hd_le : (∑ k ∈ I, (klDiv (ν k) (ν k₀)).toReal) / I.card ≤ (I.card - 1 : ℝ) / I.card * β := by
    rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hsum_le hcard.le
  refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))).trans <|
    (fano_finset_avg_klDiv_minimax_erisk_ge hI hν hsymm htri hmeas hα hsep (ν k₀) hkl_fin).trans
      (iInf₂_le κ hκ)
  gcongr

end FinsetFano

section FinFano

variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ] {r : ℕ}
  {ν : Fin r → Measure X} [∀ k, IsProbabilityMeasure (ν k)] {θ : Fin r → Θ}
  {ρ : Θ → Θ → ℝ≥0∞} {α β : ℝ}

/-- `Fin r` anchor-measure minimax Fano lower bound over all Markov-kernel estimators `κ`. -/
theorem fano_fin_anchor_minimax_erisk_ge (hr : 2 ≤ r)
    (hsymm : ∀ x y, ρ x y = ρ y x) (htri : ∀ x y z, ρ x z ≤ ρ x y + ρ y z)
    (hmeas : ∀ k, Measurable fun y ↦ ρ (θ k) y) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hsep : ∀ j k, j ≠ k → ENNReal.ofReal α ≤ ρ (θ j) (θ k))
    (Q : Measure X) [IsProbabilityMeasure Q] (hkl : ∀ k, klDiv (ν k) Q ≤ ENNReal.ofReal β) :
    ENNReal.ofReal ((α / 2) * max (1 - (β + Real.log 2) / Real.log r) 0) ≤
      ⨅ (κ : Kernel X Θ) (_ : IsMarkovKernel κ),
        ⨆ k : Fin r, ∫⁻ x, (∫⁻ y, ρ (θ k) y ∂(κ x)) ∂(ν k) :=
  le_iInf₂ fun κ _ ↦ by
    simpa using fano_finset_anchor_kernel_max_erisk_ge (I := Finset.univ) (by simpa using hr)
      (fun _ _ ↦ inferInstance) hsymm htri (fun k _ ↦ hmeas k) hα hβ
      (fun j _ k _ hne ↦ hsep j k hne) Q (fun k _ ↦ hkl k) κ

/-- `Fin r` anchor-measure Fano lower bound for a Markov-kernel estimator `κ` (`max` form). -/
theorem fano_fin_anchor_kernel_max_erisk_ge (hr : 2 ≤ r)
    (hsymm : ∀ x y, ρ x y = ρ y x) (htri : ∀ x y z, ρ x z ≤ ρ x y + ρ y z)
    (hmeas : ∀ k, Measurable fun y ↦ ρ (θ k) y) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hsep : ∀ j k, j ≠ k → ENNReal.ofReal α ≤ ρ (θ j) (θ k))
    (Q : Measure X) [IsProbabilityMeasure Q] (hkl : ∀ k, klDiv (ν k) Q ≤ ENNReal.ofReal β)
    (κ : Kernel X Θ) [hκ : IsMarkovKernel κ] :
    ENNReal.ofReal ((α / 2) * max (1 - (β + Real.log 2) / Real.log r) 0) ≤
      ⨆ k : Fin r, ∫⁻ x, (∫⁻ y, ρ (θ k) y ∂(κ x)) ∂(ν k) :=
  (fano_fin_anchor_minimax_erisk_ge hr hsymm htri hmeas hα hβ hsep Q hkl).trans (iInf₂_le κ hκ)

/-- `Fin r` anchor-measure Fano lower bound without an explicit `max · 0` clamp inside
`ENNReal.ofReal`. -/
theorem fano_fin_anchor_kernel_max_erisk_ge_ofReal (hr : 2 ≤ r)
    (hsymm : ∀ x y, ρ x y = ρ y x) (htri : ∀ x y z, ρ x z ≤ ρ x y + ρ y z)
    (hmeas : ∀ k, Measurable fun y ↦ ρ (θ k) y) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hsep : ∀ j k, j ≠ k → ENNReal.ofReal α ≤ ρ (θ j) (θ k))
    (Q : Measure X) [IsProbabilityMeasure Q] (hkl : ∀ k, klDiv (ν k) Q ≤ ENNReal.ofReal β)
    (κ : Kernel X Θ) [IsMarkovKernel κ] :
    ENNReal.ofReal ((α / 2) * (1 - (β + Real.log 2) / Real.log r)) ≤
      ⨆ k : Fin r, ∫⁻ x, (∫⁻ y, ρ (θ k) y ∂(κ x)) ∂(ν k) := by
  rw [← ofReal_mul_max_zero_eq (by positivity : 0 ≤ α / 2)]
  exact fano_fin_anchor_kernel_max_erisk_ge hr hsymm htri hmeas hα hβ hsep Q hkl κ

/-- Yu's pairwise-average KL Fano lower bound: averaging over the anchor `k₀ : Fin r` replaces `β`
with `(∑ j, ∑ k, (klDiv (ν j) (ν k)).toReal) / r ^ 2`. -/
theorem fano_fin_pairwise_avg_klDiv_kernel_max_erisk_ge (hr : 2 ≤ r)
    (hsymm : ∀ x y, ρ x y = ρ y x) (htri : ∀ x y z, ρ x z ≤ ρ x y + ρ y z)
    (hmeas : ∀ k, Measurable fun y ↦ ρ (θ k) y) (hα : 0 ≤ α)
    (hsep : ∀ j k, j ≠ k → ENNReal.ofReal α ≤ ρ (θ j) (θ k))
    (hkl : ∀ j k, klDiv (ν j) (ν k) ≠ ⊤) (κ : Kernel X Θ) [hκ : IsMarkovKernel κ] :
    ENNReal.ofReal ((α / 2) * max
        (1 - (((∑ j : Fin r, ∑ k : Fin r, (klDiv (ν j) (ν k)).toReal) / (r : ℝ) ^ 2 +
          Real.log 2) / Real.log r)) 0) ≤
      ⨆ k : Fin r, ∫⁻ x, (∫⁻ y, ρ (θ k) y ∂(κ x)) ∂(ν k) := by
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  let S : Fin r → ℝ := fun k ↦ ∑ j : Fin r, (klDiv (ν j) (ν k)).toReal
  have hex : ∃ k₀ : Fin r, S k₀ ≤ (∑ k : Fin r, S k) / r := by
    by_contra h; push Not at h
    have hlt := Finset.sum_lt_sum_of_nonempty
      (⟨⟨0, by omega⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin r)).Nonempty)
      (fun k _ ↦ h k)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
    exact lt_irrefl _ ((mul_div_cancel₀ _ hrpos.ne') ▸ hlt)
  obtain ⟨k₀, hk₀⟩ := hex
  have hlog : 0 < Real.log r := Real.log_pos (by exact_mod_cast (by omega : 1 < r))
  have hd_le : S k₀ / r ≤
      (∑ j : Fin r, ∑ k : Fin r, (klDiv (ν j) (ν k)).toReal) / (r : ℝ) ^ 2 := by
    calc S k₀ / r ≤ ((∑ k : Fin r, S k) / r) / r := div_le_div_of_nonneg_right hk₀ hrpos.le
      _ = (∑ k : Fin r, ∑ j : Fin r, (klDiv (ν j) (ν k)).toReal) / (r : ℝ) ^ 2 := by
          rw [div_div, sq]
      _ = (∑ j : Fin r, ∑ k : Fin r, (klDiv (ν j) (ν k)).toReal) / (r : ℝ) ^ 2 := by
          rw [Finset.sum_comm]
  have hfano := (fano_finset_avg_klDiv_minimax_erisk_ge (I := Finset.univ) (by simpa using hr)
    (fun _ _ ↦ inferInstance) hsymm htri (fun k _ ↦ hmeas k) hα
    (fun j _ k _ hne ↦ hsep j k hne) (ν k₀) (fun j _ ↦ hkl j k₀)).trans (iInf₂_le κ hκ)
  simp only [Finset.card_univ, Fintype.card_fin, Finset.mem_univ, iSup_pos] at hfano
  refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))).trans hfano
  gcongr

/-- Sharp `Fin r` pairwise KL Fano lower bound retaining the `(r - 1) / r` factor. -/
theorem fano_fin_pairwise_kernel_max_erisk_ge_sharp (hr : 2 ≤ r)
    (hsymm : ∀ x y, ρ x y = ρ y x) (htri : ∀ x y z, ρ x z ≤ ρ x y + ρ y z)
    (hmeas : ∀ k, Measurable fun y ↦ ρ (θ k) y) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hsep : ∀ j k, j ≠ k → ENNReal.ofReal α ≤ ρ (θ j) (θ k))
    (hkl : ∀ j k, j ≠ k → klDiv (ν j) (ν k) ≤ ENNReal.ofReal β)
    (κ : Kernel X Θ) [IsMarkovKernel κ] :
    ENNReal.ofReal ((α / 2) * max
        (1 - ((r - 1 : ℝ) / r * β + Real.log 2) / Real.log r) 0) ≤
      ⨆ k : Fin r, ∫⁻ x, (∫⁻ y, ρ (θ k) y ∂(κ x)) ∂(ν k) := by
  simpa using fano_finset_pairwise_kernel_max_erisk_ge_sharp (I := Finset.univ) (by simpa using hr)
    (fun _ _ ↦ inferInstance) hsymm htri (fun k _ ↦ hmeas k) hα hβ
    (fun j _ k _ hne ↦ hsep j k hne) (fun j _ k _ hne ↦ hkl j k hne) κ

/-- `Fin r` pairwise KL minimax Fano lower bound over all Markov-kernel estimators `κ`. -/
theorem fano_fin_pairwise_minimax_erisk_ge (hr : 2 ≤ r)
    (hsymm : ∀ x y, ρ x y = ρ y x) (htri : ∀ x y z, ρ x z ≤ ρ x y + ρ y z)
    (hmeas : ∀ k, Measurable fun y ↦ ρ (θ k) y) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hsep : ∀ j k, j ≠ k → ENNReal.ofReal α ≤ ρ (θ j) (θ k))
    (hkl : ∀ j k, j ≠ k → klDiv (ν j) (ν k) ≤ ENNReal.ofReal β) :
    ENNReal.ofReal ((α / 2) * max (1 - (β + Real.log 2) / Real.log r) 0) ≤
      ⨅ (κ : Kernel X Θ) (_ : IsMarkovKernel κ),
        ⨆ k : Fin r, ∫⁻ x, (∫⁻ y, ρ (θ k) y ∂(κ x)) ∂(ν k) := by
  let k₀ : Fin r := ⟨0, by omega⟩
  refine fano_fin_anchor_minimax_erisk_ge hr hsymm htri hmeas hα hβ hsep (ν k₀) fun k ↦ ?_
  by_cases h : k = k₀
  · subst h; rw [klDiv_self]; exact zero_le
  · exact hkl k k₀ h

/-- `Fin r` pairwise KL Fano lower bound for a single Markov-kernel estimator `κ`. -/
theorem fano_fin_pairwise_kernel_max_erisk_ge (hr : 2 ≤ r)
    (hsymm : ∀ x y, ρ x y = ρ y x) (htri : ∀ x y z, ρ x z ≤ ρ x y + ρ y z)
    (hmeas : ∀ k, Measurable fun y ↦ ρ (θ k) y) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hsep : ∀ j k, j ≠ k → ENNReal.ofReal α ≤ ρ (θ j) (θ k))
    (hkl : ∀ j k, j ≠ k → klDiv (ν j) (ν k) ≤ ENNReal.ofReal β)
    (κ : Kernel X Θ) [hκ : IsMarkovKernel κ] :
    ENNReal.ofReal ((α / 2) * max (1 - (β + Real.log 2) / Real.log r) 0) ≤
      ⨆ k : Fin r, ∫⁻ x, (∫⁻ y, ρ (θ k) y ∂(κ x)) ∂(ν k) :=
  (fano_fin_pairwise_minimax_erisk_ge hr hsymm htri hmeas hα hβ hsep hkl).trans (iInf₂_le κ hκ)

end FinFano

private lemma real_risk_le_of_erisk_le {X Θ : Type*} [MeasurableSpace X] [PseudoMetricSpace Θ]
    {r : ℕ} (hr : 2 ≤ r) {ν : Fin r → Measure X} {θ : Fin r → Θ} {est : X → Θ}
    (hint : ∀ k, Integrable (fun x ↦ dist (est x) (θ k)) (ν k)) {B : ℝ}
    (hbound : ENNReal.ofReal B ≤
      ⨆ k : Fin r, ∫⁻ x, ENNReal.ofReal (dist (θ k) (est x)) ∂(ν k)) :
    B ≤ ⨆ k : Fin r, ∫ x, dist (est x) (θ k) ∂(ν k) := by
  let f : Fin r → ℝ := fun k ↦ ∫ x, dist (est x) (θ k) ∂(ν k)
  have hbdd : BddAbove (Set.range f) := Set.Finite.bddAbove (Set.finite_range f)
  have hsup_nn : 0 ≤ ⨆ k : Fin r, f k :=
    (integral_nonneg fun _ ↦ dist_nonneg).trans (le_ciSup hbdd ⟨0, by omega⟩)
  refine (ENNReal.ofReal_le_ofReal_iff hsup_nn).1 (hbound.trans (iSup_le fun k ↦ ?_))
  have hcomm : (fun x ↦ ENNReal.ofReal (dist (θ k) (est x))) =
      fun x ↦ ENNReal.ofReal (dist (est x) (θ k)) := by ext x; rw [dist_comm]
  rw [hcomm, ← ofReal_integral_eq_lintegral_ofReal (hint k)
    (Filter.Eventually.of_forall fun _ ↦ dist_nonneg)]
  exact ENNReal.ofReal_le_ofReal (le_ciSup hbdd k)

section DeterministicAndMetric

variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ] {r : ℕ}
  {ν : Fin r → Measure X} [∀ k, IsProbabilityMeasure (ν k)] {θ : Fin r → Θ}
  {ρ : Θ → Θ → ℝ≥0∞} {α β : ℝ}

/-- Deterministic measurable estimator specialization of `fano_fin_anchor_kernel_max_erisk_ge`. -/
theorem fano_fin_anchor_det_max_erisk_ge (hr : 2 ≤ r)
    (hsymm : ∀ x y, ρ x y = ρ y x) (htri : ∀ x y z, ρ x z ≤ ρ x y + ρ y z)
    (hmeas : ∀ k, Measurable fun y ↦ ρ (θ k) y) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hsep : ∀ j k, j ≠ k → ENNReal.ofReal α ≤ ρ (θ j) (θ k))
    (Q : Measure X) [IsProbabilityMeasure Q] (hkl : ∀ k, klDiv (ν k) Q ≤ ENNReal.ofReal β)
    {est : X → Θ} (hest : Measurable est) :
    ENNReal.ofReal ((α / 2) * max (1 - (β + Real.log 2) / Real.log r) 0) ≤
      ⨆ k : Fin r, ∫⁻ x, ρ (θ k) (est x) ∂(ν k) :=
  (fano_fin_anchor_kernel_max_erisk_ge hr hsymm htri hmeas hα hβ hsep Q hkl
    (Kernel.deterministic est hest)).trans_eq
    (iSup_congr fun k ↦ lintegral_congr fun _ ↦ by
      rw [Kernel.deterministic_apply, lintegral_dirac' _ (hmeas k)])

/-- Deterministic measurable estimator specialization of `fano_fin_pairwise_kernel_max_erisk_ge`. -/
theorem fano_fin_pairwise_det_max_erisk_ge (hr : 2 ≤ r)
    (hsymm : ∀ x y, ρ x y = ρ y x) (htri : ∀ x y z, ρ x z ≤ ρ x y + ρ y z)
    (hmeas : ∀ k, Measurable fun y ↦ ρ (θ k) y) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hsep : ∀ j k, j ≠ k → ENNReal.ofReal α ≤ ρ (θ j) (θ k))
    (hkl : ∀ j k, j ≠ k → klDiv (ν j) (ν k) ≤ ENNReal.ofReal β)
    {est : X → Θ} (hest : Measurable est) :
    ENNReal.ofReal ((α / 2) * max (1 - (β + Real.log 2) / Real.log r) 0) ≤
      ⨆ k : Fin r, ∫⁻ x, ρ (θ k) (est x) ∂(ν k) :=
  (fano_fin_pairwise_kernel_max_erisk_ge hr hsymm htri hmeas hα hβ hsep hkl
    (Kernel.deterministic est hest)).trans_eq
    (iSup_congr fun k ↦ lintegral_congr fun _ ↦ by
      rw [Kernel.deterministic_apply, lintegral_dirac' _ (hmeas k)])

/-- Deterministic minimax Fano lower bound taking `iInf` over all measurable estimators `est`. -/
theorem fano_fin_pairwise_det_minimax_erisk_ge (hr : 2 ≤ r)
    (hsymm : ∀ x y, ρ x y = ρ y x) (htri : ∀ x y z, ρ x z ≤ ρ x y + ρ y z)
    (hmeas : ∀ k, Measurable fun y ↦ ρ (θ k) y) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hsep : ∀ j k, j ≠ k → ENNReal.ofReal α ≤ ρ (θ j) (θ k))
    (hkl : ∀ j k, j ≠ k → klDiv (ν j) (ν k) ≤ ENNReal.ofReal β) :
    ENNReal.ofReal ((α / 2) * max (1 - (β + Real.log 2) / Real.log r) 0) ≤
      ⨅ (est : X → Θ) (_ : Measurable est), ⨆ k : Fin r, ∫⁻ x, ρ (θ k) (est x) ∂(ν k) :=
  le_iInf₂ fun _ hest ↦ fano_fin_pairwise_det_max_erisk_ge hr hsymm htri hmeas hα hβ hsep hkl hest

/-- `PseudoEMetricSpace` (`edist`) randomized Markov-kernel Fano lower bound. -/
theorem fano_fin_pairwise_pseudoEMetric_kernel_max_erisk_ge [PseudoEMetricSpace Θ] (hr : 2 ≤ r)
    (hmeas : ∀ k, Measurable fun y ↦ edist (θ k) y) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hsep : ∀ j k, j ≠ k → ENNReal.ofReal α ≤ edist (θ j) (θ k))
    (hkl : ∀ j k, j ≠ k → klDiv (ν j) (ν k) ≤ ENNReal.ofReal β)
    (κ : Kernel X Θ) [IsMarkovKernel κ] :
    ENNReal.ofReal ((α / 2) * max (1 - (β + Real.log 2) / Real.log r) 0) ≤
      ⨆ k : Fin r, ∫⁻ x, (∫⁻ y, edist (θ k) y ∂(κ x)) ∂(ν k) :=
  fano_fin_pairwise_kernel_max_erisk_ge hr edist_comm edist_triangle hmeas hα hβ hsep hkl κ

/-- `PseudoEMetricSpace` (`edist`) deterministic measurable estimator Fano lower bound. -/
theorem fano_fin_pairwise_pseudoEMetric_det_max_erisk_ge [PseudoEMetricSpace Θ] (hr : 2 ≤ r)
    (hmeas : ∀ k, Measurable fun y ↦ edist (θ k) y) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hsep : ∀ j k, j ≠ k → ENNReal.ofReal α ≤ edist (θ j) (θ k))
    (hkl : ∀ j k, j ≠ k → klDiv (ν j) (ν k) ≤ ENNReal.ofReal β)
    {est : X → Θ} (hest : Measurable est) :
    ENNReal.ofReal ((α / 2) * max (1 - (β + Real.log 2) / Real.log r) 0) ≤
      ⨆ k : Fin r, ∫⁻ x, edist (θ k) (est x) ∂(ν k) :=
  fano_fin_pairwise_det_max_erisk_ge hr edist_comm edist_triangle hmeas hα hβ hsep hkl hest

/-- Real-valued `PseudoMetricSpace` anchor-measure Fano lower bound (unclamped form). -/
theorem fano_fin_anchor_pseudoMetric_max_risk_ge [PseudoMetricSpace Θ] (hr : 2 ≤ r)
    (hmeas : ∀ k, Measurable fun y ↦ dist y (θ k)) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hsep : ∀ j k, j ≠ k → α ≤ dist (θ j) (θ k))
    (Q : Measure X) [IsProbabilityMeasure Q] (hkl : ∀ k, klDiv (ν k) Q ≤ ENNReal.ofReal β)
    {est : X → Θ} (hest : Measurable est)
    (hint : ∀ k, Integrable (fun x ↦ dist (est x) (θ k)) (ν k)) :
    (α / 2) * (1 - (β + Real.log 2) / Real.log r) ≤
      ⨆ k : Fin r, ∫ x, dist (est x) (θ k) ∂(ν k) := by
  have hsymm : ∀ x y : Θ, ENNReal.ofReal (dist x y) = ENNReal.ofReal (dist y x) :=
    fun _ _ ↦ by rw [dist_comm]
  have htri : ∀ x y z : Θ, ENNReal.ofReal (dist x z) ≤
      ENNReal.ofReal (dist x y) + ENNReal.ofReal (dist y z) := fun x y z ↦ by
    rw [← ENNReal.ofReal_add dist_nonneg dist_nonneg]
    exact ENNReal.ofReal_le_ofReal (dist_triangle x y z)
  have hmeas' : ∀ k, Measurable fun y ↦ ENNReal.ofReal (dist (θ k) y) := fun k ↦ by
    simpa only [dist_comm] using (hmeas k).ennreal_ofReal
  exact (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)).trans <|
    real_risk_le_of_erisk_le hr hint <| fano_fin_anchor_det_max_erisk_ge hr hsymm htri hmeas'
      hα hβ (fun j k hne ↦ ENNReal.ofReal_le_ofReal (hsep j k hne)) Q hkl hest

/-- Real-valued `PseudoMetricSpace` pairwise KL Fano lower bound (unclamped form). -/
theorem fano_fin_pairwise_pseudoMetric_max_risk_ge [PseudoMetricSpace Θ] (hr : 2 ≤ r)
    (hmeas : ∀ k, Measurable fun y ↦ dist y (θ k)) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hsep : ∀ j k, j ≠ k → α ≤ dist (θ j) (θ k))
    (hkl : ∀ j k, j ≠ k → klDiv (ν j) (ν k) ≤ ENNReal.ofReal β)
    {est : X → Θ} (hest : Measurable est)
    (hint : ∀ k, Integrable (fun x ↦ dist (est x) (θ k)) (ν k)) :
    (α / 2) * (1 - (β + Real.log 2) / Real.log r) ≤
      ⨆ k : Fin r, ∫ x, dist (est x) (θ k) ∂(ν k) := by
  let k₀ : Fin r := ⟨0, by omega⟩
  refine fano_fin_anchor_pseudoMetric_max_risk_ge hr hmeas hα hβ hsep (ν k₀) ?_ hest hint
  intro k; by_cases h : k = k₀
  · subst h; rw [klDiv_self]; exact zero_le
  · exact hkl k k₀ h

/-- Real-valued `sInf` minimax Fano lower bound over all measurable deterministic estimators with
integrable distance risk on a `PseudoMetricSpace`. -/
theorem fano_fin_pairwise_pseudoMetric_sInf_risk_ge [PseudoMetricSpace Θ] (hr : 2 ≤ r)
    (hmeas : ∀ k, Measurable fun y ↦ dist y (θ k)) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hsep : ∀ j k, j ≠ k → α ≤ dist (θ j) (θ k))
    (hkl : ∀ j k, j ≠ k → klDiv (ν j) (ν k) ≤ ENNReal.ofReal β) :
    (α / 2) * (1 - (β + Real.log 2) / Real.log r) ≤
      sInf {M : ℝ | ∃ (est : X → Θ), Measurable est ∧
        (∀ k, Integrable (fun x ↦ dist (est x) (θ k)) (ν k)) ∧
        M = ⨆ k : Fin r, ∫ x, dist (est x) (θ k) ∂(ν k)} := by
  let k₀ : Fin r := ⟨0, by omega⟩
  refine le_csInf ⟨⨆ k : Fin r, ∫ x, dist (θ k₀) (θ k) ∂(ν k),
    fun _ ↦ θ k₀, measurable_const, fun _ ↦ integrable_const _, rfl⟩ ?_
  rintro _ ⟨est, hest, hint, rfl⟩
  exact fano_fin_pairwise_pseudoMetric_max_risk_ge hr hmeas hα hβ hsep hkl hest hint

end DeterministicAndMetric

section Witnesses

/-- Nontrivial `Fin 3` witness: for `θ k = (k : ℝ)` under the uninformative constant Dirac channel
`ν _ = Measure.dirac true` on the nontrivial observation space `Bool`, the extended-semimetric Fano
lower bound is strictly positive (`(1 / 2) * (1 - log 2 / log 3) > 0`). -/
theorem fano_fin_three_dirac_minimax_erisk_pos :
    0 < ENNReal.ofReal ((1 / 2 : ℝ) * (1 - Real.log 2 / Real.log (3 : ℕ))) ∧
      ENNReal.ofReal ((1 / 2 : ℝ) * (1 - Real.log 2 / Real.log (3 : ℕ))) ≤
        ⨅ (κ : Kernel Bool ℝ) (_ : IsMarkovKernel κ),
          ⨆ k : Fin 3, ∫⁻ x, (∫⁻ y, edist (k.val : ℝ) y ∂(κ x)) ∂(Measure.dirac true) := by
  have hlog3_pos : 0 < Real.log (3 : ℕ) := Real.log_pos (by norm_num)
  have hfac_pos : 0 < 1 - Real.log 2 / Real.log (3 : ℕ) := by
    rw [sub_pos, div_lt_one hlog3_pos]; exact Real.log_lt_log (by norm_num) (by norm_num)
  refine ⟨ENNReal.ofReal_pos.2 (mul_pos (by positivity) hfac_pos), ?_⟩
  have hsep : ∀ j k : Fin 3, j ≠ k → ENNReal.ofReal 1 ≤ edist (j.val : ℝ) (k.val : ℝ) := by
    intro j k hne; rw [edist_dist, Real.dist_eq]; refine ENNReal.ofReal_le_ofReal ?_
    have : j.val ≠ k.val := fun h ↦ hne (Fin.ext h)
    fin_cases j <;> fin_cases k <;> simp_all <;> norm_num
  have hmeas : ∀ k : Fin 3, Measurable fun y : ℝ ↦ edist (k.val : ℝ) y :=
    fun k ↦ (continuous_const.edist continuous_id).measurable
  simpa [zero_add, max_eq_left hfac_pos.le] using fano_fin_pairwise_minimax_erisk_ge
    (X := Bool) (Θ := ℝ) (r := 3) (by omega) (ν := fun _ ↦ Measure.dirac true)
    (θ := fun k ↦ (k.val : ℝ)) (ρ := edist) edist_comm edist_triangle hmeas
    (α := 1) (β := 0) zero_le_one le_rfl hsep (fun _ _ _ ↦ by rw [klDiv_self]; exact zero_le)

/-- Necessity of `0 ≤ α` in the unclamped real Fano inequality on nontrivial carriers (`Bool`, `ℝ`):
for every `M : ℝ`, there exist `α < 0` and `0 ≤ β` such that the unclamped Fano expression exceeds
`max M 0` while all hypotheses except `0 ≤ α` hold and the minimax distance risk is `0`. -/
theorem exists_fano_rhs_gt_zero_of_alpha_neg (M : ℝ) :
    ∃ (α β : ℝ), α < 0 ∧ 0 ≤ β ∧
      (∀ j k : Fin 2, j ≠ k → α ≤ dist (0 : ℝ) 0) ∧
      (∀ j k : Fin 2, j ≠ k →
        klDiv (Measure.dirac true : Measure Bool) (Measure.dirac true) ≤ ENNReal.ofReal β) ∧
      max M 0 < (α / 2) * (1 - (β + Real.log 2) / Real.log (2 : ℕ)) ∧
      (⨆ _k : Fin 2, ∫ _x, dist (0 : ℝ) 0 ∂(Measure.dirac true : Measure Bool)) = 0 := by
  refine ⟨-(2 * max M 0 + 2), Real.log 2, by linarith [le_max_right M 0],
    Real.log_nonneg (by norm_num), fun _ _ _ ↦ by
      simp only [dist_self]; linarith [le_max_right M 0],
    fun _ _ _ ↦ by rw [klDiv_self]; exact zero_le, ?_, by simp⟩
  have hlog2 : Real.log (2 : ℕ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hcalc : (-(2 * max M 0 + 2) / 2) *
      (1 - (Real.log 2 + Real.log 2) / Real.log (2 : ℕ)) = max M 0 + 1 := by
    push_cast; field_simp [hlog2]; ring
  linarith

end Witnesses

end ProbabilityTheory
