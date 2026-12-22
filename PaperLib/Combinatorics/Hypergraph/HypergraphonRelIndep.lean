module

public import PaperLib.Combinatorics.Hypergraph.HypergraphonLoebSpace
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Relative Independence in Loeb Hypergraphon Spaces

This module proves the **Relative Independence Theorem** (`condExp_loeb_eq_lower`) for Loeb
measures on ultraproduct spaces `LoebSpace n k`:

If `𝒢` is a finite family of coordinate sets none of which contains `S`, then for every
`loebSub n k S`-measurable set `A`,
`μ[A.indicator 1 | (⨆ T ∈ 𝒢, loebSub n k T) ⊔ loebLower n k S] =ᵐ[μ]`
`μ[A.indicator 1 | loebLower n k S]`.

The proof combines:
1. `L¹` approximation of bounded `loebSub n k S`-measurable functions by finite linear
   combinations of internal indicators on `S` (`exists_internal_simple_approx`), built from
   `exists_internal_symmDiff_lt`.
2. A finite averaging (pigeonhole) argument over the complementary coordinates `Sᶜ → Fin (n m)`
   producing a `loebLower n k S`-measurable internal slice dominating the integral on any finite
   intersection of internal sets on `T ⊉ S`.
3. A π-λ induction (`MeasurableSpace.induction_on_inter`) extending the integral identity to the
   entire σ-algebra `(⨆ T ∈ 𝒢, loebSub n k T) ⊔ loebLower n k S`.

## Main declarations

* `UniformHypergraphon.condExp_loeb_eq_lower`

## References

* Oleg Pikhurko, *On the Limit of the Positive $\ell$-Degree Turán Problem*, arXiv:2302.08123
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Finset Set
open scoped Topology ENNReal

namespace UniformHypergraphon

open PaperLib.UniformHypergraphon

/-! ### Internal simple-function approximation -/

private lemma exists_internal_simple_approx {n : ℕ → ℕ} (hn : ∀ m, 0 < n m) {k : ℕ}
    (S : Finset (Fin k)) {φ : LoebSpace n k → ℝ} (hφ_meas : Measurable[loebSub n k S] φ)
    {K : ℝ} (hK : 0 < K) (hφ_bdd : ∀ᵐ x ∂(loebMeasure n hn k), |φ x| ≤ K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : ℕ) (c : Fin M → ℝ) (A : Fin M → ∀ m, Finset (S → Fin (n m))),
      ∫ x, |φ x - ∑ j : Fin M, c j * (internalSet S (A j)).indicator (1 : LoebSpace n k → ℝ) x|
        ∂(loebMeasure n hn k) < ε := by
  classical
  have hφ_amb : Measurable φ := hφ_meas.mono (loebSub_le n k S) le_rfl
  obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt (show 0 < ε / (4 * K) by positivity)
  let M : ℕ := N₀ + 1
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hstep : 2 * K / (M : ℝ) < ε / 2 := by
    have h1 : 1 / ((N₀ : ℝ) + 1) < ε / (4 * K) := hN₀
    have hMcast : (M : ℝ) = (N₀ : ℝ) + 1 := by push_cast [M]; ring
    rw [hMcast]
    have h2 : 2 * K * (1 / ((N₀ : ℝ) + 1)) < 2 * K * (ε / (4 * K)) :=
      mul_lt_mul_of_pos_left h1 (by positivity)
    have h3 : 2 * K * (ε / (4 * K)) = ε / 2 := by field_simp; ring
    have h4 : 2 * K * (1 / ((N₀ : ℝ) + 1)) = 2 * K / ((N₀ : ℝ) + 1) := by ring
    linarith
  let lo : Fin M → ℝ := fun j ↦ -K + (j.val : ℝ) * (2 * K / (M : ℝ))
  let hi : Fin M → ℝ := fun j ↦ -K + ((j.val : ℝ) + 1) * (2 * K / (M : ℝ))
  let bin : Fin M → Set (LoebSpace n k) := fun j ↦
    if j.val + 1 = M then φ ⁻¹' Set.Icc (lo j) (hi j) else φ ⁻¹' Set.Ico (lo j) (hi j)
  have hbin_meas : ∀ j : Fin M, MeasurableSet[loebSub n k S] (bin j) := fun j ↦ by
    by_cases hj : j.val + 1 = M
    · simp only [bin, hj, ↓reduceIte]; exact hφ_meas measurableSet_Icc
    · simp only [bin, hj, ↓reduceIte]; exact hφ_meas measurableSet_Ico
  have hbin_amb : ∀ j : Fin M, MeasurableSet (bin j) := fun j ↦
    loebSub_le n k S _ (hbin_meas j)
  have hbin_disj : ∀ {j₁ j₂ : Fin M}, j₁ ≠ j₂ → Disjoint (bin j₁) (bin j₂) :=
    fun {j₁ j₂} hne ↦ by
    rw [Set.disjoint_left]
    intro x h1 h2
    have hlt_or : j₁.val < j₂.val ∨ j₂.val < j₁.val := lt_or_gt_of_ne (Fin.val_ne_of_ne hne)
    rcases hlt_or with hlt | hgt
    · have hj1 : j₁.val + 1 ≠ M := by omega
      simp only [bin, hj1, ↓reduceIte, Set.mem_preimage, Set.mem_Ico] at h1
      have h2lo : lo j₂ ≤ φ x := by
        by_cases hj2 : j₂.val + 1 = M
        · simp only [bin, hj2, ↓reduceIte, Set.mem_preimage, Set.mem_Icc] at h2; exact h2.1
        · simp only [bin, hj2, ↓reduceIte, Set.mem_preimage, Set.mem_Ico] at h2; exact h2.1
      have hcmp : hi j₁ ≤ lo j₂ := by
        dsimp only [hi, lo]
        have hstep_nn : 0 ≤ 2 * K / (M : ℝ) := by positivity
        have hle : (j₁.val : ℝ) + 1 ≤ (j₂.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        nlinarith
      linarith [h1.2]
    · have hj2 : j₂.val + 1 ≠ M := by omega
      simp only [bin, hj2, ↓reduceIte, Set.mem_preimage, Set.mem_Ico] at h2
      have h1lo : lo j₁ ≤ φ x := by
        by_cases hj1 : j₁.val + 1 = M
        · simp only [bin, hj1, ↓reduceIte, Set.mem_preimage, Set.mem_Icc] at h1; exact h1.1
        · simp only [bin, hj1, ↓reduceIte, Set.mem_preimage, Set.mem_Ico] at h1; exact h1.1
      have hcmp : hi j₂ ≤ lo j₁ := by
        dsimp only [hi, lo]
        have hstep_nn : 0 ≤ 2 * K / (M : ℝ) := by positivity
        have hle : (j₂.val : ℝ) + 1 ≤ (j₁.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        nlinarith
      linarith [h2.2]
  have hlo_abs : ∀ j : Fin M, |lo j| ≤ K := fun j ↦ by
    dsimp only [lo]
    rw [abs_le]
    have hstep_nn : 0 ≤ 2 * K / (M : ℝ) := by positivity
    have hj_le : (j.val : ℝ) ≤ (M : ℝ) := by exact_mod_cast j.isLt.le
    have hmul : (j.val : ℝ) * (2 * K / (M : ℝ)) ≤ 2 * K := by
      calc (j.val : ℝ) * (2 * K / (M : ℝ)) ≤ (M : ℝ) * (2 * K / (M : ℝ)) := by gcongr
        _ = 2 * K := mul_div_cancel₀ _ hMpos.ne'
    exact ⟨by nlinarith, by linarith⟩
  have hcover : ∀ x, |φ x| ≤ K → ∃ j : Fin M, x ∈ bin j := fun x hbdd ↦ by
    have hrange := abs_le.mp hbdd
    by_cases htop : φ x = K
    · refine ⟨⟨M - 1, Nat.sub_lt (Nat.succ_pos N₀) Nat.one_pos⟩, ?_⟩
      have hlast : M - 1 + 1 = M := Nat.sub_add_cancel (Nat.succ_pos N₀)
      simp only [bin, hlast, ↓reduceIte, Set.mem_preimage, Set.mem_Icc, lo, hi, htop]
      have hcast : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by exact_mod_cast hlast
      have hhi : -K + (((M - 1 : ℕ) : ℝ) + 1) * (2 * K / (M : ℝ)) = K := by
        rw [hcast, mul_div_cancel₀ _ hMpos.ne']; ring
      have hlo : -K + ((M - 1 : ℕ) : ℝ) * (2 * K / (M : ℝ)) ≤ K := by
        have hle : ((M - 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.sub_le M 1
        have hmul : ((M - 1 : ℕ) : ℝ) * (2 * K / (M : ℝ)) ≤ 2 * K := by
          calc ((M - 1 : ℕ) : ℝ) * (2 * K / (M : ℝ))
              ≤ (M : ℝ) * (2 * K / (M : ℝ)) := by gcongr
            _ = 2 * K := mul_div_cancel₀ _ hMpos.ne'
        linarith
      exact ⟨hlo, hhi.ge⟩
    · have hlt : φ x < K := lt_of_le_of_ne hrange.2 htop
      have hscaled_nn : 0 ≤ (φ x + K) / (2 * K) * (M : ℝ) := by
        refine mul_nonneg (div_nonneg (by linarith) (by positivity)) hMpos.le
      have hscaled_lt : (φ x + K) / (2 * K) * (M : ℝ) < (M : ℝ) := by
        have h1 : (φ x + K) / (2 * K) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
        calc (φ x + K) / (2 * K) * (M : ℝ) < 1 * (M : ℝ) := mul_lt_mul_of_pos_right h1 hMpos
          _ = (M : ℝ) := one_mul _
      let idx : ℕ := ⌊(φ x + K) / (2 * K) * (M : ℝ)⌋₊
      have hidx : idx < M := (Nat.floor_lt hscaled_nn).mpr hscaled_lt
      refine ⟨⟨idx, hidx⟩, ?_⟩
      have hfl : (idx : ℝ) ≤ (φ x + K) / (2 * K) * (M : ℝ) := Nat.floor_le hscaled_nn
      have hltfl : (φ x + K) / (2 * K) * (M : ℝ) < (idx : ℝ) + 1 := Nat.lt_floor_add_one _
      have hlo_le : lo ⟨idx, hidx⟩ ≤ φ x := by
        dsimp only [lo]
        have hmul := mul_le_mul_of_nonneg_right hfl (show 0 ≤ 2 * K / (M : ℝ) by positivity)
        have hsimp : (φ x + K) / (2 * K) * (M : ℝ) * (2 * K / (M : ℝ)) = φ x + K := by
          field_simp
        linarith
      have hlt_hi : φ x < hi ⟨idx, hidx⟩ := by
        dsimp only [hi]
        have hmul := mul_lt_mul_of_pos_right hltfl (show 0 < 2 * K / (M : ℝ) by positivity)
        have hsimp : (φ x + K) / (2 * K) * (M : ℝ) * (2 * K / (M : ℝ)) = φ x + K := by
          field_simp
        linarith
      by_cases hlast : idx + 1 = M
      · simp only [bin, hlast, ↓reduceIte, Set.mem_preimage, Set.mem_Icc]
        exact ⟨hlo_le, hlt_hi.le⟩
      · simp only [bin, hlast, ↓reduceIte, Set.mem_preimage, Set.mem_Ico]
        exact ⟨hlo_le, hlt_hi⟩
  have hδ : 0 < ε / (2 * K * (M : ℝ)) := by positivity
  have hA_ex : ∀ j : Fin M, ∃ C : ∀ m, Finset (S → Fin (n m)),
      (loebMeasure n hn k).real (bin j \ internalSet S C) +
        (loebMeasure n hn k).real (internalSet S C \ bin j) < ε / (2 * K * (M : ℝ)) :=
    fun j ↦ exists_internal_symmDiff_lt hn S (hbin_meas j) hδ
  choose A hA using hA_ex
  refine ⟨M, lo, A, ?_⟩
  let g_bin : LoebSpace n k → ℝ := fun x ↦
    ∑ j : Fin M, lo j * (bin j).indicator (1 : LoebSpace n k → ℝ) x
  let g_int : LoebSpace n k → ℝ := fun x ↦
    ∑ j : Fin M, lo j * (internalSet S (A j)).indicator (1 : LoebSpace n k → ℝ) x
  have hg_bin_meas : Measurable g_bin :=
    Finset.measurable_sum Finset.univ fun j _ ↦
      measurable_const.mul (measurable_const.indicator (hbin_amb j))
  have hg_int_meas : Measurable g_int :=
    Finset.measurable_sum Finset.univ fun j _ ↦
      measurable_const.mul (measurable_const.indicator
        (loebSub_le n k S _ (measurableSet_loebSub_internalSet S (A j))))
  have hInt1 : Integrable (fun x ↦ |φ x - g_bin x|) (loebMeasure n hn k) := by
    refine Integrable.of_bound
      (continuous_abs.measurable.comp (hφ_amb.sub hg_bin_meas)).aestronglyMeasurable
      (2 * K + M * K) ?_
    filter_upwards [hφ_bdd] with x hx
    rw [Real.norm_eq_abs, abs_abs]
    have hg_le : |g_bin x| ≤ (M : ℝ) * K := by
      calc |g_bin x| ≤ ∑ j : Fin M, |lo j * (bin j).indicator (1 : LoebSpace n k → ℝ) x| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin M, K := Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul]
            by_cases h : x ∈ bin j <;> simp [h, hlo_abs j, hK.le]
        _ = (M : ℝ) * K := by simp
    have htri := abs_sub (φ x) (g_bin x)
    linarith
  have hInt2 : Integrable (fun x ↦ |g_bin x - g_int x|) (loebMeasure n hn k) := by
    refine Integrable.of_bound
      (continuous_abs.measurable.comp (hg_bin_meas.sub hg_int_meas)).aestronglyMeasurable
      (2 * M * K) ?_
    refine Eventually.of_forall fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_abs]
    have hle : |g_bin x - g_int x| ≤
        ∑ j : Fin M, |lo j| * |(bin j).indicator (1 : LoebSpace n k → ℝ) x -
          (internalSet S (A j)).indicator (1 : LoebSpace n k → ℝ) x| := by
      have hsub : g_bin x - g_int x = ∑ j : Fin M, lo j *
          ((bin j).indicator (1 : LoebSpace n k → ℝ) x -
            (internalSet S (A j)).indicator (1 : LoebSpace n k → ℝ) x) := by
        dsimp only [g_bin, g_int]; rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsub]
      refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
      exact Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
    calc |g_bin x - g_int x|
        ≤ ∑ _j : Fin M, (K * 2) := hle.trans (Finset.sum_le_sum fun j _ ↦ by
            have h1 : |lo j| ≤ K := hlo_abs j
            have h2 : |(bin j).indicator (1 : LoebSpace n k → ℝ) x -
                (internalSet S (A j)).indicator (1 : LoebSpace n k → ℝ) x| ≤ 2 := by
              by_cases h1' : x ∈ bin j <;> by_cases h2' : x ∈ internalSet S (A j) <;>
                simp [h1', h2']
            nlinarith [abs_nonneg (lo j)])
      _ = 2 * (M : ℝ) * K := by simp; ring
  have hInt_lhs : Integrable (fun x ↦ |φ x - g_int x|) (loebMeasure n hn k) := by
    refine Integrable.mono (hInt1.add hInt2)
      (continuous_abs.measurable.comp (hφ_amb.sub hg_int_meas)).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs, Pi.add_apply,
      abs_of_nonneg (add_nonneg (abs_nonneg (φ x - g_bin x)) (abs_nonneg (g_bin x - g_int x)))]
    exact abs_sub_le (φ x) (g_bin x) (g_int x)
  have hpart1 : ∫ x, |φ x - g_bin x| ∂(loebMeasure n hn k) ≤ 2 * K / (M : ℝ) := by
    have hae : ∀ᵐ x ∂(loebMeasure n hn k), |φ x - g_bin x| ≤ 2 * K / (M : ℝ) := by
      filter_upwards [hφ_bdd] with x hx
      obtain ⟨j₀, hj₀⟩ := hcover x hx
      have hg_val : g_bin x = lo j₀ := by
        dsimp only [g_bin]
        rw [Finset.sum_eq_single j₀]
        · simp [hj₀]
        · intro j _ hne
          have hnot : x ∉ bin j := Set.disjoint_left.mp (hbin_disj hne.symm) hj₀
          simp [hnot]
        · intro h; exact (h (Finset.mem_univ j₀)).elim
      rw [hg_val]
      have hmem_Icc : φ x ∈ Set.Icc (lo j₀) (hi j₀) := by
        by_cases hlast : j₀.val + 1 = M
        · simp only [bin, hlast, ↓reduceIte, Set.mem_preimage] at hj₀; exact hj₀
        · simp only [bin, hlast, ↓reduceIte, Set.mem_preimage, Set.mem_Ico] at hj₀
          exact ⟨hj₀.1, hj₀.2.le⟩
      rw [abs_of_nonneg (sub_nonneg.mpr hmem_Icc.1)]
      have hdiff : hi j₀ - lo j₀ = 2 * K / (M : ℝ) := by dsimp only [hi, lo]; ring
      linarith [hmem_Icc.2]
    have hmono := integral_mono_ae hInt1 (integrable_const (2 * K / (M : ℝ))) hae
    simpa [integral_const] using hmono
  have hpart2 : ∫ x, |g_bin x - g_int x| ∂(loebMeasure n hn k) < ε / 2 := by
    let term : Fin M → LoebSpace n k → ℝ := fun j x ↦
      K * ((bin j \ internalSet S (A j)).indicator (fun _ ↦ (1 : ℝ)) x +
        (internalSet S (A j) \ bin j).indicator (fun _ ↦ (1 : ℝ)) x)
    have hterm_int : ∀ j : Fin M, Integrable (term j) (loebMeasure n hn k) := fun j ↦ by
      have hm1 : MeasurableSet (bin j \ internalSet S (A j)) :=
        (hbin_amb j).diff (loebSub_le n k S _ (measurableSet_loebSub_internalSet S (A j)))
      have hm2 : MeasurableSet (internalSet S (A j) \ bin j) :=
        (loebSub_le n k S _ (measurableSet_loebSub_internalSet S (A j))).diff (hbin_amb j)
      exact (((integrable_const (1 : ℝ)).indicator hm1).add
        ((integrable_const (1 : ℝ)).indicator hm2)).const_mul K
    have hpw : ∀ x, |g_bin x - g_int x| ≤ ∑ j : Fin M, term j x := fun x ↦ by
      have hsub : g_bin x - g_int x = ∑ j : Fin M, lo j *
          ((bin j).indicator (1 : LoebSpace n k → ℝ) x -
            (internalSet S (A j)).indicator (1 : LoebSpace n k → ℝ) x) := by
        dsimp only [g_bin, g_int]; rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsub]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [abs_mul]
      dsimp only [term]
      by_cases h1 : x ∈ bin j <;> by_cases h2 : x ∈ internalSet S (A j) <;>
        simp [h1, h2, hlo_abs j]
    have hmono := integral_mono_ae hInt2
      (integrable_finsetSum Finset.univ fun j _ ↦ hterm_int j) (Eventually.of_forall hpw)
    have hsum_eq : ∫ x, (∑ j : Fin M, term j x) ∂(loebMeasure n hn k) =
        ∑ j : Fin M, K * ((loebMeasure n hn k).real (bin j \ internalSet S (A j)) +
          (loebMeasure n hn k).real (internalSet S (A j) \ bin j)) := by
      rw [integral_finsetSum Finset.univ fun j _ ↦ hterm_int j]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hm1 : MeasurableSet (bin j \ internalSet S (A j)) :=
        (hbin_amb j).diff (loebSub_le n k S _ (measurableSet_loebSub_internalSet S (A j)))
      have hm2 : MeasurableSet (internalSet S (A j) \ bin j) :=
        (loebSub_le n k S _ (measurableSet_loebSub_internalSet S (A j))).diff (hbin_amb j)
      dsimp only [term]
      rw [integral_const_mul, integral_add ((integrable_const (1 : ℝ)).indicator hm1)
        ((integrable_const (1 : ℝ)).indicator hm2),
        integral_indicator hm1, integral_indicator hm2, setIntegral_const, setIntegral_const,
        smul_eq_mul, smul_eq_mul, mul_one, mul_one]
    calc ∫ x, |g_bin x - g_int x| ∂(loebMeasure n hn k)
        ≤ ∑ j : Fin M, K * ((loebMeasure n hn k).real (bin j \ internalSet S (A j)) +
            (loebMeasure n hn k).real (internalSet S (A j) \ bin j)) :=
          hmono.trans_eq hsum_eq
      _ < ∑ _j : Fin M, (K * (ε / (2 * K * (M : ℝ)))) :=
          Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr
            ⟨⟨0, Nat.succ_pos N₀⟩⟩) fun j _ ↦ mul_lt_mul_of_pos_left (hA j) hK
      _ = ε / 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
  have htri : ∫ x, |φ x - g_int x| ∂(loebMeasure n hn k) ≤
      (∫ x, |φ x - g_bin x| ∂(loebMeasure n hn k)) +
        ∫ x, |g_bin x - g_int x| ∂(loebMeasure n hn k) := by
    rw [← integral_add hInt1 hInt2]
    exact integral_mono_ae hInt_lhs (hInt1.add hInt2)
      (Eventually.of_forall fun x ↦ abs_sub_le (φ x) (g_bin x) (g_int x))
  linarith

/-! ### Finite averaging and relative independence -/

private lemma integral_internal_simple_eq_ultraLim {n : ℕ → ℕ} (hn : ∀ m, 0 < n m) {k M : ℕ}
    (S : Finset (Fin k)) (c : Fin M → ℝ) (A : Fin M → ∀ m, Finset (S → Fin (n m)))
    (T : Finset (Fin k)) (hST : S ⊆ T) (D : ∀ m, Finset (T → Fin (n m))) :
    ∫ x in internalSet T D,
        (∑ j : Fin M, c j * (internalSet S (A j)).indicator (1 : LoebSpace n k → ℝ) x)
        ∂(loebMeasure n hn k) =
      ultraLim (fun m ↦ (∑ u ∈ D m,
        ∑ j : Fin M, if (fun i : S ↦ u ⟨i.val, hST i.property⟩) ∈ A j m then c j else 0) /
          (n m : ℝ) ^ #T) := by
  classical
  have hInt : ∀ j : Fin M, Integrable
      (fun x ↦ c j * (internalSet S (A j)).indicator (1 : LoebSpace n k → ℝ) x)
      (loebMeasure n hn k) := fun j ↦
    ((integrable_const (1 : ℝ)).indicator
      (loebSub_le n k S _ (measurableSet_loebSub_internalSet S (A j)))).const_mul (c j)
  rw [integral_finsetSum Finset.univ fun j _ ↦ (hInt j).integrableOn]
  have hterm : ∀ j : Fin M,
      ∫ x in internalSet T D, c j * (internalSet S (A j)).indicator (1 : LoebSpace n k → ℝ) x
        ∂(loebMeasure n hn k) =
      ultraLim (fun m ↦ c j * (#(D m ∩ liftFinset hST (A j m)) : ℝ) / (n m : ℝ) ^ #T) := by
    intro j
    have hA_amb : MeasurableSet (internalSet S (A j)) :=
      loebSub_le n k S _ (measurableSet_loebSub_internalSet S (A j))
    rw [integral_const_mul, setIntegral_indicator hA_amb]
    simp_rw [Pi.one_apply]
    rw [setIntegral_const, smul_eq_mul, mul_one,
      ← internalSet_lift hST (A j), internalSet_inter, loebMeasure_real_internalSet hn]
    have hbdd : ∀ᶠ m in (freeUltrafilter : Filter ℕ),
        (#(D m ∩ liftFinset hST (A j m)) : ℝ) / (n m : ℝ) ^ #T ∈ Set.Icc (0 : ℝ) 1 :=
      Eventually.of_forall fun m ↦ density_mem_Icc (hn m) T _
    rw [← ultraLim_const_mul (c j) hbdd]
    congr 1; ext m; ring
  simp_rw [hterm]
  let K : ℝ := ∑ j : Fin M, |c j|
  have hbdd_j : ∀ j ∈ (Finset.univ : Finset (Fin M)),
      ∀ᶠ m in (freeUltrafilter : Filter ℕ),
        c j * (#(D m ∩ liftFinset hST (A j m)) : ℝ) / (n m : ℝ) ^ #T ∈ Set.Icc (-K) K := by
    intro j _
    refine Eventually.of_forall fun m ↦ ?_
    have hd := density_mem_Icc (hn m) T (D m ∩ liftFinset hST (A j m))
    have hc_le : |c j| ≤ K :=
      Finset.single_le_sum (f := fun i : Fin M ↦ |c i|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
    have hval : c j * (#(D m ∩ liftFinset hST (A j m)) : ℝ) / (n m : ℝ) ^ #T =
        c j * ((#(D m ∩ liftFinset hST (A j m)) : ℝ) / (n m : ℝ) ^ #T) := by ring
    rw [hval]
    have habs : |c j * ((#(D m ∩ liftFinset hST (A j m)) : ℝ) / (n m : ℝ) ^ #T)| ≤ K := by
      rw [abs_mul, abs_of_nonneg hd.1]
      calc |c j| * ((#(D m ∩ liftFinset hST (A j m)) : ℝ) / (n m : ℝ) ^ #T)
          ≤ |c j| * 1 := mul_le_mul_of_nonneg_left hd.2 (abs_nonneg _)
        _ = |c j| := mul_one _
        _ ≤ K := hc_le
    exact abs_le.mp habs
  rw [← ultraLim_sum Finset.univ hbdd_j]
  congr 1; ext m
  rw [← Finset.sum_div]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hfilt : (D m).filter (fun u ↦ (fun i : S ↦ u ⟨i.val, hST i.property⟩) ∈ A j m) =
      D m ∩ liftFinset hST (A j m) := by
    ext u; simp [Finset.mem_inter, mem_liftFinset]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    mul_comm, hfilt]

private lemma exists_slice_abs_ge {k N : ℕ} (hN : 0 < N)
    (S : Finset (Fin k)) (I : Finset (Finset (Fin k)))
    (B : ∀ T : Finset (Fin k), Finset (T → Fin N))
    (f : (S → Fin N) → ℝ) :
    let D_full : Finset (↥(Finset.univ : Finset (Fin k)) → Fin N) :=
      Finset.univ.filter fun w ↦ ∀ T ∈ I, (fun i : T ↦ w ⟨i.val, Finset.mem_univ _⟩) ∈ B T
    ∃ y : ↥(Sᶜ : Finset (Fin k)) → Fin N,
      let D_slice : Finset (S → Fin N) :=
        Finset.univ.filter fun u ↦ ∀ T ∈ I,
          (fun i : T ↦
            if h : i.val ∈ S then u ⟨i.val, h⟩ else y ⟨i.val, Finset.mem_compl.mpr h⟩) ∈ B T
      |(∑ w ∈ D_full, f (fun i : S ↦ w ⟨i.val, Finset.mem_univ _⟩)) / (N : ℝ) ^ k| ≤
        |(∑ u ∈ D_slice, f u) / (N : ℝ) ^ #S| := by
  classical
  intro D_full
  let glue : (S → Fin N) → (↥(Sᶜ : Finset (Fin k)) → Fin N) →
      (↥(Finset.univ : Finset (Fin k)) → Fin N) :=
    fun u y i ↦ if h : i.val ∈ S then u ⟨i.val, h⟩ else y ⟨i.val, Finset.mem_compl.mpr h⟩
  let D_slice : (↥(Sᶜ : Finset (Fin k)) → Fin N) → Finset (S → Fin N) := fun y ↦
    Finset.univ.filter fun u ↦ ∀ T ∈ I,
      (fun i : T ↦ if h : i.val ∈ S then u ⟨i.val, h⟩ else y ⟨i.val, Finset.mem_compl.mpr h⟩) ∈ B T
  let val : (↥(Sᶜ : Finset (Fin k)) → Fin N) → ℝ := fun y ↦ (∑ u ∈ D_slice y, f u) / (N : ℝ) ^ #S
  have hne : (Finset.univ : Finset (↥(Sᶜ : Finset (Fin k)) → Fin N)).Nonempty :=
    ⟨fun _ ↦ ⟨0, hN⟩, Finset.mem_univ _⟩
  obtain ⟨y₀, _, hy₀_max⟩ := Finset.exists_max_image Finset.univ (fun y ↦ |val y|) hne
  refine ⟨y₀, ?_⟩
  let e : ((S → Fin N) × (↥(Sᶜ : Finset (Fin k)) → Fin N)) ≃
      (↥(Finset.univ : Finset (Fin k)) → Fin N) :=
    { toFun := fun p ↦ glue p.1 p.2
      invFun := fun w ↦
        (fun i : S ↦ w ⟨i.val, Finset.mem_univ _⟩,
         fun i : ↥(Sᶜ : Finset (Fin k)) ↦ w ⟨i.val, Finset.mem_univ _⟩)
      left_inv := fun ⟨u, y⟩ ↦ by
        ext ⟨i, hi⟩
        · simp [glue, hi]
        · have hni : i ∉ S := Finset.mem_compl.mp hi
          simp [glue, hni]
      right_inv := fun w ↦ by
        ext ⟨i, _⟩
        by_cases hi : i ∈ S <;> simp [glue, hi] }
  have hsum_eq : ∑ w ∈ D_full, f (fun i : S ↦ w ⟨i.val, Finset.mem_univ _⟩) =
      ∑ y : ↥(Sᶜ : Finset (Fin k)) → Fin N, ∑ u ∈ D_slice y, f u := by
    have h1 : ∑ w ∈ D_full, f (fun i : S ↦ w ⟨i.val, Finset.mem_univ _⟩) =
        ∑ w : ↥(Finset.univ : Finset (Fin k)) → Fin N,
          if w ∈ D_full then f (fun i : S ↦ w ⟨i.val, Finset.mem_univ _⟩) else 0 := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [h1, ← e.sum_comp, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun u : S → Fin N ↦ e (u, y) ∈ D_full) = D_slice y := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, D_full, D_slice, e, glue,
        Equiv.coe_fn_mk]
    rw [hfilt]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    congr 1; ext ⟨i, hi⟩; simp [e, glue, hi]
  have hcard_compl : #(Sᶜ : Finset (Fin k)) = k - #S := by
    rw [Finset.card_compl, Fintype.card_fin]
  have hpow : (N : ℝ) ^ k = (N : ℝ) ^ #(Sᶜ : Finset (Fin k)) * (N : ℝ) ^ #S := by
    rw [hcard_compl, ← pow_add, Nat.sub_add_cancel (by
      have := Finset.card_le_univ S; simpa using this)]
  have hcard_fun : (Fintype.card ((Sᶜ : Finset (Fin k)) → Fin N) : ℝ) =
      (N : ℝ) ^ #(Sᶜ : Finset (Fin k)) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]; push_cast; rfl
  have havg : (∑ w ∈ D_full, f (fun i : S ↦ w ⟨i.val, Finset.mem_univ _⟩)) / (N : ℝ) ^ k =
      (∑ y : (Sᶜ : Finset (Fin k)) → Fin N, val y) / (N : ℝ) ^ #(Sᶜ : Finset (Fin k)) := by
    rw [hsum_eq, hpow]
    dsimp only [val]
    rw [← Finset.sum_div, div_div, mul_comm]
  have hNpos : (0 : ℝ) < (N : ℝ) ^ #(Sᶜ : Finset (Fin k)) := by positivity
  rw [havg, abs_div, abs_of_pos hNpos]
  calc |∑ y : (Sᶜ : Finset (Fin k)) → Fin N, val y| / (N : ℝ) ^ #(Sᶜ : Finset (Fin k))
      ≤ (∑ y : (Sᶜ : Finset (Fin k)) → Fin N, |val y|) / (N : ℝ) ^ #(Sᶜ : Finset (Fin k)) :=
        div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hNpos.le
    _ ≤ (∑ _y : (Sᶜ : Finset (Fin k)) → Fin N, |val y₀|) / (N : ℝ) ^ #(Sᶜ : Finset (Fin k)) :=
        div_le_div_of_nonneg_right
          (Finset.sum_le_sum fun y _ ↦ hy₀_max y (Finset.mem_univ y)) hNpos.le
    _ = |val y₀| := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_fun,
          mul_div_cancel_left₀ _ hNpos.ne']

/-- **Relative Independence in Loeb Spaces**: if `𝒢` is a finite family of coordinate subsets none
of which contains `S`, then for every `loebSub n k S`-measurable set `A`, the conditional
expectation of `A.indicator 1` given `(⨆ T ∈ 𝒢, loebSub n k T) ⊔ loebLower n k S` equals a.e. its
conditional expectation given `loebLower n k S`. -/
theorem condExp_loeb_eq_lower {n : ℕ → ℕ} (hn : ∀ m, 0 < n m) {k : ℕ}
    (S : Finset (Fin k)) (𝒢 : Finset (Finset (Fin k))) (h𝒢 : ∀ T ∈ 𝒢, ¬ S ⊆ T)
    {A : Set (LoebSpace n k)} (hA : MeasurableSet[loebSub n k S] A) :
    (loebMeasure n hn k)[A.indicator (1 : LoebSpace n k → ℝ) |
        (⨆ T ∈ 𝒢, loebSub n k T) ⊔ loebLower n k S] =ᵐ[loebMeasure n hn k]
      (loebMeasure n hn k)[A.indicator (1 : LoebSpace n k → ℝ) | loebLower n k S] := by
  classical
  have hA_amb : MeasurableSet A := loebSub_le n k S A hA
  have hIntA : Integrable (A.indicator (1 : LoebSpace n k → ℝ)) (loebMeasure n hn k) :=
    (integrable_const (1 : ℝ)).indicator hA_amb
  let ℐ : Finset (Finset (Fin k)) := 𝒢 ∪ S.ssubsets
  have hℐ_not_sup : ∀ T ∈ ℐ, ¬ S ⊆ T := by
    intro T hT
    rcases Finset.mem_union.mp hT with h1 | h2
    · exact h𝒢 T h1
    · exact fun hST ↦ (Finset.mem_ssubsets.mp h2).2 hST
  have hsup_eq : (⨆ T ∈ 𝒢, loebSub n k T) ⊔ loebLower n k S = ⨆ T ∈ ℐ, loebSub n k T := by
    rw [loebLower_eq]
    apply le_antisymm
    · refine sup_le (iSup₂_le fun T hT ↦ le_iSup₂_of_le T (Finset.mem_union_left _ hT) le_rfl) ?_
      refine iSup₂_le fun T hT ↦
        le_iSup₂_of_le T (Finset.mem_union_right _ hT) le_rfl
    · refine iSup₂_le fun T hT ↦ ?_
      rcases Finset.mem_union.mp hT with h1 | h2
      · exact (le_iSup₂_of_le (f := fun T _ ↦ loebSub n k T) T h1 le_rfl).trans le_sup_left
      · exact (le_iSup₂_of_le (f := fun T _ ↦ loebSub n k T) T h2 le_rfl).trans le_sup_right
  have hsup_le : (⨆ T ∈ 𝒢, loebSub n k T) ⊔ loebLower n k S ≤
      (inferInstance : MeasurableSpace (LoebSpace n k)) :=
    sup_le (iSup₂_le fun T _ ↦ loebSub_le n k T) (loebLower_le n k S)
  let g : LoebSpace n k → ℝ := (loebMeasure n hn k)[A.indicator (1 : LoebSpace n k → ℝ) |
    loebLower n k S]
  have hg_str : StronglyMeasurable[loebLower n k S] g := stronglyMeasurable_condExp
  have hg_str_sup : StronglyMeasurable[(⨆ T ∈ 𝒢, loebSub n k T) ⊔ loebLower n k S] g :=
    hg_str.mono le_sup_right
  have hg_int : Integrable g (loebMeasure n hn k) := integrable_condExp
  have hg_bdd : ∀ᵐ x ∂(loebMeasure n hn k), 0 ≤ g x ∧ g x ≤ 1 := by
    have h0 : 0 ≤ᵐ[loebMeasure n hn k] g := condExp_nonneg (Eventually.of_forall fun x ↦ by
      by_cases hx : x ∈ A <;> simp [hx])
    have h1 : g ≤ᵐ[loebMeasure n hn k] fun _ ↦ (1 : ℝ) := by
      have hle : A.indicator (1 : LoebSpace n k → ℝ) ≤ᵐ[loebMeasure n hn k] fun _ ↦ (1 : ℝ) :=
        Eventually.of_forall fun x ↦ by by_cases hx : x ∈ A <;> simp [hx]
      have hm := condExp_mono hIntA (integrable_const (1 : ℝ)) hle (m := loebLower n k S)
      rwa [condExp_const (loebLower_le n k S) (1 : ℝ)] at hm
    filter_upwards [h0, h1] with x hx0 hx1
    exact ⟨hx0, hx1⟩
  let φ : LoebSpace n k → ℝ := fun x ↦ A.indicator (1 : LoebSpace n k → ℝ) x - g x
  have hφ_meas : Measurable[loebSub n k S] φ :=
    (measurable_const.indicator hA).sub
      (hg_str.measurable.mono (loebLower_le_loebSub n k S) le_rfl)
  have hφ_bdd : ∀ᵐ x ∂(loebMeasure n hn k), |φ x| ≤ 2 := by
    filter_upwards [hg_bdd] with x hx
    dsimp only [φ]
    by_cases hxA : x ∈ A <;> rw [abs_le] <;> simp [hxA] <;> constructor <;> linarith
  have hφ_int : Integrable φ (loebMeasure n hn k) := hIntA.sub hg_int
  have hφ_lower_zero : ∀ M₀ : Set (LoebSpace n k), MeasurableSet[loebLower n k S] M₀ →
      ∫ x in M₀, φ x ∂(loebMeasure n hn k) = 0 := fun M₀ hM₀ ↦ by
    dsimp only [φ]
    rw [integral_sub hIntA.integrableOn hg_int.integrableOn,
      setIntegral_condExp (loebLower_le n k S) hIntA hM₀, sub_self]
  have hkey_gen : ∀ (B : ∀ T : Finset (Fin k), ∀ m, Finset (T → Fin (n m))),
      ∫ x in (⋂ T ∈ ℐ, internalSet T (B T)), φ x ∂(loebMeasure n hn k) = 0 := fun B ↦ by
    let Mset : Set (LoebSpace n k) := ⋂ T ∈ ℐ, internalSet T (B T)
    obtain ⟨D_full, hD_eq, hD_mem⟩ := biInter_internalSet_eq_sub ℐ Finset.univ
      (fun T ↦ T) (fun _ _ ↦ Finset.subset_univ _) B
    have hM_amb : MeasurableSet Mset := by
      rw [show Mset = internalSet Finset.univ D_full from hD_eq]
      exact loebSub_le n k Finset.univ _ (measurableSet_loebSub_internalSet Finset.univ D_full)
    refine abs_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (abs_nonneg _))
    rw [zero_add]
    obtain ⟨M, c, C, happrox⟩ :=
      exists_internal_simple_approx hn S hφ_meas (by norm_num : (0 : ℝ) < 2) hφ_bdd (half_pos hε)
    let sφ : LoebSpace n k → ℝ := fun x ↦
      ∑ j : Fin M, c j * (internalSet S (C j)).indicator (1 : LoebSpace n k → ℝ) x
    have hsφ_int : Integrable sφ (loebMeasure n hn k) :=
      integrable_finsetSum Finset.univ fun j _ ↦
        ((integrable_const (1 : ℝ)).indicator
          (loebSub_le n k S _ (measurableSet_loebSub_internalSet S (C j)))).const_mul (c j)
    let f_m : ∀ m, (S → Fin (n m)) → ℝ := fun m u ↦
      ∑ j : Fin M, if u ∈ C j m then c j else 0
    have hslice_ex : ∀ m, ∃ y : ↥(Sᶜ : Finset (Fin k)) → Fin (n m),
        let D_sl : Finset (S → Fin (n m)) :=
          Finset.univ.filter fun u ↦ ∀ T ∈ ℐ,
            (fun i : T ↦ if h : i.val ∈ S then u ⟨i.val, h⟩
              else y ⟨i.val, Finset.mem_compl.mpr h⟩) ∈ B T m
        |(∑ w ∈ D_full m, f_m m (fun i : S ↦ w ⟨i.val, Finset.mem_univ _⟩)) / (n m : ℝ) ^ k| ≤
          |(∑ u ∈ D_sl, f_m m u) / (n m : ℝ) ^ #S| := fun m ↦ by
      have hD_filter : D_full m =
          Finset.univ.filter fun w : ↥(Finset.univ : Finset (Fin k)) → Fin (n m) ↦
            ∀ T ∈ ℐ, (fun i : T ↦ w ⟨i.val, Finset.mem_univ _⟩) ∈ B T m := by
        ext w; simp [hD_mem]
      rw [hD_filter]
      exact exists_slice_abs_ge (hn m) S ℐ (fun T ↦ B T m) (f_m m)
    choose y hy_le using hslice_ex
    let Bslice : ∀ T : Finset (Fin k), ∀ m, Finset ((T ∩ S : Finset (Fin k)) → Fin (n m)) :=
      fun T m ↦ Finset.univ.filter fun v ↦
        (fun i : T ↦ if h : i.val ∈ S then v ⟨i.val, Finset.mem_inter.mpr ⟨i.property, h⟩⟩
          else y m ⟨i.val, Finset.mem_compl.mpr h⟩) ∈ B T m
    obtain ⟨D_sl, hD_sl_eq, hD_sl_mem⟩ := biInter_internalSet_eq_sub ℐ S
      (fun T ↦ T ∩ S) (fun _ _ ↦ Finset.inter_subset_right) Bslice
    let Mstar : Set (LoebSpace n k) := ⋂ T ∈ ℐ, internalSet (T ∩ S) (Bslice T)
    have hMstar_lo : MeasurableSet[loebLower n k S] Mstar := by
      refine MeasurableSet.biInter (Finset.countable_toSet ℐ) fun T hT ↦ ?_
      have hss : T ∩ S ⊂ S :=
        Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right, fun heq ↦
          hℐ_not_sup T hT (heq ▸ Finset.inter_subset_left)⟩
      exact loebSub_le_loebLower hss _ (measurableSet_loebSub_internalSet (T ∩ S) (Bslice T))
    have hMstar_amb : MeasurableSet Mstar := loebLower_le n k S Mstar hMstar_lo
    have hD_sl_eq' : ∀ m, D_sl m =
        Finset.univ.filter fun u : S → Fin (n m) ↦ ∀ T ∈ ℐ,
          (fun i : T ↦ if h : i.val ∈ S then u ⟨i.val, h⟩
            else y m ⟨i.val, Finset.mem_compl.mpr h⟩) ∈ B T m := fun m ↦ by
      ext u
      simp only [hD_sl_mem, Bslice, Finset.mem_filter, Finset.mem_univ, true_and]
    have hI_M : ∫ x in Mset, sφ x ∂(loebMeasure n hn k) =
        ultraLim (fun m ↦ (∑ w ∈ D_full m, f_m m (fun i : S ↦ w ⟨i.val, Finset.mem_univ _⟩)) /
          (n m : ℝ) ^ k) := by
      have hcard : #(Finset.univ : Finset (Fin k)) = k := by simp
      have h := integral_internal_simple_eq_ultraLim hn S c C Finset.univ (Finset.subset_univ S)
        D_full
      rw [hcard] at h
      simpa only [Mset, hD_eq, sφ, f_m] using h
    have hI_Mstar : ∫ x in Mstar, sφ x ∂(loebMeasure n hn k) =
        ultraLim (fun m ↦ (∑ u ∈ D_sl m, f_m m u) / (n m : ℝ) ^ #S) := by
      have h := integral_internal_simple_eq_ultraLim hn S c C S Finset.Subset.rfl D_sl
      simpa only [Mstar, hD_sl_eq, sφ, f_m] using h
    let aseq : ℕ → ℝ := fun m ↦
      (∑ w ∈ D_full m, f_m m (fun i : S ↦ w ⟨i.val, Finset.mem_univ _⟩)) / (n m : ℝ) ^ k
    let bseq : ℕ → ℝ := fun m ↦ (∑ u ∈ D_sl m, f_m m u) / (n m : ℝ) ^ #S
    let Ksum : ℝ := ∑ j : Fin M, |c j|
    have hf_le : ∀ m u, |f_m m u| ≤ Ksum := fun m u ↦ by
      calc |f_m m u| ≤ ∑ j : Fin M, |if u ∈ C j m then c j else 0| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin M, |c j| := Finset.sum_le_sum fun j _ ↦ by
            by_cases h : u ∈ C j m <;> simp [h]
    have ha_bdd : ∀ᶠ m in (freeUltrafilter : Filter ℕ), aseq m ∈ Set.Icc (-Ksum) Ksum := by
      refine Eventually.of_forall fun m ↦ abs_le.mp ?_
      have hpos : (0 : ℝ) < (n m : ℝ) ^ k := by have := hn m; positivity
      rw [abs_div, abs_of_pos hpos]
      calc |∑ w ∈ D_full m, f_m m (fun i : S ↦ w ⟨i.val, Finset.mem_univ _⟩)| / (n m : ℝ) ^ k
          ≤ (∑ w ∈ D_full m, |f_m m (fun i : S ↦ w ⟨i.val, Finset.mem_univ _⟩)|) / (n m : ℝ) ^ k :=
            div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hpos.le
        _ ≤ (∑ _w ∈ D_full m, Ksum) / (n m : ℝ) ^ k :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum fun w _ ↦ hf_le m _) hpos.le
        _ = ((#(D_full m) : ℝ) / (n m : ℝ) ^ k) * Ksum := by simp [nsmul_eq_mul]; ring
        _ ≤ 1 * Ksum := by
            have hd := density_mem_Icc (hn m) Finset.univ (D_full m)
            simp only [Finset.card_univ, Fintype.card_fin] at hd
            exact mul_le_mul_of_nonneg_right hd.2
              (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        _ = Ksum := one_mul _
    have hb_bdd : ∀ᶠ m in (freeUltrafilter : Filter ℕ), bseq m ∈ Set.Icc (-Ksum) Ksum := by
      refine Eventually.of_forall fun m ↦ abs_le.mp ?_
      have hpos : (0 : ℝ) < (n m : ℝ) ^ #S := by have := hn m; positivity
      rw [abs_div, abs_of_pos hpos]
      calc |∑ u ∈ D_sl m, f_m m u| / (n m : ℝ) ^ #S
          ≤ (∑ u ∈ D_sl m, |f_m m u|) / (n m : ℝ) ^ #S :=
            div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hpos.le
        _ ≤ (∑ _u ∈ D_sl m, Ksum) / (n m : ℝ) ^ #S :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum fun u _ ↦ hf_le m _) hpos.le
        _ = ((#(D_sl m) : ℝ) / (n m : ℝ) ^ #S) * Ksum := by simp [nsmul_eq_mul]; ring
        _ ≤ 1 * Ksum := mul_le_mul_of_nonneg_right (density_mem_Icc (hn m) S (D_sl m)).2
            (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        _ = Ksum := one_mul _
    have hnb_bdd : ∀ᶠ m in (freeUltrafilter : Filter ℕ), (-bseq m) ∈ Set.Icc (-Ksum) Ksum := by
      filter_upwards [hb_bdd] with m hm; exact ⟨by linarith [hm.2], by linarith [hm.1]⟩
    have hlim_abs : |ultraLim aseq| ≤ |ultraLim bseq| := by
      have hneg_lim : ultraLim (fun m ↦ -bseq m) = -ultraLim bseq := by
        simpa using ultraLim_const_mul (-1 : ℝ) hb_bdd
      have hsign : (∀ᶠ m in (freeUltrafilter : Filter ℕ), 0 ≤ bseq m) ∨
          (∀ᶠ m in (freeUltrafilter : Filter ℕ), bseq m ≤ 0) :=
        Ultrafilter.eventually_or.mp (Eventually.of_forall fun m ↦ le_total 0 (bseq m))
      rcases hsign with hpos | hneg
      · have hle1 : ultraLim aseq ≤ ultraLim bseq :=
          ultraLim_le_of_eventually_le ha_bdd hb_bdd (by
            filter_upwards [hpos] with m hm
            have h1 : |aseq m| ≤ |bseq m| := by simpa only [aseq, bseq, hD_sl_eq'] using hy_le m
            rw [abs_of_nonneg hm] at h1
            exact (abs_le.mp h1).2)
        have hle2 : -ultraLim bseq ≤ ultraLim aseq := by
          rw [← hneg_lim]
          exact ultraLim_le_of_eventually_le hnb_bdd ha_bdd (by
            filter_upwards [hpos] with m hm
            have h1 : |aseq m| ≤ |bseq m| := by simpa only [aseq, bseq, hD_sl_eq'] using hy_le m
            rw [abs_of_nonneg hm] at h1
            exact (abs_le.mp h1).1)
        exact abs_le.mpr ⟨(neg_le_neg (le_abs_self _)).trans hle2, hle1.trans (le_abs_self _)⟩
      · have hle1 : ultraLim aseq ≤ -ultraLim bseq := by
          rw [← hneg_lim]
          exact ultraLim_le_of_eventually_le ha_bdd hnb_bdd (by
            filter_upwards [hneg] with m hm
            have h1 : |aseq m| ≤ |bseq m| := by simpa only [aseq, bseq, hD_sl_eq'] using hy_le m
            rw [abs_of_nonpos hm] at h1
            exact (abs_le.mp h1).2)
        have hle2 : ultraLim bseq ≤ ultraLim aseq :=
          ultraLim_le_of_eventually_le hb_bdd ha_bdd (by
            filter_upwards [hneg] with m hm
            have h1 : |aseq m| ≤ |bseq m| := by simpa only [aseq, bseq, hD_sl_eq'] using hy_le m
            rw [abs_of_nonpos hm] at h1
            exact neg_neg (bseq m) ▸ (abs_le.mp h1).1)
        exact abs_le.mpr ⟨(neg_abs_le _).trans hle2, hle1.trans (neg_le_abs _)⟩
    have hdiff_le : ∀ E : Set (LoebSpace n k), MeasurableSet E →
        |∫ x in E, (φ x - sφ x) ∂(loebMeasure n hn k)| ≤
          ∫ x, |φ x - sφ x| ∂(loebMeasure n hn k) := fun E hE ↦ by
      calc |∫ x in E, (φ x - sφ x) ∂(loebMeasure n hn k)|
          ≤ ∫ x in E, |φ x - sφ x| ∂(loebMeasure n hn k) := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (f := fun x ↦ φ x - sφ x)
                (μ := (loebMeasure n hn k).restrict E)
        _ ≤ ∫ x, |φ x - sφ x| ∂(loebMeasure n hn k) :=
            setIntegral_le_integral (hφ_int.sub hsφ_int).abs
              (Eventually.of_forall fun x ↦ abs_nonneg _)
    have hM_split : ∫ x in Mset, φ x ∂(loebMeasure n hn k) =
        (∫ x in Mset, (φ x - sφ x) ∂(loebMeasure n hn k)) +
          ∫ x in Mset, sφ x ∂(loebMeasure n hn k) := by
      rw [integral_sub hφ_int.integrableOn hsφ_int.integrableOn]; ring
    have hMstar_split : ∫ x in Mstar, sφ x ∂(loebMeasure n hn k) =
        -(∫ x in Mstar, (φ x - sφ x) ∂(loebMeasure n hn k)) := by
      have h0 := hφ_lower_zero Mstar hMstar_lo
      rw [integral_sub hφ_int.integrableOn hsφ_int.integrableOn, h0, zero_sub, neg_neg]
    calc |∫ x in Mset, φ x ∂(loebMeasure n hn k)|
        ≤ |∫ x in Mset, (φ x - sφ x) ∂(loebMeasure n hn k)| +
            |∫ x in Mset, sφ x ∂(loebMeasure n hn k)| := by
          rw [hM_split]; exact abs_add_le _ _
      _ ≤ (∫ x, |φ x - sφ x| ∂(loebMeasure n hn k)) +
            |∫ x in Mstar, sφ x ∂(loebMeasure n hn k)| :=
          add_le_add (hdiff_le Mset hM_amb) (by rw [hI_M, hI_Mstar]; exact hlim_abs)
      _ = (∫ x, |φ x - sφ x| ∂(loebMeasure n hn k)) +
            |∫ x in Mstar, (φ x - sφ x) ∂(loebMeasure n hn k)| := by
          rw [hMstar_split, abs_neg]
      _ ≤ (∫ x, |φ x - sφ x| ∂(loebMeasure n hn k)) +
            (∫ x, |φ x - sφ x| ∂(loebMeasure n hn k)) :=
          add_le_add le_rfl (hdiff_le Mstar hMstar_amb)
      _ ≤ ε := by linarith
  let piSys : Set (Set (LoebSpace n k)) :=
    {M | ∃ B : ∀ T : Finset (Fin k), ∀ m, Finset (T → Fin (n m)),
      M = ⋂ T ∈ ℐ, internalSet T (B T)}
  have hpi : IsPiSystem piSys := by
    rintro _ ⟨B₁, rfl⟩ _ ⟨B₂, rfl⟩ _
    refine ⟨fun T m ↦ B₁ T m ∩ B₂ T m, ?_⟩
    simp_rw [← internalSet_inter]
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iInter]
    exact ⟨fun ⟨h1, h2⟩ T hT ↦ ⟨h1 T hT, h2 T hT⟩,
      fun h ↦ ⟨fun T hT ↦ (h T hT).1, fun T hT ↦ (h T hT).2⟩⟩
  have hgen : (⨆ T ∈ 𝒢, loebSub n k T) ⊔ loebLower n k S = MeasurableSpace.generateFrom piSys := by
    rw [hsup_eq]
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun T₀ hT₀ ↦ ?_
      rw [loebSub_eq]
      refine MeasurableSpace.generateFrom_le ?_
      intro E hE
      rcases mem_internalAlgebra_iff.mp hE with ⟨C, rfl⟩
      refine MeasurableSpace.measurableSet_generateFrom ?_
      refine ⟨fun T ↦ if h : T = T₀ then h ▸ C else fun _ ↦ Finset.univ, ?_⟩
      ext x
      simp only [Set.mem_iInter]
      constructor
      · intro hx T _
        by_cases hT : T = T₀
        · subst hT; simpa using hx
        · simp [hT]
      · intro hx
        have h := hx T₀ hT₀
        simpa using h
    · refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨B, rfl⟩
      refine MeasurableSet.biInter (Finset.countable_toSet ℐ) fun T hT ↦ ?_
      have hle : loebSub n k T ≤ ⨆ T ∈ ℐ, loebSub n k T := le_iSup₂_of_le T hT le_rfl
      exact hle _ (measurableSet_loebSub_internalSet T (B T))
  have hall_zero : ∀ M : Set (LoebSpace n k),
      MeasurableSet[(⨆ T ∈ 𝒢, loebSub n k T) ⊔ loebLower n k S] M →
      ∫ x in M, φ x ∂(loebMeasure n hn k) = 0 := by
    intro M hM
    induction M, hM using MeasurableSpace.induction_on_inter hgen hpi with
    | empty => simp
    | basic s hs =>
      rcases hs with ⟨B, rfl⟩
      exact hkey_gen B
    | compl t ht ih =>
      have ht_amb : MeasurableSet t := hsup_le t ht
      have hadd := integral_add_compl ht_amb hφ_int
      have htot : ∫ x, φ x ∂(loebMeasure n hn k) = 0 := by
        simpa using hφ_lower_zero Set.univ MeasurableSet.univ
      linarith
    | iUnion f hdisj hf ih =>
      have hf_amb : ∀ i, MeasurableSet (f i) := fun i ↦ hsup_le _ (hf i)
      rw [integral_iUnion hf_amb hdisj hφ_int.integrableOn]
      simp [ih]
  refine (ae_eq_condExp_of_forall_setIntegral_eq hsup_le hIntA
    (fun _ _ _ ↦ hg_int.integrableOn) ?_ hg_str_sup.aestronglyMeasurable).symm
  intro M hM _
  have h0 := hall_zero M hM
  dsimp only [φ] at h0
  rw [integral_sub hIntA.integrableOn hg_int.integrableOn] at h0
  linarith

end UniformHypergraphon
