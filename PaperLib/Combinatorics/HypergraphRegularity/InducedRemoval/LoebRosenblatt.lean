module

public import PaperLib.Combinatorics.HypergraphRegularity.InducedRemoval.LoebNoise
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Symmetric Conditional Rosenblatt Transform on Loeb Spaces

This module proves the symmetric conditional Rosenblatt / probability-integral transform on
`UltraTuple N U j` (`j ≥ 1`): given an everywhere permutation-invariant `[0, 1]`-valued
Loeb-measurable function `Y`, there exist an everywhere permutation-invariant `[0, 1]`-valued
Loeb-measurable random variable `ξ` that is uniform and independent of `lowerSigma hN U j`, and
an everywhere permutation-invariant `lowerSigma hN U j`-measurable conditional CDF family
`Gplus : ℚ → UltraTuple N U j → ℝ`, such that `{x | Y x ≤ q}` agrees almost everywhere
with `{x | ξ x ≤ Gplus q x}` for every `q : ℚ`.

## Main Results

* `measurable_reindex_lowerSigma`: coordinate permutations preserve `lowerSigma hN U j`.
* `exists_uniform_factor`: symmetric conditional Rosenblatt transform relative to
  `lowerSigma hN U j`.
-/

open Filter MeasureTheory Topology Finset

namespace TauCeti.UniformHypergraph.InducedRemoval

open TauCeti.UniformHypergraph

public section LoebRosenblatt

variable {N : ℕ → ℕ} {U : Ultrafilter ℕ}

/-- Coordinate permutation `UltraTuple.reindex π` is `lowerSigma`-to-`lowerSigma` measurable. -/
lemma measurable_reindex_lowerSigma (hN : ∀ n, 0 < N n) (hU : (U : Filter ℕ) ≤ atTop)
    {j : ℕ} (π : Equiv.Perm (Fin j)) :
    @Measurable (UltraTuple N U j) (UltraTuple N U j)
      (lowerSigma hN U j) (lowerSigma hN U j) (UltraTuple.reindex π) := by
  classical
  rw [measurable_iff_comap_le]
  refine le_trans MeasurableSpace.comap_iSup.le (iSup_le fun S ↦ ?_)
  refine le_trans MeasurableSpace.comap_iSup.le (iSup_le fun hS ↦ ?_)
  have hface : MeasurableSpace.comap (UltraTuple.reindex π) (faceSigma hN U j S) =
      MeasurableSpace.comap
        (UltraTuple.reindex (N := N) (U := U) (S.orderEmbOfFin rfl) ∘ UltraTuple.reindex π)
        (loebMeasurableSpace hN U #S) :=
    MeasurableSpace.comap_comp
  rw [hface]
  let φ : Fin #S → Fin j := π ∘ S.orderEmbOfFin rfl
  have hφ : Function.Injective φ := π.injective.comp (S.orderEmbOfFin rfl).injective
  have hcomp : UltraTuple.reindex (N := N) (U := U) (S.orderEmbOfFin rfl) ∘
      UltraTuple.reindex π = UltraTuple.reindex φ := by
    funext x; ext a; rfl
  rw [hcomp]
  have hcard : #(S.image π) < j := by
    rw [Finset.card_image_of_injective S π.injective]; exact hS
  refine (comap_reindex_le_faceSigma hN hU hφ fun a ↦ ?_).trans
    (faceSigma_le_lowerSigma hN hcard)
  exact Finset.mem_image_of_mem π (S.orderEmbOfFin_mem rfl a)

private lemma bddAbove_of_le_one {ι : Type*} {f : ι → ℝ} (hf : ∀ i, f i ≤ 1) :
    BddAbove (Set.range f) :=
  ⟨1, by rintro _ ⟨i, rfl⟩; exact hf i⟩

private lemma bddBelow_of_nonneg {ι : Type*} {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) :
    BddBelow (Set.range f) :=
  ⟨0, by rintro _ ⟨i, rfl⟩; exact hf i⟩

private lemma setIntegral_reindex_perm (hN : ∀ n, 0 < N n) (hU : (U : Filter ℕ) ≤ atTop)
    {j : ℕ} (π : Equiv.Perm (Fin j)) {A : Set (UltraTuple N U j)}
    (hA : MeasurableSet[loebMeasurableSpace hN U j] A) (f : UltraTuple N U j → ℝ) :
    let _ : MeasurableSpace (UltraTuple N U j) := loebMeasurableSpace hN U j
    ∫ x in A, f (x.reindex π) ∂(loebMeasure hN hU j) =
      ∫ y in UltraTuple.reindex π.symm ⁻¹' A, f y ∂(loebMeasure hN hU j) := by
  let _ : MeasurableSpace (UltraTuple N U j) := loebMeasurableSpace hN U j
  have hpre : MeasurableSet (UltraTuple.reindex (N := N) (U := U) π.symm ⁻¹' A) :=
    (measurePreserving_reindex hN hU π.symm.injective).measurable hA
  rw [← integral_indicator hA, ← integral_indicator hpre,
    ← integral_reindex_equiv hN hU π.symm]
  congr 1
  funext y
  have hmem : y.reindex π.symm ∈ A ↔ y ∈ UltraTuple.reindex π.symm ⁻¹' A := Iff.rfl
  by_cases hy : y ∈ UltraTuple.reindex π.symm ⁻¹' A
  · rw [Set.indicator_of_mem (hmem.mpr hy), Set.indicator_of_mem hy]
    congr 1; ext a; simp
  · rw [Set.indicator_of_notMem (mt hmem.mp hy), Set.indicator_of_notMem hy]

/-- **Symmetric Conditional Rosenblatt Transform**: given `1 ≤ j`, fast growth
`∀ n, 8 ^ n ≤ N n`, and an everywhere permutation-invariant `[0, 1]`-valued Loeb-measurable
function `Y : UltraTuple N U j → ℝ`, there exist an everywhere permutation-invariant
`[0, 1]`-valued Loeb-measurable random variable `ξ` (uniform and independent of
`lowerSigma hN U j`) and an everywhere permutation-invariant `[0, 1]`-valued
`lowerSigma hN U j`-measurable conditional CDF `Gplus : ℚ → UltraTuple N U j → ℝ` such that
`{x | Y x ≤ q}` agrees almost everywhere with `{x | ξ x ≤ Gplus q x}` for every `q : ℚ`. -/
theorem exists_uniform_factor (hN : ∀ n, 0 < N n) (hN_fast : ∀ n, 8 ^ n ≤ N n)
    (hU : (U : Filter ℕ) ≤ atTop) {j : ℕ} (hj : 1 ≤ j)
    {Y : UltraTuple N U j → ℝ}
    (hY_meas : Measurable[loebMeasurableSpace hN U j] Y)
    (hY_bounds : ∀ x, 0 ≤ Y x ∧ Y x ≤ 1)
    (hY_sym : ∀ (π : Equiv.Perm (Fin j)) (x : UltraTuple N U j), Y (x.reindex π) = Y x) :
    ∃ (ξ : UltraTuple N U j → ℝ) (Gplus : ℚ → UltraTuple N U j → ℝ),
      Measurable[loebMeasurableSpace hN U j] ξ ∧
      (∀ x, 0 ≤ ξ x ∧ ξ x ≤ 1) ∧
      (∀ (π : Equiv.Perm (Fin j)) (x : UltraTuple N U j), ξ (x.reindex π) = ξ x) ∧
      (∀ q : ℚ, Measurable[lowerSigma hN U j] (Gplus q)) ∧
      (∀ q x, 0 ≤ Gplus q x ∧ Gplus q x ≤ 1) ∧
      (∀ q (π : Equiv.Perm (Fin j)) x, Gplus q (x.reindex π) = Gplus q x) ∧
      (∀ B, MeasurableSet[lowerSigma hN U j] B → ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
        loebMeasure hN hU j (B ∩ {x | ξ x ≤ u}) = ENNReal.ofReal u * loebMeasure hN hU j B ∧
        loebMeasure hN hU j (B ∩ {x | ξ x < u}) = ENNReal.ofReal u * loebMeasure hN hU j B) ∧
      (∀ q : ℚ,
        loebMeasure hN hU j (symmDiff {x | Y x ≤ (q : ℝ)} {x | ξ x ≤ Gplus q x}) = 0) := by
  classical
  let m : MeasurableSpace (UltraTuple N U j) := lowerSigma hN U j
  let _ : MeasurableSpace (UltraTuple N U j) := loebMeasurableSpace hN U j
  let μ := loebMeasure hN hU j
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_loebMeasure hN hU
  have hm : m ≤ loebMeasurableSpace hN U j := lowerSigma_le_loeb hN hU j
  -- Step 1: Symmetric clamped conditional expectations of indicators 1_{Y ≤ q}.
  let indY : ℚ → UltraTuple N U j → ℝ := fun q ↦
    ({x | Y x ≤ (q : ℝ)}).indicator (fun _ ↦ (1 : ℝ))
  have hindY_meas : ∀ q : ℚ, Measurable (indY q) := fun q ↦
    measurable_const.indicator (measurableSet_le hY_meas measurable_const)
  have hindY_bounds : ∀ q x, 0 ≤ indY q x ∧ indY q x ≤ 1 := fun q x ↦ by
    dsimp only [indY]
    by_cases h : Y x ≤ (q : ℝ)
    · rw [Set.indicator_of_mem h]; exact ⟨zero_le_one, le_rfl⟩
    · rw [Set.indicator_of_notMem h]; exact ⟨le_rfl, zero_le_one⟩
  have hindY_int : ∀ q : ℚ, Integrable (indY q) μ := fun q ↦
    Integrable.of_bound (hindY_meas q).aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (hindY_bounds q x).1]; exact (hindY_bounds q x).2)
  have hindY_sym : ∀ q (π : Equiv.Perm (Fin j)) x, indY q (x.reindex π) = indY q x :=
    fun q π x ↦ by
      dsimp only [indY]
      by_cases h : Y x ≤ (q : ℝ)
      · rw [Set.indicator_of_mem
            (show x.reindex π ∈ _ by change Y (x.reindex π) ≤ _; rwa [hY_sym]),
          Set.indicator_of_mem h]
      · rw [Set.indicator_of_notMem
            (show x.reindex π ∉ _ by change ¬ Y (x.reindex π) ≤ _; rwa [hY_sym]),
          Set.indicator_of_notMem h]
  let F₀ : ℚ → UltraTuple N U j → ℝ := fun q x ↦ max 0 (min 1 ((μ[indY q | m]) x))
  have hF₀_meas : ∀ q : ℚ, Measurable[m] (F₀ q) := fun q ↦
    measurable_const.max (measurable_const.min stronglyMeasurable_condExp.measurable)
  have hF₀_bounds : ∀ q x, 0 ≤ F₀ q x ∧ F₀ q x ≤ 1 := fun q x ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hF₀_ae : ∀ q : ℚ, F₀ q =ᵐ[μ] μ[indY q | m] := by
    intro q
    have hge : (fun _ ↦ (0 : ℝ)) ≤ᵐ[μ] μ[indY q | m] := by
      have h1 := condExp_mono (m := m) (integrable_const (0 : ℝ)) (hindY_int q)
        (Eventually.of_forall fun x ↦ (hindY_bounds q x).1)
      rwa [condExp_const hm (0 : ℝ)] at h1
    have hle : μ[indY q | m] ≤ᵐ[μ] (fun _ ↦ (1 : ℝ)) := by
      have h1 := condExp_mono (m := m) (hindY_int q) (integrable_const (1 : ℝ))
        (Eventually.of_forall fun x ↦ (hindY_bounds q x).2)
      rwa [condExp_const hm (1 : ℝ)] at h1
    refine (hge.and hle).mono fun x ⟨h1, h2⟩ ↦ ?_
    dsimp only [F₀]; rw [min_eq_right h2, max_eq_right h1]
  have hF₀_perm_ae : ∀ q (π : Equiv.Perm (Fin j)),
      (fun x ↦ F₀ q (x.reindex π)) =ᵐ[μ] μ[indY q | m] := by
    intro q π
    have hperm_m : @Measurable (UltraTuple N U j) (UltraTuple N U j) m m (UltraTuple.reindex π) :=
      measurable_reindex_lowerSigma hN hU π
    have hcomp_m : Measurable[m] (fun x ↦ F₀ q (x.reindex π)) := (hF₀_meas q).comp hperm_m
    refine ae_eq_condExp_of_forall_setIntegral_eq hm (hindY_int q) ?_ ?_
      hcomp_m.stronglyMeasurable.aestronglyMeasurable
    · intro A _ _
      exact (Integrable.of_bound (hcomp_m.mono hm le_rfl).aestronglyMeasurable 1
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (hF₀_bounds q _).1]; exact (hF₀_bounds q _).2)).integrableOn
    · intro A hA _
      have hpre_m : MeasurableSet[m] (UltraTuple.reindex π.symm ⁻¹' A) :=
        measurable_reindex_lowerSigma hN hU π.symm hA
      calc ∫ x in A, F₀ q (x.reindex π) ∂μ
          = ∫ y in UltraTuple.reindex π.symm ⁻¹' A, F₀ q y ∂μ :=
            setIntegral_reindex_perm hN hU π (hm _ hA) (F₀ q)
        _ = ∫ y in UltraTuple.reindex π.symm ⁻¹' A, (μ[indY q | m]) y ∂μ :=
            setIntegral_congr_ae (hm _ hpre_m) ((hF₀_ae q).mono fun _ hy _ ↦ hy)
        _ = ∫ y in UltraTuple.reindex π.symm ⁻¹' A, indY q y ∂μ :=
            setIntegral_condExp hm (hindY_int q) hpre_m
        _ = ∫ x in A, indY q (x.reindex π) ∂μ :=
            (setIntegral_reindex_perm hN hU π (hm _ hA) (indY q)).symm
        _ = ∫ x in A, indY q x ∂μ := by
            congr 1; funext x; exact hindY_sym q π x
  let cardP : ℝ := (Fintype.card (Equiv.Perm (Fin j)) : ℝ)
  have hcardP_pos : 0 < cardP := by
    dsimp only [cardP]; exact_mod_cast Fintype.card_pos (α := Equiv.Perm (Fin j))
  let F_sym : ℚ → UltraTuple N U j → ℝ := fun q x ↦
    cardP⁻¹ * ∑ π : Equiv.Perm (Fin j), F₀ q (x.reindex π)
  let F_clamped : ℚ → UltraTuple N U j → ℝ := fun q x ↦
    if q < 0 then 0 else if 1 ≤ q then 1 else F_sym q x
  have hFc_meas : ∀ q : ℚ, Measurable[m] (F_clamped q) := by
    intro q
    dsimp only [F_clamped]
    split_ifs
    · exact measurable_const
    · exact measurable_const
    · refine measurable_const.mul (Finset.measurable_sum Finset.univ fun π _ ↦ ?_)
      exact (hF₀_meas q).comp (measurable_reindex_lowerSigma hN hU π)
  have hFc_bounds : ∀ q x, 0 ≤ F_clamped q x ∧ F_clamped q x ≤ 1 := by
    intro q x
    dsimp only [F_clamped]
    split_ifs
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
    · dsimp only [F_sym]
      have h0 : 0 ≤ ∑ π : Equiv.Perm (Fin j), F₀ q (x.reindex π) :=
        Finset.sum_nonneg fun π _ ↦ (hF₀_bounds q _).1
      have h1 : ∑ π : Equiv.Perm (Fin j), F₀ q (x.reindex π) ≤ cardP := by
        calc ∑ π : Equiv.Perm (Fin j), F₀ q (x.reindex π)
            ≤ ∑ _π : Equiv.Perm (Fin j), (1 : ℝ) :=
              Finset.sum_le_sum fun π _ ↦ (hF₀_bounds q _).2
          _ = cardP := by simp [cardP]
      refine ⟨mul_nonneg (inv_nonneg.mpr hcardP_pos.le) h0, ?_⟩
      calc cardP⁻¹ * ∑ π : Equiv.Perm (Fin j), F₀ q (x.reindex π)
          ≤ cardP⁻¹ * cardP := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hcardP_pos.le)
        _ = 1 := inv_mul_cancel₀ hcardP_pos.ne'
  have hFc_sym : ∀ q (π : Equiv.Perm (Fin j)) x, F_clamped q (x.reindex π) = F_clamped q x := by
    intro q π x
    dsimp only [F_clamped]
    split_ifs
    · rfl
    · rfl
    · dsimp only [F_sym]
      congr 1
      refine Fintype.sum_equiv (Equiv.mulLeft π) _ _ fun τ ↦ rfl
  have hFc_ae : ∀ q : ℚ, F_clamped q =ᵐ[μ] μ[indY q | m] := by
    intro q
    dsimp only [F_clamped]
    split_ifs with hq0 hq1
    · have hind0 : indY q = fun _ ↦ (0 : ℝ) := by
        funext x; dsimp only [indY]
        refine Set.indicator_of_notMem ?_ _
        change ¬ Y x ≤ (q : ℝ)
        have hqr : (q : ℝ) < 0 := by exact_mod_cast hq0
        linarith [(hY_bounds x).1]
      rw [hind0, condExp_const hm (0 : ℝ)]
    · have hind1 : indY q = fun _ ↦ (1 : ℝ) := by
        funext x; dsimp only [indY]
        refine Set.indicator_of_mem ?_ _
        change Y x ≤ (q : ℝ)
        have hqr : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
        linarith [(hY_bounds x).2]
      rw [hind1, condExp_const hm (1 : ℝ)]
    · have hall : ∀ᵐ x ∂μ, ∀ π : Equiv.Perm (Fin j),
          F₀ q (x.reindex π) = (μ[indY q | m]) x :=
        ae_all_iff.mpr fun π ↦ hF₀_perm_ae q π
      refine hall.mono fun x hx ↦ ?_
      dsimp only [F_sym]
      simp_rw [hx]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hcardP_pos.ne']
  -- Step 2: Everywhere monotone right-continuous conditional CDF Gplus.
  let G_mon : ℚ → UltraTuple N U j → ℝ := fun q x ↦
    ⨆ r : ℚ, if r ≤ q then F_clamped r x else 0
  have hGm_meas : ∀ q : ℚ, Measurable[m] (G_mon q) := fun q ↦
    Measurable.iSup fun r ↦ by
      by_cases hrq : r ≤ q
      · simpa only [hrq, ↓reduceIte] using hFc_meas r
      · simpa only [hrq, ↓reduceIte] using measurable_const
  have hGm_bounds : ∀ q x, 0 ≤ G_mon q x ∧ G_mon q x ≤ 1 := by
    intro q x
    have hbdd : BddAbove (Set.range fun r : ℚ ↦ if r ≤ q then F_clamped r x else 0) :=
      bddAbove_of_le_one fun r ↦ by split_ifs; exacts [(hFc_bounds r x).2, zero_le_one]
    refine ⟨?_, ciSup_le fun r ↦ by split_ifs; exacts [(hFc_bounds r x).2, zero_le_one]⟩
    calc (0 : ℝ) ≤ F_clamped q x := (hFc_bounds q x).1
      _ = if q ≤ q then F_clamped q x else 0 := by simp
      _ ≤ G_mon q x := le_ciSup hbdd q
  have hGm_mono : ∀ {q₁ q₂ : ℚ}, q₁ ≤ q₂ → ∀ x,
      G_mon q₁ x ≤ G_mon q₂ x := by
    intro q₁ q₂ h12 x
    have hbdd : BddAbove (Set.range fun r : ℚ ↦ if r ≤ q₂ then F_clamped r x else 0) :=
      bddAbove_of_le_one fun r ↦ by split_ifs; exacts [(hFc_bounds r x).2, zero_le_one]
    refine ciSup_le fun r ↦ ?_
    by_cases hr1 : r ≤ q₁
    · have hr2 : r ≤ q₂ := hr1.trans h12
      simpa only [hr1, hr2, ↓reduceIte] using le_ciSup hbdd r
    · simp only [hr1, ↓reduceIte]; exact (hGm_bounds q₂ x).1
  have hGm_neg : ∀ {q : ℚ}, q < 0 → ∀ x, G_mon q x = 0 := by
    intro q hq x
    refine le_antisymm (ciSup_le fun r ↦ ?_) (hGm_bounds q x).1
    split_ifs with hrq
    · have hr0 : r < 0 := lt_of_le_of_lt hrq hq
      simp [F_clamped, hr0]
    · exact le_rfl
  have hGm_ge1 : ∀ {q : ℚ}, 1 ≤ q → ∀ x, G_mon q x = 1 := by
    intro q hq x
    refine le_antisymm (hGm_bounds q x).2 ?_
    have hbdd : BddAbove (Set.range fun r : ℚ ↦ if r ≤ q then F_clamped r x else 0) :=
      bddAbove_of_le_one fun r ↦ by split_ifs; exacts [(hFc_bounds r x).2, zero_le_one]
    have h1 := le_ciSup hbdd (1 : ℚ)
    have h10 : ¬ ((1 : ℚ) < 0) := by norm_num
    simpa only [hq, ↓reduceIte, F_clamped, h10, le_refl] using h1
  have hGm_sym : ∀ q (π : Equiv.Perm (Fin j)) x, G_mon q (x.reindex π) = G_mon q x := by
    intro q π x; dsimp only [G_mon]; congr 1; funext r; split_ifs <;> simp [hFc_sym]
  have hGm_ae : ∀ q : ℚ, G_mon q =ᵐ[μ] μ[indY q | m] := by
    have hmono_ae : ∀ r q : ℚ, r ≤ q → F_clamped r ≤ᵐ[μ] F_clamped q := by
      intro r q hrq
      have hce_le : μ[indY r | m] ≤ᵐ[μ] μ[indY q | m] :=
        condExp_mono (hindY_int r) (hindY_int q) (Eventually.of_forall fun x ↦ by
          dsimp only [indY]
          by_cases h1 : Y x ≤ (r : ℝ)
          · have h2 : Y x ≤ (q : ℝ) := h1.trans (by exact_mod_cast hrq)
            rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
          · rw [Set.indicator_of_notMem h1]
            exact (hindY_bounds q x).1)
      filter_upwards [hFc_ae r, hFc_ae q, hce_le] with x h1 h2 h3
      linarith
    intro q
    have hall : ∀ᵐ x ∂μ, ∀ r : ℚ, r ≤ q → F_clamped r x ≤ F_clamped q x :=
      ae_all_iff.mpr fun r ↦ by
        by_cases hrq : r ≤ q
        · exact (hmono_ae r q hrq).mono fun x hx _ ↦ hx
        · exact Eventually.of_forall fun _ h ↦ (hrq h).elim
    filter_upwards [hall, hFc_ae q] with x hx hxq
    have hbdd : BddAbove (Set.range fun r : ℚ ↦ if r ≤ q then F_clamped r x else 0) :=
      bddAbove_of_le_one fun r ↦ by split_ifs; exacts [(hFc_bounds r x).2, zero_le_one]
    have hEq : G_mon q x = F_clamped q x := by
      refine le_antisymm (ciSup_le fun r ↦ ?_) ?_
      · split_ifs with hrq
        · exact hx r hrq
        · exact (hFc_bounds q x).1
      · simpa using le_ciSup hbdd q
    exact hEq.trans hxq
  let Gplus : ℚ → UltraTuple N U j → ℝ := fun q x ↦
    ⨅ r : ℚ, if q < r then G_mon r x else 1
  have hGp_meas : ∀ q : ℚ, Measurable[m] (Gplus q) := fun q ↦
    Measurable.iInf fun r ↦ by
      by_cases hqr : q < r
      · simpa only [hqr, ↓reduceIte] using hGm_meas r
      · simpa only [hqr, ↓reduceIte] using measurable_const
  have hGp_bounds : ∀ q x, 0 ≤ Gplus q x ∧ Gplus q x ≤ 1 := by
    intro q x
    have hbdd : BddBelow (Set.range fun r : ℚ ↦ if q < r then G_mon r x else 1) :=
      bddBelow_of_nonneg fun r ↦ by split_ifs; exacts [(hGm_bounds r x).1, zero_le_one]
    refine ⟨le_ciInf fun r ↦ by split_ifs; exacts [(hGm_bounds r x).1, zero_le_one], ?_⟩
    calc Gplus q x ≤ if q < q then G_mon q x else 1 := ciInf_le hbdd q
      _ = 1 := by simp
  have hGp_mono : ∀ {q₁ q₂ : ℚ}, q₁ ≤ q₂ → ∀ x,
      Gplus q₁ x ≤ Gplus q₂ x := by
    intro q₁ q₂ h12 x
    have hbdd : BddBelow (Set.range fun r : ℚ ↦ if q₁ < r then G_mon r x else 1) :=
      bddBelow_of_nonneg fun r ↦ by split_ifs; exacts [(hGm_bounds r x).1, zero_le_one]
    refine le_ciInf fun r ↦ ?_
    by_cases h2r : q₂ < r
    · have h1r : q₁ < r := lt_of_le_of_lt h12 h2r
      simpa only [h1r, h2r, ↓reduceIte] using ciInf_le hbdd r
    · simp only [h2r, ↓reduceIte]; exact (hGp_bounds q₁ x).2
  have hGp_neg : ∀ {q : ℚ}, q < 0 → ∀ x, Gplus q x = 0 := by
    intro q hq x
    refine le_antisymm ?_ (hGp_bounds q x).1
    have hbdd : BddBelow (Set.range fun r : ℚ ↦ if q < r then G_mon r x else 1) :=
      bddBelow_of_nonneg fun r ↦ by split_ifs; exacts [(hGm_bounds r x).1, zero_le_one]
    have h1 := ciInf_le hbdd (q / 2)
    have hlt1 : q < q / 2 := by linarith
    have hlt2 : q / 2 < 0 := by linarith
    simpa only [hlt1, ↓reduceIte, hGm_neg hlt2 x] using h1
  have hGp_ge1 : ∀ {q : ℚ}, 1 ≤ q → ∀ x, Gplus q x = 1 := by
    intro q hq x
    refine le_antisymm (hGp_bounds q x).2 (le_ciInf fun r ↦ ?_)
    split_ifs with hqr
    · rw [hGm_ge1 (hq.trans hqr.le) x]
    · exact le_rfl
  have hGp_sym : ∀ q (π : Equiv.Perm (Fin j)) x, Gplus q (x.reindex π) = Gplus q x := by
    intro q π x; dsimp only [Gplus]; congr 1; funext r; split_ifs <;> simp [hGm_sym]
  have hGm_le_Gp : ∀ q x, G_mon q x ≤ Gplus q x := by
    intro q x
    refine le_ciInf fun r ↦ ?_
    split_ifs with hqr
    · exact hGm_mono hqr.le x
    · exact (hGm_bounds q x).2
  have hGp_le_Gm : ∀ {q r : ℚ}, q < r → ∀ x, Gplus q x ≤ G_mon r x := by
    intro q r hqr x
    have hbdd : BddBelow (Set.range fun s : ℚ ↦ if q < s then G_mon s x else 1) :=
      bddBelow_of_nonneg fun s ↦ by split_ifs; exacts [(hGm_bounds s x).1, zero_le_one]
    simpa only [hqr, ↓reduceIte] using ciInf_le hbdd r
  have hGp_rcont : ∀ q x, Gplus q x = ⨅ r : ℚ, if q < r then Gplus r x else 1 := by
    intro q x
    have hbdd : BddBelow (Set.range fun r : ℚ ↦ if q < r then Gplus r x else 1) :=
      bddBelow_of_nonneg fun r ↦ by split_ifs; exacts [(hGp_bounds r x).1, zero_le_one]
    refine le_antisymm (le_ciInf fun r ↦ ?_) (le_ciInf fun s ↦ ?_)
    · split_ifs with hqr
      · exact hGp_mono hqr.le x
      · exact (hGp_bounds q x).2
    · split_ifs with hqs
      · calc (⨅ r : ℚ, if q < r then Gplus r x else 1)
            ≤ if q < (q + s) / 2 then Gplus ((q + s) / 2) x else 1 := ciInf_le hbdd ((q + s) / 2)
          _ = Gplus ((q + s) / 2) x := by
              have hmid : q < (q + s) / 2 := by linarith
              simp only [hmid, ↓reduceIte]
          _ ≤ G_mon s x := hGp_le_Gm (by linarith) x
      · exact le_trans (ciInf_le hbdd q) (by simp)
  have hGp_int : ∀ q : ℚ, Integrable (Gplus q) μ := fun q ↦
    Integrable.of_bound ((hGp_meas q).mono hm le_rfl).aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (hGp_bounds q x).1]; exact (hGp_bounds q x).2)
  have hGm_int : ∀ q : ℚ, Integrable (G_mon q) μ := fun q ↦
    Integrable.of_bound ((hGm_meas q).mono hm le_rfl).aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (hGm_bounds q x).1]; exact (hGm_bounds q x).2)
  have hGp_ae : ∀ q : ℚ, Gplus q =ᵐ[μ] μ[indY q | m] := by
    intro q
    suffices hEq : Gplus q =ᵐ[μ] G_mon q from hEq.trans (hGm_ae q)
    have hnonneg : 0 ≤ fun x ↦ Gplus q x - G_mon q x := fun x ↦ sub_nonneg.mpr (hGm_le_Gp q x)
    have hint_le : ∫ x, Gplus q x ∂μ ≤ ∫ x, G_mon q x ∂μ := by
      let rseq : ℕ → ℚ := fun n ↦ q + 1 / ((n : ℚ) + 1)
      let Sseq : ℕ → Set (UltraTuple N U j) := fun n ↦ {x | Y x ≤ (rseq n : ℝ)}
      have hS_meas : ∀ n, MeasurableSet (Sseq n) := fun n ↦
        measurableSet_le hY_meas measurable_const
      have hS_anti : Antitone Sseq := by
        intro a b hab x hx
        change Y x ≤ (rseq b : ℝ) at hx
        change Y x ≤ (rseq a : ℝ)
        have hr_le : (rseq b : ℝ) ≤ (rseq a : ℝ) := by
          have hqle : rseq b ≤ rseq a := by
            dsimp only [rseq]
            have h1 : (0 : ℚ) < (a : ℚ) + 1 := by positivity
            have h2 : ((a : ℚ) + 1) ≤ (b : ℚ) + 1 := by
              exact_mod_cast Nat.add_le_add_right hab 1
            have h3 : (1 : ℚ) / ((b : ℚ) + 1) ≤ 1 / ((a : ℚ) + 1) :=
              one_div_le_one_div_of_le h1 h2
            linarith
          exact_mod_cast hqle
        exact hx.trans hr_le
      have hS_inter : ⋂ n, Sseq n = {x | Y x ≤ (q : ℝ)} := by
        ext x
        simp only [Set.mem_iInter, Set.mem_ofPred_eq, Sseq]
        constructor
        · intro hx
          refine le_of_forall_pos_le_add fun ε hε ↦ ?_
          obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
          have hxn := hx n
          have hcast : (rseq n : ℝ) = (q : ℝ) + 1 / ((n : ℝ) + 1) := by
            dsimp only [rseq]; push_cast; rfl
          rw [hcast] at hxn
          have hinv : 1 / ((n : ℝ) + 1) < ε := by
            rw [div_lt_iff₀ (by positivity)]
            have h1 : 1 < ε * (n : ℝ) := by
              have := (div_lt_iff₀ hε).mp hn; linarith
            linarith
          linarith
        · intro hx n
          have hcast : (rseq n : ℝ) = (q : ℝ) + 1 / ((n : ℝ) + 1) := by
            dsimp only [rseq]; push_cast; rfl
          rw [hcast]
          have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          linarith
      have htend_μ : Tendsto (fun n ↦ (μ (Sseq n)).toReal) atTop
          (𝓝 (μ {x | Y x ≤ (q : ℝ)}).toReal) := by
        rw [← hS_inter]
        exact (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
          (tendsto_measure_iInter_atTop (fun n ↦ (hS_meas n).nullMeasurableSet)
            hS_anti ⟨0, measure_ne_top μ _⟩)
      have hG_int_eq : ∀ r : ℚ,
          ∫ x, G_mon r x ∂μ = (μ {x | Y x ≤ (r : ℝ)}).toReal := by
        intro r
        calc ∫ x, G_mon r x ∂μ
            = ∫ x, (μ[indY r | m]) x ∂μ := integral_congr_ae (hGm_ae r)
          _ = ∫ x, indY r x ∂μ := integral_condExp hm
          _ = (μ {x | Y x ≤ (r : ℝ)}).toReal := by
              dsimp only [indY]
              rw [integral_indicator_const _ (measurableSet_le hY_meas measurable_const),
                smul_eq_mul, mul_one, Measure.real]
      rw [hG_int_eq q]
      refine ge_of_tendsto htend_μ (Eventually.of_forall fun n ↦ ?_)
      rw [← hG_int_eq (rseq n)]
      have hlt : q < rseq n := by
        dsimp only [rseq]
        have : (0 : ℚ) < 1 / ((n : ℚ) + 1) := by positivity
        linarith
      exact integral_mono (hGp_int q) (hGm_int (rseq n)) (fun x ↦ hGp_le_Gm hlt x)
    have hzero : ∫ x, (Gplus q x - G_mon q x) ∂μ = 0 := by
      rw [integral_sub (hGp_int q) (hGm_int q)]
      have hge : ∫ x, G_mon q x ∂μ ≤ ∫ x, Gplus q x ∂μ :=
        integral_mono (hGm_int q) (hGp_int q) (fun x ↦ hGm_le_Gp q x)
      linarith
    have hae0 := (integral_eq_zero_iff_of_nonneg hnonneg ((hGp_int q).sub (hGm_int q))).mp hzero
    exact hae0.mono fun x hx ↦ sub_eq_zero.mp hx
  -- Step 3: Real-argument right/left conditional CDFs F_right and F_left.
  let F_right : UltraTuple N U j → ℝ → ℝ := fun x t ↦
    ⨅ r : ℚ, if t ≤ (r : ℝ) then Gplus r x else 1
  let F_left : UltraTuple N U j → ℝ → ℝ := fun x t ↦
    ⨆ r : ℚ, if (r : ℝ) < t then Gplus r x else 0
  have hFr_bounds : ∀ x t, 0 ≤ F_right x t ∧ F_right x t ≤ 1 := by
    intro x t
    have hbdd : BddBelow (Set.range fun r : ℚ ↦ if t ≤ (r : ℝ) then Gplus r x else 1) :=
      bddBelow_of_nonneg fun r ↦ by split_ifs; exacts [(hGp_bounds r x).1, zero_le_one]
    refine ⟨le_ciInf fun r ↦ by split_ifs; exacts [(hGp_bounds r x).1, zero_le_one], ?_⟩
    obtain ⟨r, hr⟩ := exists_rat_lt t
    have hle := ciInf_le hbdd r
    simp only [not_le.mpr hr, ↓reduceIte] at hle
    exact hle
  have hFl_bounds : ∀ x t, 0 ≤ F_left x t ∧ F_left x t ≤ 1 := by
    intro x t
    have hbdd : BddAbove (Set.range fun r : ℚ ↦ if (r : ℝ) < t then Gplus r x else 0) :=
      bddAbove_of_le_one fun r ↦ by split_ifs; exacts [(hGp_bounds r x).2, zero_le_one]
    refine ⟨?_, ciSup_le fun r ↦ by split_ifs; exacts [(hGp_bounds r x).2, zero_le_one]⟩
    obtain ⟨r, hr⟩ := exists_rat_gt t
    have hle := le_ciSup hbdd r
    simp only [not_lt.mpr hr.le, ↓reduceIte] at hle
    exact hle
  have hFl_le_Fr : ∀ x t, F_left x t ≤ F_right x t := by
    intro x t
    refine ciSup_le fun r₁ ↦ le_ciInf fun r₂ ↦ ?_
    split_ifs with h1 h2 h2
    · exact hGp_mono (by exact_mod_cast (h1.trans_le h2).le) x
    · exact (hGp_bounds r₁ x).2
    · exact (hGp_bounds r₂ x).1
    · exact zero_le_one
  have hFr_rat : ∀ x (q : ℚ), F_right x (q : ℝ) = Gplus q x := by
    intro x q
    have hbdd : BddBelow
        (Set.range fun r : ℚ ↦ if (q : ℝ) ≤ (r : ℝ) then Gplus r x else 1) :=
      bddBelow_of_nonneg fun r ↦ by split_ifs; exacts [(hGp_bounds r x).1, zero_le_one]
    refine le_antisymm ?_ (le_ciInf fun r ↦ ?_)
    · simpa only [le_refl, ↓reduceIte] using ciInf_le hbdd q
    · split_ifs with hqr
      · exact hGp_mono (by exact_mod_cast hqr) x
      · exact (hGp_bounds q x).2
  have hFr_mono : ∀ x {t₁ t₂ : ℝ}, t₁ ≤ t₂ → F_right x t₁ ≤ F_right x t₂ := by
    intro x t₁ t₂ h12
    have hbdd : BddBelow (Set.range fun r : ℚ ↦ if t₁ ≤ (r : ℝ) then Gplus r x else 1) :=
      bddBelow_of_nonneg fun r ↦ by split_ifs; exacts [(hGp_bounds r x).1, zero_le_one]
    refine le_ciInf fun r ↦ ?_
    split_ifs with h2r
    · have h1r : t₁ ≤ (r : ℝ) := h12.trans h2r
      simpa only [h1r, ↓reduceIte] using ciInf_le hbdd r
    · exact (hFr_bounds x t₁).2
  have hFr_le_Fl : ∀ x {t₁ t₂ : ℝ}, t₁ < t₂ → F_right x t₁ ≤ F_left x t₂ := by
    intro x t₁ t₂ h12
    obtain ⟨q, h1q, hq2⟩ := exists_rat_btwn h12
    have hbddR : BddBelow (Set.range fun r : ℚ ↦ if t₁ ≤ (r : ℝ) then Gplus r x else 1) :=
      bddBelow_of_nonneg fun r ↦ by split_ifs; exacts [(hGp_bounds r x).1, zero_le_one]
    have hbddL : BddAbove (Set.range fun r : ℚ ↦ if (r : ℝ) < t₂ then Gplus r x else 0) :=
      bddAbove_of_le_one fun r ↦ by split_ifs; exacts [(hGp_bounds r x).2, zero_le_one]
    calc F_right x t₁ ≤ if t₁ ≤ (q : ℝ) then Gplus q x else 1 := ciInf_le hbddR q
      _ = Gplus q x := by simp only [h1q.le, ↓reduceIte]
      _ = if (q : ℝ) < t₂ then Gplus q x else 0 := by simp only [hq2, ↓reduceIte]
      _ ≤ F_left x t₂ := le_ciSup hbddL q
  have hFl_zero : ∀ x, F_left x 0 = 0 := by
    intro x
    refine le_antisymm (ciSup_le fun r ↦ ?_) (hFl_bounds x 0).1
    split_ifs with hr0
    · rw [hGp_neg (by exact_mod_cast hr0) x]
    · exact le_rfl
  have hFr_sym : ∀ (π : Equiv.Perm (Fin j)) x t, F_right (x.reindex π) t = F_right x t := by
    intro π x t; dsimp only [F_right]; congr 1; funext r; split_ifs <;> simp [hGp_sym]
  have hFl_sym : ∀ (π : Equiv.Perm (Fin j)) x t, F_left (x.reindex π) t = F_left x t := by
    intro π x t; dsimp only [F_left]; congr 1; funext r; split_ifs <;> simp [hGp_sym]
  have hFr_meas : ∀ {m' : MeasurableSpace (UltraTuple N U j)}, m ≤ m' →
      ∀ {T : UltraTuple N U j → ℝ}, Measurable[m'] T →
        Measurable[m'] (fun x ↦ F_right x (T x)) := by
    intro m' hm' T hT
    refine Measurable.iInf fun r ↦ ?_
    exact Measurable.ite (measurableSet_le hT measurable_const)
      ((hGp_meas r).mono hm' le_rfl) measurable_const
  have hFl_meas : ∀ {m' : MeasurableSpace (UltraTuple N U j)}, m ≤ m' →
      ∀ {T : UltraTuple N U j → ℝ}, Measurable[m'] T →
        Measurable[m'] (fun x ↦ F_left x (T x)) := by
    intro m' hm' T hT
    refine Measurable.iSup fun r ↦ ?_
    exact Measurable.ite (measurableSet_lt measurable_const hT)
      ((hGp_meas r).mono hm' le_rfl) measurable_const
  have hFr_tendsto_right : ∀ x {t : ℝ} {s : ℕ → ℝ}, (∀ n, t ≤ s n) →
      Tendsto s atTop (𝓝 t) →
        Tendsto (fun n ↦ F_right x (s n)) atTop (𝓝 (F_right x t)) := by
    intro x t s hts hs
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hlt_inf : ¬ ∀ r : ℚ, F_right x t + ε / 2 ≤
        (if t ≤ (r : ℝ) then Gplus r x else 1) := by
      intro hall
      have := le_ciInf hall
      linarith
    push Not at hlt_inf
    obtain ⟨r, hr⟩ := hlt_inf
    by_cases htr : t ≤ (r : ℝ)
    · simp only [htr, ↓reduceIte] at hr
      have hlt_r : ¬ ∀ r' : ℚ, Gplus r x + ε / 2 ≤ (if r < r' then Gplus r' x else 1) := by
        intro hall
        have := le_ciInf hall
        rw [← hGp_rcont r x] at this
        linarith
      push Not at hlt_r
      obtain ⟨r', hr'⟩ := hlt_r
      by_cases hrr' : r < r'
      · simp only [hrr', ↓reduceIte] at hr'
        have htr' : t < (r' : ℝ) := lt_of_le_of_lt htr (by exact_mod_cast hrr')
        have hev : ∀ᶠ n in atTop, s n ≤ (r' : ℝ) :=
          (hs.eventually (gt_mem_nhds htr')).mono fun n hn ↦ hn.le
        obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
        refine ⟨N₀, fun n hn ↦ ?_⟩
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hFr_mono x (hts n)))]
        have hle1 : F_right x (s n) ≤ F_right x (r' : ℝ) := hFr_mono x (hN₀ n hn)
        rw [hFr_rat] at hle1
        linarith
      · simp only [hrr', ↓reduceIte] at hr'
        refine ⟨0, fun n _ ↦ ?_⟩
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hFr_mono x (hts n)))]
        linarith [(hFr_bounds x (s n)).2]
    · simp only [htr, ↓reduceIte] at hr
      refine ⟨0, fun n _ ↦ ?_⟩
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hFr_mono x (hts n)))]
      linarith [(hFr_bounds x (s n)).2]
  have hFl_tendsto_left : ∀ x {t : ℝ} {s : ℕ → ℝ}, (∀ n, s n < t) →
      Tendsto s atTop (𝓝 t) →
        Tendsto (fun n ↦ F_right x (s n)) atTop (𝓝 (F_left x t)) := by
    intro x t s hst hs
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hlt_sup : ¬ ∀ r : ℚ,
        (if (r : ℝ) < t then Gplus r x else 0) ≤ F_left x t - ε := by
      intro hall
      have := ciSup_le hall
      linarith
    push Not at hlt_sup
    obtain ⟨r, hr⟩ := hlt_sup
    by_cases hrt : (r : ℝ) < t
    · simp only [hrt, ↓reduceIte] at hr
      have hev : ∀ᶠ n in atTop, (r : ℝ) ≤ s n :=
        (hs.eventually (lt_mem_nhds hrt)).mono fun n hn ↦ hn.le
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
      refine ⟨N₀, fun n hn ↦ ?_⟩
      have hle_top : F_right x (s n) ≤ F_left x t := hFr_le_Fl x (hst n)
      have hge_bot : Gplus r x ≤ F_right x (s n) := by
        rw [← hFr_rat]; exact hFr_mono x (hN₀ n hn)
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle_top)]
      linarith
    · simp only [hrt, ↓reduceIte] at hr
      refine ⟨0, fun n _ ↦ ?_⟩
      have hle_top : F_right x (s n) ≤ F_left x t := hFr_le_Fl x (hst n)
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle_top)]
      linarith [(hFr_bounds x (s n)).1]
  -- Step 4: Conditional probability identities for any [0, 1]-valued m-measurable T.
  have hprob_le : ∀ {A : Set (UltraTuple N U j)}, MeasurableSet[m] A →
      ∀ {T : UltraTuple N U j → ℝ}, Measurable[m] T → (∀ x, 0 ≤ T x ∧ T x ≤ 1) →
        (μ (A ∩ {x | Y x ≤ T x})).toReal = ∫ x in A, F_right x (T x) ∂μ := by
    intro A hA T hT hT_bounds
    let kPlus : ℕ → UltraTuple N U j → ℕ := fun n x ↦ Nat.floor (T x * (2 : ℝ) ^ n)
    let qPlus : ℕ → ℕ → ℚ := fun n k ↦ ((k + 1 : ℕ) : ℚ) / (2 : ℚ) ^ n
    let TPlus : ℕ → UltraTuple N U j → ℝ := fun n x ↦ (qPlus n (kPlus n x) : ℝ)
    have hTPlus_gt : ∀ n x, T x < TPlus n x := by
      intro n x
      dsimp only [TPlus, qPlus, kPlus]
      push_cast
      rw [lt_div_iff₀ (by positivity)]
      exact Nat.lt_floor_add_one _
    have hTPlus_le : ∀ n x, TPlus n x ≤ T x + 1 / (2 : ℝ) ^ n := by
      intro n x
      dsimp only [TPlus, qPlus, kPlus]
      push_cast
      rw [add_div]
      have hfl : (Nat.floor (T x * (2 : ℝ) ^ n) : ℝ) / (2 : ℝ) ^ n ≤ T x := by
        rw [div_le_iff₀ (by positivity)]
        exact Nat.floor_le (mul_nonneg (hT_bounds x).1 (by positivity))
      linarith
    have hTPlus_anti : ∀ x, Antitone (fun n ↦ TPlus n x) := by
      intro x
      refine antitone_nat_of_succ_le fun n ↦ ?_
      dsimp only [TPlus, qPlus, kPlus]
      push_cast
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hnat : Nat.floor (T x * (2 : ℝ) ^ (n + 1)) + 1 ≤
          2 * (Nat.floor (T x * (2 : ℝ) ^ n) + 1) := by
        have hlt : T x * (2 : ℝ) ^ (n + 1) <
            ((2 * (Nat.floor (T x * (2 : ℝ) ^ n) + 1) : ℕ) : ℝ) := by
          have h1 := Nat.lt_floor_add_one (T x * (2 : ℝ) ^ n)
          push_cast; rw [pow_succ]; linarith
        have hfl_lt : Nat.floor (T x * (2 : ℝ) ^ (n + 1)) <
            2 * (Nat.floor (T x * (2 : ℝ) ^ n) + 1) :=
          (Nat.floor_lt (mul_nonneg (hT_bounds x).1 (by positivity))).mpr hlt
        omega
      have hcast : ((Nat.floor (T x * (2 : ℝ) ^ (n + 1)) : ℝ) + 1) ≤
          2 * ((Nat.floor (T x * (2 : ℝ) ^ n) : ℝ) + 1) := by exact_mod_cast hnat
      calc ((Nat.floor (T x * (2 : ℝ) ^ (n + 1)) : ℝ) + 1) * (2 : ℝ) ^ n
          ≤ 2 * ((Nat.floor (T x * (2 : ℝ) ^ n) : ℝ) + 1) * (2 : ℝ) ^ n :=
            mul_le_mul_of_nonneg_right hcast (pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) n)
        _ = ((Nat.floor (T x * (2 : ℝ) ^ n) : ℝ) + 1) * (2 : ℝ) ^ (n + 1) := by
            rw [pow_succ]; ring
    have hTPlus_tendsto : ∀ x, Tendsto (fun n ↦ TPlus n x) atTop (𝓝 (T x)) := by
      intro x
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
        (fun n ↦ (hTPlus_gt n x).le) (fun n ↦ hTPlus_le n x)
      simpa using (tendsto_const_nhds (x := T x)).add
        (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two))
    have hkPlus_lt : ∀ n x, kPlus n x < 2 ^ n + 1 := fun n x ↦ by
      have hle : kPlus n x ≤ 2 ^ n := Nat.floor_le_of_le (by
        calc T x * (2 : ℝ) ^ n ≤ 1 * (2 : ℝ) ^ n :=
              mul_le_mul_of_nonneg_right (hT_bounds x).2 (by positivity)
          _ = ((2 ^ n : ℕ) : ℝ) := by norm_cast; rw [one_mul])
      omega
    have hkPlus_meas : ∀ n (k : ℕ), MeasurableSet[m] {x | kPlus n x = k} := fun n k ↦ by
      have hset : {x | kPlus n x = k} =
          {x | (k : ℝ) ≤ T x * (2 : ℝ) ^ n ∧ T x * (2 : ℝ) ^ n < (k : ℝ) + 1} := by
        ext x
        simp only [Set.mem_ofPred_eq, kPlus]
        rw [Nat.floor_eq_iff (mul_nonneg (hT_bounds x).1 (by positivity))]
      rw [hset]
      exact (measurableSet_le measurable_const (hT.mul measurable_const)).inter
        (measurableSet_lt (hT.mul measurable_const) measurable_const)
    have hTPlus_meas : ∀ n, Measurable[m] (TPlus n) := fun n ↦ by
      refine measurable_of_Iic fun u ↦ ?_
      have hset : TPlus n ⁻¹' Set.Iic u =
          ⋃ k : {k : Fin (2 ^ n + 1) // (qPlus n k.val : ℝ) ≤ u},
            {x | kPlus n x = k.val.val} := by
        ext x
        simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_iUnion, Set.mem_ofPred_eq, TPlus]
        exact ⟨fun hle ↦ ⟨⟨⟨kPlus n x, hkPlus_lt n x⟩, hle⟩, rfl⟩,
          fun ⟨⟨_, hk⟩, hEq⟩ ↦ hEq ▸ hk⟩
      rw [hset]
      exact MeasurableSet.iUnion fun k ↦ hkPlus_meas n k.val.val
    have hstep_eq : ∀ n : ℕ,
        (μ (A ∩ {x | Y x ≤ TPlus n x})).toReal = ∫ x in A, F_right x (TPlus n x) ∂μ := by
      intro n
      let slab : Fin (2 ^ n + 1) → Set (UltraTuple N U j) := fun k ↦
        A ∩ {x | kPlus n x = k.val}
      have hslab_m : ∀ k, MeasurableSet[m] (slab k) := fun k ↦ hA.inter (hkPlus_meas n k.val)
      have hslab_disj : Pairwise (Function.onFun Disjoint slab) := fun k₁ k₂ hne ↦
        Set.disjoint_left.mpr fun x h1 h2 ↦ hne (Fin.ext (h1.2.symm.trans h2.2))
      have hslab_union : ⋃ k : Fin (2 ^ n + 1), slab k = A := by
        ext x
        simp only [Set.mem_iUnion, slab, Set.mem_inter_iff, Set.mem_ofPred_eq]
        exact ⟨fun ⟨_, hxA, _⟩ ↦ hxA,
          fun hxA ↦ ⟨⟨kPlus n x, hkPlus_lt n x⟩, hxA, rfl⟩⟩
      have hFr_n_meas : Measurable[m] (fun x ↦ F_right x (TPlus n x)) :=
        hFr_meas le_rfl (hTPlus_meas n)
      have hFr_n_int : Integrable (fun x ↦ F_right x (TPlus n x)) μ :=
        Integrable.of_bound (hFr_n_meas.mono hm le_rfl).aestronglyMeasurable 1
          (Eventually.of_forall fun x ↦ by
            rw [Real.norm_of_nonneg (hFr_bounds x _).1]; exact (hFr_bounds x _).2)
      have hYT_meas : MeasurableSet {x | Y x ≤ TPlus n x} :=
        measurableSet_le hY_meas ((hTPlus_meas n).mono hm le_rfl)
      rw [← hslab_union, Set.iUnion_inter,
        measure_iUnion (fun a b hab ↦ (hslab_disj hab).mono Set.inter_subset_left
          Set.inter_subset_left) (fun k ↦ (hm _ (hslab_m k)).inter hYT_meas),
        tsum_fintype, ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top μ _),
        integral_iUnion_fintype (fun k ↦ hm _ (hslab_m k)) hslab_disj
          (fun _ ↦ hFr_n_int.integrableOn)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hset_eq : slab k ∩ {x | Y x ≤ TPlus n x} =
          slab k ∩ {x | Y x ≤ (qPlus n k.val : ℝ)} := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, slab, TPlus]
        constructor <;> rintro ⟨⟨hxA, hxk⟩, hY⟩ <;>
          exact ⟨⟨hxA, hxk⟩, by simpa [hxk] using hY⟩
      rw [hset_eq]
      calc (μ (slab k ∩ {x | Y x ≤ (qPlus n k.val : ℝ)})).toReal
          = ∫ x in slab k, indY (qPlus n k.val) x ∂μ := by
            dsimp only [indY]
            rw [setIntegral_indicator (measurableSet_le hY_meas measurable_const),
              setIntegral_const, smul_eq_mul, mul_one, Measure.real]
        _ = ∫ x in slab k, (μ[indY (qPlus n k.val) | m]) x ∂μ :=
            (setIntegral_condExp hm (hindY_int _) (hslab_m k)).symm
        _ = ∫ x in slab k, Gplus (qPlus n k.val) x ∂μ :=
            setIntegral_congr_ae (hm _ (hslab_m k)) ((hGp_ae _).symm.mono fun _ hx _ ↦ hx)
        _ = ∫ x in slab k, F_right x (TPlus n x) ∂μ := by
            refine setIntegral_congr_fun (hm _ (hslab_m k)) fun x hx ↦ ?_
            have hxk : kPlus n x = k.val := hx.2
            dsimp only [TPlus]; rw [hxk, hFr_rat]
    have hA_inter : ⋂ n, (A ∩ {x | Y x ≤ TPlus n x}) = A ∩ {x | Y x ≤ T x} := by
      ext x
      simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · intro h
        exact ⟨(h 0).1,
          ge_of_tendsto (hTPlus_tendsto x) (Eventually.of_forall fun n ↦ (h n).2)⟩
      · rintro ⟨hxA, hle⟩ n
        exact ⟨hxA, hle.trans (hTPlus_gt n x).le⟩
    have hA_anti : Antitone (fun n ↦ A ∩ {x | Y x ≤ TPlus n x}) :=
      fun _ _ hab _ ⟨hxA, hle⟩ ↦ ⟨hxA, hle.trans (hTPlus_anti _ hab)⟩
    have hA_meas : ∀ n, MeasurableSet (A ∩ {x | Y x ≤ TPlus n x}) := fun n ↦
      (hm _ hA).inter (measurableSet_le hY_meas ((hTPlus_meas n).mono hm le_rfl))
    have htL : Tendsto (fun n ↦ (μ (A ∩ {x | Y x ≤ TPlus n x})).toReal) atTop
        (𝓝 (μ (A ∩ {x | Y x ≤ T x})).toReal) := by
      rw [← hA_inter]
      exact (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
        (tendsto_measure_iInter_atTop (fun n ↦ (hA_meas n).nullMeasurableSet)
          hA_anti ⟨0, measure_ne_top μ _⟩)
    have htR : Tendsto (fun n ↦ ∫ x in A, F_right x (TPlus n x) ∂μ) atTop
        (𝓝 (∫ x in A, F_right x (T x) ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun n ↦ ((hFr_meas le_rfl (hTPlus_meas n)).mono hm le_rfl).aestronglyMeasurable)
        (integrable_const 1)
        (fun _ ↦ Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (hFr_bounds x _).1]; exact (hFr_bounds x _).2)
        (Eventually.of_forall fun x ↦
          hFr_tendsto_right x (fun n ↦ (hTPlus_gt n x).le) (hTPlus_tendsto x))
    exact tendsto_nhds_unique htL (by simpa only [hstep_eq] using htR)
  have hprob_lt : ∀ {A : Set (UltraTuple N U j)}, MeasurableSet[m] A →
      ∀ {T : UltraTuple N U j → ℝ}, Measurable[m] T → (∀ x, 0 ≤ T x ∧ T x ≤ 1) →
        (μ (A ∩ {x | Y x < T x})).toReal = ∫ x in A, F_left x (T x) ∂μ := by
    intro A hA T hT hT_bounds
    let kMinus : ℕ → UltraTuple N U j → ℕ := fun n x ↦ Nat.ceil (T x * (2 : ℝ) ^ n)
    let qMinus : ℕ → ℕ → ℚ := fun n k ↦
      if k = 0 then (-1 : ℚ) else (((k - 1 : ℕ) : ℚ) / (2 : ℚ) ^ n)
    let TMinus : ℕ → UltraTuple N U j → ℝ := fun n x ↦ (qMinus n (kMinus n x) : ℝ)
    have hkMinus_zero : ∀ n x, kMinus n x = 0 ↔ T x = 0 := fun n x ↦ by
      dsimp only [kMinus]
      rw [Nat.ceil_eq_zero]
      constructor
      · intro h
        have h0 : T x * (2 : ℝ) ^ n = 0 :=
          le_antisymm h (mul_nonneg (hT_bounds x).1 (by positivity))
        exact (mul_eq_zero.mp h0).resolve_right (by positivity)
      · intro h; rw [h, zero_mul]
    have hkMinus_le : ∀ n x, kMinus n x ≤ 2 ^ n := fun n x ↦ by
      refine Nat.ceil_le.mpr ?_
      calc T x * (2 : ℝ) ^ n ≤ 1 * (2 : ℝ) ^ n :=
            mul_le_mul_of_nonneg_right (hT_bounds x).2 (by positivity)
        _ = ((2 ^ n : ℕ) : ℝ) := by norm_cast; rw [one_mul]
    have hTMinus_lt : ∀ n x, TMinus n x < T x := by
      intro n x
      dsimp only [TMinus, qMinus]
      by_cases h0 : kMinus n x = 0
      · simp only [h0, ↓reduceIte, Rat.cast_neg, Rat.cast_one]
        linarith [(hT_bounds x).1]
      · simp only [h0, ↓reduceIte, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat]
        rw [div_lt_iff₀ (by positivity)]
        have hlt : kMinus n x - 1 < kMinus n x := Nat.sub_lt (Nat.pos_of_ne_zero h0) zero_lt_one
        exact (Nat.lt_ceil.mp hlt)
    have hTMinus_ge : ∀ n x, 0 < T x → T x - 1 / (2 : ℝ) ^ n ≤ TMinus n x := by
      intro n x hTx
      have hne : kMinus n x ≠ 0 := mt (hkMinus_zero n x).mp hTx.ne'
      dsimp only [TMinus, qMinus]
      simp only [hne, ↓reduceIte, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat]
      have hceil : T x * (2 : ℝ) ^ n ≤ (kMinus n x : ℝ) := Nat.le_ceil _
      have hsub : ((kMinus n x - 1 : ℕ) : ℝ) = (kMinus n x : ℝ) - 1 := by
        rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hne), Nat.cast_one]
      rw [hsub, sub_div, le_sub_iff_add_le, sub_add_cancel]
      exact (le_div_iff₀ (by positivity)).mpr hceil
    have hTMinus_mono : ∀ x, Monotone (fun n ↦ TMinus n x) := by
      intro x
      refine monotone_nat_of_le_succ fun n ↦ ?_
      by_cases hTx : T x = 0
      · have h0 : kMinus n x = 0 := (hkMinus_zero n x).mpr hTx
        have h1 : kMinus (n + 1) x = 0 := (hkMinus_zero (n + 1) x).mpr hTx
        simp [TMinus, qMinus, h0, h1]
      · have hne0 : kMinus n x ≠ 0 := mt (hkMinus_zero n x).mp hTx
        have hne1 : kMinus (n + 1) x ≠ 0 := mt (hkMinus_zero (n + 1) x).mp hTx
        dsimp only [TMinus, qMinus]
        simp only [hne0, hne1, ↓reduceIte, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow,
          Rat.cast_ofNat]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hlt1 : ((kMinus n x - 1 : ℕ) : ℝ) < T x * (2 : ℝ) ^ n :=
          Nat.lt_ceil.mp (Nat.sub_lt (Nat.pos_of_ne_zero hne0) zero_lt_one)
        have hle2 : T x * (2 : ℝ) ^ (n + 1) ≤ (kMinus (n + 1) x : ℝ) := Nat.le_ceil _
        have hnat : 2 * (kMinus n x - 1) ≤ kMinus (n + 1) x - 1 := by
          have hlt2 : ((2 * (kMinus n x - 1) : ℕ) : ℝ) < (kMinus (n + 1) x : ℝ) := by
            push_cast; rw [pow_succ] at hle2; linarith
          have hnat_lt : 2 * (kMinus n x - 1) < kMinus (n + 1) x := by exact_mod_cast hlt2
          omega
        have hcast : 2 * ((kMinus n x - 1 : ℕ) : ℝ) ≤
            ((kMinus (n + 1) x - 1 : ℕ) : ℝ) := by
          exact_mod_cast hnat
        rw [pow_succ]
        nlinarith [pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) n]
    have hTMinus_tendsto : ∀ x, 0 < T x →
        Tendsto (fun n ↦ TMinus n x) atTop (𝓝 (T x)) := by
      intro x hTx
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds
        (fun n ↦ hTMinus_ge n x hTx) (fun n ↦ (hTMinus_lt n x).le)
      simpa using (tendsto_const_nhds (x := T x)).sub
        (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two))
    have hkMinus_meas : ∀ n (k : ℕ), MeasurableSet[m] {x | kMinus n x = k} := by
      intro n k
      by_cases hk0 : k = 0
      · subst hk0
        have hset : {x | kMinus n x = 0} = {x | T x = 0} := by
          ext x; exact hkMinus_zero n x
        rw [hset]; exact measurableSet_eq_fun hT measurable_const
      · have hset : {x | kMinus n x = k} =
            {x | ((k - 1 : ℕ) : ℝ) < T x * (2 : ℝ) ^ n ∧
              T x * (2 : ℝ) ^ n ≤ (k : ℝ)} := by
          ext x
          simp only [Set.mem_ofPred_eq, kMinus]
          constructor
          · intro hEq
            refine ⟨Nat.lt_ceil.mp (by rw [hEq]; omega), by rw [← hEq]; exact Nat.le_ceil _⟩
          · rintro ⟨hlt, hle⟩
            have h1 : k - 1 < Nat.ceil (T x * (2 : ℝ) ^ n) := Nat.lt_ceil.mpr hlt
            have h2 : Nat.ceil (T x * (2 : ℝ) ^ n) ≤ k := Nat.ceil_le.mpr hle
            omega
        rw [hset]
        exact (measurableSet_lt measurable_const (hT.mul measurable_const)).inter
          (measurableSet_le (hT.mul measurable_const) measurable_const)
    have hTMinus_meas : ∀ n, Measurable[m] (TMinus n) := by
      intro n
      refine measurable_of_Iic fun u ↦ ?_
      have hset : TMinus n ⁻¹' Set.Iic u =
          ⋃ k : {k : Fin (2 ^ n + 1) // (qMinus n k.val : ℝ) ≤ u},
            {x | kMinus n x = k.val.val} := by
        ext x
        simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_iUnion, Set.mem_ofPred_eq, TMinus]
        constructor
        · intro hle
          exact ⟨⟨⟨kMinus n x, Nat.lt_succ_of_le (hkMinus_le n x)⟩, hle⟩, rfl⟩
        · rintro ⟨⟨k, hk⟩, hEq⟩; rwa [hEq]
      rw [hset]
      exact MeasurableSet.iUnion fun k ↦ hkMinus_meas n k.val.val
    have hstep_eq : ∀ n : ℕ, (μ (A ∩ {x | Y x ≤ TMinus n x})).toReal =
        ∫ x in A, F_right x (TMinus n x) ∂μ := by
      intro n
      let slab : Fin (2 ^ n + 1) → Set (UltraTuple N U j) :=
        fun k ↦ A ∩ {x | kMinus n x = k.val}
      have hslab_m : ∀ k, MeasurableSet[m] (slab k) := fun k ↦ hA.inter (hkMinus_meas n k.val)
      have hslab_disj : Pairwise (Function.onFun Disjoint slab) := fun k₁ k₂ hne ↦
        Set.disjoint_left.mpr fun x h1 h2 ↦ hne (Fin.ext (h1.2.symm.trans h2.2))
      have hslab_union : ⋃ k : Fin (2 ^ n + 1), slab k = A := by
        ext x
        simp only [Set.mem_iUnion, slab, Set.mem_inter_iff, Set.mem_ofPred_eq]
        exact ⟨fun ⟨_, hxA, _⟩ ↦ hxA,
          fun hxA ↦ ⟨⟨kMinus n x, Nat.lt_succ_of_le (hkMinus_le n x)⟩, hxA, rfl⟩⟩
      have hFr_n_int : Integrable (fun x ↦ F_right x (TMinus n x)) μ :=
        Integrable.of_bound ((hFr_meas le_rfl (hTMinus_meas n)).mono hm le_rfl).aestronglyMeasurable
          1 (Eventually.of_forall fun x ↦ by
            rw [Real.norm_of_nonneg (hFr_bounds x _).1]; exact (hFr_bounds x _).2)
      have hYT_meas : MeasurableSet {x | Y x ≤ TMinus n x} :=
        measurableSet_le hY_meas ((hTMinus_meas n).mono hm le_rfl)
      rw [← hslab_union, Set.iUnion_inter,
        measure_iUnion (fun a b hab ↦ (hslab_disj hab).mono Set.inter_subset_left
          Set.inter_subset_left) (fun k ↦ (hm _ (hslab_m k)).inter hYT_meas),
        tsum_fintype, ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top μ _),
        integral_iUnion_fintype (fun k ↦ hm _ (hslab_m k)) hslab_disj
          (fun _ ↦ hFr_n_int.integrableOn)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hset_eq : slab k ∩ {x | Y x ≤ TMinus n x} =
          slab k ∩ {x | Y x ≤ (qMinus n k.val : ℝ)} := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, slab, TMinus]
        constructor <;> rintro ⟨⟨hxA, hxk⟩, hY⟩ <;>
          exact ⟨⟨hxA, hxk⟩, by simpa [hxk] using hY⟩
      rw [hset_eq]
      calc (μ (slab k ∩ {x | Y x ≤ (qMinus n k.val : ℝ)})).toReal
          = ∫ x in slab k, indY (qMinus n k.val) x ∂μ := by
            dsimp only [indY]
            rw [setIntegral_indicator (measurableSet_le hY_meas measurable_const),
              setIntegral_const, smul_eq_mul, mul_one, Measure.real]
        _ = ∫ x in slab k, (μ[indY (qMinus n k.val) | m]) x ∂μ :=
            (setIntegral_condExp hm (hindY_int _) (hslab_m k)).symm
        _ = ∫ x in slab k, Gplus (qMinus n k.val) x ∂μ :=
            setIntegral_congr_ae (hm _ (hslab_m k)) ((hGp_ae _).symm.mono fun _ hx _ ↦ hx)
        _ = ∫ x in slab k, F_right x (TMinus n x) ∂μ := by
            refine setIntegral_congr_fun (hm _ (hslab_m k)) fun x hx ↦ ?_
            have hxk : kMinus n x = k.val := hx.2
            dsimp only [TMinus]; rw [hxk, hFr_rat]
    have hA_union : ⋃ n, (A ∩ {x | Y x ≤ TMinus n x}) = A ∩ {x | Y x < T x} := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨n, hxA, hle⟩
        exact ⟨hxA, hle.trans_lt (hTMinus_lt n x)⟩
      · rintro ⟨hxA, hlt⟩
        have hTx_pos : 0 < T x := lt_of_le_of_lt (hY_bounds x).1 hlt
        obtain ⟨n, hn⟩ := exists_nat_gt (1 / (T x - Y x))
        have hpow_gt : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
        have hinv : 1 / (2 : ℝ) ^ n < T x - Y x := by
          rw [div_lt_iff₀ (by positivity)]
          have h1 : 1 < (T x - Y x) * (n : ℝ) := by
            have := (div_lt_iff₀ (sub_pos.mpr hlt)).mp hn; linarith
          nlinarith [sub_pos.mpr hlt]
        exact ⟨n, hxA, by linarith [hTMinus_ge n x hTx_pos]⟩
    have hA_mono : Monotone (fun n ↦ A ∩ {x | Y x ≤ TMinus n x}) :=
      fun _ _ hab _ ⟨hxA, hle⟩ ↦ ⟨hxA, hle.trans (hTMinus_mono _ hab)⟩
    have htL : Tendsto (fun n ↦ (μ (A ∩ {x | Y x ≤ TMinus n x})).toReal) atTop
        (𝓝 (μ (A ∩ {x | Y x < T x})).toReal) := by
      rw [← hA_union]
      exact (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
        (tendsto_measure_iUnion_atTop hA_mono)
    have htR : Tendsto (fun n ↦ ∫ x in A, F_right x (TMinus n x) ∂μ) atTop
        (𝓝 (∫ x in A, F_left x (T x) ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) ?_ (integrable_const 1)
        ?_ ?_
      · intro n
        exact ((hFr_meas le_rfl (hTMinus_meas n)).mono hm le_rfl).aestronglyMeasurable
      · intro n
        exact Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (hFr_bounds x _).1]; exact (hFr_bounds x _).2
      · refine Eventually.of_forall fun x ↦ ?_
        by_cases hTx0 : T x = 0
        · have hEq : ∀ n, F_right x (TMinus n x) = F_left x (T x) := fun n ↦ by
            have hk0 : kMinus n x = 0 := (hkMinus_zero n x).mpr hTx0
            have hTm : TMinus n x = ((-1 : ℚ) : ℝ) := by simp [TMinus, qMinus, hk0]
            rw [hTm, hFr_rat, hGp_neg (by norm_num) x, hTx0, hFl_zero]
          simp_rw [hEq]; exact tendsto_const_nhds
        · exact hFl_tendsto_left x (fun n ↦ hTMinus_lt n x)
            (hTMinus_tendsto x (lt_of_le_of_ne (hT_bounds x).1 (Ne.symm hTx0)))
    exact tendsto_nhds_unique htL (by simpa only [hstep_eq] using htR)
  -- Step 5: Independent symmetric uniform noise U_rv and definition of ξ.
  obtain ⟨U_rv, hU_meas, hU_bounds, hU_sym, hU_indep⟩ :=
    exists_indep_uniform_of_fun hN hN_fast hU hj hY_meas
  let ξ : UltraTuple N U j → ℝ := fun x ↦
    F_left x (Y x) + U_rv x * (F_right x (Y x) - F_left x (Y x))
  have hξ_meas : Measurable ξ :=
    (hFl_meas hm hY_meas).add
      (hU_meas.mul ((hFr_meas hm hY_meas).sub (hFl_meas hm hY_meas)))
  have hξ_sand : ∀ x, F_left x (Y x) ≤ ξ x ∧ ξ x ≤ F_right x (Y x) := fun x ↦ by
    dsimp only [ξ]
    have hdiff : 0 ≤ F_right x (Y x) - F_left x (Y x) := sub_nonneg.mpr (hFl_le_Fr x (Y x))
    constructor
    · nlinarith [(hU_bounds x).1]
    · nlinarith [(hU_bounds x).2]
  have hξ_bounds : ∀ x, 0 ≤ ξ x ∧ ξ x ≤ 1 := fun x ↦
    ⟨(hFl_bounds x (Y x)).1.trans (hξ_sand x).1, (hξ_sand x).2.trans (hFr_bounds x (Y x)).2⟩
  have hξ_sym : ∀ (π : Equiv.Perm (Fin j)) x, ξ (x.reindex π) = ξ x := fun π x ↦ by
    dsimp only [ξ]; rw [hY_sym, hFl_sym, hFr_sym, hU_sym]
  -- Step 6: Uniformity and independence of ξ from m = lowerSigma hN U j.
  have hξ_indep_lt : ∀ B, MeasurableSet[m] B → ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
      μ (B ∩ {x | ξ x < u}) = ENNReal.ofReal u * μ B := by
    intro B hB u hu0 hu1
    by_cases hu_eq0 : u = 0
    · subst hu_eq0
      have hempty : B ∩ {x | ξ x < 0} = ∅ := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨_, hlt⟩; linarith [(hξ_bounds x).1]
      rw [hempty, measure_empty, ENNReal.ofReal_zero, zero_mul]
    · have hu_pos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu_eq0)
      let τ : UltraTuple N U j → ℝ := fun x ↦
        ⨅ q : ℚ, if 0 ≤ q ∧ q ≤ 1 ∧ u ≤ Gplus q x then (q : ℝ) else 1
      have hτ_meas : Measurable[m] τ := by
        refine Measurable.iInf fun q ↦ ?_
        by_cases hq : 0 ≤ q ∧ q ≤ 1
        · have hEq : (fun x ↦ if 0 ≤ q ∧ q ≤ 1 ∧ u ≤ Gplus q x then (q : ℝ) else 1) =
              fun x ↦ if u ≤ Gplus q x then (q : ℝ) else 1 := by
            funext x; simp [hq.1, hq.2]
          rw [hEq]
          exact Measurable.ite (measurableSet_le measurable_const (hGp_meas q))
            measurable_const measurable_const
        · have hEq : (fun x ↦ if 0 ≤ q ∧ q ≤ 1 ∧ u ≤ Gplus q x then (q : ℝ) else 1) =
              fun _ ↦ (1 : ℝ) := by
            funext x
            have hnot : ¬ (0 ≤ q ∧ q ≤ 1 ∧ u ≤ Gplus q x) :=
              fun h ↦ hq ⟨h.1, h.2.1⟩
            simp only [hnot, ↓reduceIte]
          rw [hEq]; exact measurable_const
      have hτ_bounds : ∀ x, 0 ≤ τ x ∧ τ x ≤ 1 := by
        intro x
        have hbdd : BddBelow (Set.range fun q : ℚ ↦
            if 0 ≤ q ∧ q ≤ 1 ∧ u ≤ Gplus q x then (q : ℝ) else 1) :=
          bddBelow_of_nonneg fun q ↦ by
            split_ifs with h
            · exact_mod_cast h.1
            · exact zero_le_one
        refine ⟨le_ciInf fun q ↦ ?_, ?_⟩
        · split_ifs with h
          · exact_mod_cast h.1
          · exact zero_le_one
        · calc τ x ≤ if 0 ≤ (1 : ℚ) ∧ (1 : ℚ) ≤ 1 ∧ u ≤ Gplus 1 x
                then ((1 : ℚ) : ℝ) else 1 := ciInf_le hbdd 1
            _ ≤ 1 := by split_ifs <;> norm_num
      let L : UltraTuple N U j → ℝ := fun x ↦ F_left x (τ x)
      let R : UltraTuple N U j → ℝ := fun x ↦ F_right x (τ x)
      have hL_meas : Measurable[m] L := hFl_meas le_rfl hτ_meas
      have hR_meas : Measurable[m] R := hFr_meas le_rfl hτ_meas
      have hL_le_u : ∀ x, L x ≤ u := by
        intro x
        refine ciSup_le fun r ↦ ?_
        split_ifs with hr
        · by_cases hr0 : r < 0
          · rw [hGp_neg hr0 x]; exact hu0
          · push Not at hr0
            have hr1 : r ≤ 1 := by exact_mod_cast (hr.le.trans (hτ_bounds x).2)
            by_contra hgt
            push Not at hgt
            have hbdd : BddBelow (Set.range fun q : ℚ ↦
                if 0 ≤ q ∧ q ≤ 1 ∧ u ≤ Gplus q x then (q : ℝ) else 1) :=
              bddBelow_of_nonneg fun q ↦ by
                split_ifs with h
                · exact_mod_cast h.1
                · exact zero_le_one
            have hle := ciInf_le hbdd r
            have hcond : 0 ≤ r ∧ r ≤ 1 ∧ u ≤ Gplus r x := ⟨hr0, hr1, hgt.le⟩
            simp only [hcond, and_self, ↓reduceIte] at hle
            linarith
        · exact hu0
      have hu_le_R : ∀ x, u ≤ R x := by
        intro x
        refine le_ciInf fun r ↦ ?_
        split_ifs with htr
        · rw [hGp_rcont r x]
          refine le_ciInf fun s ↦ ?_
          split_ifs with hrs
          · by_cases hs1 : 1 ≤ s
            · rw [hGp_ge1 hs1 x]; exact hu1
            · push Not at hs1
              have hts : τ x < (s : ℝ) := lt_of_le_of_lt htr (by exact_mod_cast hrs)
              have hnot : ¬ ∀ q : ℚ, (s : ℝ) ≤
                  (if 0 ≤ q ∧ q ≤ 1 ∧ u ≤ Gplus q x then (q : ℝ) else 1) := by
                intro hall; have := le_ciInf hall; linarith
              push Not at hnot
              obtain ⟨q, hq⟩ := hnot
              by_cases hcond : 0 ≤ q ∧ q ≤ 1 ∧ u ≤ Gplus q x
              · simp only [hcond, and_self, ↓reduceIte] at hq
                exact hcond.2.2.trans (hGp_mono (by exact_mod_cast hq.le) x)
              · simp only [hcond, ↓reduceIte] at hq
                have : (s : ℝ) < 1 := by exact_mod_cast hs1
                linarith
          · exact hu1
        · exact hu1
      -- Exact pointwise decomposition of {ξ < u}.
      let W : UltraTuple N U j → ℝ := fun x ↦ if L x < R x then (u - L x) / (R x - L x) else 0
      have hW_meas : Measurable[m] W :=
        Measurable.ite (measurableSet_lt hL_meas hR_meas)
          ((measurable_const.sub hL_meas).div (hR_meas.sub hL_meas)) measurable_const
      have hW_bounds : ∀ x, 0 ≤ W x ∧ W x ≤ 1 := fun x ↦ by
        dsimp only [W]
        split_ifs with hLR
        · have hpos : 0 < R x - L x := sub_pos.mpr hLR
          refine ⟨div_nonneg (sub_nonneg.mpr (hL_le_u x)) hpos.le,
            (div_le_one hpos).mpr (by linarith [hu_le_R x])⟩
        · exact ⟨le_rfl, zero_le_one⟩
      have hpart : {x | ξ x < u} =
          {x | Y x < τ x} ∪ ({x | Y x = τ x ∧ L x < R x} ∩ {x | U_rv x < W x}) := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff]
        rcases lt_trichotomy (Y x) (τ x) with hlt | hEq | hgt
        · refine ⟨fun _ ↦ Or.inl hlt, fun _ ↦ ?_⟩
          obtain ⟨q, hYq, hqτ⟩ := exists_rat_btwn hlt
          have hq0 : 0 ≤ q := by exact_mod_cast ((hY_bounds x).1.trans hYq.le)
          have hq1 : q ≤ 1 := by exact_mod_cast (hqτ.le.trans (hτ_bounds x).2)
          have hGq_lt : Gplus q x < u := by
            by_contra hge
            push Not at hge
            have hbdd : BddBelow (Set.range fun r : ℚ ↦
                if 0 ≤ r ∧ r ≤ 1 ∧ u ≤ Gplus r x then (r : ℝ) else 1) :=
              bddBelow_of_nonneg fun r ↦ by
                split_ifs with h
                · exact_mod_cast h.1
                · exact zero_le_one
            have hle := ciInf_le hbdd q
            have hcond : 0 ≤ q ∧ q ≤ 1 ∧ u ≤ Gplus q x := ⟨hq0, hq1, hge⟩
            simp only [hcond, and_self, ↓reduceIte] at hle
            linarith
          have hξ_le : ξ x ≤ Gplus q x := by
            calc ξ x ≤ F_right x (Y x) := (hξ_sand x).2
              _ ≤ F_right x (q : ℝ) := hFr_mono x hYq.le
              _ = Gplus q x := hFr_rat x q
          exact hξ_le.trans_lt hGq_lt
        · have hξ_eq : ξ x = L x + U_rv x * (R x - L x) := by
            dsimp only [ξ, L, R]; rw [hEq]
          by_cases hLR : L x < R x
          · have hpos : 0 < R x - L x := sub_pos.mpr hLR
            have hW_eq : W x = (u - L x) / (R x - L x) := by simp only [W, hLR, ↓reduceIte]
            constructor
            · intro hξlt
              refine Or.inr ⟨⟨hEq, hLR⟩, ?_⟩
              rw [hW_eq, lt_div_iff₀ hpos]
              linarith
            · rintro (habs | ⟨_, hUlt⟩)
              · linarith
              · rw [hW_eq, lt_div_iff₀ hpos] at hUlt
                linarith
          · have hLR_eq : L x = R x := le_antisymm (hFl_le_Fr x (τ x)) (not_lt.mp hLR)
            have hu_eq : L x = u := le_antisymm (hL_le_u x) (hLR_eq ▸ hu_le_R x)
            constructor
            · intro hξlt
              rw [hξ_eq, hLR_eq, sub_self, mul_zero, add_zero, ← hLR_eq, hu_eq] at hξlt
              exact (lt_irrefl u hξlt).elim
            · rintro (habs | ⟨⟨_, hLR'⟩, _⟩)
              · linarith
              · exact (hLR hLR').elim
        · constructor
          · intro hξlt
            have hge : u ≤ ξ x :=
              (hu_le_R x).trans ((hFr_le_Fl x hgt).trans (hξ_sand x).1)
            linarith
          · rintro (habs | ⟨⟨hEq, _⟩, _⟩) <;> linarith
      have hmY : m ⊔ MeasurableSpace.comap Y inferInstance ≤ loebMeasurableSpace hN U j :=
        sup_le hm hY_meas.comap_le
      let E : Set (UltraTuple N U j) := B ∩ {x | Y x = τ x ∧ L x < R x}
      have hE_mY : MeasurableSet[m ⊔ MeasurableSpace.comap Y inferInstance] E := by
        have hY_mY : Measurable[m ⊔ MeasurableSpace.comap Y inferInstance] Y :=
          (Measurable.of_comap_le le_rfl).mono le_sup_right le_rfl
        have hτ_mY : Measurable[m ⊔ MeasurableSpace.comap Y inferInstance] τ :=
          hτ_meas.mono le_sup_left le_rfl
        have hleL : m ≤ m ⊔ MeasurableSpace.comap Y inferInstance := le_sup_left
        exact (hleL _ hB).inter ((measurableSet_eq_fun hY_mY hτ_mY).inter
          (hleL _ (measurableSet_lt hL_meas hR_meas)))
      have hE_loeb : MeasurableSet E := hmY _ hE_mY
      have hUW_loeb : MeasurableSet {x | U_rv x < W x} :=
        measurableSet_lt hU_meas (hW_meas.mono hm le_rfl)
      have hdisj : Disjoint (B ∩ {x | Y x < τ x}) (E ∩ {x | U_rv x < W x}) :=
        Set.disjoint_left.mpr fun x h1 h2 ↦ by
          have hlt : Y x < τ x := h1.2
          have heq : Y x = τ x := h2.1.2.1
          linarith
      have hsplit : B ∩ {x | ξ x < u} =
          (B ∩ {x | Y x < τ x}) ∪ (E ∩ {x | U_rv x < W x}) := by
        rw [hpart, Set.inter_union_distrib_left, ← Set.inter_assoc]
      have hterm1 : (μ (B ∩ {x | Y x < τ x})).toReal = ∫ x in B, L x ∂μ :=
        hprob_lt hB hτ_meas hτ_bounds
      have hterm2 : (μ (E ∩ {x | U_rv x < W x})).toReal = ∫ x in B, (u - L x) ∂μ := by
        have hstep1 : (μ (E ∩ {x | U_rv x < W x})).toReal = ∫ x in E, W x ∂μ :=
          measure_inter_lt_of_indep_uniform
            (m := m ⊔ MeasurableSpace.comap Y inferInstance)
            (m₀ := loebMeasurableSpace hN U j) hmY hU_meas
            (fun C hC v hv0 hv1 ↦ (hU_indep C hC v hv0 hv1).2)
            (hW_meas.mono le_sup_left le_rfl) hW_bounds hE_mY
        rw [hstep1]
        let h_eq : UltraTuple N U j → ℝ := ({x | Y x = τ x}).indicator (fun _ ↦ (1 : ℝ))
        have h_eq_meas : Measurable h_eq :=
          measurable_const.indicator (measurableSet_eq_fun hY_meas (hτ_meas.mono hm le_rfl))
        have h_eq_int : Integrable h_eq μ :=
          Integrable.of_bound h_eq_meas.aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ by
            dsimp only [h_eq]
            by_cases h : Y x = τ x
            · rw [Set.indicator_of_mem h]; norm_num
            · rw [Set.indicator_of_notMem h]; norm_num)
        have hce_eq : (fun x ↦ R x - L x) =ᵐ[μ] μ[h_eq | m] := by
          refine ae_eq_condExp_of_forall_setIntegral_eq hm h_eq_int ?_ ?_
            (hR_meas.sub hL_meas).stronglyMeasurable.aestronglyMeasurable
          · intro A _ _
            exact (Integrable.of_bound ((hR_meas.sub hL_meas).mono hm le_rfl).aestronglyMeasurable 2
              (Eventually.of_forall fun x ↦ by
                dsimp only [R, L]
                rw [Pi.sub_apply, Real.norm_eq_abs,
                  abs_of_nonneg (sub_nonneg.mpr (hFl_le_Fr x _))]
                linarith [(hFr_bounds x (τ x)).2, (hFl_bounds x (τ x)).1])).integrableOn
          · intro A hA _
            have hA_disj : Disjoint (A ∩ {x | Y x < τ x}) (A ∩ {x | Y x = τ x}) :=
              Set.disjoint_left.mpr fun x h1 h2 ↦ by
                have hlt : Y x < τ x := h1.2; have heq : Y x = τ x := h2.2; linarith
            have hA_union : (A ∩ {x | Y x < τ x}) ∪ (A ∩ {x | Y x = τ x}) =
                A ∩ {x | Y x ≤ τ x} := by
              ext x; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
              constructor
              · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨h1, by linarith⟩
              · rintro ⟨h1, h2⟩
                rcases lt_or_eq_of_le h2 with h | h
                · exact Or.inl ⟨h1, h⟩
                · exact Or.inr ⟨h1, h⟩
            have hμ_sum :
                (μ (A ∩ {x | Y x < τ x})).toReal + (μ (A ∩ {x | Y x = τ x})).toReal =
                (μ (A ∩ {x | Y x ≤ τ x})).toReal := by
              rw [← ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _),
                ← measure_union hA_disj
                  ((hm _ hA).inter (measurableSet_eq_fun hY_meas (hτ_meas.mono hm le_rfl))),
                hA_union]
            have hR_int : Integrable R μ :=
              Integrable.of_bound (hR_meas.mono hm le_rfl).aestronglyMeasurable 1
                (Eventually.of_forall fun x ↦ by
                  rw [Real.norm_of_nonneg (hFr_bounds x _).1]; exact (hFr_bounds x _).2)
            have hL_int : Integrable L μ :=
              Integrable.of_bound (hL_meas.mono hm le_rfl).aestronglyMeasurable 1
                (Eventually.of_forall fun x ↦ by
                  rw [Real.norm_of_nonneg (hFl_bounds x _).1]; exact (hFl_bounds x _).2)
            rw [integral_sub hR_int.integrableOn hL_int.integrableOn,
              ← hprob_le hA hτ_meas hτ_bounds, ← hprob_lt hA hτ_meas hτ_bounds]
            have h_eq_set : ∫ x in A, h_eq x ∂μ = (μ (A ∩ {x | Y x = τ x})).toReal := by
              dsimp only [h_eq]
              rw [setIntegral_indicator (measurableSet_eq_fun hY_meas (hτ_meas.mono hm le_rfl)),
                setIntegral_const, smul_eq_mul, mul_one, Measure.real]
            linarith
        let B' : Set (UltraTuple N U j) := B ∩ {x | L x < R x}
        have hB'_m : MeasurableSet[m] B' := hB.inter (measurableSet_lt hL_meas hR_meas)
        let g : UltraTuple N U j → ℝ := B'.indicator W
        have hg_m : Measurable[m] g := hW_meas.indicator hB'_m
        have hhg_int : Integrable (h_eq * g) μ :=
          Integrable.of_bound (h_eq_meas.mul (hg_m.mono hm le_rfl)).aestronglyMeasurable 1
            (Eventually.of_forall fun x ↦ by
              change |h_eq x * g x| ≤ 1
              rw [abs_mul]
              have h1 : |h_eq x| ≤ 1 := by
                dsimp only [h_eq]; by_cases h : Y x = τ x
                · rw [Set.indicator_of_mem h]; norm_num
                · rw [Set.indicator_of_notMem h]; norm_num
              have h2 : |g x| ≤ 1 := by
                dsimp only [g]; by_cases h : x ∈ B'
                · rw [Set.indicator_of_mem h, abs_of_nonneg (hW_bounds x).1]; exact (hW_bounds x).2
                · rw [Set.indicator_of_notMem h]; norm_num
              nlinarith [abs_nonneg (h_eq x), abs_nonneg (g x)])
        have hEW_eq : E.indicator W = h_eq * g := by
          funext x
          by_cases hxB : x ∈ B <;> by_cases hEq : Y x = τ x <;> by_cases hLR : L x < R x
          · have hxE : x ∈ E := ⟨hxB, hEq, hLR⟩
            have hxB' : x ∈ B' := ⟨hxB, hLR⟩
            simp [h_eq, g, hxE, hxB', hEq]
          · have hxE : x ∉ E := fun h ↦ hLR h.2.2
            have hxB' : x ∉ B' := fun h ↦ hLR h.2
            simp [h_eq, g, hxE, hxB']
          · have hxE : x ∉ E := fun h ↦ hEq h.2.1
            simp [h_eq, g, hxE, hEq]
          · have hxE : x ∉ E := fun h ↦ hEq h.2.1
            simp [h_eq, g, hxE, hEq]
          · have hxE : x ∉ E := fun h ↦ hxB h.1
            have hxB' : x ∉ B' := fun h ↦ hxB h.1
            simp [h_eq, g, hxE, hxB']
          · have hxE : x ∉ E := fun h ↦ hxB h.1
            have hxB' : x ∉ B' := fun h ↦ hxB h.1
            simp [h_eq, g, hxE, hxB']
          · have hxE : x ∉ E := fun h ↦ hxB h.1
            have hxB' : x ∉ B' := fun h ↦ hxB h.1
            simp [h_eq, g, hxE, hxB']
          · have hxE : x ∉ E := fun h ↦ hxB h.1
            have hxB' : x ∉ B' := fun h ↦ hxB h.1
            simp [h_eq, g, hxE, hxB']
        calc ∫ x in E, W x ∂μ
            = ∫ x, E.indicator W x ∂μ := (integral_indicator hE_loeb).symm
          _ = ∫ x, (h_eq * g) x ∂μ := by rw [hEW_eq]
          _ = ∫ x, (μ[h_eq * g | m]) x ∂μ := (integral_condExp hm).symm
          _ = ∫ x, (μ[h_eq | m]) x * g x ∂μ :=
              integral_congr_ae (condExp_mul_of_stronglyMeasurable_right
                hg_m.stronglyMeasurable hhg_int h_eq_int)
          _ = ∫ x, (R x - L x) * g x ∂μ :=
              integral_congr_ae (hce_eq.symm.mono fun x hx ↦ by dsimp only; rw [hx])
          _ = ∫ x, B.indicator (fun x ↦ u - L x) x ∂μ := by
              congr 1; funext x
              by_cases hxB : x ∈ B
              · rw [Set.indicator_of_mem hxB]
                by_cases hLR : L x < R x
                · have hxB' : x ∈ B' := ⟨hxB, hLR⟩
                  have hpos : R x - L x ≠ 0 := (sub_pos.mpr hLR).ne'
                  simp only [g, Set.indicator_of_mem hxB', W, hLR, ↓reduceIte]
                  exact mul_div_cancel₀ (u - L x) hpos
                · have hxB' : x ∉ B' := fun h ↦ hLR h.2
                  dsimp only [g]
                  rw [Set.indicator_of_notMem hxB', mul_zero]
                  have hLR_eq : L x = R x := le_antisymm (hFl_le_Fr x (τ x)) (not_lt.mp hLR)
                  have hu_eq : L x = u := le_antisymm (hL_le_u x) (hLR_eq ▸ hu_le_R x)
                  linarith
              · have hxB' : x ∉ B' := fun h ↦ hxB h.1
                dsimp only [g]
                rw [Set.indicator_of_notMem hxB, Set.indicator_of_notMem hxB', mul_zero]
          _ = ∫ x in B, (u - L x) ∂μ := integral_indicator (hm _ hB)
      have hL_int : Integrable L μ :=
        Integrable.of_bound (hL_meas.mono hm le_rfl).aestronglyMeasurable 1
          (Eventually.of_forall fun x ↦ by
            rw [Real.norm_of_nonneg (hFl_bounds x _).1]; exact (hFl_bounds x _).2)
      have hsub_int : Integrable (fun x ↦ u - L x) μ := (integrable_const u).sub hL_int
      have htoReal : (μ (B ∩ {x | ξ x < u})).toReal = u * (μ B).toReal := by
        rw [hsplit, measure_union hdisj (hE_loeb.inter hUW_loeb),
          ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _), hterm1, hterm2,
          ← integral_add hL_int.integrableOn hsub_int.integrableOn]
        have hsimp : (fun x ↦ L x + (u - L x)) = fun _ ↦ u := by funext x; ring
        rw [hsimp, setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
      have hfinL : μ (B ∩ {x | ξ x < u}) ≠ ⊤ := measure_ne_top μ _
      have hfinR : ENNReal.ofReal u * μ B ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ _)
      rw [← ENNReal.ofReal_toReal hfinL, ← ENNReal.ofReal_toReal hfinR, htoReal,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal hu0]
  have hξ_indep_le : ∀ B, MeasurableSet[m] B → ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
      μ (B ∩ {x | ξ x ≤ u}) = ENNReal.ofReal u * μ B := by
    intro B hB u hu0 hu1
    by_cases hu_eq1 : u = 1
    · subst hu_eq1
      have hEq : B ∩ {x | ξ x ≤ 1} = B :=
        Set.inter_eq_left.mpr fun x _ ↦ (hξ_bounds x).2
      rw [hEq, ENNReal.ofReal_one, one_mul]
    · have hu_lt1 : u < 1 := lt_of_le_of_ne hu1 hu_eq1
      let useq : ℕ → ℝ := fun n ↦ min 1 (u + 1 / ((n : ℝ) + 1))
      have hu_anti : Antitone (fun n ↦ B ∩ {x | ξ x < useq n}) := by
        intro a b hab x ⟨hxB, hlt⟩
        change ξ x < useq b at hlt
        refine ⟨hxB, lt_of_lt_of_le hlt ?_⟩
        refine min_le_min le_rfl (add_le_add le_rfl ?_)
        exact one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right hab 1)
      have hu_inter : ⋂ n, (B ∩ {x | ξ x < useq n}) = B ∩ {x | ξ x ≤ u} := by
        ext x
        simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_ofPred_eq]
        constructor
        · intro h
          refine ⟨(h 0).1, le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
          obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
          have hxn := (h n).2
          have hle_add : useq n ≤ u + 1 / ((n : ℝ) + 1) := min_le_right _ _
          have hinv : 1 / ((n : ℝ) + 1) < ε := by
            rw [div_lt_iff₀ (by positivity)]
            have h1 : 1 < ε * (n : ℝ) := by
              have := (div_lt_iff₀ hε).mp hn; linarith
            linarith
          linarith
        · rintro ⟨hxB, hle⟩ n
          refine ⟨hxB, lt_of_le_of_lt hle (lt_min hu_lt1 ?_)⟩
          have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          linarith
      have htL : Tendsto (fun n ↦ μ (B ∩ {x | ξ x < useq n})) atTop
          (𝓝 (μ (B ∩ {x | ξ x ≤ u}))) := by
        rw [← hu_inter]
        exact tendsto_measure_iInter_atTop
          (fun n ↦ ((hm _ hB).inter
            (measurableSet_lt hξ_meas measurable_const)).nullMeasurableSet)
          hu_anti ⟨0, measure_ne_top μ _⟩
      have huseq_tend : Tendsto useq atTop (𝓝 u) := by
        have h1 : Tendsto (fun n : ℕ ↦ u + 1 / ((n : ℝ) + 1)) atTop (𝓝 u) := by
          simpa using (tendsto_const_nhds (x := u)).add
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        have h2 := (tendsto_const_nhds (x := (1 : ℝ))).min h1
        rw [min_eq_right hu1] at h2
        exact h2
      have htR : Tendsto (fun n ↦ ENNReal.ofReal (useq n) * μ B) atTop
          (𝓝 (ENNReal.ofReal u * μ B)) :=
        ENNReal.Tendsto.mul_const
          ((ENNReal.continuous_ofReal.tendsto u).comp huseq_tend)
          (Or.inr (measure_ne_top μ B))
      have heq_n : ∀ n,
          μ (B ∩ {x | ξ x < useq n}) = ENNReal.ofReal (useq n) * μ B := fun n ↦
        hξ_indep_lt B hB (useq n) (le_min zero_le_one (by positivity)) (min_le_left _ _)
      exact tendsto_nhds_unique htL (by simpa only [heq_n] using htR)
  -- Step 7: Recover {Y ≤ q} =ᵐ {ξ ≤ Gplus q} for every q : ℚ.
  have hrecover : ∀ q : ℚ,
      μ (symmDiff {x | Y x ≤ (q : ℝ)} {x | ξ x ≤ Gplus q x}) = 0 := by
    intro q
    have hsub : {x | Y x ≤ (q : ℝ)} ⊆ {x | ξ x ≤ Gplus q x} := by
      intro x hx
      change Y x ≤ (q : ℝ) at hx
      change ξ x ≤ Gplus q x
      calc ξ x ≤ F_right x (Y x) := (hξ_sand x).2
        _ ≤ F_right x (q : ℝ) := hFr_mono x hx
        _ = Gplus q x := hFr_rat x q
    have hsd : symmDiff {x | Y x ≤ (q : ℝ)} {x | ξ x ≤ Gplus q x} =
        {x | ξ x ≤ Gplus q x} \ {x | Y x ≤ (q : ℝ)} := by
      rw [symmDiff_def, Set.sdiff_eq_empty.mpr hsub, Set.empty_union]
    rw [hsd, measure_sdiff hsub (measurableSet_le hY_meas measurable_const).nullMeasurableSet
      (measure_ne_top μ _)]
    have hEq_toReal :
        (μ {x | ξ x ≤ Gplus q x}).toReal = (μ {x | Y x ≤ (q : ℝ)}).toReal := by
      have h1 := measure_inter_le_of_indep_uniform hm hξ_meas hξ_indep_le
        (hGp_meas q) (hGp_bounds q) MeasurableSet.univ
      rw [Set.univ_inter, setIntegral_univ] at h1
      calc (μ {x | ξ x ≤ Gplus q x}).toReal
          = ∫ x, Gplus q x ∂μ := h1
        _ = ∫ x, (μ[indY q | m]) x ∂μ := integral_congr_ae (hGp_ae q)
        _ = ∫ x, indY q x ∂μ := integral_condExp hm
        _ = (μ {x | Y x ≤ (q : ℝ)}).toReal := by
            dsimp only [indY]
            rw [integral_indicator_const _ (measurableSet_le hY_meas measurable_const),
              smul_eq_mul, mul_one, Measure.real]
    have hEq_meas : μ {x | ξ x ≤ Gplus q x} = μ {x | Y x ≤ (q : ℝ)} := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ {x | ξ x ≤ Gplus q x}),
        ← ENNReal.ofReal_toReal (measure_ne_top μ {x | Y x ≤ (q : ℝ)}), hEq_toReal]
    rw [hEq_meas, tsub_self]
  exact ⟨ξ, Gplus, hξ_meas, hξ_bounds, hξ_sym, hGp_meas, hGp_bounds, hGp_sym,
    fun B hB u hu0 hu1 ↦
      ⟨hξ_indep_le B hB u hu0 hu1, hξ_indep_lt B hB u hu0 hu1⟩, hrecover⟩

end LoebRosenblatt

end TauCeti.UniformHypergraph.InducedRemoval
