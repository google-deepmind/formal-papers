/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.RepresentationTheory.Compact.Haar

import PaperLib.MeasureTheory.Group.SteinhausWeil
import TauCeti.RepresentationTheory.Compact.Finite

/-!
# Canonical Borel Haar Probability Measure, Product Disintegration, and Weil's Quotient Formula

On a compact topological group `G` without second-countability assumptions, `borel (A × B)` can be
strictly finer than `(borel A).prod (borel B)` and `borel (G ⧸ N)` need not coincide with
`Quotient.measurableSpace`. Packaging normalized Haar probability measure directly on
`@Measure G (borel G)` as `MeasureTheory.borelHaar G` treats `G`, compact subgroups `H`, products
`A × B` and `Fin n → A`, and quotients `G ⧸ N` uniformly without `[SecondCountableTopology]` or
`[MeasurableSpace]` hypotheses. All results are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `MeasureTheory.borelHaar`: normalized Haar probability measure on `(G, borel G)`.
* `MeasureTheory.iteratedBorelHaarIntegral`: recursive `n`-fold Borel Haar integral on
  `Fin n → A`.

## Main results

* `MeasureTheory.borelHaar_subgroup_of_finiteIndex`,
  `MeasureTheory.borelHaar_subgroup_of_infinite_quotient`,
  `MeasureTheory.borelHaar_subgroup_eq_inv_enatCard`,
  `MeasureTheory.borelHaar_real_subgroup_pos_iff_finiteIndex`,
  `MeasureTheory.enatCard_quotient_eq_iff_borelHaar_real_eq_inv`: closed-subgroup index–volume
  formulas and quotient cardinality bounds.
* `MeasureTheory.map_borelHaar_of_surjective`,
  `MeasureTheory.borelHaar_preimage_of_surjective`,
  `MeasureTheory.integral_borelHaar_comp_of_surjective`,
  `MeasureTheory.map_borelHaar_continuousMulEquiv`,
  `MeasureTheory.integral_borelHaar_comp_continuousMulEquiv`: surjective continuous homomorphism
  pushforward and topological group isomorphism invariance.
* `MeasureTheory.measurable_borelHaar_prod_mk_left`, `MeasureTheory.borelHaar_prod_apply`,
  `MeasureTheory.borelHaar_prod_prod`, `MeasureTheory.borelHaar_prod_eq_prod_apply`,
  `MeasureTheory.integral_borelHaar_prod`, `MeasureTheory.integral_borelHaar_pi_eq_iterated`:
  Radon Fubini disintegration on `A × B` and `Fin n → A`.
* `MeasureTheory.borelHaar_coset_congr`, `MeasureTheory.integral_borelHaar_coset_congr`,
  `MeasureTheory.abs_integral_borelHaar_quotient_le`,
  `MeasureTheory.measurable_borelHaar_quotient_slice`, `MeasureTheory.borelHaar_quotient_apply`,
  `MeasureTheory.measurable_integral_borelHaar_quotient`,
  `MeasureTheory.integral_borelHaar_quotient`: Weil's quotient disintegration formula along
  compact normal subgroups `N ⊴ G`.
* `MeasureTheory.borelHaar_real_evalZeroKer_pi_unitsInt`,
  `MeasureTheory.borelHaar_bot_pi_unitsInt`: non-second-countable witnesses on `ℝ → ℤˣ`.

## References

* E. Hewitt and K. A. Ross, *Abstract Harmonic Analysis*, Vol. I, Springer-Verlag, New York (1979),
  §§18.1–18.2 and §28, doi:10.1007/978-1-4419-8638-2.
* G. B. Folland, *A Course in Abstract Harmonic Analysis*, CRC Press, Boca Raton (2015), §2.6,
  doi:10.1201/b19172.
* A. Weil, *L'intégration dans les groupes topologiques et ses applications*, Hermann, Paris
  (1951).
* K. H. Hofmann and S. A. Morris, *The Structure of Compact Groups*, Walter de Gruyter, Berlin
  (2006), doi:10.1515/9783110199772.
* Rashid Rezaei, Francesco G. Russo, *Bounds for the relative n-th nilpotency degree in compact
  groups*, arXiv:0910.4716 (2009) (source licensed under CC BY 3.0).
-/

public section

open scoped ENNReal NNReal Pointwise Topology
open Filter Function MeasureTheory Set

namespace MeasureTheory

/-! ### 1. Canonical Borel Haar Probability Measure & Bridges -/

section BorelHaar

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- Normalized Haar probability measure on a compact group `G`, defined directly on `borel G`. -/
noncomputable def borelHaar : @Measure G (borel G) :=
  @TauCeti.haarProb G _ _ _ _ (borel G) (@BorelSpace.mk G _ (borel G) rfl)

/-- Explicit unfolding of `borelHaar G` in terms of `TauCeti.haarProb` on `borel G`. -/
theorem borelHaar_def :
    borelHaar G = @TauCeti.haarProb G _ _ _ _ (borel G) (@BorelSpace.mk G _ (borel G) rfl) := by
  rw [borelHaar]

/-- `borelHaar G` is a probability measure on `(G, borel G)`. -/
instance instIsProbabilityMeasureBorelHaar : IsProbabilityMeasure (borelHaar G) :=
  borelHaar_def G ▸
    @TauCeti.isProbabilityMeasure_haarProb G _ _ _ _ (borel G) (@BorelSpace.mk G _ (borel G) rfl)

/-- `borelHaar G` is a left Haar measure on `(G, borel G)`. -/
instance instIsHaarMeasureBorelHaar : @Measure.IsHaarMeasure G _ _ (borel G) (borelHaar G) :=
  borelHaar_def G ▸
    @TauCeti.isHaarMeasure_haarProb G _ _ _ _ (borel G) (@BorelSpace.mk G _ (borel G) rfl)

/-- `borelHaar G` is invariant under left multiplication on `(G, borel G)`. -/
instance instIsMulLeftInvariantBorelHaar :
    @Measure.IsMulLeftInvariant G (borel G) _ (borelHaar G) := by
  let _ : MeasurableSpace G := borel G; infer_instance

/-- `borelHaar G` is invariant under right multiplication on `(G, borel G)`. -/
instance instIsMulRightInvariantBorelHaar :
    @Measure.IsMulRightInvariant G (borel G) _ (borelHaar G) :=
  borelHaar_def G ▸
    @TauCeti.isMulRightInvariant_haarProb G _ _ _ _ (borel G) (@BorelSpace.mk G _ (borel G) rfl)

/-- `borelHaar G` is invariant under group inversion on `(G, borel G)`. -/
instance instIsInvInvariantBorelHaar :
    @Measure.IsInvInvariant G (borel G) _ (borelHaar G) :=
  borelHaar_def G ▸
    @TauCeti.isInvInvariant_haarProb G _ _ _ _ (borel G) (@BorelSpace.mk G _ (borel G) rfl)

/-- `borelHaar G` is regular on `(G, borel G)`. -/
instance instRegularBorelHaar : @Measure.Regular G (borel G) _ (borelHaar G) := by
  let _ : MeasurableSpace G := borel G; have : BorelSpace G := ⟨rfl⟩; infer_instance

/-- `borelHaar G` is inner regular with respect to compact sets on `(G, borel G)`. -/
instance instInnerRegularBorelHaar : @Measure.InnerRegular G (borel G) _ (borelHaar G) := by
  let _ : MeasurableSpace G := borel G; have : BorelSpace G := ⟨rfl⟩; infer_instance

variable {G}

/-- The total real Borel Haar measure of `G` is `1`. -/
theorem borelHaar_real_univ : (borelHaar G).real Set.univ = 1 := probReal_univ

/-- The real Borel Haar measure of any subset `s ⊆ G` is nonnegative. -/
theorem borelHaar_real_nonneg (s : Set G) : 0 ≤ (borelHaar G).real s := measureReal_nonneg

/-- The real Borel Haar measure of any subset `s ⊆ G` is at most `1`. -/
theorem borelHaar_real_le_one (s : Set G) : (borelHaar G).real s ≤ 1 := by
  let _ : MeasurableSpace G := borel G; simp

/-- Left-translation preimage invariance of `borelHaar G`. -/
theorem borelHaar_preimage_mul (g : G) (s : Set G) :
    borelHaar G ((g * ·) ⁻¹' s) = borelHaar G s := by
  let _ : MeasurableSpace G := borel G; have : BorelSpace G := ⟨rfl⟩
  exact measure_preimage_mul (borelHaar G) g s

/-- Right-translation preimage invariance of `borelHaar G`. -/
theorem borelHaar_preimage_mul_right (g : G) (s : Set G) :
    borelHaar G ((· * g) ⁻¹' s) = borelHaar G s := by
  let _ : MeasurableSpace G := borel G; have : BorelSpace G := ⟨rfl⟩
  exact measure_preimage_mul_right (borelHaar G) g s

/-- Left-translation image invariance of `borelHaar G`. -/
theorem borelHaar_mul_left (g : G) (s : Set G) : borelHaar G ((g * ·) '' s) = borelHaar G s := by
  rw [image_mul_left, borelHaar_preimage_mul]

/-- Right-translation image invariance of `borelHaar G`. -/
theorem borelHaar_mul_right (g : G) (s : Set G) : borelHaar G ((· * g) '' s) = borelHaar G s := by
  rw [image_mul_right, borelHaar_preimage_mul_right]

/-- Group-inversion invariance of `borelHaar G`. -/
theorem borelHaar_inv (s : Set G) : borelHaar G s⁻¹ = borelHaar G s := by
  let _ : MeasurableSpace G := borel G; have : BorelSpace G := ⟨rfl⟩
  rw [← Measure.inv_apply, Measure.inv_eq_self]

/-- Left-translation preimage invariance of `(borelHaar G).real`. -/
theorem borelHaar_real_preimage_mul (g : G) (s : Set G) :
    (borelHaar G).real ((g * ·) ⁻¹' s) = (borelHaar G).real s := by
  simp [Measure.real, borelHaar_preimage_mul]

/-- Right-translation preimage invariance of `(borelHaar G).real`. -/
theorem borelHaar_real_preimage_mul_right (g : G) (s : Set G) :
    (borelHaar G).real ((· * g) ⁻¹' s) = (borelHaar G).real s := by
  simp [Measure.real, borelHaar_preimage_mul_right]

/-- Left-translation image invariance of `(borelHaar G).real`. -/
theorem borelHaar_real_mul_left (g : G) (s : Set G) :
    (borelHaar G).real ((g * ·) '' s) = (borelHaar G).real s := by
  simp [Measure.real, borelHaar_preimage_mul]

/-- Right-translation image invariance of `(borelHaar G).real`. -/
theorem borelHaar_real_mul_right (g : G) (s : Set G) :
    (borelHaar G).real ((· * g) '' s) = (borelHaar G).real s := by
  simp [Measure.real, borelHaar_preimage_mul_right]

/-- Group-inversion invariance of `(borelHaar G).real`. -/
theorem borelHaar_real_inv (s : Set G) : (borelHaar G).real s⁻¹ = (borelHaar G).real s := by
  simp [Measure.real, borelHaar_inv]

private lemma lintegral_borelHaar_mul_left (g : G) (f : G → ℝ≥0∞) :
    (∫⁻ x, f (g * x) ∂borelHaar G) = ∫⁻ x, f x ∂borelHaar G := by
  let _ : MeasurableSpace G := borel G; have : BorelSpace G := ⟨rfl⟩
  exact lintegral_mul_left_eq_self f g

private lemma integral_borelHaar_mul_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : G) (f : G → E) : (∫ x, f (g * x) ∂borelHaar G) = ∫ x, f x ∂borelHaar G := by
  let _ : MeasurableSpace G := borel G; have : BorelSpace G := ⟨rfl⟩
  exact integral_mul_left_eq_self f g

/-- Bridge identifying `borelHaar G s` with `TauCeti.haarProb G s` under `[BorelSpace G]`. -/
theorem borelHaar_apply_eq_haarProb [m : MeasurableSpace G] [h : BorelSpace G] (s : Set G) :
    borelHaar G s = TauCeti.haarProb G s := by obtain ⟨rfl⟩ := h; rfl

/-- Bridge identifying `(borelHaar G).real s` with `(TauCeti.haarProb G).real s` under
`[BorelSpace G]`. -/
theorem borelHaar_real_apply_eq_haarProb [m : MeasurableSpace G] [h : BorelSpace G] (s : Set G) :
    (borelHaar G).real s = (TauCeti.haarProb G).real s := by obtain ⟨rfl⟩ := h; rfl

/-- Bridge identifying Lebesgue integration against `borelHaar G` and `TauCeti.haarProb G` under
`[BorelSpace G]`. -/
theorem lintegral_borelHaar_eq_haarProb [m : MeasurableSpace G] [h : BorelSpace G]
    (f : G → ℝ≥0∞) : (∫⁻ g, f g ∂borelHaar G) = ∫⁻ g, f g ∂TauCeti.haarProb G := by
  obtain ⟨rfl⟩ := h; rfl

/-- Bridge identifying Bochner integration against `borelHaar G` and `TauCeti.haarProb G` under
`[BorelSpace G]`. -/
theorem integral_borelHaar_eq_haarProb [m : MeasurableSpace G] [h : BorelSpace G]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : G → E) :
    (∫ g, f g ∂borelHaar G) = ∫ g, f g ∂TauCeti.haarProb G := by obtain ⟨rfl⟩ := h; rfl

end BorelHaar

section FiniteDiscrete

variable {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G] [Finite G]

/-- On a finite discrete group, `borelHaar G s = (s.ncard : ℝ≥0∞) / Nat.card G`. -/
theorem borelHaar_apply_of_discrete (s : Set G) :
    borelHaar G s = (s.ncard : ℝ≥0∞) / Nat.card G := by
  let _ : MeasurableSpace G := borel G; have : BorelSpace G := ⟨rfl⟩
  rw [borelHaar_apply_eq_haarProb, TauCeti.haarProb_apply]

/-- On a finite discrete group, `(borelHaar G).real s = (s.ncard : ℝ) / Nat.card G`. -/
theorem borelHaar_real_apply_of_discrete (s : Set G) :
    (borelHaar G).real s = (s.ncard : ℝ) / Nat.card G := by
  let _ : MeasurableSpace G := borel G; have : BorelSpace G := ⟨rfl⟩
  rw [borelHaar_real_apply_eq_haarProb, TauCeti.haarProb_real_apply]

end FiniteDiscrete

/-! ### 2. Closed-Subgroup Index–Volume Formulas -/

section SubgroupIndex

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- A closed finite-index subgroup `H ≤ G` has Borel Haar measure `(H.index : ℝ≥0∞)⁻¹`. -/
theorem borelHaar_subgroup_of_finiteIndex (H : Subgroup G) (hH : IsClosed (H : Set G))
    [H.FiniteIndex] : borelHaar G (H : Set G) = (H.index : ℝ≥0∞)⁻¹ := by
  let _ : MeasurableSpace G := borel G; have : BorelSpace G := ⟨rfl⟩
  have : T1Space (G ⧸ H) := QuotientGroup.t1Space_iff.mpr hH
  have : Finite (G ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  have hpos : 0 < borelHaar G (H : Set G) :=
    (QuotientGroup.discreteTopology_iff.mp inferInstance).measure_pos (borelHaar G) ⟨1, H.one_mem⟩
  have huniv := haar_univ_eq_index_mul_of_compactSpace (borelHaar G) H
    hH.measurableSet.nullMeasurableSet hpos
  rw [measure_univ] at huniv
  exact ENNReal.eq_inv_of_mul_eq_one_left (mul_comm (H.index : ℝ≥0∞) _ ▸ huniv.symm)

/-- A closed finite-index subgroup `H ≤ G` has real Borel Haar measure `(H.index : ℝ)⁻¹`. -/
theorem borelHaar_real_subgroup_of_finiteIndex (H : Subgroup G) (hH : IsClosed (H : Set G))
    [H.FiniteIndex] : (borelHaar G).real (H : Set G) = (H.index : ℝ)⁻¹ := by
  simp [Measure.real, borelHaar_subgroup_of_finiteIndex H hH]

private lemma borelHaar_subgroup_of_not_finiteIndex (H : Subgroup G) (hH : IsClosed (H : Set G))
    (hinf : ¬ H.FiniteIndex) : borelHaar G (H : Set G) = 0 := by
  let _ : MeasurableSpace G := borel G; have : BorelSpace G := ⟨rfl⟩
  by_contra hne
  exact hinf (finiteIndex_subgroup_of_compactSpace_nullMeasurableSet_haar_pos (borelHaar G) H
    hH.measurableSet.nullMeasurableSet (pos_iff_ne_zero.mpr hne))

/-- If `G ⧸ H` is infinite and `H` is closed in `G`, then `borelHaar G H = 0`. -/
theorem borelHaar_subgroup_of_infinite_quotient (H : Subgroup G) (hH : IsClosed (H : Set G))
    [Infinite (G ⧸ H)] : borelHaar G (H : Set G) = 0 :=
  borelHaar_subgroup_of_not_finiteIndex H hH fun hfin ↦
    @not_finite (G ⧸ H) _ (@Subgroup.finite_quotient_of_finiteIndex _ _ H hfin)

/-- If `G ⧸ H` is infinite and `H` is closed in `G`, then `(borelHaar G).real H = 0`. -/
theorem borelHaar_real_subgroup_of_infinite_quotient (H : Subgroup G) (hH : IsClosed (H : Set G))
    [Infinite (G ⧸ H)] : (borelHaar G).real (H : Set G) = 0 := by
  simp [Measure.real, borelHaar_subgroup_of_infinite_quotient H hH]

/-- Unified index–volume formula `borelHaar G H = (ENat.card (G ⧸ H) : ℝ≥0∞)⁻¹`. -/
theorem borelHaar_subgroup_eq_inv_enatCard (H : Subgroup G) (hH : IsClosed (H : Set G)) :
    borelHaar G (H : Set G) = ((ENat.card (G ⧸ H) : ℕ∞) : ℝ≥0∞)⁻¹ := by
  rcases finite_or_infinite (G ⧸ H) with _ | _
  · have : H.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    rw [borelHaar_subgroup_of_finiteIndex H hH, ENat.card_eq_coe_natCard (G ⧸ H),
      ← Subgroup.index_eq_card]; simp
  · rw [borelHaar_subgroup_of_infinite_quotient H hH, ENat.card_eq_top_of_infinite]; simp

/-- A closed subgroup `H ≤ G` has positive real Borel Haar measure iff `H.FiniteIndex`. -/
theorem borelHaar_real_subgroup_pos_iff_finiteIndex (H : Subgroup G) (hH : IsClosed (H : Set G)) :
    0 < (borelHaar G).real (H : Set G) ↔ H.FiniteIndex := by
  refine ⟨fun hpos ↦ ?_, fun _ ↦ ?_⟩
  · by_contra hinf; simp [Measure.real, borelHaar_subgroup_of_not_finiteIndex H hH hinf] at hpos
  · have : Finite (G ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
    rw [borelHaar_real_subgroup_of_finiteIndex H hH]
    exact inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite))

/-- If `n ≠ 0` and `n ≤ ENat.card (G ⧸ H)` for closed `H ≤ G`, then
`(borelHaar G).real H ≤ 1 / n`. -/
theorem borelHaar_real_subgroup_le_inv_of_le_enatCard (H : Subgroup G)
    (hH : IsClosed (H : Set G)) {n : ℕ} (hn : n ≠ 0) (hle : (n : ℕ∞) ≤ ENat.card (G ⧸ H)) :
    (borelHaar G).real (H : Set G) ≤ 1 / (n : ℝ) := by
  have hle_enn : (n : ℝ≥0∞) ≤ ((ENat.card (G ⧸ H) : ℕ∞) : ℝ≥0∞) := by exact_mod_cast hle
  have hinv : borelHaar G (H : Set G) ≤ (n : ℝ≥0∞)⁻¹ :=
    borelHaar_subgroup_eq_inv_enatCard H hH ▸ ENNReal.inv_le_inv.mpr hle_enn
  simpa [Measure.real, one_div] using
    ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hn)) hinv

/-- If `ENat.card (G ⧸ H) ≤ n` for closed `H ≤ G`, then `1 / n ≤ (borelHaar G).real H`. -/
theorem inv_le_borelHaar_real_subgroup_of_enatCard_le (H : Subgroup G)
    (hH : IsClosed (H : Set G)) {n : ℕ} (hle : ENat.card (G ⧸ H) ≤ (n : ℕ∞)) :
    1 / (n : ℝ) ≤ (borelHaar G).real (H : Set G) := by
  let _ : MeasurableSpace G := borel G
  have hle_enn : ((ENat.card (G ⧸ H) : ℕ∞) : ℝ≥0∞) ≤ (n : ℝ≥0∞) := by exact_mod_cast hle
  have hinv : (n : ℝ≥0∞)⁻¹ ≤ borelHaar G (H : Set G) :=
    borelHaar_subgroup_eq_inv_enatCard H hH ▸ ENNReal.inv_le_inv.mpr hle_enn
  simpa [Measure.real, one_div] using ENNReal.toReal_mono (measure_ne_top (borelHaar G) _) hinv

/-- For `n ≠ 0`, `ENat.card (G ⧸ H) = n` iff `(borelHaar G).real H = 1 / n`. -/
theorem enatCard_quotient_eq_iff_borelHaar_real_eq_inv (H : Subgroup G)
    (hH : IsClosed (H : Set G)) {n : ℕ} (hn : n ≠ 0) :
    ENat.card (G ⧸ H) = (n : ℕ∞) ↔ (borelHaar G).real (H : Set G) = 1 / (n : ℝ) := by
  refine ⟨fun heq ↦ le_antisymm (borelHaar_real_subgroup_le_inv_of_le_enatCard H hH hn heq.ge)
    (inv_le_borelHaar_real_subgroup_of_enatCard_le H hH heq.le), fun heq ↦ ?_⟩
  have hpos : 0 < (borelHaar G).real (H : Set G) := by
    rw [heq, one_div]; exact inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
  have : H.FiniteIndex := (borelHaar_real_subgroup_pos_iff_finiteIndex H hH).mp hpos
  have : Finite (G ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  rw [borelHaar_real_subgroup_of_finiteIndex H hH, one_div, inv_inj, Nat.cast_inj] at heq
  rw [ENat.card_eq_coe_natCard (G ⧸ H), ← Subgroup.index_eq_card, heq]

/-- Under `[BorelSpace G]`, a closed subgroup `H ≤ G` has `TauCeti.haarProb G H` equal to
`(ENat.card (G ⧸ H) : ℝ≥0∞)⁻¹`. -/
theorem haarProb_subgroup_eq_inv_enatCard [MeasurableSpace G] [BorelSpace G] (H : Subgroup G)
    (hH : IsClosed (H : Set G)) :
    TauCeti.haarProb G (H : Set G) = ((ENat.card (G ⧸ H) : ℕ∞) : ℝ≥0∞)⁻¹ := by
  rw [← borelHaar_apply_eq_haarProb, borelHaar_subgroup_eq_inv_enatCard H hH]

/-- Under `[BorelSpace G]`, a closed subgroup `H ≤ G` has positive real `TauCeti.haarProb`
measure iff `H.FiniteIndex`. -/
theorem haarProb_real_subgroup_pos_iff_finiteIndex [MeasurableSpace G] [BorelSpace G]
    (H : Subgroup G) (hH : IsClosed (H : Set G)) :
    0 < (TauCeti.haarProb G).real (H : Set G) ↔ H.FiniteIndex := by
  rw [← borelHaar_real_apply_eq_haarProb, borelHaar_real_subgroup_pos_iff_finiteIndex H hH]

end SubgroupIndex

/-! ### 3. Surjective Continuous Homomorphism Pushforward & Isomorphisms -/

section Pushforward

variable {G Q : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q]

/-- Pushing `borelHaar G` along a surjective continuous homomorphism gives `borelHaar Q`. -/
theorem map_borelHaar_of_surjective (φ : G →* Q) (hφ_cont : Continuous φ)
    (hφ_surj : Surjective φ) :
    @Measure.map G Q (borel G) (borel Q) φ (borelHaar G) = borelHaar Q := by
  let _ : MeasurableSpace G := borel G; have : BorelSpace G := ⟨rfl⟩
  let _ : MeasurableSpace Q := borel Q; have : BorelSpace Q := ⟨rfl⟩
  have := isMulLeftInvariant_map (μ := borelHaar G) φ.toMulHom hφ_cont.measurable hφ_surj
  exact Measure.isMulLeftInvariant_eq_of_measure_univ_eq _ _ (by
    rw [Measure.map_apply hφ_cont.measurable .univ, preimage_univ, measure_univ, measure_univ])

/-- Preimage measure preservation of `borelHaar` under a surjective continuous homomorphism. -/
theorem borelHaar_preimage_of_surjective (φ : G →* Q) (hφ_cont : Continuous φ)
    (hφ_surj : Surjective φ) {s : Set Q} (hs : @MeasurableSet Q (borel Q) s) :
    borelHaar G (φ ⁻¹' s) = borelHaar Q s := by
  let _ : MeasurableSpace G := borel G; have : BorelSpace G := ⟨rfl⟩
  let _ : MeasurableSpace Q := borel Q; have : BorelSpace Q := ⟨rfl⟩
  rw [← Measure.map_apply hφ_cont.measurable hs, map_borelHaar_of_surjective φ hφ_cont hφ_surj]

/-- Real-valued preimage measure preservation of `borelHaar` under a surjective continuous
homomorphism. -/
theorem borelHaar_real_preimage_of_surjective (φ : G →* Q) (hφ_cont : Continuous φ)
    (hφ_surj : Surjective φ) {s : Set Q} (hs : @MeasurableSet Q (borel Q) s) :
    (borelHaar G).real (φ ⁻¹' s) = (borelHaar Q).real s := by
  simp [Measure.real, borelHaar_preimage_of_surjective φ hφ_cont hφ_surj hs]

/-- Change of variables for Bochner integration along a surjective continuous homomorphism. -/
theorem integral_borelHaar_comp_of_surjective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : G →* Q) (hφ_cont : Continuous φ) (hφ_surj : Surjective φ) {f : Q → E}
    (hf : @AEStronglyMeasurable Q E _ (borel Q) (borel Q) f (borelHaar Q)) :
    (∫ g, f (φ g) ∂borelHaar G) = ∫ q, f q ∂borelHaar Q := by
  let _ : MeasurableSpace G := borel G; have : BorelSpace G := ⟨rfl⟩
  let _ : MeasurableSpace Q := borel Q; have : BorelSpace Q := ⟨rfl⟩
  rw [← map_borelHaar_of_surjective φ hφ_cont hφ_surj] at hf ⊢
  exact (integral_map hφ_cont.measurable.aemeasurable hf).symm

/-- Change of variables for Borel-measurable real functions along a surjective continuous
homomorphism. -/
theorem integral_borelHaar_real_comp_of_surjective (φ : G →* Q) (hφ_cont : Continuous φ)
    (hφ_surj : Surjective φ) {f : Q → ℝ} (hf : @Measurable Q ℝ (borel Q) _ f) :
    (∫ g, f (φ g) ∂borelHaar G) = ∫ q, f q ∂borelHaar Q := by
  let _ : MeasurableSpace Q := borel Q
  exact integral_borelHaar_comp_of_surjective φ hφ_cont hφ_surj hf.aestronglyMeasurable

/-- Pushforward invariance of `borelHaar` under `e : G ≃ₜ* Q`. -/
theorem map_borelHaar_continuousMulEquiv (e : G ≃ₜ* Q) :
    @Measure.map G Q (borel G) (borel Q) e (borelHaar G) = borelHaar Q :=
  map_borelHaar_of_surjective e.toMonoidHom e.continuous e.surjective

/-- Preimage invariance of `borelHaar` on arbitrary subsets under `e : G ≃ₜ* Q`. -/
theorem borelHaar_preimage_continuousMulEquiv (e : G ≃ₜ* Q) (s : Set Q) :
    borelHaar G (e ⁻¹' s) = borelHaar Q s := by
  let _ : MeasurableSpace G := borel G; have : BorelSpace G := ⟨rfl⟩
  let _ : MeasurableSpace Q := borel Q; have : BorelSpace Q := ⟨rfl⟩
  exact map_borelHaar_continuousMulEquiv e ▸ (e.toHomeomorph.toMeasurableEquiv.map_apply s).symm

/-- Real-valued preimage invariance of `borelHaar` on arbitrary subsets under `e : G ≃ₜ* Q`. -/
theorem borelHaar_real_preimage_continuousMulEquiv (e : G ≃ₜ* Q) (s : Set Q) :
    (borelHaar G).real (e ⁻¹' s) = (borelHaar Q).real s := by
  simp [Measure.real, borelHaar_preimage_continuousMulEquiv]

/-- Bochner integral invariance under `e : G ≃ₜ* Q` for arbitrary integrands `f : Q → E`. -/
theorem integral_borelHaar_comp_continuousMulEquiv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (e : G ≃ₜ* Q) (f : Q → E) :
    (∫ g, f (e g) ∂borelHaar G) = ∫ q, f q ∂borelHaar Q := by
  let _ : MeasurableSpace G := borel G; have : BorelSpace G := ⟨rfl⟩
  let _ : MeasurableSpace Q := borel Q; have : BorelSpace Q := ⟨rfl⟩
  exact map_borelHaar_continuousMulEquiv e ▸
    (integral_map_equiv e.toHomeomorph.toMeasurableEquiv f).symm

end Pushforward

/-! ### 4. Radon Fubini Disintegration on `A × B` and `Fin n → A` -/

section SliceDisintegrationEngine

private lemma measurableSet_borel_preimage {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    {s : Set Z} (hs : @MeasurableSet Z (borel Z) s) {f : X → Z} (hf : Continuous f) :
    @MeasurableSet X (borel X) (f ⁻¹' s) := by
  let _ : MeasurableSpace X := borel X; have : BorelSpace X := ⟨rfl⟩
  let _ : MeasurableSpace Z := borel Z; have : BorelSpace Z := ⟨rfl⟩; exact hf.measurable hs

private lemma measurable_borel_comp_continuous {X Z W : Type*} [TopologicalSpace X]
    [TopologicalSpace Z] [MeasurableSpace W] {g : Z → W}
    (hg : @Measurable Z W (borel Z) _ g) {f : X → Z} (hf : Continuous f) :
    @Measurable X W (borel X) _ (g ∘ f) := by
  let _ : MeasurableSpace X := borel X; have : BorelSpace X := ⟨rfl⟩
  let _ : MeasurableSpace Z := borel Z; have : BorelSpace Z := ⟨rfl⟩; exact hg.comp hf.measurable

private lemma measurable_slice_apply {Q Y Z : Type*} [TopologicalSpace Q] [TopologicalSpace Y]
    [TopologicalSpace Z] (μY : @Measure Y (borel Y)) [IsProbabilityMeasure μY] (Φ : Q → Y → Z)
    (hΦ : ∀ q, Continuous (Φ q))
    (hopen : ∀ ⦃U : Set Z⦄, IsOpen U → LowerSemicontinuous (fun q ↦ μY (Φ q ⁻¹' U)))
    {E : Set Z} (hE : @MeasurableSet Z (borel Z) E) :
    @Measurable Q ℝ≥0∞ (borel Q) _ (fun q ↦ μY (Φ q ⁻¹' E)) := by
  let _ : MeasurableSpace Q := borel Q; have : BorelSpace Q := ⟨rfl⟩
  let _ : MeasurableSpace Y := borel Y
  let _ : MeasurableSpace Z := borel Z; have : BorelSpace Z := ⟨rfl⟩
  refine MeasurableSpace.induction_on_inter rfl isPiSystem_isOpen (by simp [measurable_const])
    (fun U hU ↦ (hopen hU).measurable) (fun S hS ih ↦ ?_) (fun f hdisj hmeas ih ↦ ?_) E hE
  · exact (funext fun q ↦ prob_compl_eq_one_sub (μ := μY)
      (measurableSet_borel_preimage hS (hΦ q))) ▸ measurable_const.sub ih
  · have hu : (fun q ↦ μY (Φ q ⁻¹' ⋃ n, f n)) = fun q ↦ ∑' n, μY (Φ q ⁻¹' f n) :=
      funext fun q ↦ by
        rw [preimage_iUnion]
        exact measure_iUnion (hdisj.mono fun _ _ hij ↦ hij.preimage (Φ q))
          fun n ↦ measurableSet_borel_preimage (hmeas n) (hΦ q)
    exact hu ▸ Measurable.tsum ih

private lemma borelHaar_eq_lintegral_slice {Q Y Z : Type*} [Group Q] [TopologicalSpace Q]
    [IsTopologicalGroup Q] [CompactSpace Q] [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y]
    [CompactSpace Y] [Group Z] [TopologicalSpace Z] [IsTopologicalGroup Z] [CompactSpace Z]
    (Φ : Q → Y → Z) (hΦ : ∀ q, Continuous (Φ q))
    (hopen : ∀ ⦃U : Set Z⦄, IsOpen U → LowerSemicontinuous (fun q ↦ borelHaar Y (Φ q ⁻¹' U)))
    (hinv : ∀ (z : Z) (S : Set Z), ∃ q₀ : Q, ∀ q : Q,
      borelHaar Y (Φ q ⁻¹' ((z * ·) ⁻¹' S)) = borelHaar Y (Φ (q₀ * q) ⁻¹' S))
    {E : Set Z} (hE : @MeasurableSet Z (borel Z) E) :
    borelHaar Z E = ∫⁻ q, borelHaar Y (Φ q ⁻¹' E) ∂borelHaar Q := by
  let _ : MeasurableSpace Q := borel Q; let _ : MeasurableSpace Y := borel Y
  let mZ : MeasurableSpace Z := borel Z; have : @BorelSpace Z _ mZ := ⟨rfl⟩
  -- Step 1: define the slice-integrated Borel measure `ν` on `Z`.
  let ν : Measure Z := Measure.ofMeasurable
    (fun S _ ↦ ∫⁻ q, borelHaar Y (Φ q ⁻¹' S) ∂borelHaar Q) (by simp) fun f hf hdisj ↦ by
      have hu : ∀ q, borelHaar Y (Φ q ⁻¹' ⋃ i, f i) = ∑' i, borelHaar Y (Φ q ⁻¹' f i) :=
        fun q ↦ by
          rw [preimage_iUnion]
          exact measure_iUnion (hdisj.mono fun _ _ hij ↦ hij.preimage (Φ q))
            fun i ↦ measurableSet_borel_preimage (hf i) (hΦ q)
      exact (lintegral_congr hu).trans (lintegral_tsum fun i ↦
        (measurable_slice_apply (borelHaar Y) Φ hΦ hopen (hf i)).aemeasurable)
  -- Step 2: verify left invariance and total mass `1`, then identify `ν = borelHaar Z`.
  have hν_inv : ν.IsMulLeftInvariant := ⟨fun z ↦ Measure.ext fun S hS ↦ by
    obtain ⟨q₀, hq₀⟩ := hinv z S
    rw [Measure.map_apply (measurable_const_mul z) hS,
      Measure.ofMeasurable_apply _ (hS.preimage (measurable_const_mul z)),
      Measure.ofMeasurable_apply _ hS]
    exact (lintegral_congr hq₀).trans
      (lintegral_borelHaar_mul_left q₀ fun q ↦ borelHaar Y (Φ q ⁻¹' S))⟩
  have hν_eq : ν = borelHaar Z := Measure.isMulLeftInvariant_eq_of_measure_univ_eq ν
    (borelHaar Z) (by rw [Measure.ofMeasurable_apply _ .univ]; simp)
  exact hν_eq ▸ Measure.ofMeasurable_apply E hE

private lemma slice_lintegral_disintegration {Q Y Z : Type*} [MeasurableSpace Q]
    [MeasurableSpace Y] [MeasurableSpace Z] (μQ : Measure Q) (μY : Measure Y) (μZ : Measure Z)
    (Φ : Q → Y → Z) (hΦ : ∀ q, Measurable (Φ q))
    (hmeas : ∀ ⦃E : Set Z⦄, MeasurableSet E → Measurable (fun q ↦ μY (Φ q ⁻¹' E)))
    (happly : ∀ ⦃E : Set Z⦄, MeasurableSet E → μZ E = ∫⁻ q, μY (Φ q ⁻¹' E) ∂μQ)
    {f : Z → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun q ↦ ∫⁻ y, f (Φ q y) ∂μY) ∧
      (∫⁻ z, f z ∂μZ) = ∫⁻ q, (∫⁻ y, f (Φ q y) ∂μY) ∂μQ := by
  refine Measurable.ennreal_induction (motive := fun g ↦
    Measurable (fun q ↦ ∫⁻ y, g (Φ q y) ∂μY) ∧ (∫⁻ z, g z ∂μZ) = ∫⁻ q, (∫⁻ y, g (Φ q y) ∂μY) ∂μQ)
    (fun c E hE ↦ ?_) (fun g₁ g₂ _ hg₁ _ ih₁ ih₂ ↦ ?_) (fun g hg hmono ih ↦ ?_) hf
  · have hc : (fun q ↦ ∫⁻ y, E.indicator (fun _ ↦ c) (Φ q y) ∂μY) =
        fun q ↦ c * μY (Φ q ⁻¹' E) := funext fun q ↦ by
      simp_rw [← indicator_comp_right (Φ q)]; exact lintegral_indicator_const ((hΦ q) hE) c
    rw [hc]; exact ⟨measurable_const.mul (hmeas hE), by
      rw [lintegral_indicator_const hE c, happly hE, lintegral_const_mul c (hmeas hE)]⟩
  · have ha : (fun q ↦ ∫⁻ y, (g₁ + g₂) (Φ q y) ∂μY) =
        fun q ↦ (∫⁻ y, g₁ (Φ q y) ∂μY) + ∫⁻ y, g₂ (Φ q y) ∂μY :=
      funext fun q ↦ lintegral_add_left (hg₁.comp (hΦ q)) (g₂ ∘ Φ q)
    rw [ha]; refine ⟨ih₁.1.add ih₂.1, ?_⟩
    change (∫⁻ z, g₁ z + g₂ z ∂μZ) = _
    rw [lintegral_add_left hg₁ g₂, ih₁.2, ih₂.2, ← lintegral_add_left ih₁.1]
  · have hs : (fun q ↦ ∫⁻ y, (⨆ n, g n (Φ q y)) ∂μY) = fun q ↦ ⨆ n, ∫⁻ y, g n (Φ q y) ∂μY :=
      funext fun q ↦ lintegral_iSup (fun n ↦ (hg n).comp (hΦ q)) fun m n hmn y ↦ hmono hmn (Φ q y)
    rw [hs, lintegral_iSup hg hmono]; refine ⟨Measurable.iSup fun n ↦ (ih n).1, ?_⟩
    rw [lintegral_iSup (fun n ↦ (ih n).1) fun m n hmn q ↦
      lintegral_mono fun y ↦ hmono hmn (Φ q y)]
    exact iSup_congr fun n ↦ (ih n).2

private lemma slice_integral_disintegration {Q Y Z : Type*} [MeasurableSpace Q]
    [MeasurableSpace Y] [MeasurableSpace Z] (μQ : Measure Q) (μY : Measure Y) (μZ : Measure Z)
    [IsProbabilityMeasure μQ] [IsProbabilityMeasure μY] [IsProbabilityMeasure μZ]
    (Φ : Q → Y → Z) (hΦ : ∀ q, Measurable (Φ q))
    (hmeas : ∀ ⦃E : Set Z⦄, MeasurableSet E → Measurable (fun q ↦ μY (Φ q ⁻¹' E)))
    (happly : ∀ ⦃E : Set Z⦄, MeasurableSet E → μZ E = ∫⁻ q, μY (Φ q ⁻¹' E) ∂μQ)
    {f : Z → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ z, |f z| ≤ C) :
    Measurable (fun q ↦ ∫ y, f (Φ q y) ∂μY) ∧
      (∫ z, f z ∂μZ) = ∫ q, (∫ y, f (Φ q y) ∂μY) ∂μQ := by
  -- Step 1: shift `f` by `M = max C 0` to obtain a bounded nonnegative `ℝ≥0∞`-valued integrand.
  let M : ℝ := max C 0
  have h0 : ∀ z, 0 ≤ f z + M := fun z ↦ by
    have := neg_abs_le (f z); have := (hC z).trans (le_max_left C 0); linarith
  have hle : ∀ z, f z + M ≤ 2 * M := fun z ↦ by
    have := (le_abs_self (f z)).trans ((hC z).trans (le_max_left C 0)); linarith
  let G : Z → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (f z + M)
  have hG : Measurable G := (hf.add_const M).ennreal_ofReal
  obtain ⟨hmeas_l, heq_l⟩ := slice_lintegral_disintegration μQ μY μZ Φ hΦ hmeas happly hG
  have hlint_le : ∀ q, (∫⁻ y, G (Φ q y) ∂μY) ≤ ENNReal.ofReal (2 * M) := fun q ↦
    (lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal (hle _)).trans_eq (by simp)
  -- Step 2: establish integrability and relate Bochner integrals to `toReal` of `lintegral`.
  have hf_Z : Integrable f μZ := Integrable.of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun z ↦ by simpa [Real.norm_eq_abs] using hC z)
  have hf_Y : ∀ q, Integrable (fun y ↦ f (Φ q y)) μY := fun q ↦
    Integrable.of_bound (hf.comp (hΦ q)).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun y ↦ by simpa [Real.norm_eq_abs] using hC (Φ q y))
  have hslice_eq : ∀ q, (∫ y, f (Φ q y) ∂μY) = (∫⁻ y, G (Φ q y) ∂μY).toReal - M := fun q ↦ by
    have h1 : (∫ y, (f (Φ q y) + M) ∂μY) = (∫⁻ y, G (Φ q y) ∂μY).toReal := by
      rw [← (funext fun y ↦ ENNReal.toReal_ofReal (h0 _) : (fun y ↦ (G (Φ q y)).toReal) = _)]
      exact integral_toReal (hG.comp (hΦ q)).aemeasurable
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)
    rw [integral_add (hf_Y q) (integrable_const M), integral_const, probReal_univ, one_smul] at h1
    linarith
  -- Step 3: deduce slice measurability and compare the total integral with the iterated integral.
  refine ⟨(funext hslice_eq) ▸ hmeas_l.ennreal_toReal.sub_const M, ?_⟩
  have hZ_eq : (∫ z, f z ∂μZ) + M = (∫⁻ z, G z ∂μZ).toReal := by
    rw [← (by simp : ∫ _ : Z, M ∂μZ = M), ← integral_add hf_Z (integrable_const M),
      ← (funext fun z ↦ ENNReal.toReal_ofReal (h0 z) : (fun z ↦ (G z).toReal) = _)]
    exact integral_toReal hG.aemeasurable
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)
  have hQ_int : Integrable (fun q ↦ (∫⁻ y, G (Φ q y) ∂μY).toReal) μQ :=
    Integrable.of_bound hmeas_l.ennreal_toReal.aestronglyMeasurable (2 * M)
      (Filter.Eventually.of_forall fun q ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg,
          ← ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * M)]
        exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (hlint_le q))
  have hQ_eq : (∫ q, (∫ y, f (Φ q y) ∂μY) ∂μQ) = (∫⁻ z, G z ∂μZ).toReal - M := by
    rw [funext hslice_eq, integral_sub hQ_int (integrable_const M), heq_l,
      integral_toReal hmeas_l.aemeasurable
        (Filter.Eventually.of_forall fun q ↦ (hlint_le q).trans_lt ENNReal.ofReal_lt_top)]
    simp
  linarith

end SliceDisintegrationEngine

section ProductSliceMeasurable

variable {A B : Type*} [TopologicalSpace A] [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
  [CompactSpace B]

private lemma lowerSemicontinuous_borelHaar_prod_mk_left {U : Set (A × B)} (hU : IsOpen U) :
    LowerSemicontinuous (fun a : A ↦ borelHaar B {b : B | (a, b) ∈ U}) := by
  let _ : MeasurableSpace B := borel B; have : BorelSpace B := ⟨rfl⟩
  rw [lowerSemicontinuous_iff_isOpen_preimage]; intro y; rw [isOpen_iff_mem_nhds]; intro a₀ ha₀
  obtain ⟨K, hKU, hK, hyK⟩ :=
    (hU.preimage (Continuous.prodMk_right a₀)).exists_lt_isCompact (μ := borelHaar B) ha₀
  obtain ⟨W₁, W₂, hW₁_o, _, ha₀W₁, hKW₂, hW₁W₂⟩ := generalized_tube_lemma isCompact_singleton hK
    hU (by rintro ⟨a, b⟩ ⟨rfl, hb⟩; exact hKU hb)
  filter_upwards [hW₁_o.mem_nhds (ha₀W₁ rfl)] with a ha
  exact hyK.trans_le (measure_mono fun b hb ↦ hW₁W₂ ⟨ha, hKW₂ hb⟩)

/-- For Borel `E ⊆ A × B`, `a ↦ borelHaar B {b | (a, b) ∈ E}` is `(borel A)`-measurable. -/
theorem measurable_borelHaar_prod_mk_left {E : Set (A × B)}
    (hE : @MeasurableSet (A × B) (borel (A × B)) E) :
    @Measurable A ℝ≥0∞ (borel A) _ (fun a : A ↦ borelHaar B {b : B | (a, b) ∈ E}) :=
  measurable_slice_apply (borelHaar B) Prod.mk Continuous.prodMk_right
    (fun _ hU ↦ lowerSemicontinuous_borelHaar_prod_mk_left hU) hE

/-- For Borel `E ⊆ A × B`, `a ↦ (borelHaar B).real {b | (a, b) ∈ E}` is `(borel A)`-measurable. -/
theorem measurable_borelHaar_real_prod_mk_left {E : Set (A × B)}
    (hE : @MeasurableSet (A × B) (borel (A × B)) E) :
    @Measurable A ℝ (borel A) _ (fun a : A ↦ (borelHaar B).real {b : B | (a, b) ∈ E}) := by
  let _ : MeasurableSpace A := borel A
  exact (measurable_borelHaar_prod_mk_left hE).ennreal_toReal

end ProductSliceMeasurable

section ProductDisintegration

private def prodCommContinuousMulEquiv (A B : Type*) [Group A] [TopologicalSpace A]
    [Group B] [TopologicalSpace B] : A × B ≃ₜ* B × A :=
  { MulEquiv.prodComm with
    continuous_toFun := continuous_swap, continuous_invFun := continuous_swap }

variable {A B : Type*} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [CompactSpace A]
  [TopologicalSpace B]

/-- For Borel `E ⊆ A × B`, `b ↦ borelHaar A {a | (a, b) ∈ E}` is `(borel B)`-measurable. -/
theorem measurable_borelHaar_prod_mk_right {E : Set (A × B)}
    (hE : @MeasurableSet (A × B) (borel (A × B)) E) :
    @Measurable B ℝ≥0∞ (borel B) _ (fun b : B ↦ borelHaar A {a : A | (a, b) ∈ E}) :=
  measurable_borelHaar_prod_mk_left (measurableSet_borel_preimage hE continuous_swap)

/-- For Borel `E ⊆ A × B`, `b ↦ (borelHaar A).real {a | (a, b) ∈ E}` is `(borel B)`-measurable. -/
theorem measurable_borelHaar_real_prod_mk_right {E : Set (A × B)}
    (hE : @MeasurableSet (A × B) (borel (A × B)) E) :
    @Measurable B ℝ (borel B) _ (fun b : B ↦ (borelHaar A).real {a : A | (a, b) ∈ E}) := by
  let _ : MeasurableSpace B := borel B
  exact (measurable_borelHaar_prod_mk_right hE).ennreal_toReal

variable [Group B] [IsTopologicalGroup B] [CompactSpace B]

/-- Radon slice disintegration of `borelHaar (A × B)` on Borel sets without countability. -/
theorem borelHaar_prod_apply {E : Set (A × B)}
    (hE : @MeasurableSet (A × B) (borel (A × B)) E) :
    borelHaar (A × B) E = ∫⁻ a : A, borelHaar B {b : B | (a, b) ∈ E} ∂borelHaar A :=
  borelHaar_eq_lintegral_slice Prod.mk Continuous.prodMk_right
    (fun _ hU ↦ lowerSemicontinuous_borelHaar_prod_mk_left hU)
    (fun ⟨a₀, b₀⟩ S ↦ ⟨a₀, fun a ↦ borelHaar_preimage_mul b₀ {b : B | (a₀ * a, b) ∈ S}⟩) hE

/-- Real-valued Radon slice disintegration of `borelHaar (A × B)` on Borel sets. -/
theorem borelHaar_real_prod_apply {E : Set (A × B)}
    (hE : @MeasurableSet (A × B) (borel (A × B)) E) :
    (borelHaar (A × B)).real E =
      ∫ a : A, (borelHaar B).real {b : B | (a, b) ∈ E} ∂borelHaar A := by
  let _ : MeasurableSpace A := borel A; let _ : MeasurableSpace B := borel B
  rw [Measure.real, borelHaar_prod_apply hE]
  exact (integral_toReal (measurable_borelHaar_prod_mk_left hE).aemeasurable
    (Filter.Eventually.of_forall fun _ ↦ measure_lt_top (borelHaar B) _)).symm

/-- Symmetric real-valued Radon slice disintegration of `borelHaar (A × B)` on Borel sets. -/
theorem borelHaar_real_prod_apply_symm {E : Set (A × B)}
    (hE : @MeasurableSet (A × B) (borel (A × B)) E) :
    (borelHaar (A × B)).real E =
      ∫ b : B, (borelHaar A).real {a : A | (a, b) ∈ E} ∂borelHaar B := by
  rw [← borelHaar_real_preimage_continuousMulEquiv (prodCommContinuousMulEquiv B A) E]
  exact borelHaar_real_prod_apply (measurableSet_borel_preimage hE continuous_swap)

/-- Product rectangle formula `borelHaar (A × B) (S ×ˢ T) = borelHaar A S * borelHaar B T`. -/
theorem borelHaar_prod_prod {S : Set A} {T : Set B}
    (hS : @MeasurableSet A (borel A) S) (hT : @MeasurableSet B (borel B) T) :
    borelHaar (A × B) (S ×ˢ T) = borelHaar A S * borelHaar B T := by
  let _ : MeasurableSpace A := borel A
  have hST : @MeasurableSet (A × B) (borel (A × B)) (S ×ˢ T) := (S.prod_eq T).symm ▸
    (measurableSet_borel_preimage hS continuous_fst).inter
      (measurableSet_borel_preimage hT continuous_snd)
  rw [borelHaar_prod_apply hST]
  have hslice : (fun a : A ↦ borelHaar B {b : B | (a, b) ∈ S ×ˢ T}) =
      S.indicator (fun _ ↦ borelHaar B T) := funext fun a ↦ by by_cases ha : a ∈ S <;> simp [ha]
  rw [hslice, lintegral_indicator_const hS, mul_comm]

/-- Real-valued product rectangle formula for `borelHaar (A × B)`. -/
theorem borelHaar_real_prod_prod {S : Set A} {T : Set B}
    (hS : @MeasurableSet A (borel A) S) (hT : @MeasurableSet B (borel B) T) :
    (borelHaar (A × B)).real (S ×ˢ T) = (borelHaar A).real S * (borelHaar B).real T := by
  simp [Measure.real, borelHaar_prod_prod hS hT, ENNReal.toReal_mul]

/-- Under `SecondCountableTopologyEither A B`, `borelHaar (A × B)` agrees with `(borelHaar A).prod
(borelHaar B)`. -/
theorem borelHaar_prod_eq_prod_apply [SecondCountableTopologyEither A B] (E : Set (A × B)) :
    borelHaar (A × B) E =
      (@Measure.prod A B (borel A) (borel B) (borelHaar A) (borelHaar B)) E := by
  let _ : MeasurableSpace A := borel A; have : BorelSpace A := ⟨rfl⟩
  let _ : MeasurableSpace B := borel B; have : BorelSpace B := ⟨rfl⟩
  have : BorelSpace (A × B) := Prod.borelSpace
  rw [borelHaar_apply_eq_haarProb, ← (Measure.isMulLeftInvariant_eq_of_measure_univ_eq
    ((borelHaar A).prod (borelHaar B)) (TauCeti.haarProb (A × B)) (by simp))]

/-- Under `[BorelSpace A]`, `[BorelSpace B]`, and `SecondCountableTopologyEither A B`, the
product of `TauCeti.haarProb A` and `TauCeti.haarProb B` equals `TauCeti.haarProb (A × B)`. -/
theorem haarProb_prod_eq [MeasurableSpace A] [BorelSpace A] [MeasurableSpace B] [BorelSpace B]
    [SecondCountableTopologyEither A B] :
    (TauCeti.haarProb A).prod (TauCeti.haarProb B) = TauCeti.haarProb (A × B) :=
  Measure.isMulLeftInvariant_eq_of_measure_univ_eq _ _ (by simp)

private lemma prod_integral_aux {f : A × B → ℝ}
    (hf : @Measurable (A × B) ℝ (borel (A × B)) _ f) (hbdd : ∃ C : ℝ, ∀ p : A × B, ‖f p‖ ≤ C) :
    @Measurable A ℝ (borel A) _ (fun a : A ↦ ∫ b : B, f (a, b) ∂borelHaar B) ∧
      (∫ p : A × B, f p ∂borelHaar (A × B)) =
        ∫ a : A, (∫ b : B, f (a, b) ∂borelHaar B) ∂borelHaar A := by
  let _ : MeasurableSpace A := borel A; let _ : MeasurableSpace B := borel B
  let _ : MeasurableSpace (A × B) := borel (A × B); obtain ⟨C, hC⟩ := hbdd
  exact slice_integral_disintegration (borelHaar A) (borelHaar B) (borelHaar (A × B)) Prod.mk
    (fun a E hE ↦ measurableSet_borel_preimage hE (Continuous.prodMk_right a))
    (fun _ hE ↦ measurable_borelHaar_prod_mk_left hE) (fun _ hE ↦ borelHaar_prod_apply hE) hf
    fun p ↦ by simpa [Real.norm_eq_abs] using hC p

/-- `(borel A)`-measurability of the fiber integral `a ↦ ∫ b, f (a, b) ∂borelHaar B` for bounded
`(borel (A × B))`-measurable `f : A × B → ℝ`. -/
theorem measurable_integral_borelHaar_prod_mk_left {f : A × B → ℝ}
    (hf : @Measurable (A × B) ℝ (borel (A × B)) _ f) (hbdd : ∃ C : ℝ, ∀ p : A × B, ‖f p‖ ≤ C) :
    @Measurable A ℝ (borel A) _ (fun a : A ↦ ∫ b : B, f (a, b) ∂borelHaar B) :=
  (prod_integral_aux hf hbdd).1

/-- `(borel B)`-measurability of the fiber integral `b ↦ ∫ a, f (a, b) ∂borelHaar A` for bounded
`(borel (A × B))`-measurable `f : A × B → ℝ`. -/
theorem measurable_integral_borelHaar_prod_mk_right {f : A × B → ℝ}
    (hf : @Measurable (A × B) ℝ (borel (A × B)) _ f) (hbdd : ∃ C : ℝ, ∀ p : A × B, ‖f p‖ ≤ C) :
    @Measurable B ℝ (borel B) _ (fun b : B ↦ ∫ a : A, f (a, b) ∂borelHaar A) := by
  obtain ⟨C, hC⟩ := hbdd
  exact measurable_integral_borelHaar_prod_mk_left
    (measurable_borel_comp_continuous hf continuous_swap) ⟨C, fun q ↦ hC q.swap⟩

/-- Radon Fubini theorem for bounded `(borel (A × B))`-measurable functions `f : A × B → ℝ`. -/
theorem integral_borelHaar_prod {f : A × B → ℝ}
    (hf : @Measurable (A × B) ℝ (borel (A × B)) _ f) (hbdd : ∃ C : ℝ, ∀ p : A × B, ‖f p‖ ≤ C) :
    (∫ p : A × B, f p ∂borelHaar (A × B)) =
      ∫ a : A, (∫ b : B, f (a, b) ∂borelHaar B) ∂borelHaar A :=
  (prod_integral_aux hf hbdd).2

/-- Symmetric Radon Fubini theorem for bounded `(borel (A × B))`-measurable functions
`f : A × B → ℝ`. -/
theorem integral_borelHaar_prod_symm {f : A × B → ℝ}
    (hf : @Measurable (A × B) ℝ (borel (A × B)) _ f) (hbdd : ∃ C : ℝ, ∀ p : A × B, ‖f p‖ ≤ C) :
    (∫ p : A × B, f p ∂borelHaar (A × B)) =
      ∫ b : B, (∫ a : A, f (a, b) ∂borelHaar A) ∂borelHaar B := by
  obtain ⟨C, hC⟩ := hbdd
  rw [← integral_borelHaar_comp_continuousMulEquiv (prodCommContinuousMulEquiv B A) f]
  exact integral_borelHaar_prod (measurable_borel_comp_continuous hf continuous_swap)
    ⟨C, fun q ↦ hC q.swap⟩

end ProductDisintegration

section IteratedPi

variable (A : Type*) [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [CompactSpace A]

/-- Iterated `n`-fold Borel Haar integral of `f : (Fin n → A) → ℝ` on a compact group `A`. -/
noncomputable def iteratedBorelHaarIntegral : (n : ℕ) → ((Fin n → A) → ℝ) → ℝ
  | 0, f => f Fin.elim0
  | n + 1, f => ∫ a : A, iteratedBorelHaarIntegral n (fun tup ↦ f (Fin.snoc tup a)) ∂borelHaar A

/-- Base case of `iteratedBorelHaarIntegral` at `n = 0`. -/
@[simp] theorem iteratedBorelHaarIntegral_zero (f : (Fin 0 → A) → ℝ) :
    iteratedBorelHaarIntegral A 0 f = f Fin.elim0 := by rw [iteratedBorelHaarIntegral]

/-- Recursive step of `iteratedBorelHaarIntegral` at `n + 1`. -/
@[simp] theorem iteratedBorelHaarIntegral_succ (n : ℕ) (f : (Fin (n + 1) → A) → ℝ) :
    iteratedBorelHaarIntegral A (n + 1) f =
      ∫ a : A, iteratedBorelHaarIntegral A n (fun tup ↦ f (Fin.snoc tup a)) ∂borelHaar A := by
  rw [iteratedBorelHaarIntegral]

/-- One-dimensional specialization `iteratedBorelHaarIntegral A 1 f = ∫ a, f (fun _ ↦ a)`. -/
theorem iteratedBorelHaarIntegral_one (f : (Fin 1 → A) → ℝ) :
    iteratedBorelHaarIntegral A 1 f = ∫ a : A, f (fun _ ↦ a) ∂borelHaar A := by
  rw [iteratedBorelHaarIntegral_succ]
  refine integral_congr_ae (Filter.Eventually.of_forall fun a ↦ ?_)
  dsimp only; rw [iteratedBorelHaarIntegral_zero]; congr 1

private def snocContinuousMulEquiv (n : ℕ) : ((Fin n → A) × A) ≃ₜ* (Fin (n + 1) → A) where
  toFun p := Fin.snoc p.1 p.2
  invFun tup := (Fin.init tup, tup (Fin.last n))
  left_inv p := by cases p; simp [Fin.init_snoc, Fin.snoc_last]
  right_inv tup := Fin.snoc_init_self tup
  map_mul' p q := by ext i; exact Fin.lastCases (by simp) (fun _ ↦ by simp) i
  continuous_toFun := continuous_pi fun i ↦ Fin.lastCases (by simpa using continuous_snd)
    (fun j ↦ by simpa [Function.comp_def] using (continuous_apply j).comp continuous_fst) i
  continuous_invFun := Continuous.prodMk
    (continuous_pi fun j ↦ continuous_apply j.castSucc) (continuous_apply (Fin.last n))

variable {A}

/-- Bounded `(borel (Fin n → A))`-measurable `f` integrates to `iteratedBorelHaarIntegral`. -/
theorem integral_borelHaar_pi_eq_iterated {n : ℕ} {f : (Fin n → A) → ℝ}
    (hf : @Measurable (Fin n → A) ℝ (borel (Fin n → A)) _ f)
    (hbdd : ∃ C : ℝ, ∀ tup : Fin n → A, ‖f tup‖ ≤ C) :
    (∫ tup : Fin n → A, f tup ∂borelHaar (Fin n → A)) = iteratedBorelHaarIntegral A n f := by
  induction n with
  | zero =>
    conv_lhs => rw [funext fun tup ↦ congrArg f (Subsingleton.elim tup Fin.elim0)]
    simp
  | succ n ih =>
    let e := snocContinuousMulEquiv A n; obtain ⟨C, hC⟩ := hbdd
    have hf_comp := measurable_borel_comp_continuous hf (map_continuous e)
    rw [← integral_borelHaar_comp_continuousMulEquiv e f]
    change (∫ p : (Fin n → A) × A, (f ∘ e) p ∂borelHaar ((Fin n → A) × A)) = _
    rw [integral_borelHaar_prod_symm hf_comp ⟨C, fun p ↦ hC (e p)⟩,
      iteratedBorelHaarIntegral_succ]
    exact integral_congr_ae (Filter.Eventually.of_forall fun a ↦
      ih (measurable_borel_comp_continuous hf_comp (continuous_id.prodMk continuous_const))
        ⟨C, fun tup ↦ hC (Fin.snoc tup a)⟩)

end IteratedPi

/-! ### 5. Weil's Quotient Disintegration Formula on Compact Topological Groups -/

section CosetCongr

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Left-coset invariance of fiber Borel Haar volume `borelHaar N {x : N | g * x ∈ E}`. -/
theorem borelHaar_coset_congr (N : Subgroup G) [CompactSpace N] (E : Set G) ⦃a b : G⦄
    (hab : (QuotientGroup.leftRel N) a b) :
    borelHaar N {x : N | a * (x : G) ∈ E} = borelHaar N {x : N | b * (x : G) ∈ E} := by
  let n₀ : N := ⟨a⁻¹ * b, QuotientGroup.leftRel_apply.mp hab⟩
  have hset : {x : N | b * (x : G) ∈ E} = (n₀ * ·) ⁻¹' {x : N | a * (x : G) ∈ E} := by
    ext x; change b * (x : G) ∈ E ↔ a * ((n₀ * x : N) : G) ∈ E; simp [n₀, mul_assoc]
  rw [hset, borelHaar_preimage_mul]

/-- Left-coset invariance of real fiber Borel Haar volume `(borelHaar N).real {x : N | g * x ∈ E}`.
-/
theorem borelHaar_real_coset_congr (N : Subgroup G) [CompactSpace N] (E : Set G) ⦃a b : G⦄
    (hab : (QuotientGroup.leftRel N) a b) :
    (borelHaar N).real {x : N | a * (x : G) ∈ E} =
      (borelHaar N).real {x : N | b * (x : G) ∈ E} := by
  simp [Measure.real, borelHaar_coset_congr N E hab]

/-- Left-coset invariance of fiber Bochner integrals `∫ x : N, f (g * x) ∂borelHaar N`. -/
theorem integral_borelHaar_coset_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N : Subgroup G) [CompactSpace N] (f : G → E) ⦃a b : G⦄
    (hab : (QuotientGroup.leftRel N) a b) :
    (∫ x : N, f (a * (x : G)) ∂borelHaar N) = ∫ x : N, f (b * (x : G)) ∂borelHaar N := by
  let n₀ : N := ⟨a⁻¹ * b, QuotientGroup.leftRel_apply.mp hab⟩
  have hfun : (fun x : N ↦ f (b * (x : G))) = fun x : N ↦ f (a * ((n₀ * x : N) : G)) := by
    ext x; simp [n₀, mul_assoc]
  rw [hfun]; exact (integral_borelHaar_mul_left n₀ (fun y : N ↦ f (a * (y : G)))).symm

/-- Uniform bound on the descended coset average when `|f g| ≤ C` for all `g : G`. -/
theorem abs_integral_borelHaar_quotient_le (N : Subgroup G) [CompactSpace N]
    {f : G → ℝ} {C : ℝ} (hC : ∀ g : G, |f g| ≤ C) (q : G ⧸ N) :
    |Quotient.liftOn' q (fun g ↦ ∫ x : N, f (g * (x : G)) ∂borelHaar N)
      (integral_borelHaar_coset_congr N f)| ≤ C := by
  let _ : MeasurableSpace N := borel N
  refine Quotient.inductionOn q fun g ↦ ?_
  have hC0 : 0 ≤ C := (abs_nonneg (f 1)).trans (hC 1)
  refine ((Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)).trans ?_
  by_cases hint : Integrable (fun x : N ↦ ‖f (g * (x : G))‖) (borelHaar N)
  · exact (integral_mono hint (integrable_const C) fun x ↦ by
      simpa [Real.norm_eq_abs] using hC (g * (x : G))).trans_eq (by simp)
  · rw [integral_undef hint]; exact hC0

private lemma borelHaar_quotient_out_eq (N : Subgroup G) [CompactSpace N] (S : Set G)
    (q : G ⧸ N) : borelHaar N ((fun x : N ↦ Quotient.out q * (x : G)) ⁻¹' S) =
      Quotient.liftOn' q (fun g ↦ borelHaar N {x : N | g * (x : G) ∈ S})
        (borelHaar_coset_congr N S) :=
  Quotient.inductionOn q fun g ↦
    borelHaar_coset_congr N S (Quotient.exact' (Quotient.out_eq' (Quotient.mk'' g)))

private lemma lowerSemicontinuous_borelHaar_quotient_open (N : Subgroup G) [CompactSpace N]
    {U : Set G} (hU : IsOpen U) :
    LowerSemicontinuous (fun q : G ⧸ N ↦
      borelHaar N ((fun x : N ↦ Quotient.out q * (x : G)) ⁻¹' U)) := by
  let _ : MeasurableSpace N := borel N; have : BorelSpace N := ⟨rfl⟩
  rw [funext (borelHaar_quotient_out_eq N U), lowerSemicontinuous_iff_isOpen_preimage]; intro y
  rw [← (QuotientGroup.isQuotientMap_mk N).isOpen_preimage, isOpen_iff_mem_nhds]; intro g₀ hg₀
  change y < borelHaar N {x : N | g₀ * (x : G) ∈ U} at hg₀
  obtain ⟨K, hKU, hK, hyK⟩ :=
    (hU.preimage ((continuous_const_mul g₀).comp continuous_subtypeVal)).exists_lt_isCompact
      (μ := borelHaar N) hg₀
  have hmul_cont : Continuous (fun p : G × N ↦ p.1 * (p.2 : G)) :=
    continuous_fst.mul (continuous_subtypeVal.comp continuous_snd)
  obtain ⟨W₁, W₂, hW₁_o, _, hg₀W₁, hKW₂, hW₁W₂⟩ := generalized_tube_lemma isCompact_singleton hK
    (hU.preimage hmul_cont) (by rintro ⟨g, x⟩ ⟨rfl, hx⟩; exact hKU hx)
  filter_upwards [hW₁_o.mem_nhds (hg₀W₁ rfl)] with g hg
  exact hyK.trans_le (measure_mono fun (x : N) hx ↦ @hW₁W₂ (g, x) ⟨hg, hKW₂ hx⟩)

/-- Borel measurability on `G ⧸ N` of `q ↦ borelHaar N {x : N | g * x ∈ E}` for Borel `E ⊆ G`. -/
theorem measurable_borelHaar_quotient_slice (N : Subgroup G) [CompactSpace N]
    {E : Set G} (hE : @MeasurableSet G (borel G) E) :
    @Measurable (G ⧸ N) ℝ≥0∞ (borel (G ⧸ N)) _
      (fun q ↦ Quotient.liftOn' q (fun g ↦ borelHaar N {x : N | g * (x : G) ∈ E})
        (borelHaar_coset_congr N E)) :=
  (funext (borelHaar_quotient_out_eq N E)) ▸ measurable_slice_apply (borelHaar N)
    (fun (q : G ⧸ N) (x : N) ↦ Quotient.out q * (x : G))
    (fun q ↦ (continuous_const_mul (Quotient.out q)).comp continuous_subtypeVal)
    (fun _ hU ↦ lowerSemicontinuous_borelHaar_quotient_open N hU) hE

end CosetCongr

section WeilQuotient

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- Weil's quotient set disintegration formula for `borelHaar G` along compact `N ⊴ G`. -/
theorem borelHaar_quotient_apply (N : Subgroup G) [N.Normal] [CompactSpace N]
    {E : Set G} (hE : @MeasurableSet G (borel G) E) :
    borelHaar G E = ∫⁻ q : G ⧸ N,
      Quotient.liftOn' q (fun g ↦ borelHaar N {x : N | g * (x : G) ∈ E})
        (borelHaar_coset_congr N E) ∂borelHaar (G ⧸ N) := by
  refine (borelHaar_eq_lintegral_slice (fun (q : G ⧸ N) (x : N) ↦ Quotient.out q * (x : G))
    (fun q ↦ (continuous_const_mul (Quotient.out q)).comp continuous_subtypeVal)
    (fun _ hU ↦ lowerSemicontinuous_borelHaar_quotient_open N hU) (fun h S ↦ ?_) hE).trans
    (lintegral_congr (borelHaar_quotient_out_eq N E))
  refine ⟨QuotientGroup.mk h, fun q ↦ ?_⟩
  rw [borelHaar_quotient_out_eq N, borelHaar_quotient_out_eq N]
  exact Quotient.inductionOn q fun g ↦ by
    change borelHaar N {x : N | h * (g * (x : G)) ∈ S} =
      borelHaar N {x : N | (h * g) * (x : G) ∈ S}; simp [mul_assoc]

/-- Real-valued Weil's quotient set disintegration formula for `borelHaar G` along compact
`N ⊴ G`. -/
theorem borelHaar_real_quotient_apply (N : Subgroup G) [N.Normal] [CompactSpace N]
    {E : Set G} (hE : @MeasurableSet G (borel G) E) :
    (borelHaar G).real E = ∫ q : G ⧸ N,
      Quotient.liftOn' q (fun g ↦ (borelHaar N).real {x : N | g * (x : G) ∈ E})
        (borelHaar_real_coset_congr N E) ∂borelHaar (G ⧸ N) := by
  let _ : MeasurableSpace N := borel N; let _ : MeasurableSpace (G ⧸ N) := borel (G ⧸ N)
  rw [Measure.real, borelHaar_quotient_apply N hE,
    ← integral_toReal (measurable_borelHaar_quotient_slice N hE).aemeasurable
      (Filter.Eventually.of_forall fun q ↦
        Quotient.inductionOn q fun _ ↦ measure_lt_top (borelHaar N) _)]
  exact integral_congr_ae
    (Filter.Eventually.of_forall fun q ↦ Quotient.inductionOn q fun _ ↦ rfl)

private lemma quotient_integral_aux (N : Subgroup G) [N.Normal] [CompactSpace N]
    {f : G → ℝ} (hf : @Measurable G ℝ (borel G) _ f) (hbdd : ∃ C : ℝ, ∀ g : G, |f g| ≤ C) :
    @Measurable (G ⧸ N) ℝ (borel (G ⧸ N)) _
      (fun q ↦ Quotient.liftOn' q (fun g ↦ ∫ x : N, f (g * (x : G)) ∂borelHaar N)
        (integral_borelHaar_coset_congr N f)) ∧
      (∫ g : G, f g ∂borelHaar G) = ∫ q : G ⧸ N,
        Quotient.liftOn' q (fun g ↦ ∫ x : N, f (g * (x : G)) ∂borelHaar N)
          (integral_borelHaar_coset_congr N f) ∂borelHaar (G ⧸ N) := by
  let _ : MeasurableSpace G := borel G; let _ : MeasurableSpace N := borel N
  let _ : MeasurableSpace (G ⧸ N) := borel (G ⧸ N); obtain ⟨C, hC⟩ := hbdd
  let Φ : G ⧸ N → N → G := fun q x ↦ Quotient.out q * (x : G)
  obtain ⟨hm, hi⟩ := slice_integral_disintegration (borelHaar (G ⧸ N)) (borelHaar N) (borelHaar G)
    Φ (fun q E hE ↦ measurableSet_borel_preimage hE
      ((continuous_const_mul (Quotient.out q)).comp continuous_subtypeVal))
    (fun E hE ↦ (funext (borelHaar_quotient_out_eq N E)).symm ▸
      measurable_borelHaar_quotient_slice N hE)
    (fun E hE ↦ (borelHaar_quotient_apply N hE).trans
      (lintegral_congr fun q ↦ (borelHaar_quotient_out_eq N E q).symm)) hf hC
  have hc : ∀ q, (∫ x : N, f (Φ q x) ∂borelHaar N) = Quotient.liftOn' q
      (fun g ↦ ∫ x : N, f (g * (x : G)) ∂borelHaar N) (integral_borelHaar_coset_congr N f) :=
    fun q ↦ Quotient.inductionOn q fun g ↦
      integral_borelHaar_coset_congr N f (Quotient.exact' (Quotient.out_eq' (Quotient.mk'' g)))
  exact ⟨(funext hc) ▸ hm, hi.trans (integral_congr_ae (Filter.Eventually.of_forall hc))⟩

/-- Borel measurability on `G ⧸ N` of the descended coset average along `N ⊴ G`. -/
theorem measurable_integral_borelHaar_quotient (N : Subgroup G) [N.Normal] [CompactSpace N]
    {f : G → ℝ} (hf : @Measurable G ℝ (borel G) _ f) (hbdd : ∃ C : ℝ, ∀ g : G, |f g| ≤ C) :
    @Measurable (G ⧸ N) ℝ (borel (G ⧸ N)) _
      (fun q ↦ Quotient.liftOn' q (fun g ↦ ∫ x : N, f (g * (x : G)) ∂borelHaar N)
        (integral_borelHaar_coset_congr N f)) :=
  (quotient_integral_aux N hf hbdd).1

/-- Weil's quotient disintegration formula for bounded `(borel G)`-measurable `f : G → ℝ`. -/
theorem integral_borelHaar_quotient (N : Subgroup G) [N.Normal] [CompactSpace N]
    {f : G → ℝ} (hf : @Measurable G ℝ (borel G) _ f) (hbdd : ∃ C : ℝ, ∀ g : G, |f g| ≤ C) :
    (∫ g : G, f g ∂borelHaar G) = ∫ q : G ⧸ N,
      Quotient.liftOn' q (fun g ↦ ∫ x : N, f (g * (x : G)) ∂borelHaar N)
        (integral_borelHaar_coset_congr N f) ∂borelHaar (G ⧸ N) :=
  (quotient_integral_aux N hf hbdd).2

end WeilQuotient

/-! ### 6. Concrete Non-Vacuity & Sharpness Witnesses -/

section Witnesses

/-- On `ℝ → ℤˣ`, the kernel of evaluation at `0` has real Borel Haar measure `1 / 2`. -/
theorem borelHaar_real_evalZeroKer_pi_unitsInt :
    (borelHaar (ℝ → ℤˣ)).real
      (((Pi.evalMonoidHom (fun _ : ℝ ↦ ℤˣ) 0).ker : Subgroup (ℝ → ℤˣ)) : Set (ℝ → ℤˣ)) =
      1 / 2 := by
  let φ : (ℝ → ℤˣ) →* ℤˣ := Pi.evalMonoidHom (fun _ : ℝ ↦ ℤˣ) 0
  have hker : ((φ.ker : Subgroup (ℝ → ℤˣ)) : Set (ℝ → ℤˣ)) = φ ⁻¹' ({1} : Set ℤˣ) := rfl
  have hs : @MeasurableSet ℤˣ (borel ℤˣ) ({1} : Set ℤˣ) := by
    let _ : MeasurableSpace ℤˣ := borel ℤˣ; have : BorelSpace ℤˣ := ⟨rfl⟩
    exact isClosed_singleton.measurableSet
  rw [hker, borelHaar_real_preimage_of_surjective φ (continuous_apply (0 : ℝ))
    (fun u ↦ ⟨fun _ ↦ u, rfl⟩) hs, borelHaar_real_apply_of_discrete]
  simp

/-- On `ℝ → ℤˣ`, the closed infinite-index trivial subgroup `⊥` has Borel Haar measure `0`. -/
theorem borelHaar_bot_pi_unitsInt :
    borelHaar (ℝ → ℤˣ) (((⊥ : Subgroup (ℝ → ℤˣ)) : Set (ℝ → ℤˣ))) = 0 := by
  classical
  have hclosed : IsClosed (((⊥ : Subgroup (ℝ → ℤˣ)) : Set (ℝ → ℤˣ))) := by
    change IsClosed ({1} : Set (ℝ → ℤˣ)); exact isClosed_singleton
  have : Infinite (ℝ → ℤˣ) := Infinite.of_injective
    (fun r : ℝ ↦ Function.update (1 : ℝ → ℤˣ) r (-1)) fun r s hrs ↦ by
      by_contra hne; have := congr_fun hrs r; simp [Function.update_of_ne hne] at this
  have : Infinite ((ℝ → ℤˣ) ⧸ (⊥ : Subgroup (ℝ → ℤˣ))) :=
    Infinite.of_surjective _ QuotientGroup.quotientBot.surjective
  exact borelHaar_subgroup_of_infinite_quotient ⊥ hclosed

end Witnesses

end MeasureTheory
