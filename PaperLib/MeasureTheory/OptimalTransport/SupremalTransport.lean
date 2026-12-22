module

public import TauCeti.MeasureTheory.OptimalTransport.Cost.Basic
public import TauCeti.MeasureTheory.OptimalTransport.MultiMarginal.Pair

import Mathlib.MeasureTheory.Measure.RegularityCompacts

/-!
# Supremal Optimal Transport, Concentration Functionals, and Multi-Marginal Diagonal Bounds

This module develops $L^\infty$ (supremal) optimal transport, multi-marginal Kantorovich and
supremal transport costs, metric-measure concentration functionals with their median radius, and
Fréchet–pigeonhole lower bounds on the mass placed by self-couplings in diagonal neighborhoods.

## Main declarations

- `MeasureTheory.supTransportCost`, `MeasureTheory.transportCost_le_supTransportCost`,
  `MeasureTheory.supTransportCost_comm`: two-marginal supremal transport cost and dominance over
  `TauCeti.transportCost`.
- `MeasureTheory.multiTransportCost`, `MeasureTheory.multiSupTransportCost`,
  `MeasureTheory.multiTransportCost_le_multiSupTransportCost`,
  `MeasureTheory.multiTransportCost_finTwo_eq`, `MeasureTheory.multiSupTransportCost_finTwo_eq`:
  multi-marginal Kantorovich and supremal transport costs and `Fin 2` reductions.
- `MeasureTheory.pairwiseCost`, `MeasureTheory.pairwiseCost_finTwo`,
  `MeasureTheory.measurable_pairwiseCost`, `MeasureTheory.pairwiseCost_le_choose_mul`:
  pairwise symmetric interaction costs.
- `MeasureTheory.ballConcentration`, `MeasureTheory.openBallConcentration`,
  `MeasureTheory.pointConcentration`, `MeasureTheory.openBallConcentration_eq_iSup_lt`,
  `MeasureTheory.exists_ballConcentration_le_of_pointConcentration_lt`:
  metric-measure concentration functionals, left-continuity, and Polish tightness bridge.
- `MeasureTheory.medianConcentrationRadius`, `MeasureTheory.medianConcentrationRadius_eq_open`,
  `MeasureTheory.openBallConcentration_medianConcentrationRadius_le`,
  `MeasureTheory.half_lt_ballConcentration_of_medianConcentrationRadius_lt`,
  `MeasureTheory.half_lt_openBallConcentration_of_medianConcentrationRadius_lt`:
  median concentration radius API.
- `MeasureTheory.openDiagNbhd`, `MeasureTheory.closedDiagNbhd`, `MeasureTheory.openDiagNbhd2`,
  `MeasureTheory.closedDiagNbhd2`, `TauCeti.IsCoupling.frechet_bounds_real`,
  `TauCeti.IsCoupling.two_mul_openBallConcentration_le_openDiagNbhd2_add_one`,
  `TauCeti.IsCoupling.two_mul_ballConcentration_le_closedDiagNbhd2_add_one`,
  `MeasureTheory.multiCoupling_measure_openDiagNbhd_ge`,
  `MeasureTheory.multiCoupling_measure_closedDiagNbhd_ge`,
  `MeasureTheory.multiCoupling_measure_openDiagNbhd_pos`,
  `MeasureTheory.multiCoupling_measure_closedDiagNbhd_pos`:
  Fréchet bounds and multi-marginal diagonal-neighborhood lower bounds.

## Source correspondence

- Subsection:
  - Definition: `supTransportCost`,
    `multiTransportCost`, `multiSupTransportCost`, `pairwiseCost` and their basic APIs
  - Definition: `ballConcentration`,
    `openBallConcentration`, `pointConcentration`, `medianConcentrationRadius`
  - Proposition: concentration monotonicity,
    `openBallConcentration_eq_iSup_lt`, `exists_ballConcentration_le_of_pointConcentration_lt`,
    and the `medianConcentrationRadius` API
  - Theorem: diagonal neighborhoods,
    `TauCeti.IsCoupling` Fréchet and two-marginal diagonal bounds, and
    `multiCoupling_measure_{open,closed}DiagNbhd_{ge,real_ge,pos}`

## References

* Luigi De Pascale, Igor Pinheiro, *Some reverse inequality in optimal mass transportation*,
  arXiv:2601.15218 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Set Filter
open scoped ENNReal Topology

namespace MeasureTheory

/-! ### Supremal and multi-marginal optimal transport costs -/

section SupTransportCost

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {c c' : X × Y → ℝ≥0∞} {π : Measure (X × Y)} {μ : Measure X} {ν : Measure Y} {a : ℝ≥0∞}

/-- The supremal ($L^\infty$) optimal transport cost between `μ` and `ν` for the cost `c`: the
infimum of `essSup c π` over all couplings `π` of `μ` and `ν`. -/
def supTransportCost (c : X × Y → ℝ≥0∞) (μ : Measure X) (ν : Measure Y) : ℝ≥0∞ :=
  ⨅ (π : Measure (X × Y)) (_ : TauCeti.IsCoupling π μ ν), essSup c π

theorem supTransportCost_def (c : X × Y → ℝ≥0∞) (μ : Measure X) (ν : Measure Y) :
    supTransportCost c μ ν =
      ⨅ (π : Measure (X × Y)) (_ : TauCeti.IsCoupling π μ ν), essSup c π := by rfl

/-- Every coupling bounds `supTransportCost` from above by its essential supremum. -/
theorem supTransportCost_le_essSup (hπ : TauCeti.IsCoupling π μ ν) (c : X × Y → ℝ≥0∞) :
    supTransportCost c μ ν ≤ essSup c π :=
  iInf₂_le π hπ

/-- A lower bound on `essSup c π` over all couplings bounds `supTransportCost c μ ν` from below. -/
theorem le_supTransportCost (h : ∀ π, TauCeti.IsCoupling π μ ν → a ≤ essSup c π) :
    a ≤ supTransportCost c μ ν :=
  le_iInf₂ h

theorem supTransportCost_lt_iff :
    supTransportCost c μ ν < a ↔ ∃ π, TauCeti.IsCoupling π μ ν ∧ essSup c π < a := by
  simp only [supTransportCost, iInf_lt_iff, exists_prop]

/-- The supremal transport cost is monotone in the cost function. -/
@[gcongr]
theorem supTransportCost_mono (h : c ≤ c') : supTransportCost c μ ν ≤ supTransportCost c' μ ν :=
  iInf₂_mono fun _ _ ↦ essSup_mono_ae (ae_of_all _ h)

/-- Exchanging the two factors pulls back the cost along `Prod.swap`. -/
theorem supTransportCost_comp_swap (c : X × Y → ℝ≥0∞) (μ : Measure X) (ν : Measure Y) :
    supTransportCost (c ∘ Prod.swap) ν μ = supTransportCost c μ ν := by
  refine le_antisymm (le_supTransportCost fun π hπ ↦ ?_) (le_supTransportCost fun π hπ ↦ ?_)
  · calc supTransportCost (c ∘ Prod.swap) ν μ
        ≤ essSup (c ∘ Prod.swap) (π.map Prod.swap) := supTransportCost_le_essSup hπ.swap _
      _ = essSup ((c ∘ Prod.swap) ∘ Prod.swap) π :=
          (MeasurableEquiv.prodComm : X × Y ≃ᵐ Y × X).measurableEmbedding.essSup_map_measure
      _ = essSup c π := by congr 1
  · calc supTransportCost c μ ν
        ≤ essSup c (π.map Prod.swap) := supTransportCost_le_essSup hπ.swap _
      _ = essSup (c ∘ Prod.swap) π :=
          (MeasurableEquiv.prodComm : Y × X ≃ᵐ X × Y).measurableEmbedding.essSup_map_measure

/-- For a symmetric cost on `X × X`, `supTransportCost` is symmetric in its marginals. -/
theorem supTransportCost_comm {c : X × X → ℝ≥0∞} (hc : ∀ x y, c (x, y) = c (y, x))
    (μ ν : Measure X) : supTransportCost c μ ν = supTransportCost c ν μ := by
  have hswap : c ∘ Prod.swap = c := by funext ⟨x, y⟩; exact hc y x
  rw [← supTransportCost_comp_swap, hswap]

/-- For a probability source measure `μ`, `TauCeti.transportCost` is bounded above by
`supTransportCost`. -/
theorem transportCost_le_supTransportCost (c : X × Y → ℝ≥0∞) (μ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure μ] : TauCeti.transportCost c μ ν ≤ supTransportCost c μ ν := by
  refine le_supTransportCost fun π hπ ↦ ?_
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  calc TauCeti.transportCost c μ ν
      ≤ ∫⁻ z, c z ∂π := TauCeti.transportCost_le_lintegral hπ c
    _ ≤ ∫⁻ _, essSup c π ∂π := lintegral_mono_ae (ENNReal.ae_le_essSup c)
    _ = essSup c π := by simp

end SupTransportCost

section MultiTransportCost

variable {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
  {c c' : (∀ i, X i) → ℝ≥0∞} {π : Measure (∀ i, X i)} {μ : ∀ i, Measure (X i)} {a : ℝ≥0∞}

/-- The multi-marginal Kantorovich optimal transport cost: the infimum of `∫⁻ x, c x ∂π` over all
multi-marginal couplings `π` of `μ`. -/
def multiTransportCost (c : (∀ i, X i) → ℝ≥0∞) (μ : ∀ i, Measure (X i)) : ℝ≥0∞ :=
  ⨅ (π : Measure (∀ i, X i)) (_ : TauCeti.Measure.IsMultiCoupling π μ), ∫⁻ x, c x ∂π

theorem multiTransportCost_def (c : (∀ i, X i) → ℝ≥0∞) (μ : ∀ i, Measure (X i)) :
    multiTransportCost c μ =
      ⨅ (π : Measure (∀ i, X i)) (_ : TauCeti.Measure.IsMultiCoupling π μ), ∫⁻ x, c x ∂π := by
  rfl

/-- Every multi-marginal coupling bounds `multiTransportCost` from above. -/
theorem multiTransportCost_le_lintegral (hπ : TauCeti.Measure.IsMultiCoupling π μ)
    (c : (∀ i, X i) → ℝ≥0∞) : multiTransportCost c μ ≤ ∫⁻ x, c x ∂π :=
  iInf₂_le π hπ

/-- A lower bound over all multi-marginal couplings bounds `multiTransportCost` from below. -/
theorem le_multiTransportCost (h : ∀ π, TauCeti.Measure.IsMultiCoupling π μ → a ≤ ∫⁻ x, c x ∂π) :
    a ≤ multiTransportCost c μ :=
  le_iInf₂ h

theorem multiTransportCost_lt_iff :
    multiTransportCost c μ < a ↔ ∃ π, TauCeti.Measure.IsMultiCoupling π μ ∧ ∫⁻ x, c x ∂π < a := by
  simp only [multiTransportCost, iInf_lt_iff, exists_prop]

/-- The multi-marginal Kantorovich transport cost is monotone in the cost function. -/
@[gcongr]
theorem multiTransportCost_mono (h : c ≤ c') : multiTransportCost c μ ≤ multiTransportCost c' μ :=
  iInf₂_mono fun _ _ ↦ lintegral_mono h

/-- The multi-marginal supremal ($L^\infty$) optimal transport cost: the infimum of `essSup c π`
over all multi-marginal couplings `π` of `μ`. -/
def multiSupTransportCost (c : (∀ i, X i) → ℝ≥0∞) (μ : ∀ i, Measure (X i)) : ℝ≥0∞ :=
  ⨅ (π : Measure (∀ i, X i)) (_ : TauCeti.Measure.IsMultiCoupling π μ), essSup c π

theorem multiSupTransportCost_def (c : (∀ i, X i) → ℝ≥0∞) (μ : ∀ i, Measure (X i)) :
    multiSupTransportCost c μ =
      ⨅ (π : Measure (∀ i, X i)) (_ : TauCeti.Measure.IsMultiCoupling π μ), essSup c π := by rfl

/-- Every multi-marginal coupling bounds `multiSupTransportCost` from above. -/
theorem multiSupTransportCost_le_essSup (hπ : TauCeti.Measure.IsMultiCoupling π μ)
    (c : (∀ i, X i) → ℝ≥0∞) : multiSupTransportCost c μ ≤ essSup c π :=
  iInf₂_le π hπ

/-- A lower bound over all multi-marginal couplings bounds `multiSupTransportCost` from below. -/
theorem le_multiSupTransportCost (h : ∀ π, TauCeti.Measure.IsMultiCoupling π μ → a ≤ essSup c π) :
    a ≤ multiSupTransportCost c μ :=
  le_iInf₂ h

theorem multiSupTransportCost_lt_iff :
    multiSupTransportCost c μ < a ↔
      ∃ π, TauCeti.Measure.IsMultiCoupling π μ ∧ essSup c π < a := by
  simp only [multiSupTransportCost, iInf_lt_iff, exists_prop]

/-- The multi-marginal supremal transport cost is monotone in the cost function. -/
@[gcongr]
theorem multiSupTransportCost_mono (h : c ≤ c') :
    multiSupTransportCost c μ ≤ multiSupTransportCost c' μ :=
  iInf₂_mono fun _ _ ↦ essSup_mono_ae (ae_of_all _ h)

/-- Over a nonempty index type of probability marginals, `multiTransportCost` is bounded above by
`multiSupTransportCost`. -/
theorem multiTransportCost_le_multiSupTransportCost [Nonempty ι]
    (c : (∀ i, X i) → ℝ≥0∞) (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)] :
    multiTransportCost c μ ≤ multiSupTransportCost c μ := by
  refine le_multiSupTransportCost fun π hπ ↦ ?_
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure (Classical.arbitrary ι)
  calc multiTransportCost c μ
      ≤ ∫⁻ x, c x ∂π := multiTransportCost_le_lintegral hπ c
    _ ≤ ∫⁻ _, essSup c π ∂π := lintegral_mono_ae (ENNReal.ae_le_essSup c)
    _ = essSup c π := by simp

end MultiTransportCost

section FinTwoBridge

variable {X : Fin 2 → Type*} [∀ i, MeasurableSpace (X i)]

/-- On `Fin 2`, `multiTransportCost` agrees with `TauCeti.transportCost` along
`MeasurableEquiv.piFinTwo`. -/
theorem multiTransportCost_finTwo_eq (c : (∀ i, X i) → ℝ≥0∞) (μ : ∀ i, Measure (X i)) :
    multiTransportCost c μ =
      TauCeti.transportCost (c ∘ (MeasurableEquiv.piFinTwo X).symm) (μ 0) (μ 1) := by
  let e := MeasurableEquiv.piFinTwo X
  refine le_antisymm (TauCeti.le_transportCost fun π hπ ↦ ?_) (le_multiTransportCost fun π hπ ↦ ?_)
  · calc multiTransportCost c μ
        ≤ ∫⁻ x, c x ∂(π.map e.symm) :=
          multiTransportCost_le_lintegral hπ.isMultiCoupling_piFinTwo c
      _ = ∫⁻ p, (c ∘ e.symm) p ∂π := lintegral_map_equiv c e.symm
  · calc TauCeti.transportCost (c ∘ e.symm) (μ 0) (μ 1)
        ≤ ∫⁻ p, (c ∘ e.symm) p ∂(π.map e) :=
          TauCeti.transportCost_le_lintegral (hπ.isCoupling_map_pair 0 1) _
      _ = ∫⁻ x, (c ∘ e.symm) (e x) ∂π := lintegral_map_equiv (c ∘ e.symm) e
      _ = ∫⁻ x, c x ∂π := by congr 1; funext x; exact congrArg c (e.symm_apply_apply x)

/-- On `Fin 2`, `multiSupTransportCost` agrees with `supTransportCost` along
`MeasurableEquiv.piFinTwo`. -/
theorem multiSupTransportCost_finTwo_eq (c : (∀ i, X i) → ℝ≥0∞) (μ : ∀ i, Measure (X i)) :
    multiSupTransportCost c μ =
      supTransportCost (c ∘ (MeasurableEquiv.piFinTwo X).symm) (μ 0) (μ 1) := by
  let e := MeasurableEquiv.piFinTwo X
  refine le_antisymm (le_supTransportCost fun π hπ ↦ ?_) (le_multiSupTransportCost fun π hπ ↦ ?_)
  · calc multiSupTransportCost c μ
        ≤ essSup c (π.map e.symm) :=
          multiSupTransportCost_le_essSup hπ.isMultiCoupling_piFinTwo c
      _ = essSup (c ∘ e.symm) π := e.symm.measurableEmbedding.essSup_map_measure
  · calc supTransportCost (c ∘ e.symm) (μ 0) (μ 1)
        ≤ essSup (c ∘ e.symm) (π.map e) :=
          supTransportCost_le_essSup (hπ.isCoupling_map_pair 0 1) _
      _ = essSup ((c ∘ e.symm) ∘ e) π := e.measurableEmbedding.essSup_map_measure
      _ = essSup c π := by
          have hcomp : (c ∘ e.symm) ∘ e = c := by funext x; exact congrArg c (e.symm_apply_apply x)
          rw [hcomp]

end FinTwoBridge

section PairwiseCost

variable {X : Type*} [PseudoMetricSpace X]

/-- The pairwise interaction cost $\sum_{i < j} h(d(x_i, x_j))$ of an $N$-tuple in a
pseudometric space. -/
def pairwiseCost (N : ℕ) (h : ℝ → ℝ≥0∞) (x : Fin N → X) : ℝ≥0∞ :=
  ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2), h (dist (x p.1) (x p.2))

theorem pairwiseCost_def (N : ℕ) (h : ℝ → ℝ≥0∞) (x : Fin N → X) :
    pairwiseCost N h x =
      ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
        h (dist (x p.1) (x p.2)) := by rfl

/-- For `N = 2`, the pairwise interaction cost has a single term `h (dist (x 0) (x 1))`. -/
@[simp]
theorem pairwiseCost_finTwo (h : ℝ → ℝ≥0∞) (x : Fin 2 → X) :
    pairwiseCost 2 h x = h (dist (x 0) (x 1)) := by
  have hfilt : Finset.univ.filter (fun p : Fin 2 × Fin 2 ↦ p.1 < p.2) = {(0, 1)} := by decide
  rw [pairwiseCost_def, hfilt, Finset.sum_singleton]

/-- A pairwise interaction cost built from a measurable radial profile on a second-countable
pseudometric space is measurable. -/
theorem measurable_pairwiseCost [MeasurableSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] {N : ℕ} {h : ℝ → ℝ≥0∞} (hh : Measurable h) :
    Measurable (pairwiseCost N h : (Fin N → X) → ℝ≥0∞) :=
  Finset.measurable_sum _ fun p _ ↦
    hh.comp ((measurable_pi_apply p.1).dist (measurable_pi_apply p.2))

/-- Every distinct pair `(i, j)` contributes a lower bound to `pairwiseCost`. -/
theorem le_pairwiseCost_of_ne {N : ℕ} (h : ℝ → ℝ≥0∞) (x : Fin N → X) {i j : Fin N}
    (hij : i ≠ j) : h (dist (x i) (x j)) ≤ pairwiseCost N h x := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact Finset.single_le_sum (f := fun p : Fin N × Fin N ↦ h (dist (x p.1) (x p.2)))
      (fun _ _ ↦ zero_le) (Finset.mem_filter.2 ⟨Finset.mem_univ (i, j), hlt⟩)
  · rw [dist_comm]
    exact Finset.single_le_sum (f := fun p : Fin N × Fin N ↦ h (dist (x p.1) (x p.2)))
      (fun _ _ ↦ zero_le) (Finset.mem_filter.2 ⟨Finset.mem_univ (j, i), hgt⟩)

private theorem card_filter_lt_fin (N : ℕ) :
    (Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2)).card = N.choose 2 := by
  have hbij : Finset.card (Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2)) =
      Finset.card ((Finset.univ : Finset (Fin N)).powersetCard 2) := by
    refine Finset.card_bij (fun p _ ↦ ({p.1, p.2} : Finset (Fin N)))
      (fun p hp ↦ Finset.mem_powersetCard.2
        ⟨Finset.subset_univ _, Finset.card_pair (Finset.mem_filter.1 hp).2.ne⟩) ?_ ?_
    · rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ heq
      have h1 : a₁ < b₁ := (Finset.mem_filter.1 hp₁).2
      have h2 : a₂ < b₂ := (Finset.mem_filter.1 hp₂).2
      have hm1 : a₁ ∈ ({a₂, b₂} : Finset (Fin N)) := heq ▸ Finset.mem_insert_self _ _
      have hm2 : b₁ ∈ ({a₂, b₂} : Finset (Fin N)) :=
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
      rcases hm1 with rfl | rfl <;> rcases hm2 with rfl | rfl
      · exact absurd rfl h1.ne
      · rfl
      · exact absurd (h1.trans h2) (lt_irrefl _)
      · exact absurd rfl h1.ne
    · intro s hs
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 (Finset.mem_powersetCard.1 hs).2
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨(a, b), Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩, rfl⟩
      · exact ⟨(b, a), Finset.mem_filter.2 ⟨Finset.mem_univ _, hgt⟩, Finset.pair_comm b a⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- If `h` is antitone and all distinct coordinates of `x` are at distance at least `β`, then
`pairwiseCost N h x` is at most $\binom{N}{2} h(\beta)$. -/
theorem pairwiseCost_le_choose_mul {N : ℕ} {h : ℝ → ℝ≥0∞} (hh : Antitone h) {β : ℝ}
    {x : Fin N → X} (hsep : ∀ i j : Fin N, i ≠ j → β ≤ dist (x i) (x j)) :
    pairwiseCost N h x ≤ (N.choose 2 : ℝ≥0∞) * h β := by
  calc pairwiseCost N h x
      ≤ ∑ _p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2), h β :=
        Finset.sum_le_sum fun p hp ↦ hh (hsep p.1 p.2 (Finset.mem_filter.1 hp).2.ne)
    _ = (N.choose 2 : ℝ≥0∞) * h β := by rw [Finset.sum_const, nsmul_eq_mul, card_filter_lt_fin]

end PairwiseCost

/-! ### Concentration functionals and median radius -/

section PointConcentration

variable {X : Type*} [MeasurableSpace X] {ρ : Measure X} {c : ℝ≥0∞}

/-- The maximal atomic mass (point concentration) of `ρ`: $\sup_{x \in X} \rho(\{x\})$. -/
def pointConcentration (ρ : Measure X) : ℝ≥0∞ := ⨆ x : X, ρ {x}

theorem pointConcentration_def (ρ : Measure X) : pointConcentration ρ = ⨆ x : X, ρ {x} := by rfl

theorem le_pointConcentration (ρ : Measure X) (x : X) : ρ {x} ≤ pointConcentration ρ :=
  le_iSup (fun y ↦ ρ {y}) x

@[simp, grind =]
theorem pointConcentration_le_iff : pointConcentration ρ ≤ c ↔ ∀ x : X, ρ {x} ≤ c := iSup_le_iff

end PointConcentration

section Concentration

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {ρ : Measure X} {α β : ℝ}
  {c : ℝ≥0∞}

/-- The closed-ball concentration functional of `ρ` at radius `α`:
$\sup_{x \in X} \rho(\overline{B}(x, \alpha))$. -/
def ballConcentration (ρ : Measure X) (α : ℝ) : ℝ≥0∞ := ⨆ x : X, ρ (Metric.closedBall x α)

theorem ballConcentration_def (ρ : Measure X) (α : ℝ) :
    ballConcentration ρ α = ⨆ x : X, ρ (Metric.closedBall x α) := by rfl

theorem le_ballConcentration (ρ : Measure X) (x : X) (α : ℝ) :
    ρ (Metric.closedBall x α) ≤ ballConcentration ρ α :=
  le_iSup (fun y ↦ ρ (Metric.closedBall y α)) x

@[simp, grind =]
theorem ballConcentration_le_iff :
    ballConcentration ρ α ≤ c ↔ ∀ x : X, ρ (Metric.closedBall x α) ≤ c := iSup_le_iff

/-- The open-ball concentration functional of `ρ` at radius `α`:
$\sup_{x \in X} \rho(B(x, \alpha))$. -/
def openBallConcentration (ρ : Measure X) (α : ℝ) : ℝ≥0∞ := ⨆ x : X, ρ (Metric.ball x α)

theorem openBallConcentration_def (ρ : Measure X) (α : ℝ) :
    openBallConcentration ρ α = ⨆ x : X, ρ (Metric.ball x α) := by rfl

theorem le_openBallConcentration (ρ : Measure X) (x : X) (α : ℝ) :
    ρ (Metric.ball x α) ≤ openBallConcentration ρ α :=
  le_iSup (fun y ↦ ρ (Metric.ball y α)) x

@[simp, grind =]
theorem openBallConcentration_le_iff :
    openBallConcentration ρ α ≤ c ↔ ∀ x : X, ρ (Metric.ball x α) ≤ c := iSup_le_iff

/-- The median concentration radius of `ρ`:
$\sup \{ r > 0 \mid \sup_{x \in X} \rho(\overline{B}(x, r)) \le 1/2 \}$. -/
def medianConcentrationRadius (ρ : Measure X) : ℝ :=
  sSup {r : ℝ | 0 < r ∧ ballConcentration ρ r ≤ (1 / 2 : ℝ≥0∞)}

theorem medianConcentrationRadius_def (ρ : Measure X) :
    medianConcentrationRadius ρ =
      sSup {r : ℝ | 0 < r ∧ ballConcentration ρ r ≤ (1 / 2 : ℝ≥0∞)} := by rfl

/-- Closed-ball concentration is monotone in the radius. -/
@[gcongr]
theorem ballConcentration_mono (ρ : Measure X) (h : α ≤ β) :
    ballConcentration ρ α ≤ ballConcentration ρ β :=
  iSup_mono fun _ ↦ measure_mono (Metric.closedBall_subset_closedBall h)

/-- Open-ball concentration is monotone in the radius. -/
@[gcongr]
theorem openBallConcentration_mono (ρ : Measure X) (h : α ≤ β) :
    openBallConcentration ρ α ≤ openBallConcentration ρ β :=
  iSup_mono fun _ ↦ measure_mono (Metric.ball_subset_ball h)

/-- Open-ball concentration is bounded above by closed-ball concentration at the same radius. -/
theorem openBallConcentration_le_ballConcentration (ρ : Measure X) (α : ℝ) :
    openBallConcentration ρ α ≤ ballConcentration ρ α :=
  iSup_mono fun _ ↦ measure_mono Metric.ball_subset_closedBall

/-- Closed-ball concentration at `α` is bounded above by open-ball concentration at any larger
radius `β`. -/
theorem ballConcentration_le_openBallConcentration_of_lt (ρ : Measure X) (h : α < β) :
    ballConcentration ρ α ≤ openBallConcentration ρ β :=
  iSup_mono fun _ ↦ measure_mono (Metric.closedBall_subset_ball h)

/-- Point concentration is bounded above by closed-ball concentration at any nonnegative radius. -/
theorem pointConcentration_le_ballConcentration (ρ : Measure X) (hα : 0 ≤ α) :
    pointConcentration ρ ≤ ballConcentration ρ α :=
  iSup_mono fun _ ↦ measure_mono (Set.singleton_subset_iff.2 (Metric.mem_closedBall_self hα))

/-- Closed-ball concentration of a probability measure is at most `1`. -/
theorem ballConcentration_le_one (ρ : Measure X) [IsProbabilityMeasure ρ] (α : ℝ) :
    ballConcentration ρ α ≤ 1 := ballConcentration_le_iff.2 fun _ ↦ prob_le_one

/-- Open-ball concentration of a probability measure is at most `1`. -/
theorem openBallConcentration_le_one (ρ : Measure X) [IsProbabilityMeasure ρ] (α : ℝ) :
    openBallConcentration ρ α ≤ 1 := openBallConcentration_le_iff.2 fun _ ↦ prob_le_one

/-- Open-ball concentration is left-continuous in the radius. -/
theorem openBallConcentration_eq_iSup_lt (ρ : Measure X) (α : ℝ) :
    openBallConcentration ρ α = ⨆ (r : ℝ) (_ : r < α), openBallConcentration ρ r := by
  refine le_antisymm ?_ (iSup₂_le fun r hr ↦ openBallConcentration_mono ρ hr.le)
  by_cases hα : α ≤ 0
  · exact openBallConcentration_le_iff.2 fun x ↦ by
      rw [Metric.ball_eq_empty.2 hα, measure_empty]; exact zero_le
  · push Not at hα
    refine openBallConcentration_le_iff.2 fun x ↦ ?_
    let seq : ℕ → ℝ := fun n ↦ α * ((n : ℝ) + 1) / ((n : ℝ) + 2)
    have hlt : ∀ n, seq n < α := fun n ↦ by
      dsimp only [seq]; rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)]; nlinarith
    have hmono : Monotone fun n ↦ Metric.ball x (seq n) := fun m n hmn ↦
      Metric.ball_subset_ball <| by
        dsimp only [seq]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hmn; nlinarith
    have hunion : (⋃ n : ℕ, Metric.ball x (seq n)) = Metric.ball x α := by
      ext y; simp only [mem_iUnion, Metric.mem_ball]
      refine ⟨fun ⟨n, hn⟩ ↦ hn.trans (hlt n), fun hy ↦ ?_⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (α / (α - dist y x))
      refine ⟨n, ?_⟩
      dsimp only [seq]
      have hmul : α < (n : ℝ) * (α - dist y x) := (div_lt_iff₀ (sub_pos.2 hy)).1 hn
      rw [lt_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)]; nlinarith
    rw [← hunion, hmono.measure_iUnion]
    exact iSup_le fun n ↦ le_iSup₂_of_le (seq n) (hlt n) (le_openBallConcentration ρ x (seq n))

/-- Open-ball concentration at `α` is the supremum of closed-ball concentrations at smaller
radii. -/
theorem openBallConcentration_eq_iSup_ballConcentration_lt (ρ : Measure X) (α : ℝ) :
    openBallConcentration ρ α = ⨆ (r : ℝ) (_ : r < α), ballConcentration ρ r := by
  refine le_antisymm ?_ (iSup₂_le fun r hr ↦ ballConcentration_le_openBallConcentration_of_lt ρ hr)
  rw [openBallConcentration_eq_iSup_lt]
  exact iSup₂_mono fun r _ ↦ openBallConcentration_le_ballConcentration ρ r

end Concentration

section PolishConcentration

/-- On a Polish metric space with `OpensMeasurableSpace`, if every point has mass strictly below
`c`, then some positive radius has closed-ball concentration at most `c`. -/
theorem exists_ballConcentration_le_of_pointConcentration_lt {X : Type*} [MetricSpace X]
    [PolishSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] (ρ : Measure X)
    [IsFiniteMeasure ρ] {c : ℝ≥0∞} (hc : pointConcentration ρ < c) :
    ∃ α > 0, ballConcentration ρ α ≤ c := by
  obtain ⟨K₀, hK₀_comp, hK₀_lt⟩ :=
    exists_isCompact_closure_measure_compl_lt ρ c (lt_of_le_of_lt zero_le hc)
  set K : Set X := closure K₀
  have hK_compl : ρ Kᶜ < c := (measure_mono (compl_subset_compl.2 subset_closure)).trans_lt hK₀_lt
  have hloc : ∀ x : X, ∃ r > 0, ρ (Metric.closedBall x (2 * r)) < c := by
    intro x
    let B : ℕ → Set X := fun n ↦ Metric.closedBall x (1 / ((n : ℝ) + 1))
    have hB_inter : (⋂ n : ℕ, B n) = {x} := by
      ext y; simp only [mem_iInter, mem_singleton_iff, B, Metric.mem_closedBall]
      refine ⟨fun hy ↦ dist_le_zero.1 ?_, fun h n ↦ by rw [h, dist_self]; positivity⟩
      by_contra hpos; push Not at hpos
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos; linarith [hy n]
    have htend : Tendsto (fun n ↦ ρ (B n)) atTop (𝓝 (ρ {x})) := by
      rw [← hB_inter]
      exact tendsto_measure_iInter_atTop
        (fun _ ↦ Metric.isClosed_closedBall.measurableSet.nullMeasurableSet)
        (fun _ _ _ ↦ Metric.closedBall_subset_closedBall (by gcongr)) ⟨0, measure_ne_top ρ _⟩
    obtain ⟨n, hn⟩ :=
      (htend.eventually (gt_mem_nhds ((le_pointConcentration ρ x).trans_lt hc))).exists
    refine ⟨1 / (2 * ((n : ℝ) + 1)), by positivity, ?_⟩
    have hrad : 2 * (1 / (2 * ((n : ℝ) + 1))) = 1 / ((n : ℝ) + 1) := by field_simp
    rwa [hrad]
  choose r hr_pos hr_lt using hloc
  obtain ⟨s, hs⟩ := hK₀_comp.elim_finite_subcover (fun x : X ↦ Metric.ball x (r x))
    (fun _ ↦ Metric.isOpen_ball) (fun x _ ↦ mem_iUnion.2 ⟨x, Metric.mem_ball_self (hr_pos x)⟩)
  by_cases hs_ne : s.Nonempty
  · let α : ℝ := s.inf' hs_ne r / 2
    refine ⟨α, half_pos ((Finset.lt_inf'_iff hs_ne).2 fun x _ ↦ hr_pos x),
      ballConcentration_le_iff.2 fun y ↦ ?_⟩
    by_cases hinter : (Metric.closedBall y α ∩ K).Nonempty
    · obtain ⟨z, hzy, hzK⟩ := hinter
      obtain ⟨x, hx_mem, hzx⟩ := by simpa only [mem_iUnion, exists_prop] using hs hzK
      have hα_le : 2 * α ≤ r x := by
        dsimp only [α]; rw [mul_div_cancel₀ _ two_ne_zero]; exact Finset.inf'_le r hx_mem
      have hsub : Metric.closedBall y α ⊆ Metric.closedBall x (2 * r x) := fun w hw ↦ by
        rw [Metric.mem_closedBall] at hw hzy ⊢; rw [Metric.mem_ball] at hzx
        have h1 := dist_triangle w y z; rw [dist_comm y z] at h1
        linarith [dist_triangle w z x]
      exact (measure_mono hsub).trans (hr_lt x).le
    · exact (measure_mono (Set.subset_compl_iff_disjoint_right.2
        (Set.disjoint_iff_inter_eq_empty.2 (Set.not_nonempty_iff_eq_empty.1 hinter)))).trans
        hK_compl.le
  · rw [Finset.not_nonempty_iff_eq_empty] at hs_ne; subst hs_ne
    have hK_empty : K = ∅ := Set.subset_empty_iff.1 (by simpa using hs)
    have hcompl_univ : Kᶜ = Set.univ := by rw [hK_empty, compl_empty]
    exact ⟨1, one_pos, ballConcentration_le_iff.2 fun _ ↦
      (measure_mono (Set.subset_univ _)).trans (hcompl_univ ▸ hK_compl.le)⟩

end PolishConcentration

section MedianRadius

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- For a probability measure, the set of radii with closed-ball concentration at most `1 / 2` is
bounded above. -/
theorem bddAbove_setOf_ballConcentration_le_half (ρ : Measure X) [IsProbabilityMeasure ρ] :
    BddAbove {r : ℝ | 0 < r ∧ ballConcentration ρ r ≤ (1 / 2 : ℝ≥0∞)} := by
  have huniv_ne : (Set.univ : Set X).Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h
    exact one_ne_zero (measure_univ (μ := ρ) ▸ (by rw [h, measure_empty] : ρ Set.univ = 0))
  obtain ⟨x₀, -⟩ := huniv_ne
  have hunion : (⋃ n : ℕ, Metric.closedBall x₀ (n : ℝ)) = Set.univ := by
    ext y; simp only [mem_iUnion, Metric.mem_closedBall, mem_univ, iff_true]
    exact exists_nat_ge (dist y x₀)
  have hmono : Monotone fun n : ℕ ↦ Metric.closedBall x₀ (n : ℝ) := fun _ _ hmn ↦
    Metric.closedBall_subset_closedBall (Nat.cast_le.2 hmn)
  have hsup : (⨆ n : ℕ, ρ (Metric.closedBall x₀ (n : ℝ))) = 1 := by
    rw [← hmono.measure_iUnion, hunion, measure_univ]
  obtain ⟨n, hn⟩ := lt_iSup_iff.1
    (hsup.symm ▸ ENNReal.half_lt_self one_ne_zero ENNReal.one_ne_top :
      (1 / 2 : ℝ≥0∞) < ⨆ n : ℕ, ρ (Metric.closedBall x₀ (n : ℝ)))
  refine ⟨(n : ℝ), fun r hr ↦ ?_⟩
  by_contra hnr; push Not at hnr
  exact not_lt_of_ge hr.2
    (hn.trans_le ((le_ballConcentration ρ x₀ n).trans (ballConcentration_mono ρ hnr.le)))

/-- The median concentration radius is always nonnegative. -/
theorem medianConcentrationRadius_nonneg (ρ : Measure X) : 0 ≤ medianConcentrationRadius ρ :=
  Real.sSup_nonneg fun _ hr ↦ hr.1.le

/-- For a probability measure, `medianConcentrationRadius` is unchanged if closed-ball
concentration is replaced by open-ball concentration. -/
theorem medianConcentrationRadius_eq_open (ρ : Measure X) [IsProbabilityMeasure ρ] :
    medianConcentrationRadius ρ =
      sSup {r : ℝ | 0 < r ∧ openBallConcentration ρ r ≤ (1 / 2 : ℝ≥0∞)} := by
  let Sc : Set ℝ := {r : ℝ | 0 < r ∧ ballConcentration ρ r ≤ (1 / 2 : ℝ≥0∞)}
  let So : Set ℝ := {r : ℝ | 0 < r ∧ openBallConcentration ρ r ≤ (1 / 2 : ℝ≥0∞)}
  have hsub : Sc ⊆ So := fun r hr ↦
    ⟨hr.1, (openBallConcentration_le_ballConcentration ρ r).trans hr.2⟩
  obtain ⟨M, hM⟩ := bddAbove_setOf_ballConcentration_le_half ρ
  have hbdd_o : BddAbove So := ⟨max M 0 + 1, fun r hr ↦ by
    by_contra hgt; push Not at hgt
    have hle : max M 0 + 1 / 2 ≤ M := hM ⟨by linarith [le_max_right M 0],
      (ballConcentration_le_openBallConcentration_of_lt ρ (by linarith)).trans hr.2⟩
    linarith [le_max_left M 0]⟩
  rw [medianConcentrationRadius_def]; change sSup Sc = sSup So
  by_cases hne_o : So.Nonempty
  · obtain ⟨r₀, hr₀⟩ := hne_o
    have hne_c : Sc.Nonempty := ⟨r₀ / 2, half_pos hr₀.1,
      (ballConcentration_le_openBallConcentration_of_lt ρ (half_lt_self hr₀.1)).trans hr₀.2⟩
    refine le_antisymm (csSup_le_csSup hbdd_o hne_c hsub) (csSup_le ⟨r₀, hr₀⟩ fun r hr ↦ ?_)
    by_contra hlt; push Not at hlt
    have h0 : 0 ≤ sSup Sc := Real.sSup_nonneg fun _ h ↦ h.1.le
    have hr'_le : (sSup Sc + r) / 2 ≤ sSup Sc := le_csSup ⟨M, hM⟩
      ⟨by linarith [hr.1],
        (ballConcentration_le_openBallConcentration_of_lt ρ (by linarith)).trans hr.2⟩
    linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hne_o
    have hne_c : Sc = ∅ := Set.subset_empty_iff.1 (hne_o ▸ hsub)
    rw [hne_c, hne_o]

/-- At the median concentration radius, the open-ball concentration of any measure `ρ` is at most
`1 / 2`. -/
theorem openBallConcentration_medianConcentrationRadius_le (ρ : Measure X) :
    openBallConcentration ρ (medianConcentrationRadius ρ) ≤ (1 / 2 : ℝ≥0∞) := by
  rw [openBallConcentration_eq_iSup_ballConcentration_lt]
  refine iSup₂_le fun r hr ↦ ?_
  rcases eq_or_lt_of_le (medianConcentrationRadius_nonneg ρ) with h0 | hpos
  · exact ballConcentration_le_iff.2 fun x ↦ by
      rw [Metric.closedBall_eq_empty.2 (by linarith : r < 0), measure_empty]; exact zero_le
  · let Sc : Set ℝ := {s : ℝ | 0 < s ∧ ballConcentration ρ s ≤ (1 / 2 : ℝ≥0∞)}
    have hne : Sc.Nonempty := by
      by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h
      have hzero : medianConcentrationRadius ρ = 0 := by
        rw [medianConcentrationRadius_def]; change sSup Sc = 0; rw [h, Real.sSup_empty]
      linarith
    obtain ⟨s, hs, hrs⟩ := exists_lt_of_lt_csSup hne hr
    exact (ballConcentration_mono ρ hrs.le).trans hs.2

/-- Strictly above the median concentration radius, closed-ball concentration exceeds `1 / 2`. -/
theorem half_lt_ballConcentration_of_medianConcentrationRadius_lt (ρ : Measure X)
    [IsProbabilityMeasure ρ] {r : ℝ} (hr : medianConcentrationRadius ρ < r) :
    (1 / 2 : ℝ≥0∞) < ballConcentration ρ r := by
  by_contra hle; push Not at hle
  exact not_lt_of_ge (le_csSup (bddAbove_setOf_ballConcentration_le_half ρ)
    ⟨(medianConcentrationRadius_nonneg ρ).trans_lt hr, hle⟩) hr

/-- Strictly above the median concentration radius, open-ball concentration exceeds `1 / 2`. -/
theorem half_lt_openBallConcentration_of_medianConcentrationRadius_lt (ρ : Measure X)
    [IsProbabilityMeasure ρ] {r : ℝ} (hr : medianConcentrationRadius ρ < r) :
    (1 / 2 : ℝ≥0∞) < openBallConcentration ρ r :=
  (half_lt_ballConcentration_of_medianConcentrationRadius_lt ρ (by linarith :
      medianConcentrationRadius ρ < (medianConcentrationRadius ρ + r) / 2)).trans_le
    (ballConcentration_le_openBallConcentration_of_lt ρ (by linarith))

end MedianRadius

/-! ### Diagonal neighborhoods, Fréchet bounds, and multi-marginal lower bounds -/

section DiagNbhd

variable {X : Type*} [PseudoMetricSpace X]

/-- The open `β`-neighborhood of the fat diagonal in `Fin N → X`. -/
def openDiagNbhd (N : ℕ) (β : ℝ) : Set (Fin N → X) :=
  {x | ∃ i j : Fin N, i ≠ j ∧ dist (x i) (x j) < β}

theorem openDiagNbhd_def (N : ℕ) (β : ℝ) :
    openDiagNbhd (X := X) N β = {x | ∃ i j : Fin N, i ≠ j ∧ dist (x i) (x j) < β} := by rfl

@[simp, grind =]
theorem mem_openDiagNbhd {N : ℕ} {β : ℝ} {x : Fin N → X} :
    x ∈ openDiagNbhd N β ↔ ∃ i j : Fin N, i ≠ j ∧ dist (x i) (x j) < β := Iff.rfl

/-- The closed `β`-neighborhood of the fat diagonal in `Fin N → X`. -/
def closedDiagNbhd (N : ℕ) (β : ℝ) : Set (Fin N → X) :=
  {x | ∃ i j : Fin N, i ≠ j ∧ dist (x i) (x j) ≤ β}

theorem closedDiagNbhd_def (N : ℕ) (β : ℝ) :
    closedDiagNbhd (X := X) N β = {x | ∃ i j : Fin N, i ≠ j ∧ dist (x i) (x j) ≤ β} := by rfl

@[simp, grind =]
theorem mem_closedDiagNbhd {N : ℕ} {β : ℝ} {x : Fin N → X} :
    x ∈ closedDiagNbhd N β ↔ ∃ i j : Fin N, i ≠ j ∧ dist (x i) (x j) ≤ β := Iff.rfl

/-- The open `β`-neighborhood of the diagonal in `X × X`. -/
def openDiagNbhd2 (β : ℝ) : Set (X × X) := {p | dist p.1 p.2 < β}

theorem openDiagNbhd2_def (β : ℝ) : openDiagNbhd2 (X := X) β = {p | dist p.1 p.2 < β} := by rfl

@[simp, grind =]
theorem mem_openDiagNbhd2 {β : ℝ} {p : X × X} : p ∈ openDiagNbhd2 β ↔ dist p.1 p.2 < β := Iff.rfl

/-- The closed `β`-neighborhood of the diagonal in `X × X`. -/
def closedDiagNbhd2 (β : ℝ) : Set (X × X) := {p | dist p.1 p.2 ≤ β}

theorem closedDiagNbhd2_def (β : ℝ) : closedDiagNbhd2 (X := X) β = {p | dist p.1 p.2 ≤ β} := by rfl

@[simp, grind =]
theorem mem_closedDiagNbhd2 {β : ℝ} {p : X × X} : p ∈ closedDiagNbhd2 β ↔ dist p.1 p.2 ≤ β :=
  Iff.rfl

theorem isOpen_openDiagNbhd (N : ℕ) (β : ℝ) : IsOpen (openDiagNbhd (X := X) N β) := by
  have heq : openDiagNbhd (X := X) N β =
      ⋃ (i : Fin N) (j : Fin N) (_ : i ≠ j), {x : Fin N → X | dist (x i) (x j) < β} := by
    ext x; simp [openDiagNbhd]
  rw [heq]
  exact isOpen_iUnion fun i ↦ isOpen_iUnion fun j ↦ isOpen_iUnion fun _ ↦
    isOpen_lt ((continuous_apply i).dist (continuous_apply j)) continuous_const

theorem isClosed_closedDiagNbhd (N : ℕ) (β : ℝ) : IsClosed (closedDiagNbhd (X := X) N β) := by
  have heq : closedDiagNbhd (X := X) N β =
      ⋃ p ∈ (Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 ≠ p.2) : Set (Fin N × Fin N)),
        {x : Fin N → X | dist (x p.1) (x p.2) ≤ β} := by
    ext x; simp [closedDiagNbhd]
  rw [heq]
  exact (Finset.finite_toSet _).isClosed_biUnion fun p _ ↦
    isClosed_le ((continuous_apply p.1).dist (continuous_apply p.2)) continuous_const

theorem isOpen_openDiagNbhd2 (β : ℝ) : IsOpen (openDiagNbhd2 (X := X) β) :=
  isOpen_lt continuous_dist continuous_const

theorem isClosed_closedDiagNbhd2 (β : ℝ) : IsClosed (closedDiagNbhd2 (X := X) β) :=
  isClosed_le continuous_dist continuous_const

theorem openDiagNbhd_subset_closedDiagNbhd (N : ℕ) (β : ℝ) :
    openDiagNbhd (X := X) N β ⊆ closedDiagNbhd N β :=
  fun _ ⟨i, j, hij, h⟩ ↦ ⟨i, j, hij, h.le⟩

theorem openDiagNbhd2_subset_closedDiagNbhd2 (β : ℝ) :
    openDiagNbhd2 (X := X) β ⊆ closedDiagNbhd2 β :=
  fun _ h ↦ mem_closedDiagNbhd2.2 (le_of_lt (mem_openDiagNbhd2.1 h))

@[gcongr]
theorem openDiagNbhd_mono (N : ℕ) {α β : ℝ} (h : α ≤ β) :
    openDiagNbhd (X := X) N α ⊆ openDiagNbhd N β :=
  fun _ ⟨i, j, hij, hlt⟩ ↦ ⟨i, j, hij, hlt.trans_le h⟩

@[gcongr]
theorem closedDiagNbhd_mono (N : ℕ) {α β : ℝ} (h : α ≤ β) :
    closedDiagNbhd (X := X) N α ⊆ closedDiagNbhd N β :=
  fun _ ⟨i, j, hij, hle⟩ ↦ ⟨i, j, hij, hle.trans h⟩

@[gcongr]
theorem openDiagNbhd2_mono {α β : ℝ} (h : α ≤ β) : openDiagNbhd2 (X := X) α ⊆ openDiagNbhd2 β :=
  fun _ hlt ↦ mem_openDiagNbhd2.2 ((mem_openDiagNbhd2.1 hlt).trans_le h)

@[gcongr]
theorem closedDiagNbhd2_mono {α β : ℝ} (h : α ≤ β) :
    closedDiagNbhd2 (X := X) α ⊆ closedDiagNbhd2 β :=
  fun _ hle ↦ mem_closedDiagNbhd2.2 ((mem_closedDiagNbhd2.1 hle).trans h)

theorem closedDiagNbhd_subset_openDiagNbhd_of_lt (N : ℕ) {α β : ℝ} (h : α < β) :
    closedDiagNbhd (X := X) N α ⊆ openDiagNbhd N β :=
  fun _ ⟨i, j, hij, hle⟩ ↦ ⟨i, j, hij, hle.trans_lt h⟩

theorem closedDiagNbhd2_subset_openDiagNbhd2_of_lt {α β : ℝ} (h : α < β) :
    closedDiagNbhd2 (X := X) α ⊆ openDiagNbhd2 β :=
  fun _ hle ↦ mem_openDiagNbhd2.2 ((mem_closedDiagNbhd2.1 hle).trans_lt h)

end DiagNbhd

end MeasureTheory

namespace TauCeti.IsCoupling

open MeasureTheory

section Frechet

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {π : Measure (X × Y)} {μ : Measure X} {ν : Measure Y}

/-- Upper Fréchet bound (left marginal): `π (s ×ˢ t) ≤ μ s` for any coupling `π` of `μ` and `ν`. -/
theorem measure_prod_le_left (hπ : IsCoupling π μ ν) (s : Set X) (t : Set Y) :
    π (s ×ˢ t) ≤ μ s := by
  calc π (s ×ˢ t) ≤ π (Prod.fst ⁻¹' s) := measure_mono fun _ hp ↦ hp.1
    _ ≤ π.fst s := Measure.le_map_apply measurable_fst.aemeasurable s
    _ = μ s := by rw [hπ.fst_eq]

/-- Upper Fréchet bound (right marginal): `π (s ×ˢ t) ≤ ν t` for any coupling `π` of `μ` and `ν`. -/
theorem measure_prod_le_right (hπ : IsCoupling π μ ν) (s : Set X) (t : Set Y) :
    π (s ×ˢ t) ≤ ν t := by
  calc π (s ×ˢ t) ≤ π (Prod.snd ⁻¹' t) := measure_mono fun _ hp ↦ hp.2
    _ ≤ π.snd t := Measure.le_map_apply measurable_snd.aemeasurable t
    _ = ν t := by rw [hπ.snd_eq]

/-- Lower Fréchet bound in `ℝ≥0∞`: for a coupling of probability measures,
`μ s + ν t ≤ π (s ×ˢ t) + 1`. -/
theorem add_le_measure_prod_add_one [IsProbabilityMeasure μ] (hπ : IsCoupling π μ ν)
    {s : Set X} (hs : MeasurableSet s) {t : Set Y} (ht : MeasurableSet t) :
    μ s + ν t ≤ π (s ×ˢ t) + 1 := by
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have hinter : (s ×ˢ Set.univ) ∩ (Set.univ ×ˢ t) = s ×ˢ t := by ext ⟨x, y⟩; simp
  have hadd := measure_union_add_inter (μ := π) (s ×ˢ Set.univ) (MeasurableSet.univ.prod ht)
  rw [hinter, hπ.measure_prod_univ hs, hπ.measure_univ_prod ht] at hadd
  calc μ s + ν t = π ((s ×ˢ Set.univ) ∪ (Set.univ ×ˢ t)) + π (s ×ˢ t) := hadd.symm
    _ ≤ 1 + π (s ×ˢ t) := add_le_add_left prob_le_one _
    _ = π (s ×ˢ t) + 1 := add_comm _ _

/-- Two-sided Fréchet bounds in `ℝ` for a self-coupling of a probability measure. -/
theorem frechet_bounds_real {ρ : Measure X} [IsProbabilityMeasure ρ] {π : Measure (X × X)}
    (hπ : IsCoupling π ρ ρ) {A : Set X} (hA : MeasurableSet A) :
    max 0 (2 * ρ.real A - 1) ≤ π.real (A ×ˢ A) ∧ π.real (A ×ˢ A) ≤ ρ.real A := by
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  refine ⟨max_le ENNReal.toReal_nonneg ?_,
    ENNReal.toReal_mono (measure_ne_top ρ A) (hπ.measure_prod_le_left A A)⟩
  have h2 := ENNReal.toReal_mono
    (ENNReal.add_ne_top.2 ⟨measure_ne_top π _, ENNReal.one_ne_top⟩)
    (hπ.add_le_measure_prod_add_one hA hA)
  rw [ENNReal.toReal_add (measure_ne_top ρ A) (measure_ne_top ρ A),
    ENNReal.toReal_add (measure_ne_top π _) ENNReal.one_ne_top, ENNReal.toReal_one] at h2
  simp only [Measure.real]; linarith

end Frechet

section DiagNbhd2

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {π : Measure (X × X)} {ρ : Measure X}

/-- Two-marginal open diagonal-neighborhood lower bound in `ℝ≥0∞`. -/
theorem two_mul_openBallConcentration_le_openDiagNbhd2_add_one [IsProbabilityMeasure ρ]
    (hπ : IsCoupling π ρ ρ) (β : ℝ) :
    2 * openBallConcentration ρ (β / 2) ≤ π (openDiagNbhd2 β) + 1 := by
  rw [openBallConcentration_def, ENNReal.mul_iSup]
  refine iSup_le fun x ↦ ?_
  have hsub : Metric.ball x (β / 2) ×ˢ Metric.ball x (β / 2) ⊆ openDiagNbhd2 β := fun p hp ↦ by
    rw [Set.mem_prod, Metric.mem_ball, Metric.mem_ball] at hp; rw [mem_openDiagNbhd2]
    have htri := dist_triangle p.1 x p.2; rw [dist_comm x p.2] at htri; linarith
  calc 2 * ρ (Metric.ball x (β / 2))
      = ρ (Metric.ball x (β / 2)) + ρ (Metric.ball x (β / 2)) := two_mul _
    _ ≤ π (Metric.ball x (β / 2) ×ˢ Metric.ball x (β / 2)) + 1 :=
        hπ.add_le_measure_prod_add_one Metric.isOpen_ball.measurableSet
          Metric.isOpen_ball.measurableSet
    _ ≤ π (openDiagNbhd2 β) + 1 := add_le_add_left (measure_mono hsub) 1

/-- Two-marginal open diagonal-neighborhood lower bound in `ℝ`. -/
theorem two_mul_openBallConcentration_toReal_sub_one_le [IsProbabilityMeasure ρ]
    (hπ : IsCoupling π ρ ρ) (β : ℝ) :
    2 * (openBallConcentration ρ (β / 2)).toReal - 1 ≤ π.real (openDiagNbhd2 β) := by
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have h2 := ENNReal.toReal_mono
    (ENNReal.add_ne_top.2 ⟨measure_ne_top π _, ENNReal.one_ne_top⟩)
    (hπ.two_mul_openBallConcentration_le_openDiagNbhd2_add_one β)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat,
    ENNReal.toReal_add (measure_ne_top π _) ENNReal.one_ne_top, ENNReal.toReal_one] at h2
  simp only [Measure.real]; linarith

/-- Two-marginal closed diagonal-neighborhood lower bound in `ℝ≥0∞`. -/
theorem two_mul_ballConcentration_le_closedDiagNbhd2_add_one [IsProbabilityMeasure ρ]
    (hπ : IsCoupling π ρ ρ) (β : ℝ) :
    2 * ballConcentration ρ (β / 2) ≤ π (closedDiagNbhd2 β) + 1 := by
  rw [ballConcentration_def, ENNReal.mul_iSup]
  refine iSup_le fun x ↦ ?_
  have hsub : Metric.closedBall x (β / 2) ×ˢ Metric.closedBall x (β / 2) ⊆ closedDiagNbhd2 β :=
    fun p hp ↦ by
      rw [Set.mem_prod, Metric.mem_closedBall, Metric.mem_closedBall] at hp
      rw [mem_closedDiagNbhd2]
      have htri := dist_triangle p.1 x p.2; rw [dist_comm x p.2] at htri; linarith
  calc 2 * ρ (Metric.closedBall x (β / 2))
      = ρ (Metric.closedBall x (β / 2)) + ρ (Metric.closedBall x (β / 2)) := two_mul _
    _ ≤ π (Metric.closedBall x (β / 2) ×ˢ Metric.closedBall x (β / 2)) + 1 :=
        hπ.add_le_measure_prod_add_one Metric.isClosed_closedBall.measurableSet
          Metric.isClosed_closedBall.measurableSet
    _ ≤ π (closedDiagNbhd2 β) + 1 := add_le_add_left (measure_mono hsub) 1

/-- Two-marginal closed diagonal-neighborhood lower bound in `ℝ`. -/
theorem two_mul_ballConcentration_toReal_sub_one_le [IsProbabilityMeasure ρ]
    (hπ : IsCoupling π ρ ρ) (β : ℝ) :
    2 * (ballConcentration ρ (β / 2)).toReal - 1 ≤ π.real (closedDiagNbhd2 β) := by
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have h2 := ENNReal.toReal_mono
    (ENNReal.add_ne_top.2 ⟨measure_ne_top π _, ENNReal.one_ne_top⟩)
    (hπ.two_mul_ballConcentration_le_closedDiagNbhd2_add_one β)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat,
    ENNReal.toReal_add (measure_ne_top π _) ENNReal.one_ne_top, ENNReal.toReal_one] at h2
  simp only [Measure.real]; linarith

end DiagNbhd2

end TauCeti.IsCoupling

namespace MeasureTheory

section MultiDiagBounds

private theorem mul_measure_le_diag_of_pair_subset {X : Type*} [MeasurableSpace X]
    {N : ℕ} (hN : 1 ≤ N) {π : Measure (Fin N → X)} {ρ : Measure X} [IsProbabilityMeasure ρ]
    (hπ : TauCeti.Measure.IsMultiCoupling π (fun _ ↦ ρ))
    {B : Set X} (hB : MeasurableSet B) {D : Set (Fin N → X)}
    (hBD : ∀ x : Fin N → X, (∃ i j : Fin N, i ≠ j ∧ x i ∈ B ∧ x j ∈ B) → x ∈ D) :
    (N : ℝ≥0∞) * ρ B ≤ ((N - 1 : ℕ) : ℝ≥0∞) * π D + 1 := by
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure ⟨0, hN⟩
  set E : Set (Fin N → X) :=
    ⋃ (i : Fin N) (j : Fin N) (_ : i ≠ j), (Function.eval i ⁻¹' B) ∩ (Function.eval j ⁻¹' B)
  have hE_meas : MeasurableSet E :=
    MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦
      (measurable_pi_apply i hB).inter (measurable_pi_apply j hB)
  have hE_sub : E ⊆ D := fun x hx ↦ by
    simp only [E, mem_iUnion, mem_inter_iff, mem_preimage, Function.eval] at hx
    obtain ⟨i, j, hij, hxi, hxj⟩ := hx; exact hBD x ⟨i, j, hij, hxi, hxj⟩
  have hpt : ∀ x : Fin N → X,
      (∑ i : Fin N, (Function.eval i ⁻¹' B).indicator (1 : (Fin N → X) → ℝ≥0∞) x) ≤
        ((N - 1 : ℕ) : ℝ≥0∞) * E.indicator (1 : (Fin N → X) → ℝ≥0∞) x + 1 := by
    intro x
    by_cases hx : x ∈ E
    · rw [Set.indicator_of_mem hx, Pi.one_apply, mul_one]
      calc (∑ i : Fin N, (Function.eval i ⁻¹' B).indicator (1 : (Fin N → X) → ℝ≥0∞) x)
          ≤ ∑ _i : Fin N, (1 : ℝ≥0∞) :=
            Finset.sum_le_sum fun _ _ ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le) _
        _ = (N : ℝ≥0∞) := by simp
        _ = ((N - 1 : ℕ) : ℝ≥0∞) + 1 := by
            have : N = N - 1 + 1 := (Nat.sub_add_cancel hN).symm
            conv_lhs => rw [this]
            push_cast
            rfl
    · rw [Set.indicator_of_notMem hx, mul_zero, zero_add]
      by_cases hex : ∃ i : Fin N, x i ∈ B
      · obtain ⟨i₀, hi₀⟩ := hex
        have huniq : ∀ i : Fin N, i ≠ i₀ → x ∉ Function.eval i ⁻¹' B := fun i hi hxi ↦ hx <| by
          simp only [E, mem_iUnion, mem_inter_iff, mem_preimage, Function.eval]
          exact ⟨i, i₀, hi, hxi, hi₀⟩
        rw [Finset.sum_eq_single i₀]
        · exact Set.indicator_le_self' (fun _ _ ↦ zero_le) _
        · intro i _ hi; exact Set.indicator_of_notMem (huniq i hi) _
        · intro h; exact absurd (Finset.mem_univ i₀) h
      · push Not at hex
        have hzero :
            (∑ i : Fin N, (Function.eval i ⁻¹' B).indicator (1 : (Fin N → X) → ℝ≥0∞) x) = 0 :=
          Finset.sum_eq_zero fun i _ ↦
            Set.indicator_of_notMem (show x ∉ Function.eval i ⁻¹' B from hex i) _
        rw [hzero]; exact zero_le
  have hlint := lintegral_mono (μ := π) hpt
  have hlhs :
      ∫⁻ x, (∑ i : Fin N, (Function.eval i ⁻¹' B).indicator (1 : (Fin N → X) → ℝ≥0∞) x) ∂π =
        (N : ℝ≥0∞) * ρ B := by
    rw [lintegral_finsetSum (f := fun i x ↦ (Function.eval i ⁻¹' B).indicator 1 x) _
      fun i _ ↦ measurable_one.indicator (measurable_pi_apply i hB)]
    have hterm : ∀ i : Fin N,
        ∫⁻ x, (Function.eval i ⁻¹' B).indicator (1 : (Fin N → X) → ℝ≥0∞) x ∂π = ρ B := fun i ↦ by
      rw [lintegral_indicator_one (measurable_pi_apply i hB),
        ← Measure.map_apply (measurable_pi_apply i) hB, hπ.marginal_eq i]
    simp [hterm]
  have hrhs :
      ∫⁻ x, (((N - 1 : ℕ) : ℝ≥0∞) * E.indicator (1 : (Fin N → X) → ℝ≥0∞) x + 1) ∂π =
        ((N - 1 : ℕ) : ℝ≥0∞) * π E + 1 := by
    rw [lintegral_add_right _ measurable_const,
      lintegral_const_mul _ (measurable_one.indicator hE_meas),
      lintegral_indicator_one hE_meas, lintegral_const, measure_univ, mul_one]
  rw [hlhs, hrhs] at hlint
  exact hlint.trans (by gcongr)

private theorem toReal_div_sub_one_le_of_mul_le {N : ℕ} (hN : 2 ≤ N) {a b : ℝ≥0∞}
    (hb : b ≠ ⊤) (h : (N : ℝ≥0∞) * a ≤ ((N - 1 : ℕ) : ℝ≥0∞) * b + 1) :
    ((N : ℝ) * a.toReal - 1) / ((N : ℝ) - 1) ≤ b.toReal := by
  have hN1 : 1 ≤ N := by omega
  have h2 := ENNReal.toReal_mono
    (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hb, ENNReal.one_ne_top⟩) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_add (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hb) ENNReal.one_ne_top,
    ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_one,
    Nat.cast_sub hN1, Nat.cast_one] at h2
  have hpos : (0 : ℝ) < (N : ℝ) - 1 := by have : (2 : ℝ) ≤ (N : ℝ) := Nat.cast_le.2 hN; linarith
  rw [div_le_iff₀ hpos]; linarith

private theorem pos_of_one_div_lt_of_mul_le {N : ℕ} {a b : ℝ≥0∞} (hconc : (1 / (N : ℝ≥0∞)) < a)
    (hge : 1 ≤ N → (N : ℝ≥0∞) * a ≤ ((N - 1 : ℕ) : ℝ≥0∞) * b + 1) : 0 < b := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp at hconc
  · have hmul : (1 : ℝ≥0∞) < (N : ℝ≥0∞) * a := by
      have hdiv : (1 : ℝ≥0∞) / (N : ℝ≥0∞) < a := hconc
      rwa [ENNReal.div_lt_iff (.inl (Nat.cast_ne_zero.2 hN.ne'))
        (.inl (ENNReal.natCast_ne_top N)), mul_comm] at hdiv
    by_contra h0
    have hbound := hge hN
    rw [nonpos_iff_eq_zero.1 (not_lt.1 h0), mul_zero, zero_add] at hbound
    exact not_lt_of_ge hbound hmul

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- General $N$-marginal open diagonal-neighborhood lower bound in `ℝ≥0∞`. -/
theorem multiCoupling_measure_openDiagNbhd_ge {N : ℕ} (hN : 1 ≤ N)
    {π : Measure (Fin N → X)} {ρ : Measure X} [IsProbabilityMeasure ρ]
    (hπ : TauCeti.Measure.IsMultiCoupling π (fun _ ↦ ρ)) (β : ℝ) :
    (N : ℝ≥0∞) * openBallConcentration ρ (β / 2) ≤
      ((N - 1 : ℕ) : ℝ≥0∞) * π (openDiagNbhd N β) + 1 := by
  rw [openBallConcentration_def, ENNReal.mul_iSup]
  refine iSup_le fun x₀ ↦
    mul_measure_le_diag_of_pair_subset hN hπ Metric.isOpen_ball.measurableSet ?_
  rintro x ⟨i, j, hij, hxi, hxj⟩
  rw [Metric.mem_ball] at hxi hxj
  have htri := dist_triangle (x i) x₀ (x j); rw [dist_comm x₀ (x j)] at htri
  exact ⟨i, j, hij, by linarith⟩

/-- General $N$-marginal open diagonal-neighborhood lower bound in `ℝ` for `N ≥ 2`. -/
theorem multiCoupling_measure_openDiagNbhd_real_ge {N : ℕ} (hN : 2 ≤ N)
    {π : Measure (Fin N → X)} {ρ : Measure X} [IsProbabilityMeasure ρ]
    (hπ : TauCeti.Measure.IsMultiCoupling π (fun _ ↦ ρ)) (β : ℝ) :
    ((N : ℝ) * (openBallConcentration ρ (β / 2)).toReal - 1) / ((N : ℝ) - 1) ≤
      π.real (openDiagNbhd N β) := by
  have hN1 : 1 ≤ N := by omega
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure ⟨0, hN1⟩
  exact toReal_div_sub_one_le_of_mul_le hN (measure_ne_top π _)
    (multiCoupling_measure_openDiagNbhd_ge hN1 hπ β)

/-- General $N$-marginal closed diagonal-neighborhood lower bound in `ℝ≥0∞`. -/
theorem multiCoupling_measure_closedDiagNbhd_ge {N : ℕ} (hN : 1 ≤ N)
    {π : Measure (Fin N → X)} {ρ : Measure X} [IsProbabilityMeasure ρ]
    (hπ : TauCeti.Measure.IsMultiCoupling π (fun _ ↦ ρ)) (β : ℝ) :
    (N : ℝ≥0∞) * ballConcentration ρ (β / 2) ≤
      ((N - 1 : ℕ) : ℝ≥0∞) * π (closedDiagNbhd N β) + 1 := by
  rw [ballConcentration_def, ENNReal.mul_iSup]
  refine iSup_le fun x₀ ↦
    mul_measure_le_diag_of_pair_subset hN hπ Metric.isClosed_closedBall.measurableSet ?_
  rintro x ⟨i, j, hij, hxi, hxj⟩
  rw [Metric.mem_closedBall] at hxi hxj
  have htri := dist_triangle (x i) x₀ (x j); rw [dist_comm x₀ (x j)] at htri
  exact ⟨i, j, hij, by linarith⟩

/-- General $N$-marginal closed diagonal-neighborhood lower bound in `ℝ` for `N ≥ 2`. -/
theorem multiCoupling_measure_closedDiagNbhd_real_ge {N : ℕ} (hN : 2 ≤ N)
    {π : Measure (Fin N → X)} {ρ : Measure X} [IsProbabilityMeasure ρ]
    (hπ : TauCeti.Measure.IsMultiCoupling π (fun _ ↦ ρ)) (β : ℝ) :
    ((N : ℝ) * (ballConcentration ρ (β / 2)).toReal - 1) / ((N : ℝ) - 1) ≤
      π.real (closedDiagNbhd N β) := by
  have hN1 : 1 ≤ N := by omega
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure ⟨0, hN1⟩
  exact toReal_div_sub_one_le_of_mul_le hN (measure_ne_top π _)
    (multiCoupling_measure_closedDiagNbhd_ge hN1 hπ β)

/-- If open-ball concentration at radius `β / 2` strictly exceeds `1 / N`, then every $N$-marginal
self-coupling assigns strictly positive mass to `openDiagNbhd N β`. -/
theorem multiCoupling_measure_openDiagNbhd_pos {N : ℕ} {π : Measure (Fin N → X)}
    {ρ : Measure X} [IsProbabilityMeasure ρ]
    (hπ : TauCeti.Measure.IsMultiCoupling π (fun _ ↦ ρ)) {β : ℝ}
    (hconc : (1 / (N : ℝ≥0∞)) < openBallConcentration ρ (β / 2)) :
    0 < π (openDiagNbhd N β) :=
  pos_of_one_div_lt_of_mul_le hconc fun hN ↦ multiCoupling_measure_openDiagNbhd_ge hN hπ β

/-- If closed-ball concentration at radius `β / 2` strictly exceeds `1 / N`, then every
$N$-marginal self-coupling assigns strictly positive mass to `closedDiagNbhd N β`. -/
theorem multiCoupling_measure_closedDiagNbhd_pos {N : ℕ} {π : Measure (Fin N → X)}
    {ρ : Measure X} [IsProbabilityMeasure ρ]
    (hπ : TauCeti.Measure.IsMultiCoupling π (fun _ ↦ ρ)) {β : ℝ}
    (hconc : (1 / (N : ℝ≥0∞)) < ballConcentration ρ (β / 2)) :
    0 < π (closedDiagNbhd N β) :=
  pos_of_one_div_lt_of_mul_le hconc fun hN ↦ multiCoupling_measure_closedDiagNbhd_ge hN hπ β

end MultiDiagBounds

/-! ### Non-vacuity and non-tautology witnesses on `ℝ` -/

section Witnesses

/-- A Dirac mass on `ℝ` has unit point concentration. -/
theorem pointConcentration_dirac_zero_real : pointConcentration (Measure.dirac (0 : ℝ)) = 1 :=
  le_antisymm (pointConcentration_le_iff.2 fun _ ↦ prob_le_one)
    (calc (1 : ℝ≥0∞) = Measure.dirac (0 : ℝ) {0} := by simp
      _ ≤ pointConcentration (Measure.dirac (0 : ℝ)) := le_pointConcentration _ 0)

/-- A Dirac mass on `ℝ` has zero median concentration radius. -/
theorem medianConcentrationRadius_dirac_zero_real :
    medianConcentrationRadius (Measure.dirac (0 : ℝ)) = 0 := by
  have hempty :
      {r : ℝ | 0 < r ∧ ballConcentration (Measure.dirac (0 : ℝ)) r ≤ (1 / 2 : ℝ≥0∞)} = ∅ := by
    ext r; simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_le]
    intro hr
    exact (ENNReal.half_lt_self one_ne_zero ENNReal.one_ne_top).trans_le
      (pointConcentration_dirac_zero_real ▸ pointConcentration_le_ballConcentration _ hr.le)
  rw [medianConcentrationRadius_def, hempty, Real.sSup_empty]

/-- The symmetric two-point probability measure $\frac{1}{2}\delta_0 + \frac{1}{2}\delta_2$ on
`ℝ` has median concentration radius `1`, with open-ball concentration `1 / 2` and closed-ball
concentration `1` at radius `1`. -/
theorem medianConcentrationRadius_twoPoint_real :
    let ρ : Measure ℝ := (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 2
    IsProbabilityMeasure ρ ∧ medianConcentrationRadius ρ = 1 ∧
      openBallConcentration ρ 1 = (1 / 2 : ℝ≥0∞) ∧ ballConcentration ρ 1 = 1 := by
  intro ρ
  have hprob : IsProbabilityMeasure ρ := ⟨by
    simp only [ρ, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one, ENNReal.add_halves]⟩
  have hball_lt : ∀ r : ℝ, 0 ≤ r → r < 1 → ballConcentration ρ r = (1 / 2 : ℝ≥0∞) := by
    intro r hr0 hr1
    refine le_antisymm (ballConcentration_le_iff.2 fun x ↦ ?_) ?_
    · simp only [ρ, add_apply, smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ Metric.isClosed_closedBall.measurableSet]
      by_cases h0 : (0 : ℝ) ∈ Metric.closedBall x r
      · have h2 : (2 : ℝ) ∉ Metric.closedBall x r := fun h2 ↦ by
          rw [Metric.mem_closedBall, Real.dist_eq] at h0 h2
          linarith [abs_le.1 h0, abs_le.1 h2]
        simp [h0, h2]
      · by_cases h2 : (2 : ℝ) ∈ Metric.closedBall x r <;> simp [h0, h2]
    · calc (1 / 2 : ℝ≥0∞)
          ≤ ρ (Metric.closedBall 0 r) := by
            simp only [ρ, add_apply, smul_apply, smul_eq_mul,
              Measure.dirac_apply' _ Metric.isClosed_closedBall.measurableSet,
              Set.indicator_of_mem (Metric.mem_closedBall_self hr0), Pi.one_apply, mul_one]
            exact le_self_add
        _ ≤ ballConcentration ρ r := le_ballConcentration ρ 0 r
  have hball_ge : ∀ r : ℝ, 1 ≤ r → ballConcentration ρ r = 1 := fun r hr1 ↦
    le_antisymm (ballConcentration_le_one ρ r) <| by
      have h0 : (0 : ℝ) ∈ Metric.closedBall 1 r := by
        rw [Metric.mem_closedBall, Real.dist_eq]; norm_num; linarith
      have h2 : (2 : ℝ) ∈ Metric.closedBall 1 r := by
        rw [Metric.mem_closedBall, Real.dist_eq]; norm_num; linarith
      calc (1 : ℝ≥0∞) = ρ (Metric.closedBall 1 r) := by
            simp only [ρ, add_apply, smul_apply, smul_eq_mul,
              Measure.dirac_apply' _ Metric.isClosed_closedBall.measurableSet,
              Set.indicator_of_mem h0, Set.indicator_of_mem h2, Pi.one_apply, mul_one,
              ENNReal.add_halves]
        _ ≤ ballConcentration ρ r := le_ballConcentration ρ 1 r
  have hmed : medianConcentrationRadius ρ = 1 := by
    have hset : {r : ℝ | 0 < r ∧ ballConcentration ρ r ≤ (1 / 2 : ℝ≥0∞)} = Set.Ioo 0 1 := by
      ext r; simp only [Set.mem_ofPred_eq, mem_Ioo]
      refine ⟨fun ⟨hr0, hrle⟩ ↦ ⟨hr0, ?_⟩, fun ⟨hr0, hr1⟩ ↦ ⟨hr0, (hball_lt r hr0.le hr1).le⟩⟩
      by_contra h1; push Not at h1; rw [hball_ge r h1] at hrle
      exact not_lt_of_ge hrle (ENNReal.half_lt_self one_ne_zero ENNReal.one_ne_top)
    rw [medianConcentrationRadius_def, hset, csSup_Ioo zero_lt_one]
  have hopen : openBallConcentration ρ 1 = (1 / 2 : ℝ≥0∞) := by
    refine le_antisymm (hmed ▸ openBallConcentration_medianConcentrationRadius_le ρ) ?_
    calc (1 / 2 : ℝ≥0∞)
        ≤ ρ (Metric.ball 0 1) := by
          simp only [ρ, add_apply, smul_apply, smul_eq_mul,
            Measure.dirac_apply' _ Metric.isOpen_ball.measurableSet,
            Set.indicator_of_mem (Metric.mem_ball_self zero_lt_one), Pi.one_apply, mul_one]
          exact le_self_add
      _ ≤ openBallConcentration ρ 1 := le_openBallConcentration ρ 0 1
  exact ⟨hprob, hmed, hopen, hball_ge 1 le_rfl⟩

/-- Non-vacuity witness for `supTransportCost`: between `δ₀` and `δ₂` on `ℝ` under distance cost,
the supremal transport cost equals `2`. -/
theorem supTransportCost_dist_dirac_zero_two_real :
    supTransportCost (fun p : ℝ × ℝ ↦ ENNReal.ofReal (dist p.1 p.2))
      (Measure.dirac 0) (Measure.dirac 2) = 2 := by
  have hpair : TauCeti.IsCoupling (Measure.dirac ((0 : ℝ), (2 : ℝ)))
      (Measure.dirac 0) (Measure.dirac 2) := by
    rw [← Measure.dirac_prod_dirac]; exact TauCeti.isCoupling_prod _ _
  have hmeas : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (dist p.1 p.2)) :=
    ENNReal.measurable_ofReal.comp measurable_dist
  refine le_antisymm ?_ ?_
  · calc supTransportCost (fun p : ℝ × ℝ ↦ ENNReal.ofReal (dist p.1 p.2))
            (Measure.dirac 0) (Measure.dirac 2)
        ≤ essSup (fun p : ℝ × ℝ ↦ ENNReal.ofReal (dist p.1 p.2))
            (Measure.dirac ((0 : ℝ), (2 : ℝ))) := supTransportCost_le_essSup hpair _
      _ = ENNReal.ofReal (dist (0 : ℝ) 2) := essSup_dirac _
      _ = 2 := by rw [Real.dist_eq]; norm_num
  · calc (2 : ℝ≥0∞) = ENNReal.ofReal (dist (0 : ℝ) 2) := by rw [Real.dist_eq]; norm_num
      _ = TauCeti.transportCost (fun p : ℝ × ℝ ↦ ENNReal.ofReal (dist p.1 p.2))
            (Measure.dirac 0) (Measure.dirac 2) := by
          rw [TauCeti.transportCost_dirac_dirac hmeas]
      _ ≤ supTransportCost (fun p : ℝ × ℝ ↦ ENNReal.ofReal (dist p.1 p.2))
            (Measure.dirac 0) (Measure.dirac 2) := transportCost_le_supTransportCost _ _ _

end Witnesses

end MeasureTheory
