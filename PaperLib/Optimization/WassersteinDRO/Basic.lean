/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling
public import PaperLib.Optimization.ChanceConstrained.WassersteinDualNorm

/-!
# Optimal Transport Ambiguity Balls, Pareto Tails, and Nearest-Neighbor Selection

Reusable infrastructure for general-cost optimal transport distributionally robust
optimization (OT-DRO):

1. **General-cost optimal transport ambiguity balls**: `Optimization.transportAmbiguityBall` built
   on `TauCeti.transportCost`, with radius/support/cost monotonicity, self-membership under
   vanishing diagonal cost, and exact bridges to `ChanceConstrained.wassersteinAmbiguityBall 1`
   and finite power-order `p`-Wasserstein balls (`0 < p < ∞`).
2. **Diameter worst-case robust optimization limit**: when the radius `ε` bounds the transport
   cost across `S ×ˢ S`, every Dirac measure in `S` lies in the ambiguity ball and worst-case
   suprema/infima over `transportAmbiguityBall` reduce to classical robust extrema over `S`.
3. **One-dimensional Pareto-type tail decay**: `Optimization.realPowerCost` and exact
   characterizations of shifted Dirac mass `(1 - α) • δ_0 + α • δ_x` and Markov tail bounds
   `Q.real {y | q ≤ |y|} ≤ ε * q⁻¹ ^ p` from `transportAmbiguityBall`.
4. **Deterministic nearest-neighbor subset selection**: `Optimization.nearestSubset` on finite
   linearly ordered index types with exact cardinality `min k (Fintype.card ι)` and score
   separation between selected and unselected indices.
5. **Non-vacuity and sharpness witnesses**: nontrivial witnesses on `ℝ` and `Fin 4` for diameter
   worst-case attainment, exact Pareto tail saturation vs overshoot, and sorted subset selection.

## Main declarations

- `Optimization.transportAmbiguityBall`, `Optimization.transportAmbiguityBall_def`,
  `Optimization.mem_transportAmbiguityBall_iff`,
  `Optimization.transportAmbiguityBall_mono_radius`,
  `Optimization.transportAmbiguityBall_mono_support`,
  `Optimization.transportAmbiguityBall_anti_cost`,
  `Optimization.self_mem_transportAmbiguityBall`,
  `Optimization.transportAmbiguityBall_edist_eq_wassersteinAmbiguityBall`,
  `Optimization.transportAmbiguityBall_edist_rpow_eq_wassersteinAmbiguityBall`.
- `Optimization.dirac_mem_transportAmbiguityBall_of_diam_le`,
  `Optimization.sSup_integral_transportAmbiguityBall_eq_of_diam_le`,
  `Optimization.sInf_integral_transportAmbiguityBall_eq_of_diam_le`.
- `Optimization.realPowerCost`, `Optimization.realPowerCost_def`,
  `Optimization.realPowerCost_apply`, `Optimization.measurable_realPowerCost`,
  `Optimization.twoPointShift_mem_transportAmbiguityBall_realPowerCost_iff`,
  `Optimization.le_mul_inv_rpow_of_twoPointShift_mem`,
  `Optimization.measureReal_abs_ge_le_mul_inv_rpow`,
  `Optimization.measureReal_ge_le_mul_inv_rpow`.
- `Optimization.nearestSubset`, `Optimization.nearestSubset_def`,
  `Optimization.card_nearestSubset`, `Optimization.score_le_of_mem_of_notMem_nearestSubset`,
  `Optimization.nearestSubset_nonempty`.
- `Optimization.diam_limit_interval_witness`,
  `Optimization.pareto_tail_saturation_and_overshoot_witness`,
  `Optimization.nearestSubset_fin4_witness`.

## References

* Liviu Aolaritei, Boubacar Bangoura, Saverio Bolognani, Nicolas Lanzetti, Florian Dörfler,
  *Hedging against Black Swans in Day-Ahead Energy Markets*, arXiv:2510.14328 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace Optimization

/-! ### 1. General-cost optimal transport ambiguity balls -/

section TransportAmbiguityBall

variable {Ξ : Type*} [MeasurableSpace Ξ]

/-- The optimal transport ambiguity ball of budget `ε` centered at `μ₀` and supported on `S`
with respect to cost `c : Ξ × Ξ → ℝ≥0∞`: probability measures `Q` with `Q Sᶜ = 0` and
`TauCeti.transportCost c μ₀ Q ≤ ENNReal.ofReal ε`. -/
def transportAmbiguityBall (c : Ξ × Ξ → ℝ≥0∞) (S : Set Ξ) (μ₀ : Measure Ξ) (ε : ℝ) :
    Set (Measure Ξ) :=
  {Q | IsProbabilityMeasure Q ∧ Q Sᶜ = 0 ∧ TauCeti.transportCost c μ₀ Q ≤ ENNReal.ofReal ε}

/-- Definitional unfolding of `Optimization.transportAmbiguityBall`. -/
theorem transportAmbiguityBall_def (c : Ξ × Ξ → ℝ≥0∞) (S : Set Ξ) (μ₀ : Measure Ξ) (ε : ℝ) :
    transportAmbiguityBall c S μ₀ ε =
      {Q | IsProbabilityMeasure Q ∧ Q Sᶜ = 0 ∧ TauCeti.transportCost c μ₀ Q ≤ ENNReal.ofReal ε} :=
  rfl

/-- Membership characterization for `Optimization.transportAmbiguityBall`. -/
@[simp, grind =]
theorem mem_transportAmbiguityBall_iff {c : Ξ × Ξ → ℝ≥0∞} {S : Set Ξ} {μ₀ : Measure Ξ} {ε : ℝ}
    {Q : Measure Ξ} :
    Q ∈ transportAmbiguityBall c S μ₀ ε ↔
      IsProbabilityMeasure Q ∧ Q Sᶜ = 0 ∧ TauCeti.transportCost c μ₀ Q ≤ ENNReal.ofReal ε :=
  Iff.rfl

/-- Enlarging the radius `ε` enlarges `Optimization.transportAmbiguityBall`. -/
theorem transportAmbiguityBall_mono_radius (c : Ξ × Ξ → ℝ≥0∞) (S : Set Ξ) (μ₀ : Measure Ξ)
    {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    transportAmbiguityBall c S μ₀ ε₁ ⊆ transportAmbiguityBall c S μ₀ ε₂ := fun _ hQ ↦
  ⟨hQ.1, hQ.2.1, hQ.2.2.trans (ENNReal.ofReal_le_ofReal hε)⟩

/-- Enlarging the support set `S` enlarges `Optimization.transportAmbiguityBall`. -/
theorem transportAmbiguityBall_mono_support (c : Ξ × Ξ → ℝ≥0∞) {S₁ S₂ : Set Ξ} (μ₀ : Measure Ξ)
    (ε : ℝ) (hS : S₁ ⊆ S₂) :
    transportAmbiguityBall c S₁ μ₀ ε ⊆ transportAmbiguityBall c S₂ μ₀ ε := fun _ hQ ↦
  ⟨hQ.1, measure_mono_null (Set.compl_subset_compl.mpr hS) hQ.2.1, hQ.2.2⟩

/-- Decreasing the transport cost pointwise enlarges `Optimization.transportAmbiguityBall`. -/
theorem transportAmbiguityBall_anti_cost {c₁ c₂ : Ξ × Ξ → ℝ≥0∞} (hc : c₂ ≤ c₁) (S : Set Ξ)
    (μ₀ : Measure Ξ) (ε : ℝ) :
    transportAmbiguityBall c₁ S μ₀ ε ⊆ transportAmbiguityBall c₂ S μ₀ ε := fun _ hQ ↦
  ⟨hQ.1, hQ.2.1, (TauCeti.transportCost_mono hc).trans hQ.2.2⟩

/-- Any probability measure concentrated on `S` belongs to the optimal transport ambiguity ball
centered at itself whenever the measurable cost vanishes on the diagonal. -/
theorem self_mem_transportAmbiguityBall {c : Ξ × Ξ → ℝ≥0∞} (hc : Measurable c)
    (hc0 : ∀ x, c (x, x) = 0) (S : Set Ξ) (μ₀ : Measure Ξ) [IsProbabilityMeasure μ₀]
    (hμ₀ : μ₀ Sᶜ = 0) (ε : ℝ) :
    μ₀ ∈ transportAmbiguityBall c S μ₀ ε := by
  refine ⟨inferInstance, hμ₀, ?_⟩
  have hle : TauCeti.transportCost c μ₀ μ₀ ≤ ∫⁻ z, c z ∂μ₀.diagonalCoupling :=
    TauCeti.transportCost_le_lintegral μ₀.isCoupling_diagonalCoupling c
  have hdiag : ∫⁻ z, c z ∂μ₀.diagonalCoupling = 0 := by
    rw [← μ₀.measurePreserving_diagonal.map_eq,
      lintegral_map hc (measurable_id'.prodMk measurable_id')]
    simp [hc0]
  rw [hdiag] at hle
  exact hle.trans zero_le

/-- Exact equivalence between `Optimization.transportAmbiguityBall` for the ground metric `edist`
and `ChanceConstrained.wassersteinAmbiguityBall 1`. -/
theorem transportAmbiguityBall_edist_eq_wassersteinAmbiguityBall
    [PseudoMetricSpace Ξ] [SecondCountableTopology Ξ] [OpensMeasurableSpace Ξ]
    (S : Set Ξ) (μ₀ : Measure Ξ) (ε : ℝ) :
    transportAmbiguityBall (fun z : Ξ × Ξ ↦ edist z.1 z.2) S μ₀ ε =
      ChanceConstrained.wassersteinAmbiguityBall 1 S μ₀ ε := by
  ext Q
  simp only [mem_transportAmbiguityBall_iff, ChanceConstrained.mem_wassersteinAmbiguityBall_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [TauCeti.wassersteinEDist_one_eq_transportCost measurable_edist Q μ₀,
    TauCeti.transportCost_comm (fun x y ↦ edist_comm x y) μ₀ Q]

/-- Exact equivalence between `Optimization.transportAmbiguityBall` for the power-law cost
`edist ^ p.toReal` (`0 < p < ∞`) and `ChanceConstrained.wassersteinAmbiguityBall p` at radius
`ε ^ p.toReal⁻¹` when `0 ≤ ε`. -/
theorem transportAmbiguityBall_edist_rpow_eq_wassersteinAmbiguityBall
    [PseudoMetricSpace Ξ] [SecondCountableTopology Ξ] [OpensMeasurableSpace Ξ]
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) (S : Set Ξ) (μ₀ : Measure Ξ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    transportAmbiguityBall (fun z : Ξ × Ξ ↦ edist z.1 z.2 ^ p.toReal) S μ₀ ε =
      ChanceConstrained.wassersteinAmbiguityBall p S μ₀ (ε ^ p.toReal⁻¹) := by
  have hr_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  ext Q
  simp only [mem_transportAmbiguityBall_iff, ChanceConstrained.mem_wassersteinAmbiguityBall_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [TauCeti.transportCost_comm (fun x y ↦ by rw [edist_comm]) μ₀ Q,
    ← TauCeti.wassersteinEDist_rpow_eq_transportCost measurable_edist hp0 hp Q μ₀]
  constructor
  · intro h
    calc
      TauCeti.wassersteinEDist p Q μ₀
          = (TauCeti.wassersteinEDist p Q μ₀ ^ p.toReal) ^ p.toReal⁻¹ := by
            rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hr_pos.ne', ENNReal.rpow_one]
      _ ≤ (ENNReal.ofReal ε) ^ p.toReal⁻¹ := ENNReal.rpow_le_rpow h (inv_nonneg.mpr hr_pos.le)
      _ = ENNReal.ofReal (ε ^ p.toReal⁻¹) :=
            ENNReal.ofReal_rpow_of_nonneg hε (inv_nonneg.mpr hr_pos.le)
  · intro h
    calc
      TauCeti.wassersteinEDist p Q μ₀ ^ p.toReal
          ≤ ENNReal.ofReal (ε ^ p.toReal⁻¹) ^ p.toReal := ENNReal.rpow_le_rpow h hr_pos.le
      _ = ENNReal.ofReal ((ε ^ p.toReal⁻¹) ^ p.toReal) :=
            ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hε _) hr_pos.le
      _ = ENNReal.ofReal ε := by
            rw [← Real.rpow_mul hε, inv_mul_cancel₀ hr_pos.ne', Real.rpow_one]

end TransportAmbiguityBall

/-! ### 2. Diameter worst-case robust optimization limit -/

section DiameterLimit

variable {Ξ : Type*} [MeasurableSpace Ξ]

/-- When every point of `S` has transport cost at most `ENNReal.ofReal ε` to `ξ ∈ S` (`0 ≤ ε`),
the Dirac measure at `ξ` lies in `Optimization.transportAmbiguityBall c S μ₀ ε`. -/
theorem dirac_mem_transportAmbiguityBall_of_diam_le [MeasurableSingletonClass Ξ]
    {c : Ξ × Ξ → ℝ≥0∞} {S : Set Ξ} {μ₀ : Measure Ξ} [IsProbabilityMeasure μ₀]
    (hμ₀ : μ₀ Sᶜ = 0) {ξ : Ξ} (hξ : ξ ∈ S) {ε : ℝ}
    (hdiam : ∀ x ∈ S, c (x, ξ) ≤ ENNReal.ofReal ε) :
    Measure.dirac ξ ∈ transportAmbiguityBall c S μ₀ ε := by
  refine ⟨inferInstance, ?_, ?_⟩
  · rw [Measure.dirac_apply, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hξ)]
  · let π : Measure (Ξ × Ξ) := μ₀.map fun x ↦ (x, ξ)
    have hπ : TauCeti.IsCoupling π μ₀ (Measure.dirac ξ) :=
      ⟨(Measure.fst_map_prodMk measurable_id' measurable_const).trans Measure.map_id,
        (Measure.snd_map_prodMk measurable_id' measurable_const).trans
          (by rw [Measure.map_const, measure_univ, one_smul])⟩
    have hae_fst : ∀ᵐ z ∂π, z.1 ∈ S :=
      hπ.measurePreserving_fst.quasiMeasurePreserving.ae (ae_iff.mpr hμ₀)
    have hae_snd : ∀ᵐ z ∂π, z.2 = ξ := by
      have hdir : (Measure.dirac ξ) {y | ¬y = ξ} = 0 := by
        rw [Measure.dirac_apply]
        simp
      exact hπ.measurePreserving_snd.quasiMeasurePreserving.ae (ae_iff.mpr hdir)
    have hae : ∀ᵐ z ∂π, c z ≤ ENNReal.ofReal ε := by
      filter_upwards [hae_fst, hae_snd] with z hz1 hz2
      rw [← Prod.eta z, hz2]
      exact hdiam z.1 hz1
    have hpi_prob : IsProbabilityMeasure π := hπ.isProbabilityMeasure
    calc
      TauCeti.transportCost c μ₀ (Measure.dirac ξ)
          ≤ ∫⁻ z, c z ∂π := TauCeti.transportCost_le_lintegral hπ c
      _ ≤ ∫⁻ _, ENNReal.ofReal ε ∂π := lintegral_mono_ae hae
      _ = ENNReal.ofReal ε := by simp

/-- **Diameter worst-case supremum limit**: when the radius `ε` bounds the transport cost across
`S ×ˢ S`, the worst-case expectation supremum over `Optimization.transportAmbiguityBall c S μ₀ ε`
reduces to the deterministic robust supremum `sSup (f '' S)`. -/
theorem sSup_integral_transportAmbiguityBall_eq_of_diam_le [MeasurableSingletonClass Ξ]
    {c : Ξ × Ξ → ℝ≥0∞} {S : Set Ξ} {μ₀ : Measure Ξ} [IsProbabilityMeasure μ₀]
    (hμ₀ : μ₀ Sᶜ = 0) (hS : S.Nonempty) {ε : ℝ}
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, c (x, y) ≤ ENNReal.ofReal ε)
    {f : Ξ → ℝ} (hbdd : BddAbove (f '' S))
    (hf : ∀ Q ∈ transportAmbiguityBall c S μ₀ ε, Integrable f Q) :
    sSup ((fun Q ↦ ∫ ξ, f ξ ∂Q) '' transportAmbiguityBall c S μ₀ ε) = sSup (f '' S) := by
  obtain ⟨ξ₀, hξ₀⟩ := hS
  have hmem₀ : Measure.dirac ξ₀ ∈ transportAmbiguityBall c S μ₀ ε :=
    dirac_mem_transportAmbiguityBall_of_diam_le hμ₀ hξ₀ fun x hx ↦ hdiam x hx ξ₀ hξ₀
  have hle : ∀ Q ∈ transportAmbiguityBall c S μ₀ ε, ∫ ξ, f ξ ∂Q ≤ sSup (f '' S) := by
    intro Q hQ
    have : IsProbabilityMeasure Q := hQ.1
    have hae : ∀ᵐ ξ ∂Q, f ξ ≤ sSup (f '' S) :=
      (ae_iff.mpr hQ.2.1).mono fun ξ hξ ↦ le_csSup hbdd ⟨ξ, hξ, rfl⟩
    calc
      ∫ ξ, f ξ ∂Q ≤ ∫ _, sSup (f '' S) ∂Q := integral_mono_ae (hf Q hQ) (integrable_const _) hae
      _ = sSup (f '' S) := by simp
  have hbddP : BddAbove ((fun Q ↦ ∫ ξ, f ξ ∂Q) '' transportAmbiguityBall c S μ₀ ε) :=
    ⟨sSup (f '' S), Set.forall_mem_image.mpr hle⟩
  refine le_antisymm
    (csSup_le (Set.Nonempty.image _ ⟨Measure.dirac ξ₀, hmem₀⟩) (Set.forall_mem_image.mpr hle))
    (csSup_le (Set.Nonempty.image f ⟨ξ₀, hξ₀⟩) ?_)
  rintro _ ⟨ξ, hξ, rfl⟩
  have hmem : Measure.dirac ξ ∈ transportAmbiguityBall c S μ₀ ε :=
    dirac_mem_transportAmbiguityBall_of_diam_le hμ₀ hξ fun x hx ↦ hdiam x hx ξ hξ
  simpa [integral_dirac] using le_csSup hbddP ⟨Measure.dirac ξ, hmem, rfl⟩

/-- **Diameter worst-case infimum limit**: when the radius `ε` bounds the transport cost across
`S ×ˢ S`, the worst-case expected value infimum over `Optimization.transportAmbiguityBall c S μ₀ ε`
reduces to the deterministic worst-case infimum `sInf (f '' S)`. -/
theorem sInf_integral_transportAmbiguityBall_eq_of_diam_le [MeasurableSingletonClass Ξ]
    {c : Ξ × Ξ → ℝ≥0∞} {S : Set Ξ} {μ₀ : Measure Ξ} [IsProbabilityMeasure μ₀]
    (hμ₀ : μ₀ Sᶜ = 0) (hS : S.Nonempty) {ε : ℝ}
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, c (x, y) ≤ ENNReal.ofReal ε)
    {f : Ξ → ℝ} (hbdd : BddBelow (f '' S))
    (hf : ∀ Q ∈ transportAmbiguityBall c S μ₀ ε, Integrable f Q) :
    sInf ((fun Q ↦ ∫ ξ, f ξ ∂Q) '' transportAmbiguityBall c S μ₀ ε) = sInf (f '' S) := by
  have hbddNeg : BddAbove ((fun ξ ↦ -f ξ) '' S) := by
    obtain ⟨m, hm⟩ := hbdd
    refine ⟨-m, ?_⟩
    rintro _ ⟨ξ, hξ, rfl⟩
    exact neg_le_neg (hm ⟨ξ, hξ, rfl⟩)
  have hneg := sSup_integral_transportAmbiguityBall_eq_of_diam_le hμ₀ hS hdiam hbddNeg
    fun Q hQ ↦ (hf Q hQ).neg
  have hleft : sSup ((fun Q ↦ ∫ ξ, -f ξ ∂Q) '' transportAmbiguityBall c S μ₀ ε) =
      -sInf ((fun Q ↦ ∫ ξ, f ξ ∂Q) '' transportAmbiguityBall c S μ₀ ε) := by
    have himg : (fun Q ↦ ∫ ξ, -f ξ ∂Q) '' transportAmbiguityBall c S μ₀ ε =
        Neg.neg '' ((fun Q ↦ ∫ ξ, f ξ ∂Q) '' transportAmbiguityBall c S μ₀ ε) := by
      ext y; simp [integral_neg, neg_eq_iff_eq_neg]
    rw [himg, Set.image_neg_eq_neg, Real.sSup_neg]
  have hright : sSup ((fun ξ ↦ -f ξ) '' S) = -sInf (f '' S) := by
    have himg : (fun ξ ↦ -f ξ) '' S = Neg.neg '' (f '' S) := by
      ext y; simp [neg_eq_iff_eq_neg]
    rw [himg, Set.image_neg_eq_neg, Real.sSup_neg]
  rw [hleft, hright] at hneg
  exact neg_injective hneg

end DiameterLimit

/-! ### 3. One-dimensional Pareto-type tail decay and Markov bounds -/

section ParetoTail

/-- The one-dimensional power-law transportation cost `|z₁ - z₂| ^ p` in `ℝ≥0∞`. -/
def realPowerCost (p : ℝ) : ℝ × ℝ → ℝ≥0∞ :=
  fun z ↦ ENNReal.ofReal (|z.1 - z.2| ^ p)

/-- Definitional unfolding of `Optimization.realPowerCost`. -/
theorem realPowerCost_def (p : ℝ) :
    realPowerCost p = fun z : ℝ × ℝ ↦ ENNReal.ofReal (|z.1 - z.2| ^ p) :=
  rfl

/-- Evaluation of `Optimization.realPowerCost`. -/
@[simp, grind =]
theorem realPowerCost_apply (p : ℝ) (z : ℝ × ℝ) :
    realPowerCost p z = ENNReal.ofReal (|z.1 - z.2| ^ p) :=
  rfl

/-- Measurability of `Optimization.realPowerCost p` for any `0 ≤ p`. -/
@[fun_prop]
theorem measurable_realPowerCost {p : ℝ} (hp : 0 ≤ p) : Measurable (realPowerCost p) := by
  refine ENNReal.continuous_ofReal.measurable.comp ?_
  have habs : Continuous fun z : ℝ × ℝ ↦ |z.1 - z.2| := (continuous_fst.sub continuous_snd).abs
  exact (habs.rpow_const fun _ ↦ Or.inr hp).measurable

private lemma isProbabilityMeasure_twoPointShift (α x : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    IsProbabilityMeasure
      (ENNReal.ofReal (1 - α) • Measure.dirac (0 : ℝ) + ENNReal.ofReal α • Measure.dirac x) := by
  refine ⟨?_⟩
  simp [← ENNReal.ofReal_add (sub_nonneg.mpr hα1) hα0]

/-- **Exact transport cost of a shifted mass against Dirac at zero**: for `0 < p`,
`0 ≤ α ≤ 1`, and `0 ≤ ε`, the mixture `(1 - α) • δ_0 + α • δ_x` lies in
`transportAmbiguityBall (realPowerCost p) Set.univ (Measure.dirac 0) ε` if and only if
`α * |x| ^ p ≤ ε`. -/
theorem twoPointShift_mem_transportAmbiguityBall_realPowerCost_iff {p α x ε : ℝ}
    (hp : 0 < p) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hε : 0 ≤ ε) :
    ENNReal.ofReal (1 - α) • Measure.dirac (0 : ℝ) + ENNReal.ofReal α • Measure.dirac x ∈
        transportAmbiguityBall (realPowerCost p) Set.univ (Measure.dirac 0) ε ↔
      α * |x| ^ p ≤ ε := by
  let Q : Measure ℝ :=
    ENNReal.ofReal (1 - α) • Measure.dirac (0 : ℝ) + ENNReal.ofReal α • Measure.dirac x
  have hprob : IsProbabilityMeasure Q := isProbabilityMeasure_twoPointShift α x hα0 hα1
  have hcost : TauCeti.transportCost (realPowerCost p) (Measure.dirac (0 : ℝ)) Q =
      ENNReal.ofReal (α * |x| ^ p) := by
    rw [TauCeti.transportCost_dirac_left (measurable_realPowerCost hp.le) 0]
    have hm : Measurable fun y : ℝ ↦ realPowerCost p (0, y) :=
      (measurable_realPowerCost hp.le).comp measurable_prodMk_left
    rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_dirac' _ hm, lintegral_dirac' _ hm]
    simp only [smul_eq_mul, realPowerCost_apply, sub_zero, zero_sub, abs_zero,
      Real.zero_rpow hp.ne', ENNReal.ofReal_zero, mul_zero, zero_add, abs_neg,
      ENNReal.ofReal_mul hα0]
  rw [mem_transportAmbiguityBall_iff, hcost, Set.compl_univ, measure_empty, eq_self, true_and,
    and_iff_right hprob, ENNReal.ofReal_le_ofReal_iff hε]

/-- **Pareto-type decay exponent for shifted Dirac mass**: under `α` mass moved from `0` to
`x ≠ 0`, membership in the `|·|^p`-transport ball (`0 < p`, `0 ≤ ε`) yields `α ≤ ε * |x|⁻¹ ^ p`. -/
theorem le_mul_inv_rpow_of_twoPointShift_mem {p α x ε : ℝ} (hp : 0 < p) (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (hx : x ≠ 0) (hε : 0 ≤ ε)
    (hmem : ENNReal.ofReal (1 - α) • Measure.dirac (0 : ℝ) + ENNReal.ofReal α • Measure.dirac x ∈
      transportAmbiguityBall (realPowerCost p) Set.univ (Measure.dirac 0) ε) :
    α ≤ ε * |x|⁻¹ ^ p := by
  have hle := (twoPointShift_mem_transportAmbiguityBall_realPowerCost_iff hp hα0 hα1 hε).1 hmem
  have hpow : 0 < |x| ^ p := Real.rpow_pos_of_pos (abs_pos.mpr hx) p
  rw [Real.inv_rpow (abs_nonneg x), ← div_eq_mul_inv]
  exact (le_div_iff₀ hpow).mpr hle

/-- **Markov power-tail inequality on an optimal transport ball around Dirac at zero**: any
probability measure `Q` in `transportAmbiguityBall (realPowerCost p) Set.univ (Measure.dirac 0) ε`
(`0 < p`, `0 ≤ ε`) satisfies `Q.real {y | q ≤ |y|} ≤ ε * q⁻¹ ^ p` for every threshold `0 < q`. -/
theorem measureReal_abs_ge_le_mul_inv_rpow {p ε q : ℝ} (hp : 0 < p) (hε : 0 ≤ ε) (hq : 0 < q)
    {Q : Measure ℝ}
    (hQ : Q ∈ transportAmbiguityBall (realPowerCost p) Set.univ (Measure.dirac 0) ε) :
    Q.real {y : ℝ | q ≤ |y|} ≤ ε * q⁻¹ ^ p := by
  have : IsProbabilityMeasure Q := hQ.1
  have hcost_eq : TauCeti.transportCost (realPowerCost p) (Measure.dirac (0 : ℝ)) Q =
      ∫⁻ y, realPowerCost p (0, y) ∂Q :=
    TauCeti.transportCost_dirac_left (measurable_realPowerCost hp.le) 0
  have hmarkov : ENNReal.ofReal (q ^ p) * Q {y : ℝ | q ≤ |y|} ≤
      ∫⁻ y, realPowerCost p (0, y) ∂Q := by
    calc
      ENNReal.ofReal (q ^ p) * Q {y : ℝ | q ≤ |y|}
          = ∫⁻ _ in {y : ℝ | q ≤ |y|}, ENNReal.ofReal (q ^ p) ∂Q := by
            rw [setLIntegral_const]
      _ ≤ ∫⁻ y in {y : ℝ | q ≤ |y|}, realPowerCost p (0, y) ∂Q := by
            refine setLIntegral_mono' (measurableSet_le measurable_const continuous_abs.measurable)
              fun y hy ↦ ?_
            simp only [realPowerCost_apply, zero_sub, abs_neg]
            exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hq.le hy hp.le)
      _ ≤ ∫⁻ y, realPowerCost p (0, y) ∂Q := setLIntegral_le_lintegral _ _
  have hprod : ENNReal.ofReal (q ^ p) * Q {y : ℝ | q ≤ |y|} ≤ ENNReal.ofReal ε :=
    hmarkov.trans (hcost_eq ▸ hQ.2.2)
  have hqpow : 0 < q ^ p := Real.rpow_pos_of_pos hq p
  have hreal : q ^ p * Q.real {y : ℝ | q ≤ |y|} ≤ ε := by
    have hmul := ENNReal.toReal_mono ENNReal.ofReal_ne_top hprod
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hqpow.le, ENNReal.toReal_ofReal hε,
      ← Measure.real_def] at hmul
    exact hmul
  rw [Real.inv_rpow hq.le, ← div_eq_mul_inv]
  exact (le_div_iff₀ hqpow).mpr (by linarith)

/-- One-sided right-tail specialization `Q.real {y | q ≤ y} ≤ ε * q⁻¹ ^ p` for `0 < q`. -/
theorem measureReal_ge_le_mul_inv_rpow {p ε q : ℝ} (hp : 0 < p) (hε : 0 ≤ ε) (hq : 0 < q)
    {Q : Measure ℝ}
    (hQ : Q ∈ transportAmbiguityBall (realPowerCost p) Set.univ (Measure.dirac 0) ε) :
    Q.real {y : ℝ | q ≤ y} ≤ ε * q⁻¹ ^ p := by
  have : IsProbabilityMeasure Q := hQ.1
  have hsub : {y : ℝ | q ≤ y} ⊆ {y : ℝ | q ≤ |y|} := fun y (hy : q ≤ y) ↦
    show q ≤ |y| from hy.trans (le_abs_self y)
  exact (measureReal_mono hsub).trans (measureReal_abs_ge_le_mul_inv_rpow hp hε hq hQ)

end ParetoTail

/-! ### 4. Deterministic nearest-neighbor index selection -/

section NearestSubset

/-- Deterministic selection of `min k (Fintype.card ι)` indices minimizing `score : ι → ℝ` on a
finite linearly ordered index type (breaking ties by `i ≤ j`). -/
def nearestSubset {ι : Type*} [Fintype ι] [LinearOrder ι] (score : ι → ℝ) (k : ℕ) : Finset ι :=
  ((((Finset.univ : Finset ι).image (fun i ↦ toLex (score i, i))).sort (· ≤ ·)).take
    (min k (Fintype.card ι)) |>.map (fun p ↦ (ofLex p).2)).toFinset

/-- Definitional unfolding of `Optimization.nearestSubset`. -/
theorem nearestSubset_def {ι : Type*} [Fintype ι] [LinearOrder ι] (score : ι → ℝ) (k : ℕ) :
    nearestSubset score k =
      ((((Finset.univ : Finset ι).image (fun i ↦ toLex (score i, i))).sort (· ≤ ·)).take
        (min k (Fintype.card ι)) |>.map (fun p ↦ (ofLex p).2)).toFinset :=
  rfl

/-- Exact cardinality of `Optimization.nearestSubset score k`: `min k (Fintype.card ι)`. -/
theorem card_nearestSubset {ι : Type*} [Fintype ι] [LinearOrder ι] (score : ι → ℝ) (k : ℕ) :
    (nearestSubset score k).card = min k (Fintype.card ι) := by
  let f : ι → Lex (ℝ × ι) := fun i ↦ toLex (score i, i)
  have hf_inj : Function.Injective f := fun i j h ↦ congrArg (fun p ↦ (ofLex p).2) h
  let s : Finset (Lex (ℝ × ι)) := (Finset.univ : Finset ι).image f
  have hs_card : s.card = Fintype.card ι :=
    (Finset.card_image_of_injective Finset.univ hf_inj).trans Finset.card_univ
  let l : List (Lex (ℝ × ι)) := s.sort (· ≤ ·)
  let m : ℕ := min k (Fintype.card ι)
  have hlen : l.length = Fintype.card ι := (Finset.length_sort (· ≤ ·)).trans hs_card
  have htake_nodup : (l.take m).Nodup := (Finset.sort_nodup s (· ≤ ·)).take
  have hmap_inj : ∀ p₁ ∈ l.take m, ∀ p₂ ∈ l.take m, (ofLex p₁).2 = (ofLex p₂).2 → p₁ = p₂ := by
    intro p₁ hp₁ p₂ hp₂ heq
    have hp₁' : p₁ ∈ s := (Finset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_take hp₁)
    have hp₂' : p₂ ∈ s := (Finset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_take hp₂)
    obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp hp₁'
    obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp hp₂'
    have hi : i₁ = i₂ := heq
    subst hi
    rfl
  have hmap_nodup : ((l.take m).map (fun p ↦ (ofLex p).2)).Nodup := htake_nodup.map_on hmap_inj
  rw [nearestSubset_def]
  change ((l.take m).map (fun p ↦ (ofLex p).2)).toFinset.card = m
  rw [List.toFinset_card_of_nodup hmap_nodup, List.length_map, List.length_take, hlen,
    min_eq_left (min_le_right _ _)]

/-- When `0 < k` and `Nonempty ι`, `Optimization.nearestSubset score k` is nonempty. -/
theorem nearestSubset_nonempty {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]
    (score : ι → ℝ) {k : ℕ} (hk : 0 < k) :
    (nearestSubset score k).Nonempty := by
  rw [← Finset.card_pos, card_nearestSubset]
  exact lt_min hk Fintype.card_pos

/-- **Score separation**: every selected index `i ∈ nearestSubset score k` has score at most every
unselected index `j ∉ nearestSubset score k`. -/
theorem score_le_of_mem_of_notMem_nearestSubset {ι : Type*} [Fintype ι] [LinearOrder ι]
    (score : ι → ℝ) (k : ℕ) {i j : ι} (hi : i ∈ nearestSubset score k)
    (hj : j ∉ nearestSubset score k) :
    score i ≤ score j := by
  let f : ι → Lex (ℝ × ι) := fun a ↦ toLex (score a, a)
  let s : Finset (Lex (ℝ × ι)) := (Finset.univ : Finset ι).image f
  let l : List (Lex (ℝ × ι)) := s.sort (· ≤ ·)
  let m : ℕ := min k (Fintype.card ι)
  have hi' : f i ∈ l.take m := by
    rw [nearestSubset_def, List.mem_toFinset, List.mem_map] at hi
    obtain ⟨p, hp, hp_eq⟩ := hi
    have hp_s : p ∈ s := (Finset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_take hp)
    obtain ⟨i', _, rfl⟩ := Finset.mem_image.mp hp_s
    have hidx : i' = i := hp_eq
    subst hidx
    exact hp
  have hj_not : f j ∉ l.take m := by
    intro hmem
    apply hj
    rw [nearestSubset_def, List.mem_toFinset]
    exact List.mem_map.mpr ⟨f j, hmem, rfl⟩
  have hj_l : f j ∈ l :=
    (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_image_of_mem f (Finset.mem_univ j))
  have hj_mem : f j ∈ l.take m ++ l.drop m := by
    rwa [List.take_append_drop]
  have hj_drop : f j ∈ l.drop m := (List.mem_append.mp hj_mem).resolve_left hj_not
  have hpw : (l.take m ++ l.drop m).Pairwise (· ≤ ·) := by
    rw [List.take_append_drop]
    exact Finset.pairwise_sort s (· ≤ ·)
  have hle_lex : f i ≤ f j := (List.pairwise_append.mp hpw).2.2 (f i) hi' (f j) hj_drop
  rcases Prod.Lex.toLex_le_toLex.mp hle_lex with hlt | ⟨heq, _⟩
  · exact hlt.le
  · exact heq.le

end NearestSubset

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Diameter-limit non-vacuity witness on `[0, 2]`: when `ε = 2` equals the diameter of
`S = Set.Icc (0 : ℝ) 2`, the ambiguity ball around `δ_0` attains `2` via `δ_2`. -/
theorem diam_limit_interval_witness :
    let c : ℝ × ℝ → ℝ≥0∞ := fun z ↦ edist z.1 z.2
    let S : Set ℝ := Set.Icc (0 : ℝ) 2
    Measure.dirac (2 : ℝ) ∈ transportAmbiguityBall c S (Measure.dirac 0) 2 ∧
      sSup ((fun Q ↦ ∫ ξ, ξ ∂Q) '' transportAmbiguityBall c S (Measure.dirac 0) 2) = 2 := by
  intro c S
  have hS_ne : S.Nonempty := ⟨(0 : ℝ), ⟨le_rfl, by norm_num⟩⟩
  have hdiam : ∀ x ∈ S, ∀ y ∈ S, c (x, y) ≤ ENNReal.ofReal 2 := fun x hx y hy ↦ by
    simp only [c, edist_dist, Real.dist_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [abs_sub_le_iff]
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  have hmem : Measure.dirac (2 : ℝ) ∈ transportAmbiguityBall c S (Measure.dirac 0) 2 :=
    dirac_mem_transportAmbiguityBall_of_diam_le
      (by rw [Measure.dirac_apply, Set.indicator_of_notMem (by simp [S])])
      (⟨by norm_num, by norm_num⟩ : (2 : ℝ) ∈ S) fun x hx ↦ hdiam x hx 2 ⟨by norm_num, by norm_num⟩
  have hsup :
      sSup ((fun Q ↦ ∫ ξ, ξ ∂Q) '' transportAmbiguityBall c S (Measure.dirac 0) 2) = 2 := by
    have hbdd : BddAbove ((fun ξ : ℝ ↦ ξ) '' S) :=
      ⟨2, by rintro _ ⟨ξ, hξ, rfl⟩; exact hξ.2⟩
    have hint :
        ∀ Q ∈ transportAmbiguityBall c S (Measure.dirac 0) 2, Integrable (fun ξ : ℝ ↦ ξ) Q :=
      fun Q hQ ↦ by
        have : IsProbabilityMeasure Q := hQ.1
        refine Integrable.of_mem_Icc 0 2 aemeasurable_id ?_
        exact (ae_iff.mpr hQ.2.1).mono fun ξ hξ ↦ hξ
    have hmu0 : (Measure.dirac (0 : ℝ)) Sᶜ = 0 := by
      rw [Measure.dirac_apply, Set.indicator_of_notMem (by simp [S])]
    rw [sSup_integral_transportAmbiguityBall_eq_of_diam_le hmu0 hS_ne hdiam hbdd hint]
    refine le_antisymm (csSup_le (Set.Nonempty.image _ hS_ne) ?_) ?_
    · rintro _ ⟨ξ, hξ, rfl⟩; exact hξ.2
    · exact le_csSup hbdd ⟨2, ⟨by norm_num, by norm_num⟩, rfl⟩
  exact ⟨hmem, hsup⟩

/-- Pareto-tail saturation and overshoot separation witness on `ℝ` (`p = 1`, `ε = 1`, `x = 3000`):
mass `α = 1 / 3000` shifted to `3000` lies in the unit `W₁` ball around `δ_0`, while `α' = 1 / 2000`
exceeds the transport budget and falls outside the ball. -/
theorem pareto_tail_saturation_and_overshoot_witness :
    (ENNReal.ofReal (1 - (1 / 3000 : ℝ)) • Measure.dirac (0 : ℝ) +
        ENNReal.ofReal (1 / 3000 : ℝ) • Measure.dirac (3000 : ℝ)) ∈
      transportAmbiguityBall (realPowerCost 1) Set.univ (Measure.dirac 0) 1 ∧
    (ENNReal.ofReal (1 - (1 / 2000 : ℝ)) • Measure.dirac (0 : ℝ) +
        ENNReal.ofReal (1 / 2000 : ℝ) • Measure.dirac (3000 : ℝ)) ∉
      transportAmbiguityBall (realPowerCost 1) Set.univ (Measure.dirac 0) 1 := by
  constructor
  · rw [twoPointShift_mem_transportAmbiguityBall_realPowerCost_iff zero_lt_one (by norm_num)
      (by norm_num) zero_le_one]
    norm_num
  · rw [twoPointShift_mem_transportAmbiguityBall_realPowerCost_iff zero_lt_one (by norm_num)
      (by norm_num) zero_le_one]
    norm_num

/-- Active nearest-neighbor subset witness on `Fin 4`: for scores `![5, 1, 4, 2]` and `k = 2`,
exactly `2` indices are selected (`1` and `3`), separating selected scores `≤ 2` from unselected
scores `≥ 4`. -/
theorem nearestSubset_fin4_witness :
    let score : Fin 4 → ℝ := ![5, 1, 4, 2]
    (nearestSubset score 2).card = 2 ∧
      ∀ i ∈ nearestSubset score 2, ∀ j ∉ nearestSubset score 2, score i ≤ score j := by
  intro score
  exact ⟨by simpa using card_nearestSubset score 2,
    fun i hi j hj ↦ score_le_of_mem_of_notMem_nearestSubset score 2 hi hj⟩

end Witnesses

end Optimization
