module

public import PaperLib.Combinatorics.SimpleGraph.Energetic
public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.CoupledWigner

import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Correlation

/-!
# Nikiforov's Random Graph Energy Law and Gutman's Non-Hypoenergeticity Theorem

This module establishes the asymptotic spectral energy law for the Erdős–Rényi binomial random
graph `SimpleGraph.binomialRandom (Fin n) p` (`G(Fin n, p)`) and deduces Gutman's theorem that
almost all finite simple graphs are non-hypoenergetic under standard Lean axioms:

1. **Nikiforov's random graph energy theorem (2007)**:
   unconditionally for every `p : unitInterval`, convergence in probability and in `L¹` of the
   rescaled random graph energy `G.energy / (n : ℝ) ^ (3 / 2)` under `binomialRandom (Fin n) p` as
   `n → ∞` to `(8 / (3 * π)) * √(p * (1 - p))`, together with the expected-energy limit
   `(∫ G, G.energy ∂binomialRandom (Fin n) p) / (n : ℝ) ^ (3 / 2) → (8 / (3 * π)) * √(p * (1 - p))`
   and `p = 1 / 2` specializations to `4 / (3 * π)`.
2. **Gutman's non-hypoenergetic graphs theorem (2007–2011)**:
   predicate `SimpleGraph.IsNonHypoenergetic` (`|V| ≤ E(G)`), duality with
   `SimpleGraph.IsHypoenergetic` (`E(G) < |V|`) from
   `PaperLib.Combinatorics.SimpleGraph.Energetic`, isomorphism invariance, asymptotic
   probability `1` (resp. `0`) of non-hypoenergeticity (resp. hypoenergeticity) under
   `binomialRandom (Fin n) p` for every `0 < p < 1`, asymptotic uniform counting densities `1` and
   `0`, exact singleton mass `1 / 8` on `Fin 3` at `p = 1 / 2`, and `Fin 2` benchmark witnesses.

## Main declarations

- **Nikiforov's random graph energy theorem**:
  `SimpleGraph.tendsto_binomialRandom_energy_div_rpow_sub_ge_zero`,
  `SimpleGraph.tendsto_binomialRandom_energy_div_rpow_lt_one`,
  `SimpleGraph.tendsto_integral_abs_energy_div_rpow_sub_binomialRandom`,
  `SimpleGraph.tendsto_integral_energy_div_rpow_binomialRandom`,
  `SimpleGraph.tendsto_binomialRandom_half_energy_div_rpow_sub_ge_zero`,
  `SimpleGraph.tendsto_binomialRandom_half_energy_div_rpow_lt_one`,
  `SimpleGraph.tendsto_integral_abs_energy_div_rpow_sub_binomialRandom_half`,
  `SimpleGraph.tendsto_integral_energy_div_rpow_binomialRandom_half`.
- **Gutman's non-hypoenergetic graphs theorem**:
  `SimpleGraph.IsNonHypoenergetic`,
  `SimpleGraph.isNonHypoenergetic_def`,
  `SimpleGraph.isNonHypoenergetic_iff`,
  `SimpleGraph.not_isHypoenergetic_iff_isNonHypoenergetic`,
  `SimpleGraph.not_isNonHypoenergetic_iff_isHypoenergetic`,
  `SimpleGraph.Iso.isNonHypoenergetic_iff`,
  `SimpleGraph.binomialRandom_half_real_singleton`,
  `SimpleGraph.binomialRandom_half_real_apply`,
  `SimpleGraph.binomialRandom_half_real_singleton_fin_three`,
  `SimpleGraph.tendsto_binomialRandom_isNonHypoenergetic`,
  `SimpleGraph.tendsto_binomialRandom_half_isNonHypoenergetic`,
  `SimpleGraph.tendsto_ncard_isNonHypoenergetic_div_card`,
  `SimpleGraph.tendsto_binomialRandom_isHypoenergetic`,
  `SimpleGraph.tendsto_binomialRandom_half_isHypoenergetic`,
  `SimpleGraph.tendsto_ncard_isHypoenergetic_div_card`,
  `SimpleGraph.isHypoenergetic_bot_fin_two`,
  `SimpleGraph.isNonHypoenergetic_top_fin_two`,
  `SimpleGraph.not_isHypoenergetic_top_fin_two`.

## References

* Alexander Guterman, Shib Sankar Saha, *Characterizing uniform hypergraphs via Seidel matrix
  and Seidel energy*, arXiv:2606.17817 (2026) (source licensed under CC0 1.0).
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace SimpleGraph

/-! ### 1. Nikiforov's Random Graph Energy Theorem -/

section NikiforovTheorem

private lemma rpow_three_halves_eq {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((3 : ℝ) / 2) = x * Real.sqrt x := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · norm_num
  · rw [show ((3 : ℝ) / 2) = 1 + (1 : ℝ) / 2 by norm_num, Real.rpow_add hpos, Real.rpow_one,
      Real.sqrt_eq_rpow]

private lemma nikiforov_const_half :
    (8 / (3 * Real.pi)) * Real.sqrt ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))) =
      4 / (3 * Real.pi) := by
  have hsq : Real.sqrt ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))) = 1 / 2 := by
    rw [show (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ)) = (1 / 2 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [hsq]
  ring

private lemma edgeSet_ncard_le_choose_two_of_fintype {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.edgeSet.ncard ≤ (Fintype.card V).choose 2 := by
  classical
  have htop : (Sym2.diagSetᶜ : Set (Sym2 V)).ncard = (Fintype.card V).choose 2 := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Sym2.card_diagSet_compl]
  rw [← htop]
  exact Set.ncard_le_ncard G.edgeSet_subset_compl_diagSet (Set.toFinite _)

private lemma energy_div_rpow_three_halves_le_one {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    G.energy / (n : ℝ) ^ ((3 : ℝ) / 2) ≤ 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · norm_num
  · have hpos : 0 < (n : ℝ) ^ ((3 : ℝ) / 2) :=
      Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) _
    rw [div_le_one hpos]
    simpa only [Fintype.card_fin] using G.energy_le_card_rpow_three_halves

/-- **Nikiforov's random graph energy theorem (2007)**, upper-tail convergence-in-probability form:
for every `p : unitInterval` and `ε > 0`,
`P(|E(G) / n ^ (3 / 2) - (8 / (3 * π)) * √(p * (1 - p))| ≥ ε) → 0` under
`binomialRandom (Fin n) p` as `n → ∞`. -/
theorem tendsto_binomialRandom_energy_div_rpow_sub_ge_zero (p : unitInterval) {ε : ℝ}
    (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (binomialRandom (Fin n) p).real
      {G : SimpleGraph (Fin n) |
        ε ≤ |@SimpleGraph.energy (Fin n) _ _ G (Classical.decRel _) / (n : ℝ) ^ ((3 : ℝ) / 2) -
          (8 / (3 * Real.pi)) * Real.sqrt ((p : ℝ) * (1 - (p : ℝ)))|})
      atTop (𝓝 0) := by
  set c : ℝ := (8 / (3 * Real.pi)) * Real.sqrt ((p : ℝ) * (1 - (p : ℝ)))
  let Bad (n : ℕ) : Set (SimpleGraph (Fin n)) :=
    {G | ε ≤ |@SimpleGraph.energy (Fin n) _ _ G (Classical.decRel _) /
      (n : ℝ) ^ ((3 : ℝ) / 2) - c|}
  let E (n : ℕ) : Set (SimpleGraph ℕ) :=
    (SimpleGraph.comap (Fin.val : Fin n → ℕ)) ⁻¹' Bad n
  have hE_meas (n : ℕ) : MeasurableSet (E n) :=
    (Set.toFinite (Bad n)).measurableSet.preimage (measurable_comap Fin.val)
  have hprob_eq (n : ℕ) :
      (binomialRandom (Fin n) p).real (Bad n) =
        ∫ G, (E n).indicator (1 : SimpleGraph ℕ → ℝ) G ∂binomialRandom ℕ p := by
    rw [← map_comap_binomialRandom (Fin.val_injective (n := n)) p,
      map_measureReal_apply (measurable_comap Fin.val) (Set.toFinite (Bad n)).measurableSet,
      integral_indicator_one (hE_meas n)]
  change Tendsto (fun n : ℕ ↦ (binomialRandom (Fin n) p).real (Bad n)) atTop (𝓝 0)
  simp_rw [hprob_eq]
  have hae_ind : ∀ᵐ G ∂binomialRandom ℕ p,
      Tendsto (fun n : ℕ ↦ (E n).indicator (1 : SimpleGraph ℕ → ℝ) G) atTop (𝓝 0) := by
    filter_upwards [ae_tendsto_comap_energy_div_rpow_binomialRandom p] with G hG
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp hG ε hε)] with n hn
    symm
    refine Set.indicator_of_notMem (fun hmem ↦ ?_) (1 : SimpleGraph ℕ → ℝ)
    rw [Set.mem_preimage, Set.mem_ofPred_eq] at hmem
    rw [Real.dist_eq] at hn
    exact not_le_of_gt hn hmem
  have hlim := tendsto_integral_of_dominated_convergence (fun _ : SimpleGraph ℕ ↦ (1 : ℝ))
    (fun n ↦ (measurable_one.indicator (hE_meas n)).aestronglyMeasurable)
    (integrable_const 1)
    (fun n ↦ .of_forall fun G ↦ by
      by_cases h : G ∈ E n
      · rw [Set.indicator_of_mem h, Pi.one_apply, norm_one]
      · rw [Set.indicator_of_notMem h, norm_zero]
        exact zero_le_one)
    hae_ind
  rwa [integral_zero] at hlim

/-- **Nikiforov's random graph energy theorem (2007)**, concentration event form:
for every `p : unitInterval` and `ε > 0`,
`P(|E(G) / n ^ (3 / 2) - (8 / (3 * π)) * √(p * (1 - p))| < ε) → 1` under
`binomialRandom (Fin n) p` as `n → ∞`. -/
theorem tendsto_binomialRandom_energy_div_rpow_lt_one (p : unitInterval) {ε : ℝ}
    (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (binomialRandom (Fin n) p).real
      {G : SimpleGraph (Fin n) |
        |@SimpleGraph.energy (Fin n) _ _ G (Classical.decRel _) / (n : ℝ) ^ ((3 : ℝ) / 2) -
          (8 / (3 * Real.pi)) * Real.sqrt ((p : ℝ) * (1 - (p : ℝ)))| < ε})
      atTop (𝓝 1) := by
  have h0 := tendsto_binomialRandom_energy_div_rpow_sub_ge_zero p hε
  have hcompl (n : ℕ) :
      (binomialRandom (Fin n) p).real
        {G : SimpleGraph (Fin n) |
          |@SimpleGraph.energy (Fin n) _ _ G (Classical.decRel _) / (n : ℝ) ^ ((3 : ℝ) / 2) -
            (8 / (3 * Real.pi)) * Real.sqrt ((p : ℝ) * (1 - (p : ℝ)))| < ε} =
      1 - (binomialRandom (Fin n) p).real
        {G : SimpleGraph (Fin n) |
          ε ≤ |@SimpleGraph.energy (Fin n) _ _ G (Classical.decRel _) / (n : ℝ) ^ ((3 : ℝ) / 2) -
            (8 / (3 * Real.pi)) * Real.sqrt ((p : ℝ) * (1 - (p : ℝ)))|} := by
    have heq :
        {G : SimpleGraph (Fin n) |
          |@SimpleGraph.energy (Fin n) _ _ G (Classical.decRel _) / (n : ℝ) ^ ((3 : ℝ) / 2) -
            (8 / (3 * Real.pi)) * Real.sqrt ((p : ℝ) * (1 - (p : ℝ)))| < ε} =
        ({G : SimpleGraph (Fin n) |
          ε ≤ |@SimpleGraph.energy (Fin n) _ _ G (Classical.decRel _) / (n : ℝ) ^ ((3 : ℝ) / 2) -
            (8 / (3 * Real.pi)) * Real.sqrt ((p : ℝ) * (1 - (p : ℝ)))|})ᶜ := by
      ext G
      simp [not_le]
    rw [heq, probReal_compl_eq_one_sub (Set.toFinite _).measurableSet]
  simp_rw [hcompl]
  simpa using tendsto_const_nhds.sub h0

/-- Half-probability specialization of Nikiforov's theorem (`p = 1 / 2`, upper-tail form):
`P(|E(G) / n ^ (3 / 2) - 4 / (3 * π)| ≥ ε) → 0` under `binomialRandom (Fin n) (1 / 2)`. -/
theorem tendsto_binomialRandom_half_energy_div_rpow_sub_ge_zero {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦
      (binomialRandom (Fin n) ⟨1 / 2, by norm_num, by norm_num⟩).real
        {G : SimpleGraph (Fin n) |
          ε ≤ |@SimpleGraph.energy (Fin n) _ _ G (Classical.decRel _) / (n : ℝ) ^ ((3 : ℝ) / 2) -
            4 / (3 * Real.pi)|})
      atTop (𝓝 0) := by
  have h := tendsto_binomialRandom_energy_div_rpow_sub_ge_zero ⟨1 / 2, by norm_num, by norm_num⟩ hε
  simpa only [Subtype.coe_mk, nikiforov_const_half] using h

/-- Half-probability specialization of Nikiforov's theorem (`p = 1 / 2`, concentration form):
`P(|E(G) / n ^ (3 / 2) - 4 / (3 * π)| < ε) → 1` under `binomialRandom (Fin n) (1 / 2)`. -/
theorem tendsto_binomialRandom_half_energy_div_rpow_lt_one {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦
      (binomialRandom (Fin n) ⟨1 / 2, by norm_num, by norm_num⟩).real
        {G : SimpleGraph (Fin n) |
          |@SimpleGraph.energy (Fin n) _ _ G (Classical.decRel _) / (n : ℝ) ^ ((3 : ℝ) / 2) -
            4 / (3 * Real.pi)| < ε})
      atTop (𝓝 1) := by
  have h := tendsto_binomialRandom_energy_div_rpow_lt_one ⟨1 / 2, by norm_num, by norm_num⟩ hε
  simpa only [Subtype.coe_mk, nikiforov_const_half] using h

/-- **Nikiforov's random graph energy theorem (2007)**, `L¹` convergence form:
for every `p : unitInterval`, the expected absolute deviation
`E[|E(G) / n ^ (3 / 2) - (8 / (3 * π)) * √(p * (1 - p))|]` under `binomialRandom (Fin n) p`
tends to `0` as `n → ∞`. -/
theorem tendsto_integral_abs_energy_div_rpow_sub_binomialRandom (p : unitInterval) :
    Tendsto (fun n : ℕ ↦
      ∫ G : SimpleGraph (Fin n),
        |@SimpleGraph.energy (Fin n) _ _ G (Classical.decRel _) / (n : ℝ) ^ ((3 : ℝ) / 2) -
          (8 / (3 * Real.pi)) * Real.sqrt ((p : ℝ) * (1 - (p : ℝ)))|
        ∂binomialRandom (Fin n) p)
      atTop (𝓝 0) := by
  set c : ℝ := (8 / (3 * Real.pi)) * Real.sqrt ((p : ℝ) * (1 - (p : ℝ)))
  have hc_nonneg : 0 ≤ c := by
    have hprod : 0 ≤ (p : ℝ) * (1 - (p : ℝ)) :=
        mul_nonneg p.property.1 (sub_nonneg.mpr p.property.2)
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  let f (n : ℕ) (G : SimpleGraph (Fin n)) : ℝ :=
    |@SimpleGraph.energy (Fin n) _ _ G (Classical.decRel _) / (n : ℝ) ^ ((3 : ℝ) / 2) - c|
  have hf_bound (n : ℕ) (G : SimpleGraph (Fin n)) : f n G ≤ 1 + c := by
    have hle1 : @SimpleGraph.energy (Fin n) _ _ G (Classical.decRel _) /
        (n : ℝ) ^ ((3 : ℝ) / 2) ≤ 1 :=
      @energy_div_rpow_three_halves_le_one n G (Classical.decRel _)
    have hge0 : 0 ≤ @SimpleGraph.energy (Fin n) _ _ G (Classical.decRel _) /
        (n : ℝ) ^ ((3 : ℝ) / 2) :=
      div_nonneg (@SimpleGraph.energy_nonneg (Fin n) _ _ G (Classical.decRel _))
        (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    dsimp only [f]
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  have hf_int (n : ℕ) : Integrable (f n) (binomialRandom (Fin n) p) := by
    have hmeas : Measurable (f n) := fun s _ ↦ (Set.toFinite (f n ⁻¹' s)).measurableSet
    refine Integrable.of_bound hmeas.aestronglyMeasurable (1 + c) (.of_forall fun G ↦ ?_)
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    exact hf_bound n G
  refine tendsto_order.mpr ⟨fun ε hε ↦ .of_forall fun n ↦ lt_of_lt_of_le hε
    (integral_nonneg fun _ ↦ abs_nonneg _), fun ε hε ↦ ?_⟩
  let B (n : ℕ) : Set (SimpleGraph (Fin n)) := {G | ε / 2 ≤ f n G}
  have hprob : Tendsto (fun n : ℕ ↦
      (1 + c) * (binomialRandom (Fin n) p).real (B n) + ε / 2) atTop (𝓝 (ε / 2)) := by
    have h0 := tendsto_binomialRandom_energy_div_rpow_sub_ge_zero p (half_pos hε)
    simpa using (h0.const_mul (1 + c)).add_const (ε / 2)
  filter_upwards [(tendsto_order.mp hprob).2 ε (half_lt_self hε)] with n hn
  refine lt_of_le_of_lt ?_ hn
  have hB_meas : MeasurableSet (B n) := (Set.toFinite (B n)).measurableSet
  have hpt (G : SimpleGraph (Fin n)) :
      f n G ≤ (1 + c) * (B n).indicator (1 : SimpleGraph (Fin n) → ℝ) G + ε / 2 := by
    by_cases hG : G ∈ B n
    · rw [Set.indicator_of_mem hG, Pi.one_apply, mul_one]
      linarith [hf_bound n G]
    · rw [Set.indicator_of_notMem hG, mul_zero, zero_add]
      exact le_of_not_ge hG
  have hind_int : Integrable (fun G ↦ (1 + c) * (B n).indicator (1 : SimpleGraph (Fin n) → ℝ) G)
      (binomialRandom (Fin n) p) :=
    ((integrable_const (1 : ℝ)).indicator hB_meas).const_mul (1 + c)
  calc ∫ G, f n G ∂binomialRandom (Fin n) p
      ≤ ∫ G, ((1 + c) * (B n).indicator (1 : SimpleGraph (Fin n) → ℝ) G + ε / 2)
          ∂binomialRandom (Fin n) p :=
        integral_mono (hf_int n) (hind_int.add (integrable_const (ε / 2))) hpt
    _ = (1 + c) * (binomialRandom (Fin n) p).real (B n) + ε / 2 := by
        rw [integral_add hind_int (integrable_const (ε / 2)), integral_const_mul,
          integral_indicator_one hB_meas, integral_const, probReal_univ, one_smul]

/-- **Nikiforov's random graph energy theorem (2007)**, expected-energy asymptotic form:
for every `p : unitInterval`,
`(∫ G, E(G) ∂binomialRandom (Fin n) p) / n ^ (3 / 2) → (8 / (3 * π)) * √(p * (1 - p))`
as `n → ∞`. -/
theorem tendsto_integral_energy_div_rpow_binomialRandom (p : unitInterval) :
    Tendsto (fun n : ℕ ↦
      (∫ G : SimpleGraph (Fin n),
        @SimpleGraph.energy (Fin n) _ _ G (Classical.decRel _) ∂binomialRandom (Fin n) p) /
        (n : ℝ) ^ ((3 : ℝ) / 2))
      atTop (𝓝 ((8 / (3 * Real.pi)) * Real.sqrt ((p : ℝ) * (1 - (p : ℝ))))) := by
  set c : ℝ := (8 / (3 * Real.pi)) * Real.sqrt ((p : ℝ) * (1 - (p : ℝ)))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (tendsto_integral_abs_energy_div_rpow_sub_binomialRandom p)
  let μ := binomialRandom (Fin n) p
  let g : SimpleGraph (Fin n) → ℝ := fun G ↦
    @SimpleGraph.energy (Fin n) _ _ G (Classical.decRel _) / (n : ℝ) ^ ((3 : ℝ) / 2)
  have hg_int : Integrable g μ := by
    have hmeas : Measurable g := fun s _ ↦ (Set.toFinite (g ⁻¹' s)).measurableSet
    refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (.of_forall fun G ↦ ?_)
    rw [Real.norm_of_nonneg
      (div_nonneg (@SimpleGraph.energy_nonneg (Fin n) _ _ G (Classical.decRel _))
        (Real.rpow_nonneg (Nat.cast_nonneg n) _))]
    exact @energy_div_rpow_three_halves_le_one n G (Classical.decRel _)
  have heq : (∫ G : SimpleGraph (Fin n),
        @SimpleGraph.energy (Fin n) _ _ G (Classical.decRel _) ∂μ) / (n : ℝ) ^ ((3 : ℝ) / 2) - c =
      ∫ G : SimpleGraph (Fin n), (g G - c) ∂μ := by
    rw [integral_sub hg_int (integrable_const c), integral_div, integral_const, probReal_univ,
      one_smul]
  rw [heq]
  simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun G ↦ g G - c)

/-- Half-probability specialization of Nikiforov's theorem (`p = 1 / 2`, `L¹` form):
`∫ G, |E(G) / n ^ (3 / 2) - 4 / (3 * π)| ∂binomialRandom (Fin n) (1 / 2) → 0` as `n → ∞`. -/
theorem tendsto_integral_abs_energy_div_rpow_sub_binomialRandom_half :
    Tendsto (fun n : ℕ ↦
      ∫ G : SimpleGraph (Fin n),
        |@SimpleGraph.energy (Fin n) _ _ G (Classical.decRel _) / (n : ℝ) ^ ((3 : ℝ) / 2) -
          4 / (3 * Real.pi)|
        ∂binomialRandom (Fin n) ⟨1 / 2, by norm_num, by norm_num⟩)
      atTop (𝓝 0) := by
  have h :=
    tendsto_integral_abs_energy_div_rpow_sub_binomialRandom ⟨1 / 2, by norm_num, by norm_num⟩
  simpa only [Subtype.coe_mk, nikiforov_const_half] using h

/-- Half-probability specialization of Nikiforov's theorem (`p = 1 / 2`, expected-energy form):
`(∫ G, E(G) ∂binomialRandom (Fin n) (1 / 2)) / n ^ (3 / 2) → 4 / (3 * π)` as `n → ∞`. -/
theorem tendsto_integral_energy_div_rpow_binomialRandom_half :
    Tendsto (fun n : ℕ ↦
      (∫ G : SimpleGraph (Fin n), @SimpleGraph.energy (Fin n) _ _ G (Classical.decRel _)
        ∂binomialRandom (Fin n) ⟨1 / 2, by norm_num, by norm_num⟩) /
        (n : ℝ) ^ ((3 : ℝ) / 2))
      atTop (𝓝 (4 / (3 * Real.pi))) := by
  have h :=
    tendsto_integral_energy_div_rpow_binomialRandom ⟨1 / 2, by norm_num, by norm_num⟩
  simpa only [Subtype.coe_mk, nikiforov_const_half] using h

end NikiforovTheorem

/-! ### 2. Gutman's Non-Hypoenergetic Graphs -/

section NonHypoenergeticDefs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A finite simple graph `G` on `V` is **non-hypoenergetic** (Gutman, 2011) if its graph energy
is at least its order: `|V| ≤ E(G)`. -/
def IsNonHypoenergetic (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  (Fintype.card V : ℝ) ≤ G.energy

/-- Definitional expansion of `SimpleGraph.IsNonHypoenergetic`. -/
theorem isNonHypoenergetic_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsNonHypoenergetic ↔ (Fintype.card V : ℝ) ≤ G.energy :=
  Iff.rfl

@[simp, grind =]
theorem isNonHypoenergetic_iff (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsNonHypoenergetic ↔ (Fintype.card V : ℝ) ≤ G.energy :=
  Iff.rfl

/-- Negation duality: a finite simple graph is not hypoenergetic if and only if it is
non-hypoenergetic. -/
theorem not_isHypoenergetic_iff_isNonHypoenergetic (G : SimpleGraph V) [DecidableRel G.Adj] :
    ¬ G.IsHypoenergetic ↔ G.IsNonHypoenergetic := by
  rw [isHypoenergetic_iff, isNonHypoenergetic_iff, not_lt]

/-- Negation duality: a finite simple graph is not non-hypoenergetic if and only if it is
hypoenergetic. -/
theorem not_isNonHypoenergetic_iff_isHypoenergetic (G : SimpleGraph V) [DecidableRel G.Adj] :
    ¬ G.IsNonHypoenergetic ↔ G.IsHypoenergetic := by
  rw [isHypoenergetic_iff, isNonHypoenergetic_iff, not_le]

/-- Graph-isomorphism invariance of `SimpleGraph.IsNonHypoenergetic`. -/
theorem Iso.isNonHypoenergetic_iff {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) :
    G.IsNonHypoenergetic ↔ H.IsNonHypoenergetic := by
  rw [G.isNonHypoenergetic_iff, H.isNonHypoenergetic_iff, e.energy_eq, Fintype.card_congr e.toEquiv]

end NonHypoenergeticDefs

/-! ### 3. Gutman's Asymptotic Non-Hypoenergeticity Theorem -/

section GutmanTheorem

/-- At `p = 1 / 2` on any finite vertex type `V`, every graph `G : SimpleGraph V` has uniform
singleton probability `(Nat.card (SimpleGraph V) : ℝ)⁻¹`. -/
theorem binomialRandom_half_real_singleton {V : Type*} [Finite V] (G : SimpleGraph V) :
    (binomialRandom V ⟨1 / 2, by norm_num, by norm_num⟩).real {G} =
      (Nat.card (SimpleGraph V) : ℝ)⁻¹ := by
  let _ : Fintype V := Fintype.ofFinite V
  rw [binomialRandom_real_singleton, natCard_simpleGraph]
  have hle := edgeSet_ncard_le_choose_two_of_fintype G
  change (1 / 2 : ℝ) ^ G.edgeSet.ncard *
    (1 - (1 / 2 : ℝ)) ^ ((Fintype.card V).choose 2 - G.edgeSet.ncard) =
      (((2 : ℕ) ^ (Fintype.card V).choose 2 : ℕ) : ℝ)⁻¹
  rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num, ← pow_add, Nat.add_sub_cancel' hle, one_div,
    inv_pow, Nat.cast_pow, Nat.cast_ofNat]

/-- At `p = 1 / 2` on any finite vertex type `V`, the probability of any graph property
`A : Set (SimpleGraph V)` equals its uniform counting density
`A.ncard / Nat.card (SimpleGraph V)`. -/
theorem binomialRandom_half_real_apply {V : Type*} [Finite V] (A : Set (SimpleGraph V)) :
    (binomialRandom V ⟨1 / 2, by norm_num, by norm_num⟩).real A =
      (A.ncard : ℝ) / (Nat.card (SimpleGraph V) : ℝ) := by
  classical
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hfin : A.Finite := Set.toFinite A
  have heq : A = (hfin.toFinset : Set (SimpleGraph V)) := (Set.Finite.coe_toFinset hfin).symm
  have hmeas : (binomialRandom V half) A = ∑ G ∈ hfin.toFinset, (binomialRandom V half) {G} := by
    conv_lhs => rw [heq]
    exact MeasureTheory.sum_measure_singleton.symm
  rw [measureReal_def, hmeas, ENNReal.toReal_sum (fun G _ ↦ measure_ne_top _ _)]
  have hterm (G : SimpleGraph V) :
      (binomialRandom V half {G}).toReal = (Nat.card (SimpleGraph V) : ℝ)⁻¹ :=
    binomialRandom_half_real_singleton G
  simp_rw [hterm]
  rw [Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card A hfin, div_eq_mul_inv]

/-- Concrete `Fin 3` benchmark: at `p = 1 / 2`, every graph on `3` labelled vertices has exact
singleton probability `1 / 8`. -/
theorem binomialRandom_half_real_singleton_fin_three (G : SimpleGraph (Fin 3)) :
    (binomialRandom (Fin 3) ⟨1 / 2, by norm_num, by norm_num⟩).real {G} = 1 / 8 := by
  rw [binomialRandom_half_real_singleton, natCard_simpleGraph, Fintype.card_fin]
  norm_num

/-- **Gutman's theorem (2011)**: for every non-degenerate edge probability `p ∈ (0, 1)`, a
binomial random graph `G ~ binomialRandom (Fin n) p` is non-hypoenergetic (`n ≤ E(G)`) with
probability tending to `1` as `n → ∞`. -/
theorem tendsto_binomialRandom_isNonHypoenergetic {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) :
    Tendsto (fun n : ℕ ↦
      (binomialRandom (Fin n) p).real
        {G : SimpleGraph (Fin n) |
          @SimpleGraph.IsNonHypoenergetic (Fin n) _ _ G (Classical.decRel _)})
      atTop (𝓝 1) := by
  set c : ℝ := (8 / (3 * Real.pi)) * Real.sqrt ((p : ℝ) * (1 - (p : ℝ)))
  have hc : 0 < c := by
    have hprod : 0 < (p : ℝ) * (1 - (p : ℝ)) := mul_pos hp0 (sub_pos.mpr hp1)
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  have hnik := tendsto_binomialRandom_energy_div_rpow_lt_one p (half_pos hc)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hnik tendsto_const_nhds ?_
     (.of_forall fun _ ↦ measureReal_le_one)
  have hev_large : ∀ᶠ n : ℕ in atTop, (2 / c) ^ 2 ≤ (n : ℝ) :=
    (tendsto_atTop.mp tendsto_natCast_atTop_atTop) ((2 / c) ^ 2)
  filter_upwards [hev_large] with n hn
  refine measureReal_mono (fun G hG ↦ ?_) (measure_ne_top _ _)
  rw [Set.mem_ofPred_eq] at hG ⊢
  rw [isNonHypoenergetic_iff, Fintype.card_fin]
  have hn_nonneg : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hsqrt_ge : 2 / c ≤ Real.sqrt (n : ℝ) := by
    calc 2 / c = Real.sqrt ((2 / c) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt hn
  have hc_sqrt : 1 ≤ (c / 2) * Real.sqrt (n : ℝ) := by
    have := mul_le_mul_of_nonneg_left hsqrt_ge (by positivity : 0 ≤ c / 2)
    have h1 : (c / 2) * (2 / c) = 1 := by field_simp [hc.ne']
    linarith
  have hrpow : (n : ℝ) ^ ((3 : ℝ) / 2) = (n : ℝ) * Real.sqrt (n : ℝ) :=
    rpow_three_halves_eq hn_nonneg
  have hrpow_pos : 0 < (n : ℝ) ^ ((3 : ℝ) / 2) := by
    have hn_pos : 0 < (n : ℝ) := lt_of_lt_of_le (by positivity) hn
    rw [hrpow]
    positivity
  have hlo : c / 2 <
      @SimpleGraph.energy (Fin n) _ _ G (Classical.decRel _) / (n : ℝ) ^ ((3 : ℝ) / 2) := by
    linarith [(abs_lt.mp hG).1]
  have hE_gt :
      (c / 2) * ((n : ℝ) * Real.sqrt (n : ℝ)) <
        @SimpleGraph.energy (Fin n) _ _ G (Classical.decRel _) := by
    rw [← hrpow]
    exact (lt_div_iff₀ hrpow_pos).mp hlo
  calc (n : ℝ) = 1 * (n : ℝ) := (one_mul _).symm
    _ ≤ ((c / 2) * Real.sqrt (n : ℝ)) * (n : ℝ) := mul_le_mul_of_nonneg_right hc_sqrt hn_nonneg
    _ = (c / 2) * ((n : ℝ) * Real.sqrt (n : ℝ)) := by ring
    _ ≤ @SimpleGraph.energy (Fin n) _ _ G (Classical.decRel _) := hE_gt.le

/-- Half-probability specialization (`p = 1 / 2`) of Gutman's theorem:
`P(G.IsNonHypoenergetic) → 1` under `binomialRandom (Fin n) (1 / 2)` as `n → ∞`. -/
theorem tendsto_binomialRandom_half_isNonHypoenergetic :
    Tendsto (fun n : ℕ ↦
      (binomialRandom (Fin n) ⟨1 / 2, by norm_num, by norm_num⟩).real
        {G : SimpleGraph (Fin n) |
          @SimpleGraph.IsNonHypoenergetic (Fin n) _ _ G (Classical.decRel _)})
      atTop (𝓝 1) :=
  tendsto_binomialRandom_isNonHypoenergetic (by norm_num) (by norm_num)

/-- **Asymptotic uniform density `1` of non-hypoenergetic graphs** (Gutman): the proportion of
labelled simple graphs on `Fin n` that are non-hypoenergetic tends to `1` as `n → ∞`. -/
theorem tendsto_ncard_isNonHypoenergetic_div_card :
    Tendsto (fun n : ℕ ↦
      ({G : SimpleGraph (Fin n) |
          @SimpleGraph.IsNonHypoenergetic (Fin n) _ _ G (Classical.decRel _)}.ncard : ℝ) /
        (Nat.card (SimpleGraph (Fin n)) : ℝ))
      atTop (𝓝 1) := by
  simpa only [binomialRandom_half_real_apply] using tendsto_binomialRandom_half_isNonHypoenergetic

/-- Complementary hypoenergetic form of Gutman's theorem: for every `p ∈ (0, 1)`, a binomial
random graph `G ~ binomialRandom (Fin n) p` is hypoenergetic (`E(G) < n`) with probability tending
to `0` as `n → ∞`. -/
theorem tendsto_binomialRandom_isHypoenergetic {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) :
    Tendsto (fun n : ℕ ↦
      (binomialRandom (Fin n) p).real
        {G : SimpleGraph (Fin n) |
          @SimpleGraph.IsHypoenergetic (Fin n) _ _ G (Classical.decRel _)})
      atTop (𝓝 0) := by
  have hnon := tendsto_binomialRandom_isNonHypoenergetic hp0 hp1
  have hcompl (n : ℕ) :
      (binomialRandom (Fin n) p).real
          {G : SimpleGraph (Fin n) |
            @SimpleGraph.IsHypoenergetic (Fin n) _ _ G (Classical.decRel _)} =
        1 - (binomialRandom (Fin n) p).real
          {G : SimpleGraph (Fin n) |
            @SimpleGraph.IsNonHypoenergetic (Fin n) _ _ G (Classical.decRel _)} := by
    have heq :
        {G : SimpleGraph (Fin n) |
            @SimpleGraph.IsHypoenergetic (Fin n) _ _ G (Classical.decRel _)} =
          ({G : SimpleGraph (Fin n) |
            @SimpleGraph.IsNonHypoenergetic (Fin n) _ _ G (Classical.decRel _)})ᶜ := by
      ext G
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
      exact (@not_isNonHypoenergetic_iff_isHypoenergetic (Fin n) _ _ G (Classical.decRel _)).symm
    rw [heq, probReal_compl_eq_one_sub (Set.toFinite _).measurableSet]
  simp_rw [hcompl]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hnon

/-- Half-probability specialization (`p = 1 / 2`) of Gutman's hypoenergetic vanishing law:
`P(G.IsHypoenergetic) → 0` under `binomialRandom (Fin n) (1 / 2)` as `n → ∞`. -/
theorem tendsto_binomialRandom_half_isHypoenergetic :
    Tendsto (fun n : ℕ ↦
      (binomialRandom (Fin n) ⟨1 / 2, by norm_num, by norm_num⟩).real
        {G : SimpleGraph (Fin n) |
          @SimpleGraph.IsHypoenergetic (Fin n) _ _ G (Classical.decRel _)})
      atTop (𝓝 0) :=
  tendsto_binomialRandom_isHypoenergetic (by norm_num) (by norm_num)

/-- **Asymptotic uniform density `0` of hypoenergetic graphs** (Gutman): the proportion of labelled
simple graphs on `Fin n` that are hypoenergetic tends to `0` as `n → ∞`. -/
theorem tendsto_ncard_isHypoenergetic_div_card :
    Tendsto (fun n : ℕ ↦
      ({G : SimpleGraph (Fin n) |
          @SimpleGraph.IsHypoenergetic (Fin n) _ _ G (Classical.decRel _)}.ncard : ℝ) /
        (Nat.card (SimpleGraph (Fin n)) : ℝ))
      atTop (𝓝 0) := by
  simpa only [binomialRandom_half_real_apply] using tendsto_binomialRandom_half_isHypoenergetic

end GutmanTheorem

/-! ### 4. Positive and Negative `[Nontrivial]` Benchmark Witnesses on `Fin 2` -/

section Witnesses

/-- Positive witness for `SimpleGraph.IsHypoenergetic` on the nontrivial vertex type `Fin 2`:
the edgeless graph `⊥ : SimpleGraph (Fin 2)` has energy `0 < 2`, hence is hypoenergetic. -/
theorem isHypoenergetic_bot_fin_two : (⊥ : SimpleGraph (Fin 2)).IsHypoenergetic :=
  isHypoenergetic_bot

/-- Positive witness for `SimpleGraph.IsNonHypoenergetic` on `Fin 2`: the complete graph
`⊤ : SimpleGraph (Fin 2)` has energy `2 ≥ 2`, hence is non-hypoenergetic. -/
theorem isNonHypoenergetic_top_fin_two : (⊤ : SimpleGraph (Fin 2)).IsNonHypoenergetic := by
  rw [isNonHypoenergetic_iff, energy_top_of_nonempty, Fintype.card_fin]
  norm_num

/-- Negative witness for `SimpleGraph.IsHypoenergetic` on `Fin 2`: the complete graph
`⊤ : SimpleGraph (Fin 2)` has energy `2`, hence is not hypoenergetic. -/
theorem not_isHypoenergetic_top_fin_two : ¬ (⊤ : SimpleGraph (Fin 2)).IsHypoenergetic := by
  rw [not_isHypoenergetic_iff_isNonHypoenergetic]
  exact isNonHypoenergetic_top_fin_two

end Witnesses

end SimpleGraph
