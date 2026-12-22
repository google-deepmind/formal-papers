module

public import PaperLib.Optimization.DistributionallyRobust.WassersteinTailRisk

import PaperLib.Optimization.Conic.SimplexLinearProgramming
import Mathlib.Topology.Sion
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Mixture.Basic

/-!
# Worst-Case CVaR Duality under Compact Polyhedral 1-Wasserstein Ambiguity Balls

Reusable theory completing `PaperLib.Optimization.DistributionallyRobust.WassersteinTailRisk`
with compact-polyhedral 1-Wasserstein worst-case Conditional Value-at-Risk ($\mathrm{CVaR}$)
duality and concrete `Fin 2` positive and negative witnesses:

1. **Compact-polyhedron 1-Wasserstein worst-case CVaR duality**:
   `ChanceConstrained.convex_empiricalWassersteinBall`,
   `ChanceConstrained.exists_shared_cvar_threshold_polyhedron`,
   `ChanceConstrained.exists_kantorovich_beta_compact`,
   `ChanceConstrained.sion_farkas_polyhedron_dual`, and
   `ChanceConstrained.isDRCVaRFeasible_polyhedron_iff_exists_dual`.
2. **Concrete nontrivial witnesses**: positive and negative witnesses on `PiLp 2 (Fin 2 → ℝ)`
   and `PiLp 1 (Fin 2 → ℝ)` for both unbounded and compact-box ambiguity balls.

## Main declarations

- `ChanceConstrained.convex_empiricalWassersteinBall`,
  `ChanceConstrained.exists_shared_cvar_threshold_polyhedron`,
  `ChanceConstrained.exists_kantorovich_beta_compact`,
  `ChanceConstrained.sion_farkas_polyhedron_dual`,
  `ChanceConstrained.isDRCVaRFeasible_polyhedron_iff_exists_dual`.
- `ChanceConstrained.isDRCVaRFeasible_univ_fin2_witness`,
  `ChanceConstrained.not_isDRCVaRFeasible_univ_fin2_witness`,
  `ChanceConstrained.unitBoxMatrix`,
  `ChanceConstrained.isDRCVaRFeasible_box_fin2_witness`,
  `ChanceConstrained.not_isDRCVaRFeasible_box_fin2_witness`.

## References

* Kehan Long, Yinzhuang Yi, Jorge Cortes, Nikolay Atanasov, *Safe and Stable Control Synthesis
  for Uncertain System Models via Distributionally Robust Optimization*, arXiv:2210.01341 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace ChanceConstrained

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix NNReal Topology

/-! ### 4. Compact-polyhedron 1-Wasserstein worst-case CVaR duality -/

section CompactPolyhedronDuality

private lemma lipschitzWith_moreau_poly {Ξ : Type*} [PseudoMetricSpace Ξ] {S : Set Ξ}
    (hS_ne : S.Nonempty) (hS_comp : IsCompact S) {ℓ : Ξ → ℝ} (hℓ : ContinuousOn ℓ S)
    {β : ℝ} (hβ : 0 ≤ β) :
    let Φ : Ξ → ℝ := fun ζ' ↦ sSup ((fun ζ ↦ ℓ ζ - β * dist ζ ζ') '' S)
    LipschitzWith β.toNNReal Φ ∧ (∀ ζ ∈ S, ℓ ζ ≤ Φ ζ) ∧
      ∀ ζ' : Ξ, ∀ c : ℝ, (∀ ζ ∈ S, ℓ ζ - β * dist ζ ζ' ≤ c) → Φ ζ' ≤ c := by
  intro Φ
  have hbdd : ∀ ζ' : Ξ, BddAbove ((fun ζ ↦ ℓ ζ - β * dist ζ ζ') '' S) := fun ζ' ↦
    (hS_comp.image_of_continuousOn
      (hℓ.sub (continuous_const.mul (continuous_id.dist continuous_const)).continuousOn)).bddAbove
  refine ⟨LipschitzWith.of_le_add_mul β.toNNReal fun x y ↦ ?_, fun ζ hζ ↦ ?_, fun ζ' c hc ↦ ?_⟩
  · simp only [Real.coe_toNNReal β hβ]; refine csSup_le (hS_ne.image _) ?_
    rintro _ ⟨ζ, hζ, rfl⟩
    nlinarith [le_csSup (hbdd y) ⟨ζ, hζ, rfl⟩, dist_triangle ζ x y]
  · exact (by simp : ℓ ζ = ℓ ζ - β * dist ζ ζ).trans_le (le_csSup (hbdd ζ) ⟨ζ, hζ, rfl⟩)
  · exact csSup_le (hS_ne.image _) (by rintro _ ⟨ζ, hζ, rfl⟩; exact hc ζ hζ)

/-- Finite convex combinations of measures in `empiricalWassersteinBall 1 S ξ r` (`0 < N`) remain
in `empiricalWassersteinBall 1 S ξ r`. -/
theorem convex_empiricalWassersteinBall {Ξ : Type*} [PseudoMetricSpace Ξ]
    [MeasurableSpace Ξ] [OpensMeasurableSpace Ξ] [SecondCountableTopology Ξ] {N : ℕ}
    (hN : 0 < N) (S : Set Ξ) (ξ : Fin N → Ξ) (r : ℝ) {m : ℕ}
    (P : Fin m → Measure Ξ) (lam : Fin m → ℝ)
    (hP : ∀ j, P j ∈ empiricalWassersteinBall 1 S ξ r)
    (hlam_nn : ∀ j, 0 ≤ lam j) (hlam_sum : ∑ j, lam j = 1) :
    (∑ j, ENNReal.ofReal (lam j) • P j) ∈ empiricalWassersteinBall 1 S ξ r := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  let emp : Measure Ξ := (TauCeti.Probability.empiricalFiniteMeasure ξ : Measure Ξ)
  let Q : Measure Ξ := ∑ j, ENNReal.ofReal (lam j) • P j
  have hQ_prob : IsProbabilityMeasure Q := ⟨by
    simp only [Q, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
    have hterm : ∀ j : Fin m, ENNReal.ofReal (lam j) * P j univ = ENNReal.ofReal (lam j) :=
      fun j ↦ by have := (hP j).1; simp
    simp_rw [hterm, ← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hlam_nn j), hlam_sum,
      ENNReal.ofReal_one]⟩
  have hQ_supp : Q Sᶜ = 0 := by
    simp only [Q, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [(hP j).2.1, mul_zero]
  refine ⟨hQ_prob, hQ_supp, ?_⟩
  rw [TauCeti.wassersteinEDist_comm measurable_edist]
  have hsum_emp : emp = ∑ j : Fin m, ENNReal.ofReal (lam j) • emp := by
    rw [← Finset.sum_smul, ← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hlam_nn j), hlam_sum,
      ENNReal.ofReal_one, one_smul]
  have hmix : TauCeti.wassersteinEDist 1 (∑ j : Fin m, ENNReal.ofReal (lam j) • emp)
      (∑ j : Fin m, ENNReal.ofReal (lam j) • P j) ≤
      ∑ j : Fin m, ENNReal.ofReal (lam j) * TauCeti.wassersteinEDist 1 emp (P j) := by
    have hpow := TauCeti.wassersteinEDist_finset_sum_smul_rpow_le (p := (1 : ℝ≥0∞))
      measurable_edist one_ne_zero ENNReal.one_ne_top (Finset.univ : Finset (Fin m))
      (a := fun j ↦ ENNReal.ofReal (lam j)) (fun j _ ↦ ENNReal.ofReal_ne_top) (fun _ ↦ emp) P
    simpa [ENNReal.toReal_one, ENNReal.rpow_one] using hpow
  change TauCeti.wassersteinEDist 1 emp Q ≤ ENNReal.ofReal r
  rw [hsum_emp]; refine hmix.trans ?_
  calc ∑ j : Fin m, ENNReal.ofReal (lam j) * TauCeti.wassersteinEDist 1 emp (P j)
      ≤ ∑ j : Fin m, ENNReal.ofReal (lam j) * ENNReal.ofReal r := by
        gcongr with j; rw [TauCeti.wassersteinEDist_comm measurable_edist]; exact (hP j).2.2
    _ = ENNReal.ofReal r := by
        rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hlam_nn j), hlam_sum,
          ENNReal.ofReal_one, one_mul]

/-- **Uniform CVaR threshold interchange on compact support**: if `ζ ↦ a ⬝ᵥ WithLp.ofLp ζ + b` is
distributionally robust CVaR feasible over `empiricalWassersteinBall 1 S ξ r` for compact `S`
(`0 < N`, `∀ i, ξ i ∈ S`, `ε ∈ Set.Ioo 0 1`), then a single threshold `tStar : ℝ` satisfies
`∫ ζ, max (a ⬝ᵥ WithLp.ofLp ζ + b + tStar) 0 ∂P ≤ tStar * ε` across all `P` in the ball. -/
theorem exists_shared_cvar_threshold_polyhedron {k N : ℕ} (p qNorm : ℝ≥0∞)
    [Fact (1 ≤ p)] [p.HolderConjugate qNorm] (hN : 0 < N)
    (ξ : Fin N → PiLp p (fun _ : Fin k ↦ ℝ))
    {S : Set (PiLp p (fun _ : Fin k ↦ ℝ))} (hS_comp : IsCompact S)
    (hξ : ∀ i, ξ i ∈ S) (a : Fin k → ℝ) (b r ε : ℝ) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hfeas : IsDRCVaRFeasible (empiricalWassersteinBall 1 S ξ r)
      (fun ζ : PiLp p (fun _ : Fin k ↦ ℝ) ↦ a ⬝ᵥ WithLp.ofLp ζ + b) ε) :
    ∃ tStar : ℝ, ∀ P ∈ empiricalWassersteinBall 1 S ξ r,
      ∫ ζ, max (a ⬝ᵥ WithLp.ofLp ζ + b + tStar) 0 ∂P ≤ tStar * ε := by
  let _ : Fact (1 ≤ qNorm) := ⟨ENNReal.HolderConjugate.one_le qNorm p⟩
  let ΞSpace := PiLp p (fun _ : Fin k ↦ ℝ)
  let Q : ΞSpace → ℝ := fun ζ ↦ a ⬝ᵥ WithLp.ofLp ζ + b
  have hQ_lip := lipschitzWith_affine_dotProduct p qNorm a b
  let M_S : ℝ := sSup ((fun ζ : ΞSpace ↦ |Q ζ|) '' S)
  have hbdd_M : BddAbove ((fun ζ : ΞSpace ↦ |Q ζ|) '' S) :=
    (hS_comp.image hQ_lip.continuous.abs).bddAbove
  have hMS_nonneg : 0 ≤ M_S :=
    (abs_nonneg (Q (ξ ⟨0, hN⟩))).trans (le_csSup hbdd_M ⟨ξ ⟨0, hN⟩, hξ _, rfl⟩)
  have hQ_bound : ∀ ζ ∈ S, -M_S ≤ Q ζ ∧ Q ζ ≤ M_S := fun ζ hζ ↦
    abs_le.mp (le_csSup hbdd_M ⟨ζ, hζ, rfl⟩)
  let X : Set ℝ := Set.Icc (-M_S) M_S
  have hX_ne : X.Nonempty := ⟨0, ⟨by linarith, hMS_nonneg⟩⟩
  have hX_conv : Convex ℝ X := convex_Icc (-M_S) M_S
  have hX_comp : IsCompact X := isCompact_Icc
  let D : Set (Measure ΞSpace) := empiricalWassersteinBall 1 S ξ r
  have h_lipschitz_int : ∀ P ∈ D,
      LipschitzWith 1 (fun t : ℝ ↦ ∫ ζ, max (Q ζ + t) 0 ∂P) := fun P hP ↦ by
    have : IsProbabilityMeasure P := hP.1
    have hQ_int : Integrable Q P :=
      integrable_of_lipschitzWith_of_mem_empiricalWassersteinBall hN hP hQ_lip
    refine LipschitzWith.of_le_add fun t₁ t₂ ↦ ?_
    have hint1 : Integrable (fun ζ ↦ max (Q ζ + t₁) 0) P :=
      (hQ_int.add (integrable_const t₁)).sup (integrable_const 0)
    have hint2 : Integrable (fun ζ ↦ max (Q ζ + t₂) 0) P :=
      (hQ_int.add (integrable_const t₂)).sup (integrable_const 0)
    have hpt : ∀ ζ : ΞSpace, max (Q ζ + t₁) 0 ≤ max (Q ζ + t₂) 0 + dist t₁ t₂ := fun ζ ↦ by
      have hd : t₁ - t₂ ≤ dist t₁ t₂ := (le_abs_self _).trans_eq (Real.dist_eq t₁ t₂).symm
      exact max_le (by linarith [le_max_left (Q ζ + t₂) 0])
        (add_nonneg (le_max_right _ _) dist_nonneg)
    have hint_mono := integral_mono hint1 (hint2.add (integrable_const _)) hpt
    have hadd : ∫ ζ, (max (Q ζ + t₂) 0 + dist t₁ t₂) ∂P =
        (∫ ζ, max (Q ζ + t₂) 0 ∂P) + dist t₁ t₂ := by
      rw [integral_add hint2 (integrable_const _), integral_const, probReal_univ, one_smul]
    exact hint_mono.trans hadd.le
  have h_convex_int : ∀ P ∈ D, ConvexOn ℝ Set.univ (fun t : ℝ ↦ ∫ ζ, max (Q ζ + t) 0 ∂P) :=
    fun P hP ↦ by
    have : IsProbabilityMeasure P := hP.1
    have hQ_int : Integrable Q P :=
      integrable_of_lipschitzWith_of_mem_empiricalWassersteinBall hN hP hQ_lip
    refine ⟨convex_univ, fun t₁ _ t₂ _ α β hα hβ hαβ ↦ ?_⟩
    have hint1 : Integrable (fun ζ ↦ max (Q ζ + t₁) 0) P :=
      (hQ_int.add (integrable_const t₁)).sup (integrable_const 0)
    have hint2 : Integrable (fun ζ ↦ max (Q ζ + t₂) 0) P :=
      (hQ_int.add (integrable_const t₂)).sup (integrable_const 0)
    have hint_comb : Integrable (fun ζ ↦ max (Q ζ + (α • t₁ + β • t₂)) 0) P :=
      (hQ_int.add (integrable_const _)).sup (integrable_const 0)
    have hpt : ∀ ζ : ΞSpace, max (Q ζ + (α • t₁ + β • t₂)) 0 ≤
        α * max (Q ζ + t₁) 0 + β * max (Q ζ + t₂) 0 := fun ζ ↦ by
      have hlin : Q ζ + (α • t₁ + β • t₂) = α * (Q ζ + t₁) + β * (Q ζ + t₂) := by
        simp only [smul_eq_mul]
        calc Q ζ + (α * t₁ + β * t₂) = (α + β) * Q ζ + α * t₁ + β * t₂ := by
              rw [hαβ, one_mul]; ring
          _ = α * (Q ζ + t₁) + β * (Q ζ + t₂) := by ring
      rw [hlin]
      exact max_le
        (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hα)
          (mul_le_mul_of_nonneg_left (le_max_left _ _) hβ))
        (add_nonneg (mul_nonneg hα (le_max_right _ _)) (mul_nonneg hβ (le_max_right _ _)))
    have hmono := integral_mono hint_comb ((hint1.const_mul α).add (hint2.const_mul β)) hpt
    have hrhs : ∫ ζ, (α * max (Q ζ + t₁) 0 + β * max (Q ζ + t₂) 0) ∂P =
        α • (∫ ζ, max (Q ζ + t₁) 0 ∂P) + β • (∫ ζ, max (Q ζ + t₂) 0 ∂P) := by
      rw [integral_add (hint1.const_mul α) (hint2.const_mul β),
        integral_const_mul, integral_const_mul]
      simp [smul_eq_mul]
    exact hmono.trans hrhs.le
  have h_attains_on_X : ∀ P ∈ D, ∃ t ∈ X, ∫ ζ, max (Q ζ + t) 0 ∂P ≤ t * ε := fun P hP ↦ by
    have : IsProbabilityMeasure P := hP.1
    obtain ⟨hQ_int, t₀, ht₀⟩ := hfeas P hP
    have ht₀_le : ∫ ζ, max (Q ζ + t₀) 0 ∂P ≤ t₀ * ε := by
      rw [cvarShiftObj_apply] at ht₀
      have hmul := mul_le_mul_of_nonneg_left ht₀ hε.1.le
      rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hε.1.ne', one_mul, mul_zero] at hmul
      linarith
    have ht₀_ge : -M_S ≤ t₀ := by
      have h0 : 0 ≤ ∫ ζ, max (Q ζ + t₀) 0 ∂P := integral_nonneg fun _ ↦ le_max_right _ _
      have ht₀_nn : 0 ≤ t₀ := nonneg_of_mul_nonneg_left (h0.trans ht₀_le) hε.1
      linarith
    rcases le_or_gt t₀ M_S with ht₀_le_MS | hMS_lt
    · exact ⟨t₀, ⟨ht₀_ge, ht₀_le_MS⟩, ht₀_le⟩
    · have hae : ∀ᵐ ζ ∂P, ζ ∈ S := mem_ae_iff.mpr hP.2.1
      have h_eq_t0 : ∀ᵐ ζ ∂P, max (Q ζ + t₀) 0 = Q ζ + t₀ :=
        hae.mono fun ζ hζ ↦ max_eq_left (by linarith [(hQ_bound ζ hζ).1])
      have h_eq_MS : ∀ᵐ ζ ∂P, max (Q ζ + M_S) 0 = Q ζ + M_S :=
        hae.mono fun ζ hζ ↦ max_eq_left (by linarith [(hQ_bound ζ hζ).1])
      have hint_t0 : ∫ ζ, max (Q ζ + t₀) 0 ∂P = (∫ ζ, Q ζ ∂P) + t₀ := by
        rw [integral_congr_ae h_eq_t0, integral_add hQ_int (integrable_const t₀),
          integral_const, probReal_univ, one_smul]
      have hint_MS : ∫ ζ, max (Q ζ + M_S) 0 ∂P = (∫ ζ, Q ζ ∂P) + M_S := by
        rw [integral_congr_ae h_eq_MS, integral_add hQ_int (integrable_const M_S),
          integral_const, probReal_univ, one_smul]
      have hlt_mul : (1 - ε) * M_S ≤ (1 - ε) * t₀ :=
        mul_le_mul_of_nonneg_left hMS_lt.le (sub_pos.mpr hε.2).le
      exact ⟨M_S, ⟨by linarith, le_rfl⟩, by linarith⟩
  let Kset : Measure ΞSpace → Set ℝ := fun P ↦ {t ∈ X | ∫ ζ, max (Q ζ + t) 0 ∂P ≤ t * ε}
  have hK_closed : ∀ P ∈ D, IsClosed (Kset P) := fun P hP ↦ by
    have hcont : Continuous fun t : ℝ ↦ (∫ ζ, max (Q ζ + t) 0 ∂P) - t * ε :=
      (h_lipschitz_int P hP).continuous.sub (continuous_id.mul continuous_const)
    have heq : Kset P = X ∩ {t : ℝ | (∫ ζ, max (Q ζ + t) 0 ∂P) - t * ε ≤ 0} := by
      ext t; simp [Kset]
    rw [heq]
    exact isClosed_Icc.inter (isClosed_le hcont continuous_const)
  have hK_fin_inter : ∀ u : Finset (Measure ΞSpace), (↑u : Set (Measure ΞSpace)) ⊆ D →
      (X ∩ ⋂ P ∈ u, Kset P).Nonempty := by
    intro u hu
    rcases u.eq_empty_or_nonempty with rfl | hu_ne
    · simpa using hX_ne
    · let m : ℕ := u.card
      have hm_pos : 0 < m := Finset.card_pos.mpr hu_ne
      let e : Fin m ≃ u := (Fintype.equivFinOfCardEq (Fintype.card_coe u)).symm
      let Pvec : Fin m → Measure ΞSpace := fun j ↦ (e j).val
      have hPvec : ∀ j, Pvec j ∈ D := fun j ↦ hu (e j).property
      let Y : Set (Fin m → ℝ) := Optimization.probSimplex m
      let f : ℝ → (Fin m → ℝ) → ℝ := fun t lam ↦
        ∑ j : Fin m, lam j * ((∫ ζ, max (Q ζ + t) 0 ∂Pvec j) - t * ε)
      have hY_ne : Y.Nonempty := Optimization.probSimplex_nonempty hm_pos
      have hY_conv : Convex ℝ Y := Optimization.convex_probSimplex m
      have hY_comp : IsCompact Y := Optimization.isCompact_probSimplex m
      have hfy : ∀ lam ∈ Y, LowerSemicontinuousOn (fun t : ℝ ↦ f t lam) X := fun lam _ ↦
        (continuous_finsetSum _ fun j _ ↦ continuous_const.mul
          ((h_lipschitz_int (Pvec j) (hPvec j)).continuous.sub
            (continuous_id.mul continuous_const))).lowerSemicontinuous.lowerSemicontinuousOn _
      have hfy' : ∀ lam ∈ Y, QuasiconvexOn ℝ X (fun t : ℝ ↦ f t lam) := fun lam hlam ↦ by
        refine ConvexOn.quasiconvexOn ⟨hX_conv, fun t₁ _ t₂ _ α β hα hβ hαβ ↦ ?_⟩
        have hterm : ∀ j : Fin m,
            lam j * ((∫ ζ, max (Q ζ + (α • t₁ + β • t₂)) 0 ∂Pvec j) - (α • t₁ + β • t₂) * ε) ≤
            α * (lam j * ((∫ ζ, max (Q ζ + t₁) 0 ∂Pvec j) - t₁ * ε)) +
            β * (lam j * ((∫ ζ, max (Q ζ + t₂) 0 ∂Pvec j) - t₂ * ε)) := fun j ↦ by
          have hc := (h_convex_int (Pvec j) (hPvec j)).2 (mem_univ t₁) (mem_univ t₂) hα hβ hαβ
          simp only [smul_eq_mul] at hc ⊢
          have hlamj : 0 ≤ lam j := hlam.1 j
          nlinarith
        calc f (α • t₁ + β • t₂) lam
            ≤ ∑ j : Fin m,
                (α * (lam j * ((∫ ζ, max (Q ζ + t₁) 0 ∂Pvec j) - t₁ * ε)) +
                 β * (lam j * ((∫ ζ, max (Q ζ + t₂) 0 ∂Pvec j) - t₂ * ε))) :=
              Finset.sum_le_sum fun j _ ↦ hterm j
          _ = α • f t₁ lam + β • f t₂ lam := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; simp [f, smul_eq_mul]
      have hfx : ∀ t ∈ X, UpperSemicontinuousOn (fun lam : Fin m → ℝ ↦ f t lam) Y := fun t _ ↦
        (continuous_finsetSum _ fun j _ ↦
          (continuous_apply j).mul continuous_const).upperSemicontinuous.upperSemicontinuousOn _
      have hfx' : ∀ t ∈ X, QuasiconcaveOn ℝ Y (fun lam : Fin m → ℝ ↦ f t lam) := fun t _ ↦ by
        refine ConcaveOn.quasiconcaveOn ⟨hY_conv, fun l₁ _ l₂ _ α β _ _ _ ↦ ?_⟩
        simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have heq : ∑ j : Fin m, (α * l₁ j + β * l₂ j) *
              ((∫ ζ, max (Q ζ + t) 0 ∂Pvec j) - t * ε) =
            α * f t l₁ + β * f t l₂ := by
          simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
          rfl
        rw [heq]
      obtain ⟨t₀, ht₀X, lam₀, hlam₀Y, hsaddle⟩ :=
        Sion.exists_isSaddlePointOn' hX_ne hX_comp hfy hfy' hY_conv hY_comp hfx hfx' hX_conv hY_ne
      let Pmix : Measure ΞSpace := ∑ j : Fin m, ENNReal.ofReal (lam₀ j) • Pvec j
      have hPmix_mem : Pmix ∈ D :=
        convex_empiricalWassersteinBall hN S ξ r Pvec lam₀ hPvec hlam₀Y.1 hlam₀Y.2
      obtain ⟨tmix, htmixX, htmix_le⟩ := h_attains_on_X Pmix hPmix_mem
      have h_mix_eval : f tmix lam₀ = (∫ ζ, max (Q ζ + tmix) 0 ∂Pmix) - tmix * ε := by
        have hint : ∀ j : Fin m, Integrable (fun ζ ↦ max (Q ζ + tmix) 0) (Pvec j) := fun j ↦
          let _ := (hPvec j).1
          ((integrable_of_lipschitzWith_of_mem_empiricalWassersteinBall hN (hPvec j) hQ_lip).add
            (integrable_const tmix)).sup (integrable_const 0)
        have hsum_int : ∫ ζ, max (Q ζ + tmix) 0 ∂Pmix =
            ∑ j : Fin m, lam₀ j * ∫ ζ, max (Q ζ + tmix) 0 ∂Pvec j := by
          change ∫ ζ, max (Q ζ + tmix) 0 ∂(∑ j ∈ Finset.univ, ENNReal.ofReal (lam₀ j) • Pvec j) = _
          rw [integral_finsetSum_measure (fun j _ ↦ (hint j).smul_measure ENNReal.ofReal_ne_top)]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [integral_smul_measure, ENNReal.toReal_ofReal (hlam₀Y.1 j), smul_eq_mul]
        rw [hsum_int]
        dsimp only [f]
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hlam₀Y.2, one_mul]
      refine ⟨t₀, ht₀X, Set.mem_iInter₂.mpr fun P hPu ↦ ?_⟩
      obtain ⟨j, hj⟩ := e.surjective ⟨P, hPu⟩
      have hPj : Pvec j = P := congrArg Subtype.val hj
      have hfj : f t₀ (Pi.single j 1) ≤ 0 := by
        have h1 := hsaddle tmix htmixX (Pi.single j 1) (Optimization.single_mem_probSimplex j)
        rw [h_mix_eval] at h1
        linarith
      have hsingle : f t₀ (Pi.single j 1) = (∫ ζ, max (Q ζ + t₀) 0 ∂P) - t₀ * ε := by
        dsimp only [f]
        rw [Finset.sum_eq_single j]
        · simp [hPj]
        · intro i _ hij; simp [Pi.single_eq_of_ne hij]
        · intro hj0; exact (hj0 (Finset.mem_univ j)).elim
      rw [hsingle] at hfj
      exact ⟨ht₀X, by linarith⟩
  have hnonempty : (X ∩ ⋂ P : D, Kset P.val).Nonempty := by
    refine hX_comp.inter_iInter_nonempty (fun P : D ↦ Kset P.val)
      (fun P ↦ hK_closed P.val P.property) fun u ↦ ?_
    classical
    obtain ⟨t, htX, ht_inter⟩ := hK_fin_inter (u.image Subtype.val) fun P hP ↦ by
      obtain ⟨⟨P', hP'⟩, _, rfl⟩ := Finset.mem_image.mp hP
      exact hP'
    exact ⟨t, htX, Set.mem_iInter₂.mpr fun P hPu ↦
      Set.mem_iInter₂.mp ht_inter P.val (Finset.mem_image.mpr ⟨P, hPu, rfl⟩)⟩
  obtain ⟨tStar, _, htStar_all⟩ := hnonempty
  exact ⟨tStar, fun P hP ↦ (Set.mem_iInter.mp htStar_all ⟨P, hP⟩).2⟩

/-- **Compact Kantorovich dual multiplier existence**: if an `L`-Lipschitz function `ℓ : Ξ → ℝ` on a
second-countable metric space satisfies `∫ ζ, ℓ ζ ∂P ≤ rhs` for every
`P ∈ empiricalWassersteinBall 1 S ξ r` (`0 < N`, `IsCompact S`, `∀ i, ξ i ∈ S`, `0 ≤ r`), then
there exists `βStar ∈ Set.Icc (0 : ℝ) L` such that
`βStar * r + N⁻¹ * ∑ i, sSup ((fun ζ ↦ ℓ ζ - βStar * dist ζ (ξ i)) '' S) ≤ rhs`. -/
theorem exists_kantorovich_beta_compact {Ξ : Type*} [MetricSpace Ξ]
    [MeasurableSpace Ξ] [OpensMeasurableSpace Ξ] [SecondCountableTopology Ξ]
    {N : ℕ} (hN : 0 < N) {S : Set Ξ} (hS_comp : IsCompact S)
    (ξ : Fin N → Ξ) (hξ : ∀ i, ξ i ∈ S) {r : ℝ} (hr : 0 ≤ r)
    {ℓ : Ξ → ℝ} {L : ℝ≥0} (hℓ_lip : LipschitzWith L ℓ) {rhs : ℝ}
    (hbound : ∀ P ∈ empiricalWassersteinBall 1 S ξ r, ∫ ζ, ℓ ζ ∂P ≤ rhs) :
    ∃ βStar ∈ Set.Icc (0 : ℝ) (L : ℝ),
      βStar * r + (N : ℝ)⁻¹ * ∑ i : Fin N, sSup ((fun ζ ↦ ℓ ζ - βStar * dist ζ (ξ i)) '' S) ≤
        rhs := by
  classical
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hS_ne : S.Nonempty := ⟨ξ ⟨0, hN⟩, hξ ⟨0, hN⟩⟩
  let g : ℝ → ℝ := fun β ↦
    β * r + (N : ℝ)⁻¹ * ∑ i : Fin N, sSup ((fun ζ ↦ ℓ ζ - β * dist ζ (ξ i)) '' S)
  have hg_cont : Continuous g := by
    refine (continuous_id.mul continuous_const).add (continuous_const.mul
      (continuous_finsetSum _ fun i _ ↦ ?_))
    obtain ⟨D, hD⟩ := (hS_comp.image (continuous_id.dist continuous_const)).bddAbove
    have hD_le : ∀ ζ ∈ S, dist ζ (ξ i) ≤ D := fun ζ hζ ↦ hD ⟨ζ, hζ, rfl⟩
    have hD_nn : 0 ≤ D := dist_nonneg.trans (hD_le (ξ ⟨0, hN⟩) (hξ ⟨0, hN⟩))
    refine Metric.continuous_iff.mpr fun β₀ δ hδ ↦ ⟨δ / (D + 1), by positivity, fun β hβ ↦ ?_⟩
    have hbdd_at : ∀ β' : ℝ, BddAbove ((fun ζ ↦ ℓ ζ - β' * dist ζ (ξ i)) '' S) := fun β' ↦
      (hS_comp.image (hℓ_lip.continuous.sub
        (continuous_const.mul (continuous_id.dist continuous_const)))).bddAbove
    have hdiff_le : ∀ β₁ β₂ : ℝ,
        sSup ((fun ζ ↦ ℓ ζ - β₁ * dist ζ (ξ i)) '' S) -
        sSup ((fun ζ ↦ ℓ ζ - β₂ * dist ζ (ξ i)) '' S) ≤ |β₁ - β₂| * D := fun β₁ β₂ ↦ by
      refine sub_le_iff_le_add'.mpr (csSup_le (hS_ne.image _) ?_)
      rintro _ ⟨ζ, hζ, rfl⟩
      have h1 := le_csSup (hbdd_at β₂) ⟨ζ, hζ, rfl⟩
      have h2 : (β₂ - β₁) * dist ζ (ξ i) ≤ |β₁ - β₂| * D :=
        (mul_le_mul_of_nonneg_right (abs_sub_comm β₁ β₂ ▸ le_abs_self _) dist_nonneg).trans
          (mul_le_mul_of_nonneg_left (hD_le ζ hζ) (abs_nonneg _))
      linarith
    rw [Real.dist_eq] at hβ ⊢
    have hD_lt : |β - β₀| * D < δ :=
      (mul_le_mul_of_nonneg_left (by linarith : D ≤ D + 1) (abs_nonneg _)).trans_lt
        ((lt_div_iff₀ (by positivity)).mp hβ)
    have h1 := hdiff_le β β₀
    have h2 := hdiff_le β₀ β
    rw [abs_sub_comm β₀ β] at h2
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  obtain ⟨βStar, hβStar_mem, hβStar_min⟩ :=
    isCompact_Icc (a := (0 : ℝ)) (b := (L : ℝ)) |>.exists_isMinOn
      (⟨0, ⟨le_rfl, L.coe_nonneg⟩⟩ : (Set.Icc (0 : ℝ) (L : ℝ)).Nonempty) hg_cont.continuousOn
  refine ⟨βStar, hβStar_mem, ?_⟩
  suffices h_le_eps : ∀ δ : ℝ, 0 < δ → g βStar ≤ rhs + 2 * (L : ℝ) * δ by
    refine le_of_forall_pos_le_add fun ε₁ hε₁ ↦ ?_
    by_cases hL0 : (L : ℝ) = 0
    · have := h_le_eps 1 zero_lt_one; rw [hL0, mul_zero, zero_mul, add_zero] at this; linarith
    · have hL_pos : 0 < (L : ℝ) := lt_of_le_of_ne L.coe_nonneg (Ne.symm hL0)
      have := h_le_eps (ε₁ / (2 * (L : ℝ))) (div_pos hε₁ (mul_pos two_pos hL_pos))
      have hmul : 2 * (L : ℝ) * (ε₁ / (2 * (L : ℝ))) = ε₁ := by field_simp [hL_pos.ne']
      linarith
  intro δ hδ
  obtain ⟨T0, hT0_sub, hT0_fin, hT0_cov⟩ :=
    Metric.finite_approx_of_totallyBounded hS_comp.totallyBounded δ hδ
  let Fset : Finset Ξ := hT0_fin.toFinset ∪ Finset.univ.image ξ
  have hFset_sub : (Fset : Set Ξ) ⊆ S := by
    intro z hz
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hz) with hz0 | hzξ
    · exact hT0_sub (hT0_fin.mem_toFinset.mp hz0)
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hzξ; exact hξ i
  have hFset_ne : Fset.Nonempty := ⟨ξ ⟨0, hN⟩, by simp [Fset]⟩
  let V : ℕ := Fset.card
  have hV_pos : 0 < V := Finset.card_pos.mpr hFset_ne
  have : Nonempty (Fin V) := Fin.pos_iff_nonempty.mp hV_pos
  let eF : Fin V ≃ Fset := (Fintype.equivFinOfCardEq (Fintype.card_coe Fset)).symm
  let xF : Fin V → Ξ := fun v ↦ (eF v).val
  have hxF_mem : ∀ v : Fin V, xF v ∈ S := fun v ↦ hFset_sub (eF v).property
  let dF : Fin V → Fin V → ℝ := fun u v ↦ dist (xF u) (xF v)
  have hdF_diag : ∀ v : Fin V, dF v v = 0 := fun v ↦ dist_self _
  let idxOf : Fin N → Fin V := fun i ↦
    eF.symm ⟨ξ i, Finset.mem_union_right _ (Finset.mem_image_of_mem ξ (Finset.mem_univ i))⟩
  have hidxOf_eq : ∀ i : Fin N, xF (idxOf i) = ξ i := fun i ↦ by simp [xF, idxOf]
  let pF : Fin V → ℝ := fun v ↦
    ((Finset.univ.filter fun i : Fin N ↦ idxOf i = v).card : ℝ) / (N : ℝ)
  have hpF_mem : pF ∈ Optimization.probSimplex V := by
    refine ⟨fun v ↦ div_nonneg (Nat.cast_nonneg _) hN_pos.le, ?_⟩
    rw [← Finset.sum_div, ← Nat.cast_sum]
    have hcard : ∑ v : Fin V, (Finset.univ.filter fun i : Fin N ↦ idxOf i = v).card =
        (Finset.univ : Finset (Fin N)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext i; simp
      · intro u _ v _ huv; rw [Function.onFun, Finset.disjoint_left]
        intro i hi1 hi2
        exact huv ((Finset.mem_filter.mp hi1).2.symm.trans (Finset.mem_filter.mp hi2).2)
    rw [hcard, Finset.card_fin, div_self hN_pos.ne']
  let gF : Fin V → ℝ := fun v ↦ ℓ (xF v)
  have hprimal_le_rhs :
      sSup ((fun q : Fin V → ℝ ↦ ∑ u : Fin V, q u * gF u) ''
        Optimization.discreteKantorovichBall dF pF r) ≤ rhs := by
    have hball_ne : ((fun q : Fin V → ℝ ↦ ∑ u : Fin V, q u * gF u) ''
        Optimization.discreteKantorovichBall dF pF r).Nonempty :=
      ⟨_, ⟨pF, Optimization.self_mem_discreteKantorovichBall hpF_mem hdF_diag hr, rfl⟩⟩
    refine csSup_le hball_ne ?_
    rintro _ ⟨q, hq, rfl⟩
    rcases hq with ⟨hq_simp, π, hπ_nn, hπ_col, hπ_row, hπ_cost⟩
    let P : Measure Ξ := finiteProbMeasure xF q
    have hP_prob : IsProbabilityMeasure P :=
      isProbabilityMeasure_finiteProbMeasure xF ⟨hq_simp.1, hq_simp.2⟩
    have hP_supp : P Sᶜ = 0 := by
      dsimp only [P]
      rw [finiteProbMeasure_def]
      simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      have hdirac : Measure.dirac (xF v) Sᶜ = 0 := by
        rw [Measure.dirac_apply' _ hS_comp.isClosed.measurableSet.compl,
          Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (hxF_mem v))]
      rw [hdirac, mul_zero]
    have hemp_eq_pF : (TauCeti.Probability.empiricalFiniteMeasure ξ : Measure Ξ) =
        finiteProbMeasure xF pF := by
      rw [empiricalFiniteMeasure_eq_finiteProbMeasure hN, finiteProbMeasure_def,
        finiteProbMeasure_def, ← Finset.sum_fiberwise_of_maps_to (g := idxOf) (t := Finset.univ)
          (fun i _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have hterm : ∀ i ∈ Finset.univ.filter (fun i : Fin N ↦ idxOf i = v),
          ENNReal.ofReal ((N : ℝ)⁻¹) • Measure.dirac (ξ i) =
            ENNReal.ofReal ((N : ℝ)⁻¹) • Measure.dirac (xF v) := fun i hi ↦ by
        rw [← hidxOf_eq i, (Finset.mem_filter.mp hi).2]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ≥0∞, smul_smul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← div_eq_mul_inv]
    have hP_mem : P ∈ empiricalWassersteinBall 1 S ξ r := by
      refine ⟨hP_prob, hP_supp, ?_⟩
      rw [hemp_eq_pF]
      have hW_le := wassersteinEDist_finiteProbMeasure_rpow_le_of_isDiscreteCoupling
        (p := (1 : ℝ≥0∞)) one_ne_zero ENNReal.one_ne_top xF xF
        ⟨hπ_nn, hπ_row, hπ_col⟩
      simp only [ENNReal.toReal_one, ENNReal.rpow_one] at hW_le
      refine hW_le.trans ?_
      have hsum_eq : ∑ u : Fin V, ∑ v : Fin V, ENNReal.ofReal (π u v) * edist (xF u) (xF v) =
          ENNReal.ofReal (∑ u : Fin V, ∑ v : Fin V, dF u v * π u v) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun u _ ↦ Finset.sum_nonneg fun v _ ↦
          mul_nonneg dist_nonneg (hπ_nn u v))]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [ENNReal.ofReal_sum_of_nonneg (fun v _ ↦ mul_nonneg dist_nonneg (hπ_nn u v))]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [edist_dist, ← ENNReal.ofReal_mul (hπ_nn u v), mul_comm (π u v) (dF u v)]
      rw [hsum_eq]
      exact ENNReal.ofReal_le_ofReal hπ_cost
    have hP_eval : ∫ ζ, ℓ ζ ∂P = ∑ u : Fin V, q u * gF u := by
      dsimp only [P]
      rw [finiteProbMeasure_def, integral_finsetSum_measure]
      · refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [integral_smul_measure, integral_dirac' ℓ (xF v) hℓ_lip.continuous.stronglyMeasurable,
          ENNReal.toReal_ofReal (hq_simp.1 _), smul_eq_mul]
      · intro v _
        exact (integrable_dirac' hℓ_lip.continuous.stronglyMeasurable (by simp)).smul_measure
          (by simp)
    change ∑ u : Fin V, q u * gF u ≤ rhs
    rw [← hP_eval]
    exact hbound P hP_mem
  rw [Optimization.discreteKantorovich_strong_duality_oneDim dF pF r gF hpF_mem hdF_diag hr]
    at hprimal_le_rhs
  let hDual : ℝ → ℝ := fun lam ↦
    lam * r + ∑ v : Fin V, pF v * sSup (Set.range fun u : Fin V ↦ gF u - lam * dF u v)
  have hDual_rewrite : ∀ lam : ℝ, hDual lam =
      lam * r + (N : ℝ)⁻¹ * ∑ i : Fin N,
        sSup (Set.range fun u : Fin V ↦ ℓ (xF u) - lam * dist (xF u) (ξ i)) := fun lam ↦ by
    dsimp only [hDual]
    congr 1
    rw [← Finset.sum_fiberwise_of_maps_to (g := idxOf) (t := Finset.univ)
      (fun i _ ↦ Finset.mem_univ _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hterm : ∀ i ∈ Finset.univ.filter (fun i : Fin N ↦ idxOf i = v),
        sSup (Set.range fun u : Fin V ↦ ℓ (xF u) - lam * dist (xF u) (ξ i)) =
          sSup (Set.range fun u : Fin V ↦ gF u - lam * dF u v) := fun i hi ↦ by
      congr 1; ext y; simp only [Set.mem_range, gF, dF]
      constructor <;> rintro ⟨u, rfl⟩ <;>
        exact ⟨u, by rw [← hidxOf_eq i, (Finset.mem_filter.mp hi).2]⟩
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    dsimp only [pF]
    rw [div_eq_mul_inv]
    ring
  have hDual_cont : Continuous hDual := by
    refine (continuous_id.mul continuous_const).add (continuous_finsetSum _ fun v _ ↦
      continuous_const.mul ?_)
    obtain ⟨D, hD⟩ := (Finset.univ.image (fun u : Fin V ↦ dF u v)).bddAbove
    have hD_le : ∀ u : Fin V, dF u v ≤ D := fun u ↦
      hD (Finset.mem_image_of_mem _ (Finset.mem_univ u))
    have hD_nn : 0 ≤ D := dist_nonneg.trans (hD_le v)
    refine Metric.continuous_iff.mpr fun β₀ δ₁ hδ₁ ↦ ⟨δ₁ / (D + 1), by positivity, fun β hβ ↦ ?_⟩
    have hdiff : ∀ β₁ β₂ : ℝ,
        sSup (Set.range fun u : Fin V ↦ gF u - β₁ * dF u v) -
        sSup (Set.range fun u : Fin V ↦ gF u - β₂ * dF u v) ≤ |β₁ - β₂| * D := fun β₁ β₂ ↦ by
      refine sub_le_iff_le_add'.mpr (csSup_le (Set.range_nonempty _) ?_)
      rintro _ ⟨u, rfl⟩
      have h1 := le_csSup (Set.finite_range _).bddAbove (⟨u, rfl⟩ :
        gF u - β₂ * dF u v ∈ Set.range fun u : Fin V ↦ gF u - β₂ * dF u v)
      have h2 : (β₂ - β₁) * dF u v ≤ |β₁ - β₂| * D :=
        (mul_le_mul_of_nonneg_right (abs_sub_comm β₁ β₂ ▸ le_abs_self _) dist_nonneg).trans
          (mul_le_mul_of_nonneg_left (hD_le u) (abs_nonneg _))
      linarith
    rw [Real.dist_eq] at hβ ⊢
    have hD_lt : |β - β₀| * D < δ₁ :=
      (mul_le_mul_of_nonneg_left (by linarith : D ≤ D + 1) (abs_nonneg _)).trans_lt
        ((lt_div_iff₀ (by positivity)).mp hβ)
    have h1 := hdiff β β₀
    have h2 := hdiff β₀ β
    rw [abs_sub_comm β₀ β] at h2
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hDual_ge_L : ∀ lam : ℝ, (L : ℝ) ≤ lam → hDual (L : ℝ) ≤ hDual lam := fun lam hlam ↦ by
    rw [hDual_rewrite (L : ℝ), hDual_rewrite lam]
    have hsup_L : ∀ i : Fin N,
        sSup (Set.range fun u : Fin V ↦ ℓ (xF u) - (L : ℝ) * dist (xF u) (ξ i)) = ℓ (ξ i) :=
      fun i ↦ le_antisymm
        (csSup_le (Set.range_nonempty _) (by
          rintro _ ⟨u, rfl⟩
          have hdist := hℓ_lip.dist_le_mul (xF u) (ξ i)
          rw [Real.dist_eq] at hdist
          linarith [(le_abs_self (ℓ (xF u) - ℓ (ξ i))).trans hdist]))
        (le_csSup (Set.finite_range _).bddAbove ⟨idxOf i, by simp [hidxOf_eq i]⟩)
    have hsup_lam : ∀ i : Fin N,
        ℓ (ξ i) ≤ sSup (Set.range fun u : Fin V ↦ ℓ (xF u) - lam * dist (xF u) (ξ i)) := fun i ↦
      le_csSup (Set.finite_range _).bddAbove ⟨idxOf i, by simp [hidxOf_eq i]⟩
    have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ (hsup_L i).trans_le (hsup_lam i)
    have h2 := mul_le_mul_of_nonneg_right hlam hr
    have h3 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hN_pos.le)
    linarith
  obtain ⟨lamStar, hlamStar_mem, hlamStar_min⟩ :=
    isCompact_Icc (a := (0 : ℝ)) (b := (L : ℝ)) |>.exists_isMinOn
      (⟨0, ⟨le_rfl, L.coe_nonneg⟩⟩ : (Set.Icc (0 : ℝ) (L : ℝ)).Nonempty) hDual_cont.continuousOn
  have hDual_lamStar_le : hDual lamStar ≤ rhs := by
    have hmin_all : ∀ lam ∈ Set.Ici (0 : ℝ), hDual lamStar ≤ hDual lam := fun lam hlam ↦ by
      rcases le_or_gt lam (L : ℝ) with hle | hgt
      · exact hlamStar_min ⟨hlam, hle⟩
      · exact (hlamStar_min ⟨L.coe_nonneg, le_rfl⟩).trans (hDual_ge_L lam hgt.le)
    have hcsInf : hDual lamStar ≤
        sInf ((fun lam : ℝ ↦ lam * r + ∑ j, pF j * sSup (Set.range fun i ↦ gF i - lam * dF i j)) ''
          Set.Ici (0 : ℝ)) :=
      le_csInf (Set.nonempty_Ici.image _) (by rintro _ ⟨lam, hlam, rfl⟩; exact hmin_all lam hlam)
    exact hcsInf.trans hprimal_le_rhs
  have h_approx_S : g lamStar ≤ hDual lamStar + 2 * (L : ℝ) * δ := by
    rw [hDual_rewrite lamStar]
    have hitem : ∀ i : Fin N,
        sSup ((fun ζ ↦ ℓ ζ - lamStar * dist ζ (ξ i)) '' S) ≤
          sSup (Set.range fun u : Fin V ↦ ℓ (xF u) - lamStar * dist (xF u) (ξ i)) +
            2 * (L : ℝ) * δ := fun i ↦ by
      refine csSup_le (hS_ne.image _) ?_
      rintro _ ⟨ζ, hζ, rfl⟩
      have hcov : ζ ∈ ⋃ y ∈ T0, Metric.ball y δ := hT0_cov hζ
      simp only [Set.mem_iUnion, Metric.mem_ball] at hcov
      obtain ⟨y, hyT0, hy_dist⟩ := hcov
      let u0 : Fin V := eF.symm ⟨y, Finset.mem_union_left _ (hT0_fin.mem_toFinset.mpr hyT0)⟩
      have hx_u0 : xF u0 = y := by simp [xF, u0]
      have h1 : ℓ (xF u0) - lamStar * dist (xF u0) (ξ i) ≤
          sSup (Set.range fun u : Fin V ↦ ℓ (xF u) - lamStar * dist (xF u) (ξ i)) :=
        le_csSup (Set.finite_range _).bddAbove ⟨u0, rfl⟩
      have hℓ_diff : ℓ ζ - ℓ y ≤ (L : ℝ) * δ := by
        have hd := hℓ_lip.dist_le_mul ζ y
        rw [Real.dist_eq] at hd
        exact (le_abs_self _).trans (hd.trans (mul_le_mul_of_nonneg_left hy_dist.le L.coe_nonneg))
      have htri : dist y (ξ i) ≤ dist y ζ + dist ζ (ξ i) := dist_triangle y ζ (ξ i)
      have hdist_diff : lamStar * dist y (ξ i) ≤ lamStar * dist ζ (ξ i) + lamStar * δ := by
        rw [dist_comm y ζ] at htri
        have htri1 := mul_le_mul_of_nonneg_left htri hlamStar_mem.1
        have htri2 := mul_le_mul_of_nonneg_left hy_dist.le hlamStar_mem.1
        linarith
      have hlam_le_L : lamStar * δ ≤ (L : ℝ) * δ :=
        mul_le_mul_of_nonneg_right hlamStar_mem.2 hδ.le
      rw [hx_u0] at h1
      linarith
    have hsum_approx : (N : ℝ)⁻¹ * ∑ i : Fin N,
        sSup ((fun ζ ↦ ℓ ζ - lamStar * dist ζ (ξ i)) '' S) ≤
        (N : ℝ)⁻¹ * ∑ i : Fin N,
          sSup (Set.range fun u : Fin V ↦ ℓ (xF u) - lamStar * dist (xF u) (ξ i)) +
          2 * (L : ℝ) * δ := by
      have hsum1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hitem i
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum1
      have hmul := mul_le_mul_of_nonneg_left hsum1 (inv_nonneg.mpr hN_pos.le)
      rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul] at hmul
      exact hmul
    dsimp only [g]
    linarith
  exact (hβStar_min hlamStar_mem).trans (h_approx_S.trans (by linarith))

/-- **Sion–Farkas dualization of samplewise polyhedral Moreau envelopes**: over a nonempty compact
polyhedron `S = {ζ : PiLp p (Fin k → ℝ) | C *ᵥ WithLp.ofLp ζ ≤ d}`, if
`max (a ⬝ᵥ WithLp.ofLp ζ + b + t) 0 - β * dist ζ ξ0 ≤ s` for all `ζ ∈ S` (`0 ≤ β`), then there
exists `η : Fin q → ℝ` with `0 ≤ η`, `‖WithLp.toLp qNorm (a - Cᵀ *ᵥ η)‖ ≤ β`, and
`b + t + (a - Cᵀ *ᵥ η) ⬝ᵥ WithLp.ofLp ξ0 + d ⬝ᵥ η ≤ s`. -/
theorem sion_farkas_polyhedron_dual {k q : ℕ} (p qNorm : ℝ≥0∞) [Fact (1 ≤ p)]
    [p.HolderConjugate qNorm] (C : Matrix (Fin q) (Fin k) ℝ) (d : Fin q → ℝ)
    (hS_ne : {ζ : PiLp p (fun _ : Fin k ↦ ℝ) | C *ᵥ WithLp.ofLp ζ ≤ d}.Nonempty)
    (hS_comp : IsCompact {ζ : PiLp p (fun _ : Fin k ↦ ℝ) | C *ᵥ WithLp.ofLp ζ ≤ d})
    (a : Fin k → ℝ) (b t s β : ℝ) (hβ : 0 ≤ β) (ξ0 : PiLp p (fun _ : Fin k ↦ ℝ))
    (hle : ∀ ζ ∈ {ζ : PiLp p (fun _ : Fin k ↦ ℝ) | C *ᵥ WithLp.ofLp ζ ≤ d},
      max (a ⬝ᵥ WithLp.ofLp ζ + b + t) 0 - β * dist ζ ξ0 ≤ s) :
    ∃ η : Fin q → ℝ, 0 ≤ η ∧ ‖WithLp.toLp qNorm (a - Cᵀ *ᵥ η)‖ ≤ β ∧
      b + t + (a - Cᵀ *ᵥ η) ⬝ᵥ WithLp.ofLp ξ0 + d ⬝ᵥ η ≤ s := by
  let _ : Fact (1 ≤ qNorm) := ⟨ENNReal.HolderConjugate.one_le qNorm p⟩
  let S : Set (PiLp p (fun _ : Fin k ↦ ℝ)) := {ζ | C *ᵥ WithLp.ofLp ζ ≤ d}
  let Z : Set (PiLp qNorm (fun _ : Fin k ↦ ℝ)) := Metric.closedBall 0 β
  have hZ_ne : Z.Nonempty := ⟨0, Metric.mem_closedBall_self hβ⟩
  have hZ_conv : Convex ℝ Z := convex_closedBall 0 β
  have hZ_comp : IsCompact Z := isCompact_closedBall 0 β
  have hS_conv : Convex ℝ S := fun ζ₁ hζ₁ ζ₂ hζ₂ α₁ α₂ hα₁ hα₂ hα₁₂ j ↦ by
    have hmul : (C *ᵥ WithLp.ofLp (α₁ • ζ₁ + α₂ • ζ₂)) j =
        α₁ * (C *ᵥ WithLp.ofLp ζ₁) j + α₂ * (C *ᵥ WithLp.ofLp ζ₂) j := by
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hmul]
    calc α₁ * (C *ᵥ WithLp.ofLp ζ₁) j + α₂ * (C *ᵥ WithLp.ofLp ζ₂) j
        ≤ α₁ * d j + α₂ * d j := add_le_add
          (mul_le_mul_of_nonneg_left (hζ₁ j) hα₁) (mul_le_mul_of_nonneg_left (hζ₂ j) hα₂)
      _ = d j := by rw [← add_mul, hα₁₂, one_mul]
  let φ : PiLp qNorm (fun _ : Fin k ↦ ℝ) → PiLp p (fun _ : Fin k ↦ ℝ) → ℝ := fun z ζ ↦
    a ⬝ᵥ WithLp.ofLp ζ + b + t - (WithLp.ofLp z) ⬝ᵥ (WithLp.ofLp ζ - WithLp.ofLp ξ0)
  have hfy : ∀ ζ ∈ S, LowerSemicontinuousOn (fun z ↦ φ z ζ) Z := fun ζ _ ↦
    (continuous_const.sub (continuous_finsetSum _ fun j _ ↦
      (PiLp.continuous_apply qNorm _ j).mul
        continuous_const)).lowerSemicontinuous.lowerSemicontinuousOn _
  have hfy' : ∀ ζ ∈ S, QuasiconvexOn ℝ Z (fun z ↦ φ z ζ) := fun ζ _ ↦ by
    refine ConvexOn.quasiconvexOn ⟨hZ_conv, fun z₁ _ z₂ _ α₁ α₂ _ _ hα₁₂ ↦ le_of_eq ?_⟩
    dsimp only [φ]
    rw [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_smul, add_dotProduct, smul_dotProduct,
      smul_dotProduct, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    calc a ⬝ᵥ WithLp.ofLp ζ + b + t -
          (α₁ * (WithLp.ofLp z₁ ⬝ᵥ (WithLp.ofLp ζ - WithLp.ofLp ξ0)) +
            α₂ * (WithLp.ofLp z₂ ⬝ᵥ (WithLp.ofLp ζ - WithLp.ofLp ξ0)))
        = (α₁ + α₂) * (a ⬝ᵥ WithLp.ofLp ζ + b + t) -
          (α₁ * (WithLp.ofLp z₁ ⬝ᵥ (WithLp.ofLp ζ - WithLp.ofLp ξ0)) +
            α₂ * (WithLp.ofLp z₂ ⬝ᵥ (WithLp.ofLp ζ - WithLp.ofLp ξ0))) := by rw [hα₁₂, one_mul]
      _ = α₁ * (a ⬝ᵥ WithLp.ofLp ζ + b + t - WithLp.ofLp z₁ ⬝ᵥ (WithLp.ofLp ζ - WithLp.ofLp ξ0)) +
          α₂ * (a ⬝ᵥ WithLp.ofLp ζ + b + t - WithLp.ofLp z₂ ⬝ᵥ (WithLp.ofLp ζ - WithLp.ofLp ξ0)) :=
            by ring
  have hfx : ∀ z ∈ Z, UpperSemicontinuousOn (fun ζ ↦ φ z ζ) S := fun z _ ↦
    (((continuous_finsetSum _ fun j _ ↦ continuous_const.mul
      (PiLp.continuous_apply p _ j)).add continuous_const).add continuous_const).sub
        (continuous_finsetSum _ fun j _ ↦ continuous_const.mul
          ((PiLp.continuous_apply p _ j).sub continuous_const))
      |>.upperSemicontinuous.upperSemicontinuousOn _
  have hfx' : ∀ z ∈ Z, QuasiconcaveOn ℝ S (fun ζ ↦ φ z ζ) := fun z _ ↦ by
    refine ConcaveOn.quasiconcaveOn
      ⟨hS_conv, fun ζ₁ _ ζ₂ _ α₁ α₂ _ _ hα₁₂ ↦ (?_ : φ z _ = _).symm.le⟩
    simp only [φ, WithLp.ofLp_add, WithLp.ofLp_smul, dotProduct_add, dotProduct_smul, smul_eq_mul]
    have hsub : α₁ • WithLp.ofLp ζ₁ + α₂ • WithLp.ofLp ζ₂ - WithLp.ofLp ξ0 =
        α₁ • (WithLp.ofLp ζ₁ - WithLp.ofLp ξ0) + α₂ • (WithLp.ofLp ζ₂ - WithLp.ofLp ξ0) := by
      ext j; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc α₁ * ζ₁ j + α₂ * ζ₂ j - ξ0 j
          = α₁ * ζ₁ j + α₂ * ζ₂ j - (α₁ + α₂) * ξ0 j := by rw [hα₁₂, one_mul]
        _ = α₁ * (ζ₁ j - ξ0 j) + α₂ * (ζ₂ j - ξ0 j) := by ring
    rw [hsub, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    calc α₁ * (a ⬝ᵥ WithLp.ofLp ζ₁) + α₂ * (a ⬝ᵥ WithLp.ofLp ζ₂) + b + t -
          (α₁ * (WithLp.ofLp z ⬝ᵥ (WithLp.ofLp ζ₁ - WithLp.ofLp ξ0)) +
            α₂ * (WithLp.ofLp z ⬝ᵥ (WithLp.ofLp ζ₂ - WithLp.ofLp ξ0)))
        = α₁ * (a ⬝ᵥ WithLp.ofLp ζ₁) + α₂ * (a ⬝ᵥ WithLp.ofLp ζ₂) + (α₁ + α₂) * (b + t) -
          (α₁ * (WithLp.ofLp z ⬝ᵥ (WithLp.ofLp ζ₁ - WithLp.ofLp ξ0)) +
            α₂ * (WithLp.ofLp z ⬝ᵥ (WithLp.ofLp ζ₂ - WithLp.ofLp ξ0))) := by
            rw [hα₁₂, one_mul]; ring
      _ = α₁ * (a ⬝ᵥ WithLp.ofLp ζ₁ + b + t - WithLp.ofLp z ⬝ᵥ (WithLp.ofLp ζ₁ - WithLp.ofLp ξ0)) +
          α₂ * (a ⬝ᵥ WithLp.ofLp ζ₂ + b + t - WithLp.ofLp z ⬝ᵥ (WithLp.ofLp ζ₂ - WithLp.ofLp ξ0)) :=
            by ring
  obtain ⟨zStar, hzStarZ, ζStar, hζStarS, hsaddle⟩ :=
    Sion.exists_isSaddlePointOn' hZ_ne hZ_comp hfy hfy' hS_conv hS_comp hfx hfx' hZ_conv hS_ne
  have hval_le_s : φ zStar ζStar ≤ s := by
    obtain ⟨⟨zmax, hzmaxZ, hzmax_eq⟩, _⟩ :=
      isGreatest_dotProduct_closedBall_piLp p qNorm hβ (WithLp.ofLp ζStar - WithLp.ofLp ξ0)
    have hnorm_dist : ‖WithLp.toLp p (WithLp.ofLp ζStar - WithLp.ofLp ξ0)‖ = dist ζStar ξ0 := by
      simp [dist_eq_norm]
    have hle_ζ := hle ζStar hζStarS
    have h1 : a ⬝ᵥ WithLp.ofLp ζStar + b + t ≤ max (a ⬝ᵥ WithLp.ofLp ζStar + b + t) 0 :=
      le_max_left _ _
    have hzmax_eq' : (WithLp.ofLp zmax) ⬝ᵥ (WithLp.ofLp ζStar - WithLp.ofLp ξ0) =
        β * ‖WithLp.toLp p (WithLp.ofLp ζStar - WithLp.ofLp ξ0)‖ := hzmax_eq
    have hzmax_le : φ zmax ζStar ≤ s := by dsimp only [φ]; rw [hzmax_eq', hnorm_dist]; linarith
    exact (hsaddle zmax hzmaxZ ζStar hζStarS).trans hzmax_le
  have h_poly_ne : (Matrix.matrixPolyhedron C d).Nonempty :=
    let ⟨ζ₀, hζ₀⟩ := hS_ne; ⟨WithLp.ofLp ζ₀, hζ₀⟩
  have h_poly_le : ∀ w ∈ Matrix.matrixPolyhedron C d,
      (a - WithLp.ofLp zStar) ⬝ᵥ w ≤ s - b - t - (WithLp.ofLp zStar) ⬝ᵥ (WithLp.ofLp ξ0) := by
    intro w hw
    have hφ := (hsaddle zStar hzStarZ (WithLp.toLp p w) hw).trans hval_le_s
    dsimp only [φ] at hφ; simp only [dotProduct_sub, sub_dotProduct] at hφ ⊢; linarith
  rw [Matrix.forall_mem_matrixPolyhedron_dotProduct_le_iff h_poly_ne] at h_poly_le
  obtain ⟨η, hη0, hCη, hηd⟩ := h_poly_le
  have hz_eq : a - C.transpose *ᵥ η = WithLp.ofLp zStar := by rw [hCη]; ext j; simp
  refine ⟨η, hη0, ?_, ?_⟩
  · rw [hz_eq]; rw [Metric.mem_closedBall, dist_zero_right] at hzStarZ; simpa using hzStarZ
  · rw [hz_eq, dotProduct_comm d η]; linarith

/-- **Compact-polyhedron 1-Wasserstein worst-case CVaR duality**: for `Ξ = PiLp p (Fin k → ℝ)`
with `[Fact (1 ≤ p)]`, `[p.HolderConjugate qNorm]`, compact polyhedral support
`S = {ζ | C *ᵥ WithLp.ofLp ζ ≤ d}` (`IsCompact S`), `0 < N`, `∀ i, ξ i ∈ S`, `0 ≤ r`, and
`ε ∈ Set.Ioo (0 : ℝ) 1`, distributionally robust CVaR feasibility of `ζ ↦ a ⬝ᵥ WithLp.ofLp ζ + b`
over `empiricalWassersteinBall 1 S ξ r` is equivalent to existence of dual multipliers
`(t, s, β, η)` satisfying the finite-dimensional linear/norm system. -/
theorem isDRCVaRFeasible_polyhedron_iff_exists_dual {k q N : ℕ} (p qNorm : ℝ≥0∞)
    [Fact (1 ≤ p)] [p.HolderConjugate qNorm] (C : Matrix (Fin q) (Fin k) ℝ) (d : Fin q → ℝ)
    (hS_comp : IsCompact {ζ : PiLp p (fun _ : Fin k ↦ ℝ) | C *ᵥ WithLp.ofLp ζ ≤ d})
    (hN : 0 < N) (ξ : Fin N → PiLp p (fun _ : Fin k ↦ ℝ))
    (hξ : ∀ i, ξ i ∈ {ζ : PiLp p (fun _ : Fin k ↦ ℝ) | C *ᵥ WithLp.ofLp ζ ≤ d})
    (a : Fin k → ℝ) (b : ℝ) {r : ℝ} (hr : 0 ≤ r) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    IsDRCVaRFeasible
        (empiricalWassersteinBall 1
          {ζ : PiLp p (fun _ : Fin k ↦ ℝ) | C *ᵥ WithLp.ofLp ζ ≤ d} ξ r)
        (fun ζ : PiLp p (fun _ : Fin k ↦ ℝ) ↦ a ⬝ᵥ WithLp.ofLp ζ + b) ε ↔
      ∃ (t : ℝ) (s : Fin N → ℝ) (β : ℝ) (η : Fin N → Fin q → ℝ),
        0 ≤ β ∧ (∀ i, 0 ≤ s i) ∧ (∀ i, 0 ≤ η i) ∧
        (∀ i, ‖WithLp.toLp qNorm (a - C.transpose *ᵥ η i)‖ ≤ β) ∧
        (∀ i, b + t + (a - C.transpose *ᵥ η i) ⬝ᵥ WithLp.ofLp (ξ i) + d ⬝ᵥ η i ≤ s i) ∧
        β * r + (N : ℝ)⁻¹ * (∑ i : Fin N, s i) - t * ε ≤ 0 := by
  let _ : Fact (1 ≤ qNorm) := ⟨ENNReal.HolderConjugate.one_le qNorm p⟩
  let ΞSpace := PiLp p (fun _ : Fin k ↦ ℝ)
  let S : Set ΞSpace := {ζ | C *ᵥ WithLp.ofLp ζ ≤ d}
  have hS_ne : S.Nonempty := ⟨ξ ⟨0, hN⟩, hξ ⟨0, hN⟩⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let Q : ΞSpace → ℝ := fun ζ ↦ a ⬝ᵥ WithLp.ofLp ζ + b
  have hQ_lip := lipschitzWith_affine_dotProduct p qNorm a b
  constructor
  · intro hfeas
    obtain ⟨tStar, htStar⟩ :=
      exists_shared_cvar_threshold_polyhedron p qNorm hN ξ hS_comp hξ a b r ε hε hfeas
    let ℓ : ΞSpace → ℝ := fun ζ ↦ max (Q ζ + tStar) 0
    have hℓ_lip : LipschitzWith ‖WithLp.toLp qNorm a‖₊ ℓ :=
      lipschitzWith_max_affine_dotProduct p qNorm a b tStar
    obtain ⟨βStar, hβStar_mem, hβStar_le⟩ :=
      exists_kantorovich_beta_compact hN hS_comp ξ hξ hr hℓ_lip htStar
    let s : Fin N → ℝ := fun i ↦ sSup ((fun ζ ↦ ℓ ζ - βStar * dist ζ (ξ i)) '' S)
    have hbdd_s : ∀ i : Fin N, BddAbove ((fun ζ ↦ ℓ ζ - βStar * dist ζ (ξ i)) '' S) := fun i ↦
      (hS_comp.image (hℓ_lip.continuous.sub
        (continuous_const.mul (continuous_id.dist continuous_const)))).bddAbove
    have hs_nonneg : ∀ i : Fin N, 0 ≤ s i := fun i ↦
      (le_max_right _ _).trans ((by simp : ℓ (ξ i) = ℓ (ξ i) - βStar * dist (ξ i) (ξ i)).trans_le
        (le_csSup (hbdd_s i) ⟨ξ i, hξ i, rfl⟩))
    have hdual_i : ∀ i : Fin N,
        ∃ ηi : Fin q → ℝ, 0 ≤ ηi ∧ ‖WithLp.toLp qNorm (a - C.transpose *ᵥ ηi)‖ ≤ βStar ∧
          b + tStar + (a - C.transpose *ᵥ ηi) ⬝ᵥ WithLp.ofLp (ξ i) + d ⬝ᵥ ηi ≤ s i := fun i ↦
      sion_farkas_polyhedron_dual p qNorm C d hS_ne hS_comp a b tStar (s i) βStar
        hβStar_mem.1 (ξ i) fun ζ hζ ↦ le_csSup (hbdd_s i) ⟨ζ, hζ, rfl⟩
    choose η hη0 hη_norm hη_ineq using hdual_i
    exact ⟨tStar, s, βStar, η, hβStar_mem.1, hs_nonneg, hη0, hη_norm, hη_ineq, by linarith⟩
  · rintro ⟨t, s, β, η, hβ0, hs0, hη0, hdual_norm, hdual_ineq, hbudget⟩ P hP
    have hP_prob : IsProbabilityMeasure P := hP.1
    have hQ_int : Integrable Q P :=
      integrable_of_lipschitzWith_of_mem_empiricalWassersteinBall hN hP hQ_lip
    refine ⟨hQ_int, t, ?_⟩
    let ℓ : ΞSpace → ℝ := fun ζ ↦ max (Q ζ + t) 0
    have hℓ_lip : LipschitzWith ‖WithLp.toLp qNorm a‖₊ ℓ :=
      lipschitzWith_max_affine_dotProduct p qNorm a b t
    let Φ : ΞSpace → ℝ := fun ζ' ↦ sSup ((fun ζ ↦ ℓ ζ - β * dist ζ ζ') '' S)
    obtain ⟨hΦ_lip, hℓ_le_Φ, hΦ_le_of⟩ :=
      lipschitzWith_moreau_poly hS_ne hS_comp hℓ_lip.continuous.continuousOn hβ0
    have hΦ_le_s : ∀ i : Fin N, Φ (ξ i) ≤ s i := fun i ↦ by
      refine hΦ_le_of (ξ i) (s i) fun ζ hζ ↦ ?_
      have hCζ : C *ᵥ WithLp.ofLp ζ ≤ d := hζ
      have hηd : (C.transpose *ᵥ η i) ⬝ᵥ WithLp.ofLp ζ ≤ d ⬝ᵥ η i := by
        rw [dotProduct_comm, Matrix.dotProduct_transpose_mulVec, dotProduct_comm d (η i)]
        exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hCζ j) (hη0 i j)
      have hholder : (a - C.transpose *ᵥ η i) ⬝ᵥ (WithLp.ofLp ζ - WithLp.ofLp (ξ i)) ≤
          β * dist ζ (ξ i) := by
        have h1 := abs_dotProduct_le_piLp_norm_mul p qNorm
          (WithLp.ofLp (ζ - ξ i)) (a - C.transpose *ᵥ η i)
        have h2 : (a - C.transpose *ᵥ η i) ⬝ᵥ (WithLp.ofLp ζ - WithLp.ofLp (ξ i)) ≤
            ‖WithLp.toLp p (WithLp.ofLp (ζ - ξ i))‖ *
              ‖WithLp.toLp qNorm (a - C.transpose *ᵥ η i)‖ := by
          rw [dotProduct_comm, ← WithLp.ofLp_sub]
          exact (le_abs_self _).trans h1
        have hnorm_dist : ‖WithLp.toLp p (WithLp.ofLp (ζ - ξ i))‖ = dist ζ (ξ i) := by
          simp [dist_eq_norm]
        rw [hnorm_dist] at h2
        exact h2.trans ((mul_le_mul_of_nonneg_left (hdual_norm i) dist_nonneg).trans_eq
          (mul_comm _ _))
      have hsplit : a ⬝ᵥ WithLp.ofLp ζ =
          (a - C.transpose *ᵥ η i) ⬝ᵥ (WithLp.ofLp ζ - WithLp.ofLp (ξ i)) +
          (a - C.transpose *ᵥ η i) ⬝ᵥ WithLp.ofLp (ξ i) +
          (C.transpose *ᵥ η i) ⬝ᵥ WithLp.ofLp ζ := by
        simp only [dotProduct_sub, sub_dotProduct]; ring
      have hQ_bound : Q ζ + t ≤ s i + β * dist ζ (ξ i) := by dsimp only [Q]; linarith [hdual_ineq i]
      linarith [max_le hQ_bound (add_nonneg (hs0 i) (mul_nonneg hβ0 dist_nonneg))]
    have hΦ_intP : Integrable Φ P :=
      integrable_of_lipschitzWith_of_mem_empiricalWassersteinBall hN hP hΦ_lip
    have hKR_real : ∫ ζ, Φ ζ ∂P -
        ∫ ζ, Φ ζ ∂(TauCeti.Probability.empiricalFiniteMeasure ξ : Measure ΞSpace) ≤ β * r := by
      simpa [Real.coe_toNNReal β hβ0] using
        integral_sub_empirical_le_mul_of_lipschitzWith hN hr hP hΦ_lip
    have hℓ_intP : Integrable ℓ P :=
      integrable_of_lipschitzWith_of_mem_empiricalWassersteinBall hN hP hℓ_lip
    have hae_supp : ∀ᵐ ζ ∂P, ζ ∈ S := mem_ae_iff.mpr hP.2.1
    have hint_ℓ_le_Φ : ∫ ζ, ℓ ζ ∂P ≤ ∫ ζ, Φ ζ ∂P :=
      integral_mono_ae hℓ_intP hΦ_intP (hae_supp.mono fun ζ hζ ↦ hℓ_le_Φ ζ hζ)
    have hemp_eval :
        ∫ ζ, Φ ζ ∂(TauCeti.Probability.empiricalFiniteMeasure ξ : Measure ΞSpace) =
          (N : ℝ)⁻¹ * ∑ i : Fin N, Φ (ξ i) := by
      rw [TauCeti.Probability.integral_empiricalFiniteMeasure
        hΦ_lip.continuous.stronglyMeasurable, Fintype.card_fin, smul_eq_mul]
    have hsum_le : (N : ℝ)⁻¹ * ∑ i : Fin N, Φ (ξ i) ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, s i :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hΦ_le_s i)
        (inv_nonneg.mpr hN_pos.le)
    have hP_le : ∫ ζ, ℓ ζ ∂P ≤ β * r + (N : ℝ)⁻¹ * ∑ i : Fin N, s i := by linarith
    rw [cvarShiftObj_apply]
    have hε_le : ε⁻¹ * ∫ ζ, ℓ ζ ∂P ≤ t := by rw [inv_mul_le_iff₀ hε.1]; linarith
    linarith

end CompactPolyhedronDuality

/-! ### 5. Concrete nontrivial witnesses on `Fin 2` -/

section Witnesses

/-- Positive witness for unbounded 1-Wasserstein worst-case CVaR feasibility on
`PiLp 2 (Fin 2 → ℝ)`: for `ξ = ![0, 0]`, `a = ![1, 0]`, `b = -2`, `r = 1`, `ε = 1 / 2`, the
worst-case CVaR constraint is feasible (witnessed by `t = 2`, `s = 0`). -/
theorem isDRCVaRFeasible_univ_fin2_witness :
    let ξ : Fin 2 → PiLp 2 (fun _ : Fin 2 ↦ ℝ) := ![0, 0]
    let a : Fin 2 → ℝ := ![1, 0]
    IsDRCVaRFeasible (empiricalWassersteinBall 1 Set.univ ξ 1)
      (fun ζ : PiLp 2 (fun _ : Fin 2 ↦ ℝ) ↦ a ⬝ᵥ WithLp.ofLp ζ + (-2)) (1 / 2) := by
  intro ξ a
  rw [isDRCVaRFeasible_univ_iff_exists_slack (p := 2) (q := 2) (by norm_num) ξ a (-2)
    (by norm_num) ⟨by norm_num, by norm_num⟩]
  have hnorm : ‖WithLp.toLp 2 a‖ = 1 := by
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]; simp [a]
  refine ⟨2, fun _ ↦ 0, fun _ ↦ le_rfl, fun i ↦ ?_, ?_⟩
  · fin_cases i <;> simp [ξ, a]
  · simp [hnorm]

/-- Negative witness for unbounded 1-Wasserstein worst-case CVaR feasibility on
`PiLp 2 (Fin 2 → ℝ)`: increasing the radius from `1` to `3` makes the same CVaR constraint
infeasible. -/
theorem not_isDRCVaRFeasible_univ_fin2_witness :
    let ξ : Fin 2 → PiLp 2 (fun _ : Fin 2 ↦ ℝ) := ![0, 0]
    let a : Fin 2 → ℝ := ![1, 0]
    ¬ IsDRCVaRFeasible (empiricalWassersteinBall 1 Set.univ ξ 3)
      (fun ζ : PiLp 2 (fun _ : Fin 2 ↦ ℝ) ↦ a ⬝ᵥ WithLp.ofLp ζ + (-2)) (1 / 2) := by
  intro ξ a hfeas
  rw [isDRCVaRFeasible_univ_iff_exists_slack (p := 2) (q := 2) (by norm_num) ξ a (-2)
    (by norm_num) ⟨by norm_num, by norm_num⟩] at hfeas
  obtain ⟨t, s, hs0, hgs, hle⟩ := hfeas
  have hnorm : ‖WithLp.toLp 2 a‖ = 1 := by
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]; simp [a]
  have hg0 : -2 + t ≤ s 0 := by simpa [ξ, a] using hgs 0
  have hg1 : -2 + t ≤ s 1 := by simpa [ξ, a] using hgs 1
  simp only [hnorm, mul_one, Fin.sum_univ_two, Nat.cast_ofNat] at hle
  linarith [hs0 0, hs0 1]

/-- Constraint matrix for the unit box `[-1, 1]^2 ⊆ ℝ^2` in `{ζ | C *ᵥ ζ ≤ 1}`. -/
def unitBoxMatrix : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of fun j k ↦
    if j = 0 then (if k = 0 then 1 else 0)
    else if j = 1 then (if k = 0 then -1 else 0)
    else if j = 2 then (if k = 1 then 1 else 0)
    else (if k = 1 then -1 else 0)

theorem unitBoxMatrix_def :
    unitBoxMatrix = Matrix.of fun j k ↦
      if j = 0 then (if k = 0 then 1 else 0)
      else if j = 1 then (if k = 0 then -1 else 0)
      else if j = 2 then (if k = 1 then 1 else 0)
      else (if k = 1 then -1 else 0) := rfl

@[simp, grind =] theorem unitBoxMatrix_apply (j : Fin 4) (k : Fin 2) :
    unitBoxMatrix j k =
      if j = 0 then (if k = 0 then 1 else 0)
      else if j = 1 then (if k = 0 then -1 else 0)
      else if j = 2 then (if k = 1 then 1 else 0)
      else (if k = 1 then -1 else 0) := rfl

private lemma isCompact_unitBox_l1 :
    IsCompact {ζ : PiLp 1 (fun _ : Fin 2 ↦ ℝ) | unitBoxMatrix *ᵥ WithLp.ofLp ζ ≤ fun _ ↦ 1} := by
  have hsub : {ζ : PiLp 1 (fun _ : Fin 2 ↦ ℝ) | unitBoxMatrix *ᵥ WithLp.ofLp ζ ≤ fun _ ↦ 1} =
      Metric.closedBall (0 : PiLp 1 (fun _ : Fin 2 ↦ ℝ)) 2 ∩
        {ζ | unitBoxMatrix *ᵥ WithLp.ofLp ζ ≤ fun _ ↦ 1} := by
    ext ζ; refine ⟨fun h ↦ ⟨?_, h⟩, fun h ↦ h.2⟩
    have h0 : ζ 0 ≤ 1 := by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h 0
    have h1 : -ζ 0 ≤ 1 := by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h 1
    have h2 : ζ 1 ≤ 1 := by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h 2
    have h3 : -ζ 1 ≤ 1 := by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h 3
    rw [Metric.mem_closedBall, dist_zero_right, PiLp.norm_eq_of_L1, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs]
    linarith [abs_le.mpr ⟨by linarith, h0⟩, abs_le.mpr ⟨by linarith, h2⟩]
  have hclosed : IsClosed {ζ : PiLp 1 (fun _ : Fin 2 ↦ ℝ) |
      unitBoxMatrix *ᵥ WithLp.ofLp ζ ≤ fun _ ↦ 1} := by
    have heq : {ζ : PiLp 1 (fun _ : Fin 2 ↦ ℝ) |
        unitBoxMatrix *ᵥ WithLp.ofLp ζ ≤ fun _ ↦ 1} =
        ⋂ j : Fin 4, {ζ : PiLp 1 (fun _ : Fin 2 ↦ ℝ) |
          (unitBoxMatrix *ᵥ WithLp.ofLp ζ) j ≤ 1} := by ext ζ; simp [Pi.le_def]
    rw [heq]; refine isClosed_iInter fun j ↦ isClosed_le ?_ continuous_const
    change Continuous fun ζ : PiLp 1 (fun _ : Fin 2 ↦ ℝ) ↦ ∑ k : Fin 2, unitBoxMatrix j k * ζ k
    exact continuous_finsetSum _ fun k _ ↦ continuous_const.mul (PiLp.continuous_apply 1 _ k)
  rw [hsub]; exact (isCompact_closedBall (0 : PiLp 1 (fun _ : Fin 2 ↦ ℝ)) 2).inter_right hclosed

/-- Positive witness for compact-polyhedron 1-Wasserstein worst-case CVaR feasibility on the
unit box `[-1, 1]^2 ⊆ PiLp 1 (Fin 2 → ℝ)`: even at large radius `r = 5`, truncating at the box
boundary keeps `ζ 0 - 1 ≤ 0` everywhere on the box, so `IsDRCVaRFeasible` holds. -/
theorem isDRCVaRFeasible_box_fin2_witness :
    let S : Set (PiLp 1 (fun _ : Fin 2 ↦ ℝ)) :=
      {ζ | unitBoxMatrix *ᵥ WithLp.ofLp ζ ≤ fun _ ↦ 1}
    let ξ : Fin 2 → PiLp 1 (fun _ : Fin 2 ↦ ℝ) := ![0, 0]
    let a : Fin 2 → ℝ := ![1, 0]
    IsDRCVaRFeasible (empiricalWassersteinBall 1 S ξ 5)
      (fun ζ : PiLp 1 (fun _ : Fin 2 ↦ ℝ) ↦ a ⬝ᵥ WithLp.ofLp ζ + (-1)) (1 / 2) := by
  intro S ξ a
  have hξ : ∀ i, ξ i ∈ S := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [ξ, Matrix.mulVec, dotProduct]
  rw [isDRCVaRFeasible_polyhedron_iff_exists_dual (p := 1) (qNorm := ⊤) unitBoxMatrix
    (fun _ ↦ 1) isCompact_unitBox_l1 (by norm_num) ξ hξ a (-1) (by norm_num)
    ⟨by norm_num, by norm_num⟩]
  have hzero : a - unitBoxMatrix.transpose *ᵥ (fun j : Fin 4 ↦ if j = 0 then 1 else 0) = 0 := by
    ext k; fin_cases k <;> simp [a, Matrix.mulVec, dotProduct]
  refine ⟨0, fun _ ↦ 0, 0, fun _ j ↦ if j = 0 then 1 else 0, le_rfl, fun _ ↦ le_rfl,
    fun _ j ↦ by fin_cases j <;> norm_num, fun _ ↦ by simp [hzero], fun i ↦ ?_, by norm_num⟩
  rw [hzero]; fin_cases i <;> simp [ξ, dotProduct]

/-- Negative witness for compact-polyhedron 1-Wasserstein worst-case CVaR feasibility on the
unit box `[-1, 1]^2 ⊆ PiLp 1 (Fin 2 → ℝ)`: for `a = ![1, 0]`, `b = 0`, `r = 1`, `ε = 1 / 2`,
the constraint `ζ 0 ≤ 0` fails on the radius-1 ambiguity ball around `![0, 0]`. -/
theorem not_isDRCVaRFeasible_box_fin2_witness :
    let S : Set (PiLp 1 (fun _ : Fin 2 ↦ ℝ)) :=
      {ζ | unitBoxMatrix *ᵥ WithLp.ofLp ζ ≤ fun _ ↦ 1}
    let ξ : Fin 2 → PiLp 1 (fun _ : Fin 2 ↦ ℝ) := ![0, 0]
    let a : Fin 2 → ℝ := ![1, 0]
    ¬ IsDRCVaRFeasible (empiricalWassersteinBall 1 S ξ 1)
      (fun ζ : PiLp 1 (fun _ : Fin 2 ↦ ℝ) ↦ a ⬝ᵥ WithLp.ofLp ζ + 0) (1 / 2) := by
  intro S ξ a hfeas
  let ζ₁ : PiLp 1 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 1 ![1, 0]
  have hζ₁_mem : ζ₁ ∈ S := fun j ↦ by
    fin_cases j <;> simp [ζ₁, unitBoxMatrix, Matrix.mulVec, dotProduct]
  let P : Measure (PiLp 1 (fun _ : Fin 2 ↦ ℝ)) := Measure.dirac ζ₁
  have hP_mem : P ∈ empiricalWassersteinBall 1 S ξ 1 := by
    refine ⟨inferInstance, ?_, ?_⟩
    · have hnot : ζ₁ ∉ Sᶜ := Set.notMem_compl_iff.mpr hζ₁_mem
      exact measure_mono_null (Set.subset_compl_singleton_iff.mpr hnot)
        (by rw [Measure.dirac_apply' _ (measurableSet_singleton ζ₁).compl]; simp)
    · rw [TauCeti.wassersteinEDist_dirac_left measurable_edist,
        eLpNorm_one_eq_lintegral_eNorm measurable_edist_right.aestronglyMeasurable]
      simp_rw [eNorm_eq_self]
      rw [TauCeti.Probability.lintegral_empiricalFiniteMeasure measurable_edist_right,
        Fintype.card_fin, Fin.sum_univ_two]
      have hd0 : edist ζ₁ (ξ 0) = 1 := by
        rw [edist_dist, dist_eq_norm]; simp [ζ₁, ξ, PiLp.norm_eq_of_L1, Fin.sum_univ_two]
      have hd1 : edist ζ₁ (ξ 1) = 1 := by
        rw [edist_dist, dist_eq_norm]; simp [ζ₁, ξ, PiLp.norm_eq_of_L1, Fin.sum_univ_two]
      rw [hd0, hd1]
      have hhalf : (2 : ℝ≥0∞)⁻¹ * (1 + 1) ≤ 1 := by
        rw [one_add_one_eq_two, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]
      simpa using hhalf
  obtain ⟨_, t, ht⟩ := hfeas P hP_mem
  rw [cvarShiftObj_apply, integral_dirac] at ht
  have hval : a ⬝ᵥ WithLp.ofLp ζ₁ + 0 = 1 := by simp [a, ζ₁]
  rw [hval] at ht
  rcases le_or_gt (1 + t) 0 with hle | hgt
  · rw [max_eq_right hle] at ht; linarith
  · rw [max_eq_left hgt.le] at ht; linarith

end Witnesses

end ChanceConstrained
