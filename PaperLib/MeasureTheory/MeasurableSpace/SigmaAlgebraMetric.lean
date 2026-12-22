module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Real

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Total-Variation Metric on $\sigma$-Algebras and Rogge's Inequality

This module develops the total-variation (symmetric-difference) pseudometric between
sub-$\sigma$-algebras on a measure space, its variational characterization via conditional
expectation, Rogge's $L^2$ conditional-expectation comparison inequality, single-event
$\sigma$-algebra enlargement bounds, and a concrete finite witness:

- **Best $\mathcal{G}$-measurable symmetric-difference approximation**: for a finite measure $\mu$,
  a sub-$\sigma$-algebra $\mathcal{G} \le \mathcal{F}$, and an $\mathcal{F}$-measurable set $A$,
  the superlevel event
  $$G^* := \bigl\{\omega \in \Omega :
    \tfrac{1}{2} \le \mu[\mathbf{1}_A \mid \mathcal{G}](\omega)\bigr\}$$
  is $\mathcal{G}$-measurable and minimizes $\mu_{\mathrm{real}}(A \triangle G')$ over all
  $\mathcal{G}$-measurable sets $G'$, attaining the infimum
  $\int \min(Y, 1 - Y) \, d\mu$ where $Y = \mu[\mathbf{1}_A \mid \mathcal{G}]$
  (`MeasureTheory.exists_measurableSet_symmDiff_eq_iInf`).
- **Total-variation distance between $\sigma$-algebras**: the Hausdorff-type symmetric-difference
  pseudometric
  $$d_\mu(\mathcal{G}_1, \mathcal{G}_2) := \max\Bigl(
    \sup_{A \in \mathcal{G}_1} \inf_{B \in \mathcal{G}_2} \mu_{\mathrm{real}}(A \triangle B),\;
    \sup_{B \in \mathcal{G}_2} \inf_{A \in \mathcal{G}_1} \mu_{\mathrm{real}}(A \triangle B)
  \Bigr)$$
  (`MeasureTheory.sigmaAlgebraDist`), together with its nonnegativity, reflexivity, symmetry,
  triangle inequality, $1/2$ upper bound on probability spaces, and infimum/upper-bound API
  (`MeasureTheory.sigmaAlgebraDist_def`, `MeasureTheory.sigmaAlgebraDist_nonneg`,
  `MeasureTheory.sigmaAlgebraDist_self`, `MeasureTheory.sigmaAlgebraDist_comm`,
  `MeasureTheory.sigmaAlgebraDist_triangle`, `MeasureTheory.sigmaAlgebraDist_le_half`,
  `MeasureTheory.iInf_symmDiff_le_sigmaAlgebraDist`, `MeasureTheory.sigmaAlgebraDist_le`).
- **Rogge's inequality**: for a probability measure $\mu$, sub-$\sigma$-algebras
  $\mathcal{G}_1, \mathcal{G}_2 \le \mathcal{F}$, and a $[0, 1]$-valued random variable $X$,
  $$\int \bigl(\mu[X \mid \mathcal{G}_1] - \mu[X \mid \mathcal{G}_2]\bigr)^2 \, d\mu
    \le 2 \, d_\mu(\mathcal{G}_1, \mathcal{G}_2)
      \bigl(1 - d_\mu(\mathcal{G}_1, \mathcal{G}_2)\bigr)$$
  (`MeasureTheory.integral_condExp_sub_condExp_sq_le`), and for $X \in L^\infty(\mu)$,
  $$\int \bigl(\mu[X \mid \mathcal{G}_1] - \mu[X \mid \mathcal{G}_2]\bigr)^2 \, d\mu
    \le 4 \|X\|_{L^\infty(\mu)}^2 \cdot
      2 \, d_\mu(\mathcal{G}_1, \mathcal{G}_2)
      \bigl(1 - d_\mu(\mathcal{G}_1, \mathcal{G}_2)\bigr)$$
  (`MeasureTheory.integral_condExp_sub_condExp_sq_le_of_memLp_top`).
- **Single-event $\sigma$-algebra enlargement**: exact decomposition of
  $\mathcal{G} \vee \sigma(\{A\})$ into sets $(G_1 \cap A) \cup (G_2 \cap A^c)$ with
  $G_1, G_2 \in \mathcal{G}$ (`MeasurableSpace.measurableSet_sup_generateFrom_singleton_iff`),
  together with the distance bounds
  `MeasureTheory.sigmaAlgebraDist_sup_generateFrom_singleton_le` and
  `MeasureTheory.sigmaAlgebraDist_sup_generateFrom_singleton_sub_le`.
- **Finite benchmark witness**: explicit four-point probability space with two non-nested
  $\sigma$-algebras having $d_\mu(\mathcal{G}_1, \mathcal{G}_2) = 1/4$ and verifying Rogge's bound
  (`MeasureTheory.sigmaAlgebraDist_fin4_witness`).

## Main declarations

- `MeasureTheory.exists_measurableSet_symmDiff_eq_iInf`: variational minimizer for symmetric
  difference against a sub-$\sigma$-algebra.
- `MeasureTheory.sigmaAlgebraDist`, `MeasureTheory.sigmaAlgebraDist_def`,
  `MeasureTheory.sigmaAlgebraDist_nonneg`, `MeasureTheory.sigmaAlgebraDist_self`,
  `MeasureTheory.sigmaAlgebraDist_comm`, `MeasureTheory.sigmaAlgebraDist_triangle`,
  `MeasureTheory.sigmaAlgebraDist_le_half`, `MeasureTheory.iInf_symmDiff_le_sigmaAlgebraDist`,
  `MeasureTheory.sigmaAlgebraDist_le`, `MeasureTheory.sigmaAlgebraDist_le_iff`: total-variation
  pseudometric on $\sigma$-algebras and its complete order/metric API.
- `MeasureTheory.integral_condExp_sub_condExp_sq_le`,
  `MeasureTheory.integral_condExp_sub_condExp_sq_le_of_memLp_top`: Rogge's $L^2$ conditional
  expectation inequality for $[0, 1]$-bounded and $L^\infty$ random variables.
- `MeasurableSpace.measurableSet_sup_generateFrom_singleton_iff`,
  `MeasureTheory.sigmaAlgebraDist_sup_generateFrom_singleton_le`,
  `MeasureTheory.sigmaAlgebraDist_sup_generateFrom_singleton_le_of_measurableSet`,
  `MeasureTheory.sigmaAlgebraDist_sup_generateFrom_singleton_sub_le`: single-event enlargement
  characterization and distance bounds.
- `MeasureTheory.sigmaAlgebraDist_fin4_witness`: four-point non-nested $\sigma$-algebra witness.

## References

* Christina Pawlowitsch, Stefan Schrott, Daniel Toneian, *Delta-Epsilon-Common Knowledge and
  Quantitative Agreement Theorems*, arXiv:2606.11902 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology symmDiff

namespace MeasureTheory

/-! ### 1. Best $\mathcal{G}$-Measurable Symmetric-Difference Approximation -/

section BestApprox

private theorem measureReal_symmDiff_eq_integral_condExp {Ω : Type*} {G : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] (hG : G ≤ mΩ)
    {A : Set Ω} (hA : MeasurableSet A) {G' : Set Ω} (hG' : MeasurableSet[G] G') :
    μ.real (A ∆ G') =
      ∫ ω, (G'.indicator (fun ω ↦ 1 - (μ[A.indicator (fun _ ↦ (1 : ℝ)) | G]) ω) ω +
        (G')ᶜ.indicator (μ[A.indicator (fun _ ↦ (1 : ℝ)) | G]) ω) ∂μ := by
  let f : Ω → ℝ := A.indicator (fun _ ↦ (1 : ℝ))
  let Y : Ω → ℝ := μ[f | G]
  have hG'Ω : MeasurableSet G' := hG G' hG'
  have hf_int : Integrable f μ := (integrable_const (1 : ℝ)).indicator hA
  have hY_int : Integrable Y μ := integrable_condExp
  have h1Y_int : Integrable (fun ω ↦ 1 - Y ω) μ := (integrable_const (1 : ℝ)).sub hY_int
  rw [integral_add (h1Y_int.indicator hG'Ω) (hY_int.indicator hG'Ω.compl),
    integral_indicator hG'Ω, integral_indicator hG'Ω.compl]
  have h_int1 : ∫ ω in G', (1 - Y ω) ∂μ = μ.real G' - μ.real (G' ∩ A) := by
    rw [integral_sub (integrable_const (1 : ℝ)).integrableOn hY_int.integrableOn,
      setIntegral_const, smul_eq_mul, mul_one, setIntegral_condExp hG hf_int hG']
    congr 1
    rw [← integral_indicator hG'Ω]
    have h_ind : G'.indicator f = (G' ∩ A).indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω
      by_cases hωG : ω ∈ G' <;> by_cases hωA : ω ∈ A <;> simp [f, hωG, hωA]
    rw [h_ind, integral_indicator (hG'Ω.inter hA), setIntegral_const, smul_eq_mul, mul_one]
  have h_int2 : ∫ ω in G'ᶜ, Y ω ∂μ = μ.real A - μ.real (G' ∩ A) := by
    have h_add := integral_add_compl hG'Ω hY_int
    have h_tot : ∫ ω, Y ω ∂μ = μ.real A := by
      rw [integral_condExp hG, integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one]
    have h_G' : ∫ ω in G', Y ω ∂μ = μ.real (G' ∩ A) := by
      rw [setIntegral_condExp hG hf_int hG', ← integral_indicator hG'Ω]
      have h_ind : G'.indicator f = (G' ∩ A).indicator (fun _ ↦ (1 : ℝ)) := by
        ext ω
        by_cases hωG : ω ∈ G' <;> by_cases hωA : ω ∈ A <;> simp [f, hωG, hωA]
      rw [h_ind, integral_indicator (hG'Ω.inter hA), setIntegral_const, smul_eq_mul, mul_one]
    linarith
  rw [h_int1, h_int2, measureReal_symmDiff_eq hA hG'Ω]
  have h1 := measureReal_inter_add_sdiff hG'Ω (μ := μ) (s := A)
  have h2 := measureReal_inter_add_sdiff hA (μ := μ) (s := G')
  rw [inter_comm A G'] at h1
  linarith

private theorem measureReal_symmDiff_condExp_half_eq_integral_min {Ω : Type*}
    {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (hG : G ≤ mΩ) {A : Set Ω} (hA : MeasurableSet A) :
    MeasurableSet[G] {ω | (1 / 2 : ℝ) ≤ (μ[A.indicator (fun _ ↦ (1 : ℝ)) | G]) ω} ∧
      μ.real (A ∆ {ω | (1 / 2 : ℝ) ≤ (μ[A.indicator (fun _ ↦ (1 : ℝ)) | G]) ω}) =
        ∫ ω, min ((μ[A.indicator (fun _ ↦ (1 : ℝ)) | G]) ω)
          (1 - (μ[A.indicator (fun _ ↦ (1 : ℝ)) | G]) ω) ∂μ ∧
      (∀ G', MeasurableSet[G] G' →
        μ.real (A ∆ {ω | (1 / 2 : ℝ) ≤ (μ[A.indicator (fun _ ↦ (1 : ℝ)) | G]) ω}) ≤
          μ.real (A ∆ G')) := by
  classical
  set Y : Ω → ℝ := μ[A.indicator (fun _ ↦ (1 : ℝ)) | G]
  set Gstar : Set Ω := {ω | (1 / 2 : ℝ) ≤ Y ω}
  have hGstar : MeasurableSet[G] Gstar :=
    measurableSet_le measurable_const stronglyMeasurable_condExp.measurable
  have hY_int : Integrable Y μ := integrable_condExp
  have h_ind_eq : ∀ H : Set Ω,
      (fun ω ↦ H.indicator (fun ω ↦ 1 - Y ω) ω + (H)ᶜ.indicator Y ω) =
        fun ω ↦ if ω ∈ H then 1 - Y ω else Y ω := by
    intro H
    ext ω
    by_cases hω : ω ∈ H <;> simp [hω]
  have h_pt : (fun ω ↦ if ω ∈ Gstar then 1 - Y ω else Y ω) =
      fun ω ↦ min (Y ω) (1 - Y ω) := by
    ext ω
    by_cases hω : (1 / 2 : ℝ) ≤ Y ω
    · simp only [Gstar, Set.mem_ofPred_eq, hω, ↓reduceIte]
      exact (min_eq_right (by linarith)).symm
    · simp only [Gstar, Set.mem_ofPred_eq, hω, ↓reduceIte]
      exact (min_eq_left (by linarith)).symm
  have h_eq_min : μ.real (A ∆ Gstar) = ∫ ω, min (Y ω) (1 - Y ω) ∂μ := by
    rw [measureReal_symmDiff_eq_integral_condExp hG hA hGstar, h_ind_eq Gstar, h_pt]
  refine ⟨hGstar, h_eq_min, fun G' hG' ↦ ?_⟩
  rw [h_eq_min, measureReal_symmDiff_eq_integral_condExp hG hA hG']
  have hG'Ω : MeasurableSet G' := hG G' hG'
  have h_int_min : Integrable (fun ω ↦ min (Y ω) (1 - Y ω)) μ := by
    rw [← h_pt, ← h_ind_eq Gstar]
    exact ((integrable_const (1 : ℝ)).sub hY_int).indicator (hG Gstar hGstar) |>.add
      (hY_int.indicator (hG Gstar hGstar).compl)
  have h_int_G' : Integrable (fun ω ↦ G'.indicator (fun ω ↦ 1 - Y ω) ω + (G')ᶜ.indicator Y ω) μ :=
    ((integrable_const (1 : ℝ)).sub hY_int).indicator hG'Ω |>.add (hY_int.indicator hG'Ω.compl)
  refine integral_mono h_int_min h_int_G' fun ω ↦ ?_
  by_cases hω : ω ∈ G' <;> simp [hω, Y]

/-- For a finite measure `μ`, sub-σ-algebra `G ≤ mΩ`, and measurable set `A`, the superlevel set
`Gstar := {ω | (1 / 2 : ℝ) ≤ (μ[A.indicator (fun _ ↦ (1 : ℝ)) | G]) ω}` is `G`-measurable and
minimizes `μ.real (A ∆ G')` among all `G`-measurable sets `G'`. -/
theorem exists_measurableSet_symmDiff_eq_iInf {Ω : Type*} {G : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] (hG : G ≤ mΩ)
    {A : Set Ω} (hA : MeasurableSet A) :
    ∃ Gstar : Set Ω, MeasurableSet[G] Gstar ∧
      (∀ G', MeasurableSet[G] G' → μ.real (A ∆ Gstar) ≤ μ.real (A ∆ G')) ∧
      μ.real (A ∆ Gstar) = ⨅ G' : {s : Set Ω // MeasurableSet[G] s}, μ.real (A ∆ G'.val) := by
  let Gstar : Set Ω := {ω | (1 / 2 : ℝ) ≤ (μ[A.indicator (fun _ ↦ (1 : ℝ)) | G]) ω}
  obtain ⟨hGstar, _, hmin⟩ := measureReal_symmDiff_condExp_half_eq_integral_min (μ := μ) hG hA
  refine ⟨Gstar, hGstar, hmin, ?_⟩
  have h_bdd :
      BddBelow (Set.range fun G' : {s : Set Ω // MeasurableSet[G] s} ↦ μ.real (A ∆ G'.val)) :=
    ⟨0, by rintro _ ⟨G', rfl⟩; exact ENNReal.toReal_nonneg⟩
  exact le_antisymm (le_ciInf fun G' ↦ hmin G'.val G'.property) (ciInf_le h_bdd ⟨Gstar, hGstar⟩)

end BestApprox

/-! ### 2. Total-Variation Distance Between $\sigma$-Algebras -/

section SigmaAlgebraDist

/-- Total-variation (symmetric-difference) pseudometric between two $\sigma$-algebras `G₁` and
`G₂` on `(Ω, μ)`:
`max (⨆ G₁', ⨅ G₂', μ.real (G₁'.1 ∆ G₂'.1)) (⨆ G₂', ⨅ G₁', μ.real (G₁'.1 ∆ G₂'.1))`. -/
noncomputable def sigmaAlgebraDist {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    (G₁ G₂ : MeasurableSpace Ω) : ℝ :=
  max
    (⨆ G₁' : {s : Set Ω // MeasurableSet[G₁] s},
      ⨅ G₂' : {s : Set Ω // MeasurableSet[G₂] s}, μ.real (G₁'.val ∆ G₂'.val))
    (⨆ G₂' : {s : Set Ω // MeasurableSet[G₂] s},
      ⨅ G₁' : {s : Set Ω // MeasurableSet[G₁] s}, μ.real (G₁'.val ∆ G₂'.val))

/-- Definitional unfolding of `MeasureTheory.sigmaAlgebraDist`. -/
theorem sigmaAlgebraDist_def {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    (G₁ G₂ : MeasurableSpace Ω) :
    sigmaAlgebraDist μ G₁ G₂ =
      max
        (⨆ G₁' : {s : Set Ω // MeasurableSet[G₁] s},
          ⨅ G₂' : {s : Set Ω // MeasurableSet[G₂] s}, μ.real (G₁'.val ∆ G₂'.val))
        (⨆ G₂' : {s : Set Ω // MeasurableSet[G₂] s},
          ⨅ G₁' : {s : Set Ω // MeasurableSet[G₁] s}, μ.real (G₁'.val ∆ G₂'.val)) :=
  rfl

private theorem bddBelow_symmDiff_real {Ω : Type*} {G : MeasurableSpace Ω}
    {mΩ : MeasurableSpace Ω} (μ : Measure Ω) (s : Set Ω) :
    BddBelow (Set.range fun t : {u : Set Ω // MeasurableSet[G] u} ↦ μ.real (s ∆ t.val)) :=
  ⟨0, by rintro _ ⟨t, rfl⟩; exact ENNReal.toReal_nonneg⟩

private theorem bddBelow_symmDiff_real_left {Ω : Type*} {G : MeasurableSpace Ω}
    {mΩ : MeasurableSpace Ω} (μ : Measure Ω) (t : Set Ω) :
    BddBelow (Set.range fun s : {u : Set Ω // MeasurableSet[G] u} ↦ μ.real (s.val ∆ t)) :=
  ⟨0, by rintro _ ⟨s, rfl⟩; exact ENNReal.toReal_nonneg⟩

private theorem iInf_symmDiff_real_le_univ {Ω : Type*} {G : MeasurableSpace Ω}
    {mΩ : MeasurableSpace Ω} (μ : Measure Ω) (s : Set Ω) :
    (⨅ t : {u : Set Ω // MeasurableSet[G] u}, μ.real (s ∆ t.val)) ≤ μ.real Set.univ := by
  by_cases hμ : μ Set.univ = ⊤
  · have huniv : μ Set.univ ≤ μ s + μ sᶜ := by
      calc
        μ Set.univ = μ (s ∪ sᶜ) := by rw [Set.union_compl_self]
        _ ≤ μ s + μ sᶜ := measure_union_le s sᶜ
    rw [hμ, top_le_iff, ENNReal.add_eq_top] at huniv
    rcases huniv with hs | hsc
    · have h0 : μ.real (s ∆ (∅ : Set Ω)) = 0 := by
        rw [Measure.real, ← Set.bot_eq_empty, symmDiff_bot, hs, ENNReal.toReal_top]
      calc
        (⨅ t : {u : Set Ω // MeasurableSet[G] u}, μ.real (s ∆ t.val)) ≤ μ.real (s ∆ ∅) :=
          ciInf_le (bddBelow_symmDiff_real (mΩ := mΩ) μ s) ⟨∅, @MeasurableSet.empty Ω G⟩
        _ = 0 := h0
        _ ≤ μ.real Set.univ := ENNReal.toReal_nonneg
    · have h0 : μ.real (s ∆ (Set.univ : Set Ω)) = 0 := by
        have hcompl : s ∆ (Set.univ : Set Ω) = sᶜ := by
          ext ω; rw [Set.mem_symmDiff]; simp
        rw [Measure.real, hcompl, hsc, ENNReal.toReal_top]
      calc
        (⨅ t : {u : Set Ω // MeasurableSet[G] u}, μ.real (s ∆ t.val)) ≤ μ.real (s ∆ Set.univ) :=
          ciInf_le (bddBelow_symmDiff_real (mΩ := mΩ) μ s) ⟨Set.univ, @MeasurableSet.univ Ω G⟩
        _ = 0 := h0
        _ ≤ μ.real Set.univ := ENNReal.toReal_nonneg
  · calc
      (⨅ t : {u : Set Ω // MeasurableSet[G] u}, μ.real (s ∆ t.val)) ≤ μ.real (s ∆ ∅) :=
        ciInf_le (bddBelow_symmDiff_real (mΩ := mΩ) μ s) ⟨∅, @MeasurableSet.empty Ω G⟩
      _ ≤ μ.real Set.univ := measureReal_mono (Set.subset_univ _) hμ

private theorem bddAbove_iSup_iInf_symmDiff {Ω : Type*} {G₁ G₂ : MeasurableSpace Ω}
    {mΩ : MeasurableSpace Ω} (μ : Measure Ω) :
    BddAbove (Set.range fun s : {u : Set Ω // MeasurableSet[G₁] u} ↦
      ⨅ t : {v : Set Ω // MeasurableSet[G₂] v}, μ.real (s.val ∆ t.val)) :=
  ⟨μ.real Set.univ, by rintro _ ⟨s, rfl⟩; exact iInf_symmDiff_real_le_univ (mΩ := mΩ) μ s.val⟩

private theorem bddAbove_iSup_iInf_symmDiff_comm {Ω : Type*} {G₁ G₂ : MeasurableSpace Ω}
    {mΩ : MeasurableSpace Ω} (μ : Measure Ω) :
    BddAbove (Set.range fun t : {v : Set Ω // MeasurableSet[G₂] v} ↦
      ⨅ s : {u : Set Ω // MeasurableSet[G₁] u}, μ.real (s.val ∆ t.val)) := by
  have h_eq : (fun t : {v : Set Ω // MeasurableSet[G₂] v} ↦
      ⨅ s : {u : Set Ω // MeasurableSet[G₁] u}, μ.real (s.val ∆ t.val)) =
      fun t : {v : Set Ω // MeasurableSet[G₂] v} ↦
        ⨅ s : {u : Set Ω // MeasurableSet[G₁] u}, μ.real (t.val ∆ s.val) := by
    ext t
    congr 1
    ext s
    rw [symmDiff_comm]
  rw [h_eq]
  exact bddAbove_iSup_iInf_symmDiff (mΩ := mΩ) μ

/-- Nonnegativity of `MeasureTheory.sigmaAlgebraDist`. -/
@[simp]
theorem sigmaAlgebraDist_nonneg {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    (G₁ G₂ : MeasurableSpace Ω) : 0 ≤ sigmaAlgebraDist μ G₁ G₂ := by
  rw [sigmaAlgebraDist_def, le_max_iff]
  left
  have h1 : (0 : ℝ) ≤ ⨅ t : {v : Set Ω // MeasurableSet[G₂] v}, μ.real ((∅ : Set Ω) ∆ t.val) :=
    le_ciInf fun _ ↦ ENNReal.toReal_nonneg
  exact h1.trans
    (le_ciSup (bddAbove_iSup_iInf_symmDiff (G₁ := G₁) (G₂ := G₂) (mΩ := mΩ) μ)
      ⟨∅, @MeasurableSet.empty Ω G₁⟩)

/-- Symmetry of `MeasureTheory.sigmaAlgebraDist`. -/
theorem sigmaAlgebraDist_comm {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    (G₁ G₂ : MeasurableSpace Ω) : sigmaAlgebraDist μ G₁ G₂ = sigmaAlgebraDist μ G₂ G₁ := by
  simp only [sigmaAlgebraDist_def]
  have h1 : (⨆ G₁' : {s : Set Ω // MeasurableSet[G₁] s},
      ⨅ G₂' : {s : Set Ω // MeasurableSet[G₂] s}, μ.real (G₁'.val ∆ G₂'.val)) =
      ⨆ G₁' : {s : Set Ω // MeasurableSet[G₁] s},
        ⨅ G₂' : {s : Set Ω // MeasurableSet[G₂] s}, μ.real (G₂'.val ∆ G₁'.val) := by
    congr 1; ext G₁'; congr 1; ext G₂'; rw [symmDiff_comm]
  have h2 : (⨆ G₂' : {s : Set Ω // MeasurableSet[G₂] s},
      ⨅ G₁' : {s : Set Ω // MeasurableSet[G₁] s}, μ.real (G₁'.val ∆ G₂'.val)) =
      ⨆ G₂' : {s : Set Ω // MeasurableSet[G₂] s},
        ⨅ G₁' : {s : Set Ω // MeasurableSet[G₁] s}, μ.real (G₂'.val ∆ G₁'.val) := by
    congr 1; ext G₂'; congr 1; ext G₁'; rw [symmDiff_comm]
  rw [h1, h2, max_comm]

/-- Self-distance vanishes for `MeasureTheory.sigmaAlgebraDist`. -/
@[simp]
theorem sigmaAlgebraDist_self {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    (G : MeasurableSpace Ω) : sigmaAlgebraDist μ G G = 0 := by
  have h_sup : (⨆ G₁' : {s : Set Ω // MeasurableSet[G] s},
      ⨅ G₂' : {s : Set Ω // MeasurableSet[G] s}, μ.real (G₁'.val ∆ G₂'.val)) = 0 := by
    refine le_antisymm (ciSup_le fun G₁' ↦ ?_) ?_
    · have h := ciInf_le (bddBelow_symmDiff_real (G := G) (mΩ := mΩ) μ G₁'.val) G₁'
      rwa [symmDiff_self, Set.bot_eq_empty, measureReal_empty] at h
    · exact (le_ciInf fun _ ↦ ENNReal.toReal_nonneg).trans
        (le_ciSup (bddAbove_iSup_iInf_symmDiff (G₁ := G) (G₂ := G) (mΩ := mΩ) μ)
          ⟨∅, @MeasurableSet.empty Ω G⟩)
  have h_sup' : (⨆ G₂' : {s : Set Ω // MeasurableSet[G] s},
      ⨅ G₁' : {s : Set Ω // MeasurableSet[G] s}, μ.real (G₁'.val ∆ G₂'.val)) = 0 := by
    have h_eq : (fun G₂' : {s : Set Ω // MeasurableSet[G] s} ↦
        ⨅ G₁' : {s : Set Ω // MeasurableSet[G] s}, μ.real (G₁'.val ∆ G₂'.val)) =
        fun G₂' : {s : Set Ω // MeasurableSet[G] s} ↦
          ⨅ G₁' : {s : Set Ω // MeasurableSet[G] s}, μ.real (G₂'.val ∆ G₁'.val) := by
      ext G₂'; congr 1; ext G₁'; rw [symmDiff_comm]
    rw [h_eq]
    exact h_sup
  rw [sigmaAlgebraDist_def, h_sup, h_sup', max_self]

/-- Characterization of `sigmaAlgebraDist μ G₁ G₂ ≤ c` in terms of `⨅` bounds on each side. -/
theorem sigmaAlgebraDist_le_iff {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    {G₁ G₂ : MeasurableSpace Ω} {c : ℝ} :
    sigmaAlgebraDist μ G₁ G₂ ≤ c ↔
      (∀ s, MeasurableSet[G₁] s →
        (⨅ t : {u : Set Ω // MeasurableSet[G₂] u}, μ.real (s ∆ t.val)) ≤ c) ∧
      (∀ t, MeasurableSet[G₂] t →
        (⨅ s : {u : Set Ω // MeasurableSet[G₁] u}, μ.real (s.val ∆ t)) ≤ c) := by
  rw [sigmaAlgebraDist_def, max_le_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun s hs ↦ ?_, fun t ht ↦ ?_⟩
    · exact (le_ciSup (bddAbove_iSup_iInf_symmDiff (G₁ := G₁) (G₂ := G₂) (mΩ := mΩ) μ)
        ⟨s, hs⟩).trans h1
    · exact (le_ciSup (bddAbove_iSup_iInf_symmDiff_comm (G₁ := G₁) (G₂ := G₂) (mΩ := mΩ) μ)
        ⟨t, ht⟩).trans h2
  · rintro ⟨h1, h2⟩
    exact ⟨ciSup_le fun s ↦ h1 s.val s.property, ciSup_le fun t ↦ h2 t.val t.property⟩

/-- Sufficient condition for `sigmaAlgebraDist μ G₁ G₂ ≤ c` via pointwise witnesses. -/
theorem sigmaAlgebraDist_le {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    {G₁ G₂ : MeasurableSpace Ω} {c : ℝ}
    (h₁ : ∀ s, MeasurableSet[G₁] s → ∃ t, MeasurableSet[G₂] t ∧ μ.real (s ∆ t) ≤ c)
    (h₂ : ∀ t, MeasurableSet[G₂] t → ∃ s, MeasurableSet[G₁] s ∧ μ.real (s ∆ t) ≤ c) :
    sigmaAlgebraDist μ G₁ G₂ ≤ c := by
  rw [sigmaAlgebraDist_le_iff]
  refine ⟨fun s hs ↦ ?_, fun t ht ↦ ?_⟩
  · obtain ⟨t, ht, hst⟩ := h₁ s hs
    exact (ciInf_le (bddBelow_symmDiff_real (G := G₂) (mΩ := mΩ) μ s) ⟨t, ht⟩).trans hst
  · obtain ⟨s, hs, hst⟩ := h₂ t ht
    exact (ciInf_le (bddBelow_symmDiff_real_left (G := G₁) (mΩ := mΩ) μ t) ⟨s, hs⟩).trans hst

/-- For any `G₁`-measurable set `A`, the best `G₂`-measurable symmetric-difference distance to `A`
is at most `sigmaAlgebraDist μ G₁ G₂`. -/
theorem iInf_symmDiff_le_sigmaAlgebraDist {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) {G₁ G₂ : MeasurableSpace Ω} {A : Set Ω} (hA : MeasurableSet[G₁] A) :
    (⨅ G₂' : {s : Set Ω // MeasurableSet[G₂] s}, μ.real (A ∆ G₂'.val)) ≤
      sigmaAlgebraDist μ G₁ G₂ :=
  (sigmaAlgebraDist_le_iff μ).1 le_rfl |>.1 A hA

private theorem sigmaAlgebraDist_triangle_aux {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) (hμ : μ Set.univ ≠ ⊤) (F₁ F₂ F₃ : MeasurableSpace Ω)
    {A : Set Ω} (hA : MeasurableSet[F₁] A) :
    (⨅ C : {s : Set Ω // MeasurableSet[F₃] s}, μ.real (A ∆ C.val)) ≤
      sigmaAlgebraDist μ F₁ F₂ + sigmaAlgebraDist μ F₂ F₃ := by
  have h_step1 : ∀ B : {s : Set Ω // MeasurableSet[F₂] s},
      (⨅ C : {s : Set Ω // MeasurableSet[F₃] s}, μ.real (A ∆ C.val)) ≤
        μ.real (A ∆ B.val) + sigmaAlgebraDist μ F₂ F₃ := by
    intro B
    have h_sub : (⨅ C : {s : Set Ω // MeasurableSet[F₃] s}, μ.real (A ∆ C.val)) -
        μ.real (A ∆ B.val) ≤
        ⨅ C : {s : Set Ω // MeasurableSet[F₃] s}, μ.real (B.val ∆ C.val) := by
      refine le_ciInf fun C ↦ ?_
      have h1 : (⨅ C' : {s : Set Ω // MeasurableSet[F₃] s}, μ.real (A ∆ C'.val)) ≤
          μ.real (A ∆ C.val) := ciInf_le (bddBelow_symmDiff_real (G := F₃) (mΩ := mΩ) μ A) C
      have h2 : μ.real (A ∆ C.val) ≤ μ.real (A ∆ B.val) + μ.real (B.val ∆ C.val) :=
        @measureReal_symmDiff_le Ω mΩ μ A B.val C.val
          (@measure_ne_top_of_subset Ω mΩ μ Set.univ A (Set.subset_univ A) hμ)
          (@measure_ne_top_of_subset Ω mΩ μ Set.univ B.val (Set.subset_univ B.val) hμ)
      linarith
    have h_dist := iInf_symmDiff_le_sigmaAlgebraDist μ (G₂ := F₃) B.property
    linarith
  have h_step2 : (⨅ C : {s : Set Ω // MeasurableSet[F₃] s}, μ.real (A ∆ C.val)) -
      sigmaAlgebraDist μ F₂ F₃ ≤
      ⨅ B : {s : Set Ω // MeasurableSet[F₂] s}, μ.real (A ∆ B.val) := by
    refine le_ciInf fun B ↦ ?_
    linarith [h_step1 B]
  have h_dist12 := iInf_symmDiff_le_sigmaAlgebraDist μ (G₂ := F₂) hA
  linarith

/-- Triangle inequality for `MeasureTheory.sigmaAlgebraDist`. -/
theorem sigmaAlgebraDist_triangle {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    (G₁ G₂ G₃ : MeasurableSpace Ω) :
    sigmaAlgebraDist μ G₁ G₃ ≤ sigmaAlgebraDist μ G₁ G₂ + sigmaAlgebraDist μ G₂ G₃ := by
  by_cases hμ : μ Set.univ = ⊤
  · have h_zero : ∀ F₁ F₂ : MeasurableSpace Ω, sigmaAlgebraDist μ F₁ F₂ = 0 := by
      intro F₁ F₂
      refine le_antisymm ?_ (sigmaAlgebraDist_nonneg μ F₁ F₂)
      rw [sigmaAlgebraDist_le_iff]
      constructor
      · intro s _
        have h := iInf_symmDiff_real_le_univ (G := F₂) (mΩ := mΩ) μ s
        simpa [Measure.real, hμ] using h
      · intro t _
        have h := iInf_symmDiff_real_le_univ (G := F₁) (mΩ := mΩ) μ t
        have h_comm : (⨅ s : {u : Set Ω // MeasurableSet[F₁] u}, μ.real (s.val ∆ t)) =
            ⨅ s : {u : Set Ω // MeasurableSet[F₁] u}, μ.real (t ∆ s.val) := by
          congr 1; ext s; rw [symmDiff_comm]
        rw [h_comm]
        simpa [Measure.real, hμ] using h
    rw [h_zero G₁ G₃, h_zero G₁ G₂, h_zero G₂ G₃, add_zero]
  · rw [sigmaAlgebraDist_le_iff]
    refine ⟨fun A hA ↦ sigmaAlgebraDist_triangle_aux μ hμ G₁ G₂ G₃ hA, fun C hC ↦ ?_⟩
    have h_comm : (⨅ A : {s : Set Ω // MeasurableSet[G₁] s}, μ.real (A.val ∆ C)) =
        ⨅ A : {s : Set Ω // MeasurableSet[G₁] s}, μ.real (C ∆ A.val) := by
      congr 1; ext A; rw [symmDiff_comm]
    rw [h_comm, sigmaAlgebraDist_comm μ G₁ G₂, sigmaAlgebraDist_comm μ G₂ G₃, add_comm]
    exact sigmaAlgebraDist_triangle_aux μ hμ G₃ G₂ G₁ hC

private theorem iInf_symmDiff_le_half_aux {Ω : Type*} {F₁ F₂ : MeasurableSpace Ω}
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hF₁ : F₁ ≤ mΩ) {s : Set Ω} (hs : MeasurableSet[F₁] s) :
    (⨅ t : {u : Set Ω // MeasurableSet[F₂] u}, μ.real (s ∆ t.val)) ≤ 1 / 2 := by
  have hsΩ : MeasurableSet s := hF₁ s hs
  have h_empty : (⨅ t : {u : Set Ω // MeasurableSet[F₂] u}, μ.real (s ∆ t.val)) ≤ μ.real s := by
    have h_se : s ∆ (∅ : Set Ω) = s := by ext ω; rw [Set.mem_symmDiff]; simp
    exact (ciInf_le (bddBelow_symmDiff_real (G := F₂) (mΩ := mΩ) μ s)
      ⟨∅, @MeasurableSet.empty Ω F₂⟩).trans_eq (congrArg μ.real h_se)
  have h_univ : (⨅ t : {u : Set Ω // MeasurableSet[F₂] u}, μ.real (s ∆ t.val)) ≤ μ.real sᶜ := by
    have h_su : s ∆ Set.univ = sᶜ := by ext ω; rw [Set.mem_symmDiff]; simp
    exact (ciInf_le (bddBelow_symmDiff_real (G := F₂) (mΩ := mΩ) μ s)
      ⟨Set.univ, @MeasurableSet.univ Ω F₂⟩).trans_eq (congrArg μ.real h_su)
  have h_sum : μ.real s + μ.real sᶜ = 1 := by
    rw [measureReal_add_measureReal_compl hsΩ, probReal_univ]
  linarith

/-- On a probability space, the total-variation distance between any two sub-σ-algebras
`G₁ ≤ mΩ` and `G₂ ≤ mΩ` is at most `1 / 2`. -/
theorem sigmaAlgebraDist_le_half {Ω : Type*} {G₁ G₂ : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hG₁ : G₁ ≤ mΩ) (hG₂ : G₂ ≤ mΩ) :
    sigmaAlgebraDist μ G₁ G₂ ≤ 1 / 2 := by
  rw [sigmaAlgebraDist_le_iff]
  refine ⟨fun s hs ↦ iInf_symmDiff_le_half_aux (mΩ := mΩ) hG₁ hs, fun t ht ↦ ?_⟩
  have h_comm : (⨅ s : {u : Set Ω // MeasurableSet[G₁] u}, μ.real (s.val ∆ t)) =
      ⨅ s : {u : Set Ω // MeasurableSet[G₁] u}, μ.real (t ∆ s.val) := by
    congr 1; ext s; rw [symmDiff_comm]
  rw [h_comm]
  exact iInf_symmDiff_le_half_aux (mΩ := mΩ) hG₂ ht

end SigmaAlgebraDist

/-! ### 3. Rogge's $L^2$ Conditional-Expectation Comparison Inequality -/

section RoggeInequality

private theorem min_mul_one_sub_min {x : ℝ} :
    min x (1 - x) * (1 - min x (1 - x)) = x * (1 - x) := by
  by_cases hx : x ≤ 1 - x
  · rw [min_eq_left hx]
  · rw [min_eq_right (le_of_not_ge hx)]
    ring

private theorem setIntegral_sub_condExp_le {Ω : Type*} {G₁ G₂ : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hG₁ : G₁ ≤ mΩ) (hG₂ : G₂ ≤ mΩ) {X : Ω → ℝ}
    (hXm : AEStronglyMeasurable X μ) (hX01 : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc (0 : ℝ) 1)
    {A : Set Ω} (hA₁ : MeasurableSet[G₁] A) :
    ∫ ω in A, (X ω - μ[X | G₂] ω) ∂μ ≤
      sigmaAlgebraDist μ G₁ G₂ * (1 - sigmaAlgebraDist μ G₁ G₂) := by
  have hA : MeasurableSet A := hG₁ A hA₁
  have hX_norm : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ 1 := by
    filter_upwards [hX01] with ω hω
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [hω.1], hω.2⟩
  have hX_int : Integrable X μ := Integrable.of_bound hXm 1 hX_norm
  let indA : Ω → ℝ := A.indicator (fun _ ↦ (1 : ℝ))
  have hindA_int : Integrable indA μ := (integrable_const (1 : ℝ)).indicator hA
  let Y : Ω → ℝ := μ[indA | G₂]
  have hY_int : Integrable Y μ := integrable_condExp
  have hY_sm : StronglyMeasurable[G₂] Y := stronglyMeasurable_condExp
  have hY_nonneg : 0 ≤ᵐ[μ] Y :=
    condExp_nonneg (ae_of_all μ fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
  have hY_le_one : Y ≤ᵐ[μ] 1 :=
    condExp_le_nonneg_const zero_le_one
      (ae_of_all μ fun ω ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le_one) ω)
  have hY_norm : ∀ᵐ ω ∂μ, ‖Y ω‖ ≤ 1 := by
    filter_upwards [hY_nonneg, hY_le_one] with ω h0 h1
    simp only [Pi.zero_apply, Pi.one_apply] at h0 h1
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith, h1⟩
  let f₂ : Ω → ℝ := μ[X | G₂]
  have hf₂_int : Integrable f₂ μ := integrable_condExp
  have hf₂_sm : StronglyMeasurable[G₂] f₂ := stronglyMeasurable_condExp
  have hf₂_nonneg : 0 ≤ᵐ[μ] f₂ := condExp_nonneg (hX01.mono fun ω hω ↦ hω.1)
  have hf₂_le_one : f₂ ≤ᵐ[μ] 1 := condExp_le_nonneg_const zero_le_one (hX01.mono fun ω hω ↦ hω.2)
  have hf₂_norm : ∀ᵐ ω ∂μ, ‖f₂ ω‖ ≤ 1 := by
    filter_upwards [hf₂_nonneg, hf₂_le_one] with ω h0 h1
    simp only [Pi.zero_apply, Pi.one_apply] at h0 h1
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith, h1⟩
  have h_pull1 : ∫ ω, indA ω * f₂ ω ∂μ = ∫ ω, f₂ ω * Y ω ∂μ := by
    calc
      ∫ ω, indA ω * f₂ ω ∂μ = ∫ ω, f₂ ω * indA ω ∂μ := by
        refine integral_congr_ae (ae_of_all μ fun ω ↦ mul_comm _ _)
      _ = ∫ ω, μ[f₂ * indA | G₂] ω ∂μ := (integral_condExp hG₂).symm
      _ = ∫ ω, f₂ ω * Y ω ∂μ :=
        integral_congr_ae (condExp_stronglyMeasurable_mul_of_bound hG₂ hf₂_sm hindA_int 1 hf₂_norm)
  have h_pull2 : ∫ ω, X ω * Y ω ∂μ = ∫ ω, f₂ ω * Y ω ∂μ := by
    calc
      ∫ ω, X ω * Y ω ∂μ = ∫ ω, Y ω * X ω ∂μ := by
        refine integral_congr_ae (ae_of_all μ fun ω ↦ mul_comm _ _)
      _ = ∫ ω, μ[Y * X | G₂] ω ∂μ := (integral_condExp hG₂).symm
      _ = ∫ ω, Y ω * f₂ ω ∂μ :=
        integral_congr_ae (condExp_stronglyMeasurable_mul_of_bound hG₂ hY_sm hX_int 1 hY_norm)
      _ = ∫ ω, f₂ ω * Y ω ∂μ := by
        refine integral_congr_ae (ae_of_all μ fun ω ↦ mul_comm _ _)
  have hXindA_int : Integrable (fun ω ↦ X ω * indA ω) μ := hindA_int.bdd_mul hXm hX_norm
  have hXY_int : Integrable (fun ω ↦ X ω * Y ω) μ := hY_int.bdd_mul hXm hX_norm
  have hindAf₂_int : Integrable (fun ω ↦ indA ω * f₂ ω) μ :=
    hf₂_int.bdd_mul hindA_int.1 (ae_of_all μ fun ω ↦ by
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨le_trans (by norm_num : (-1 : ℝ) ≤ 0)
        (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω),
        Set.indicator_le_self' (fun _ _ ↦ zero_le_one) ω⟩)
  have h_eq_diff : ∫ ω in A, (X ω - f₂ ω) ∂μ = ∫ ω, X ω * (indA ω - Y ω) ∂μ := by
    rw [← integral_indicator hA]
    have h_lhs : (fun ω ↦ A.indicator (fun ω ↦ X ω - f₂ ω) ω) =
        (fun ω ↦ indA ω * X ω - indA ω * f₂ ω) := by
      ext ω
      by_cases hω : ω ∈ A <;> simp [indA, hω]
    have h_rhs : (fun ω ↦ X ω * (indA ω - Y ω)) = (fun ω ↦ X ω * indA ω - X ω * Y ω) := by
      ext ω; ring
    have hindAX_int : Integrable (fun ω ↦ indA ω * X ω) μ := by
      simpa only [mul_comm] using hXindA_int
    rw [h_lhs, integral_sub hindAX_int hindAf₂_int, h_rhs, integral_sub hXindA_int hXY_int]
    have h_comm : ∫ ω, indA ω * X ω ∂μ = ∫ ω, X ω * indA ω ∂μ :=
      integral_congr_ae (ae_of_all μ fun ω ↦ mul_comm _ _)
    rw [h_comm, h_pull1, h_pull2]
  have h1Y_sm : StronglyMeasurable[G₂] (fun ω ↦ 1 - Y ω) :=
    stronglyMeasurable_const.sub hY_sm
  have h1Y_norm : ∀ᵐ ω ∂μ, ‖1 - Y ω‖ ≤ 1 := by
    filter_upwards [hY_nonneg, hY_le_one] with ω h0 h1
    simp only [Pi.zero_apply, Pi.one_apply] at h0 h1
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith, by linarith⟩
  have hindA1Y_int : Integrable (fun ω ↦ indA ω * (1 - Y ω)) μ := by
    have h1Y_int : Integrable (fun ω ↦ 1 - Y ω) μ := (integrable_const (1 : ℝ)).sub hY_int
    have h_prod : Integrable (fun ω ↦ (1 - Y ω) * indA ω) μ :=
      hindA_int.bdd_mul h1Y_int.1 h1Y_norm
    refine h_prod.congr (ae_of_all μ fun ω ↦ mul_comm _ _)
  have h_le_Y1Y : ∫ ω, X ω * (indA ω - Y ω) ∂μ ≤ ∫ ω, Y ω * (1 - Y ω) ∂μ := by
    have h_ae_le : (fun ω ↦ X ω * (indA ω - Y ω)) ≤ᵐ[μ] (fun ω ↦ indA ω * (1 - Y ω)) := by
      filter_upwards [hX01, hY_nonneg, hY_le_one] with ω hX hY0 hY1
      simp only [Pi.zero_apply, Pi.one_apply] at hY0 hY1
      by_cases hω : ω ∈ A
      · simp only [indA, Set.indicator_of_mem hω]
        nlinarith [hX.1, hX.2, hY1]
      · simp only [indA, Set.indicator_of_notMem hω, zero_sub, zero_mul]
        nlinarith [hX.1, hY0]
    have h_sub_int : Integrable (fun ω ↦ X ω * (indA ω - Y ω)) μ :=
      (hXindA_int.sub hXY_int).congr (ae_of_all μ fun ω ↦ (mul_sub (X ω) (indA ω) (Y ω)).symm)
    have h_step1 : ∫ ω, X ω * (indA ω - Y ω) ∂μ ≤ ∫ ω, indA ω * (1 - Y ω) ∂μ :=
      integral_mono_ae h_sub_int hindA1Y_int h_ae_le
    have h_step2 : ∫ ω, indA ω * (1 - Y ω) ∂μ = ∫ ω, Y ω * (1 - Y ω) ∂μ := by
      calc
        ∫ ω, indA ω * (1 - Y ω) ∂μ = ∫ ω, (1 - Y ω) * indA ω ∂μ :=
          integral_congr_ae (ae_of_all μ fun ω ↦ mul_comm _ _)
        _ = ∫ ω, μ[(fun ω ↦ 1 - Y ω) * indA | G₂] ω ∂μ := (integral_condExp hG₂).symm
        _ = ∫ ω, (1 - Y ω) * Y ω ∂μ :=
          integral_congr_ae
            (condExp_stronglyMeasurable_mul_of_bound hG₂ h1Y_sm hindA_int 1 h1Y_norm)
        _ = ∫ ω, Y ω * (1 - Y ω) ∂μ :=
          integral_congr_ae (ae_of_all μ fun ω ↦ mul_comm _ _)
    exact h_step1.trans_eq h_step2
  let Z : Ω → ℝ := fun ω ↦ min (Y ω) (1 - Y ω)
  have hZ_meas : Measurable Z :=
    (hY_sm.measurable.mono hG₂ le_rfl).min
      (measurable_const.sub (hY_sm.measurable.mono hG₂ le_rfl))
  have hZ_norm : ∀ᵐ ω ∂μ, ‖Z ω‖ ≤ 1 := by
    filter_upwards [hY_nonneg, hY_le_one] with ω h0 h1
    simp only [Pi.zero_apply, Pi.one_apply] at h0 h1
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [le_min h0 (by linarith : 0 ≤ 1 - Y ω)],
      (min_le_left _ _).trans h1⟩
  have hZ_int : Integrable Z μ := Integrable.of_bound hZ_meas.aestronglyMeasurable 1 hZ_norm
  have hZ2_int : Integrable (fun ω ↦ Z ω ^ 2) μ := by
    refine Integrable.of_bound (hZ_meas.pow_const 2).aestronglyMeasurable 1 ?_
    filter_upwards [hZ_norm] with ω hω
    rw [Real.norm_eq_abs, abs_sq, ← sq_abs]
    nlinarith [abs_nonneg (Z ω), Real.norm_eq_abs (Z ω) ▸ hω]
  let m : ℝ := ∫ ω, Z ω ∂μ
  have hm_sq : m ^ 2 ≤ ∫ ω, Z ω ^ 2 ∂μ := by
    have h_nonneg : 0 ≤ ∫ ω, (Z ω ^ 2 - 2 * m * Z ω + m ^ 2) ∂μ := by
      refine integral_nonneg fun ω ↦ ?_
      have h_sq : Z ω ^ 2 - 2 * m * Z ω + m ^ 2 = (Z ω - m) ^ 2 := by ring
      rw [h_sq]
      exact sq_nonneg _
    have h1 := integral_add (f := fun ω ↦ Z ω ^ 2 - 2 * m * Z ω) (g := fun _ ↦ m ^ 2)
      (hZ2_int.sub (hZ_int.const_mul (2 * m))) (integrable_const (m ^ 2))
    have h2 := integral_sub (f := fun ω ↦ Z ω ^ 2) (g := fun ω ↦ 2 * m * Z ω)
      hZ2_int (hZ_int.const_mul (2 * m))
    simp only [integral_const_mul, integral_const, probReal_univ, smul_eq_mul] at h1 h2
    linarith
  have hY1Y_eq_Z : ∫ ω, Y ω * (1 - Y ω) ∂μ = m - ∫ ω, Z ω ^ 2 ∂μ := by
    have h_pt : (fun ω ↦ Y ω * (1 - Y ω)) = fun ω ↦ Z ω - Z ω ^ 2 := by
      ext ω
      have h := min_mul_one_sub_min (x := Y ω)
      change Z ω * (1 - Z ω) = Y ω * (1 - Y ω) at h
      linarith
    rw [h_pt, integral_sub hZ_int hZ2_int]
  have hm_nonneg : 0 ≤ m := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hY_nonneg, hY_le_one] with ω h0 h1
    simp only [Pi.zero_apply, Pi.one_apply] at h0 h1 ⊢
    exact le_min h0 (by linarith)
  obtain ⟨_, h_eq_min, hmin⟩ := measureReal_symmDiff_condExp_half_eq_integral_min (μ := μ) hG₂ hA
  have hm_le_d : m ≤ sigmaAlgebraDist μ G₁ G₂ := by
    have hm_eq : m =
        μ.real (A ∆ {ω | (1 / 2 : ℝ) ≤ (μ[A.indicator (fun _ ↦ (1 : ℝ)) | G₂]) ω}) :=
      h_eq_min.symm
    have hm_le_iInf : m ≤ ⨅ G₂' : {s : Set Ω // MeasurableSet[G₂] s}, μ.real (A ∆ G₂'.val) := by
      rw [hm_eq]
      exact le_ciInf fun G₂' ↦ hmin G₂'.val G₂'.property
    exact hm_le_iInf.trans (iInf_symmDiff_le_sigmaAlgebraDist (G₂ := G₂) μ hA₁)
  have hd_half : sigmaAlgebraDist μ G₁ G₂ ≤ 1 / 2 := sigmaAlgebraDist_le_half hG₁ hG₂
  have hm_quad : m * (1 - m) ≤ sigmaAlgebraDist μ G₁ G₂ * (1 - sigmaAlgebraDist μ G₁ G₂) := by
    nlinarith
  linarith

private theorem integral_mul_sub_condExp_le {Ω : Type*} {G₁ G₂ : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hG₁ : G₁ ≤ mΩ) (hG₂ : G₂ ≤ mΩ) {X : Ω → ℝ}
    (hXm : AEStronglyMeasurable X μ) (hX01 : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc (0 : ℝ) 1) :
    ∫ ω, μ[X | G₁] ω * (μ[X | G₁] ω - μ[X | G₂] ω) ∂μ ≤
      sigmaAlgebraDist μ G₁ G₂ * (1 - sigmaAlgebraDist μ G₁ G₂) := by
  have hX_norm : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ 1 := by
    filter_upwards [hX01] with ω hω
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [hω.1], hω.2⟩
  have hX_int : Integrable X μ := Integrable.of_bound hXm 1 hX_norm
  let f₁ : Ω → ℝ := μ[X | G₁]
  let f₂ : Ω → ℝ := μ[X | G₂]
  have hf₁_int : Integrable f₁ μ := integrable_condExp
  have hf₂_int : Integrable f₂ μ := integrable_condExp
  have hf₁_sm : StronglyMeasurable[G₁] f₁ := stronglyMeasurable_condExp
  have hf₁_nonneg : 0 ≤ᵐ[μ] f₁ := condExp_nonneg (hX01.mono fun ω hω ↦ hω.1)
  have hf₁_le_one : f₁ ≤ᵐ[μ] 1 := condExp_le_nonneg_const zero_le_one (hX01.mono fun ω hω ↦ hω.2)
  have hf₁_norm : ∀ᵐ ω ∂μ, ‖f₁ ω‖ ≤ 1 := by
    filter_upwards [hf₁_nonneg, hf₁_le_one] with ω h0 h1
    simp only [Pi.zero_apply, Pi.one_apply] at h0 h1
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith, h1⟩
  let S : ℕ → ℝ → ℝ := fun n u ↦
    (1 / (n : ℝ)) * ∑ k ∈ Finset.Icc 1 n, if (k : ℝ) / (n : ℝ) ≤ u then (1 : ℝ) else 0
  have hS_nonneg : ∀ n u, 0 ≤ S n u := by
    intro n u
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ ?_)
    split_ifs <;> norm_num
  have hS_le_one : ∀ n u, S n u ≤ 1 := by
    intro n u
    by_cases hn : n = 0
    · subst hn; simp [S]
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
      have h_sum : (∑ k ∈ Finset.Icc 1 n, if (k : ℝ) / (n : ℝ) ≤ u then (1 : ℝ) else 0) ≤ n := by
        calc
          (∑ k ∈ Finset.Icc 1 n, if (k : ℝ) / (n : ℝ) ≤ u then (1 : ℝ) else 0) ≤
              ∑ _k ∈ Finset.Icc 1 n, (1 : ℝ) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            split_ifs <;> norm_num
          _ = (n : ℝ) := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one, Nat.add_sub_cancel]
      calc
        S n u = (1 / (n : ℝ)) *
            ∑ k ∈ Finset.Icc 1 n, if (k : ℝ) / (n : ℝ) ≤ u then (1 : ℝ) else 0 := rfl
        _ ≤ (1 / (n : ℝ)) * n := mul_le_mul_of_nonneg_left h_sum (by positivity)
        _ = 1 := one_div_mul_cancel hn_pos.ne'
  have hS_tendsto : ∀ u ∈ Set.Icc (0 : ℝ) 1, Tendsto (fun n ↦ S n u) atTop (𝓝 u) := by
    intro u hu
    have h_norm_le : ∀ᶠ n : ℕ in atTop, ‖S n u - u‖ ≤ (1 : ℝ) / n := by
      refine eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
      let m : ℕ := Nat.floor ((n : ℝ) * u)
      have hm_le_nu : (m : ℝ) ≤ (n : ℝ) * u := Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) hu.1)
      have hnu_lt_m1 : (n : ℝ) * u < (m : ℝ) + 1 := Nat.lt_floor_add_one ((n : ℝ) * u)
      have hm_le_n : m ≤ n := Nat.floor_le_of_le (by nlinarith [hu.2])
      have h_filt : (Finset.Icc 1 n).filter (fun k : ℕ ↦ (k : ℝ) / (n : ℝ) ≤ u) =
          Finset.Icc 1 m := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_Icc]
        rw [div_le_iff₀ hn_pos, mul_comm u (n : ℝ),
          ← Nat.le_floor_iff (mul_nonneg (Nat.cast_nonneg n) hu.1)]
        exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans hm_le_n⟩, h2⟩⟩
      have hS_eq : S n u = (m : ℝ) / (n : ℝ) := by
        simp only [S, Finset.sum_boole, h_filt, Nat.card_Icc, Nat.add_sub_cancel]
        ring
      rw [hS_eq, Real.norm_eq_abs, abs_le]
      constructor
      · rw [neg_le_sub_iff_le_add, ← add_div, le_div_iff₀ hn_pos]
        linarith
      · rw [sub_le_iff_le_add, div_le_iff₀ hn_pos, add_mul, one_div_mul_cancel hn_pos.ne']
        linarith
    exact tendsto_iff_norm_sub_tendsto_zero.2
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
        h_norm_le tendsto_one_div_atTop_nhds_zero_nat)
  let d := sigmaAlgebraDist μ G₁ G₂
  have h_step_le : ∀ n : ℕ, 0 < n →
      ∫ ω, S n (f₁ ω) * (X ω - f₂ ω) ∂μ ≤ d * (1 - d) := by
    intro n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
    let A : ℕ → Set Ω := fun k ↦ {ω | (k : ℝ) / (n : ℝ) ≤ f₁ ω}
    have hA₁ : ∀ k, MeasurableSet[G₁] (A k) := fun k ↦
      measurableSet_le measurable_const hf₁_sm.measurable
    have hA : ∀ k, MeasurableSet (A k) := fun k ↦ hG₁ (A k) (hA₁ k)
    have h_pt : (fun ω ↦ S n (f₁ ω) * (X ω - f₂ ω)) =
        fun ω ↦ (1 / (n : ℝ)) * ∑ k ∈ Finset.Icc 1 n, (A k).indicator (fun ω ↦ X ω - f₂ ω) ω := by
      ext ω
      dsimp only [S]
      rw [mul_assoc, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hω : (k : ℝ) / (n : ℝ) ≤ f₁ ω
      · have hmem : ω ∈ A k := hω
        rw [ite_eq_left hω, Set.indicator_of_mem hmem, one_mul]
      · have hmem : ω ∉ A k := hω
        rw [ite_eq_right hω, Set.indicator_of_notMem hmem, zero_mul]
    have h_sum_int : (∫ ω, ∑ k ∈ Finset.Icc 1 n, (A k).indicator (fun ω ↦ X ω - f₂ ω) ω ∂μ) =
        ∑ k ∈ Finset.Icc 1 n, ∫ ω, (A k).indicator (fun ω ↦ X ω - f₂ ω) ω ∂μ :=
      integral_finsetSum (Finset.Icc 1 n) (fun k _ ↦ (hX_int.sub hf₂_int).indicator (hA k))
    rw [h_pt, integral_const_mul, h_sum_int]
    have h_sum_le : (∑ k ∈ Finset.Icc 1 n,
        ∫ ω, (A k).indicator (fun ω ↦ X ω - f₂ ω) ω ∂μ) ≤ n * (d * (1 - d)) := by
      calc
        (∑ k ∈ Finset.Icc 1 n, ∫ ω, (A k).indicator (fun ω ↦ X ω - f₂ ω) ω ∂μ) ≤
            ∑ _k ∈ Finset.Icc 1 n, d * (1 - d) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [integral_indicator (hA k)]
          exact setIntegral_sub_condExp_le hG₁ hG₂ hXm hX01 (hA₁ k)
        _ = (n : ℝ) * (d * (1 - d)) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
    calc
      (1 / (n : ℝ)) * (∑ k ∈ Finset.Icc 1 n, ∫ ω, (A k).indicator (fun ω ↦ X ω - f₂ ω) ω ∂μ) ≤
          (1 / (n : ℝ)) * ((n : ℝ) * (d * (1 - d))) :=
        mul_le_mul_of_nonneg_left h_sum_le (by positivity)
      _ = d * (1 - d) := by
        rw [← mul_assoc, one_div_mul_cancel hn_pos.ne', one_mul]
  have hf₁_meas : Measurable f₁ := hf₁_sm.measurable.mono hG₁ le_rfl
  have h_lim_le : ∫ ω, f₁ ω * (X ω - f₂ ω) ∂μ ≤ d * (1 - d) := by
    have h_meas_seq : ∀ n : ℕ, AEStronglyMeasurable (fun ω ↦ S n (f₁ ω) * (X ω - f₂ ω)) μ := by
      intro n
      have hSn_meas : Measurable (fun ω ↦ S n (f₁ ω)) := by
        refine Measurable.const_mul (Finset.measurable_sum _ fun k _ ↦ ?_) _
        exact Measurable.ite (measurableSet_le measurable_const hf₁_meas)
          measurable_const measurable_const
      exact hSn_meas.aestronglyMeasurable.mul (hX_int.sub hf₂_int).aestronglyMeasurable
    have h_bound_seq : ∀ n : ℕ, ∀ᵐ ω ∂μ, ‖S n (f₁ ω) * (X ω - f₂ ω)‖ ≤ ‖X ω - f₂ ω‖ := by
      intro n
      refine ae_of_all μ fun ω ↦ ?_
      rw [norm_mul, Real.norm_eq_abs (S n (f₁ ω)),
        abs_of_nonneg (hS_nonneg n (f₁ ω))]
      exact mul_le_of_le_one_left (norm_nonneg _) (hS_le_one n (f₁ ω))
    have h_ae_lim : ∀ᵐ ω ∂μ,
        Tendsto (fun n ↦ S n (f₁ ω) * (X ω - f₂ ω)) atTop (𝓝 (f₁ ω * (X ω - f₂ ω))) := by
      filter_upwards [hf₁_nonneg, hf₁_le_one] with ω h0 h1
      simp only [Pi.zero_apply, Pi.one_apply] at h0 h1
      exact (hS_tendsto (f₁ ω) ⟨h0, h1⟩).mul_const (X ω - f₂ ω)
    have h_tendsto := tendsto_integral_of_dominated_convergence (fun ω ↦ ‖X ω - f₂ ω‖)
      h_meas_seq (hX_int.sub hf₂_int).norm h_bound_seq h_ae_lim
    exact le_of_tendsto h_tendsto (eventually_atTop.2 ⟨1, h_step_le⟩)
  have hf₁X_int : Integrable (fun ω ↦ f₁ ω * X ω) μ := hX_int.bdd_mul hf₁_int.1 hf₁_norm
  have hf₁f₂_int : Integrable (fun ω ↦ f₁ ω * f₂ ω) μ := hf₂_int.bdd_mul hf₁_int.1 hf₁_norm
  have hf₁f₁_int : Integrable (fun ω ↦ f₁ ω * f₁ ω) μ := hf₁_int.bdd_mul hf₁_int.1 hf₁_norm
  have h_pull : ∫ ω, f₁ ω * X ω ∂μ = ∫ ω, f₁ ω * f₁ ω ∂μ := by
    calc
      ∫ ω, f₁ ω * X ω ∂μ = ∫ ω, μ[f₁ * X | G₁] ω ∂μ := (integral_condExp hG₁).symm
      _ = ∫ ω, f₁ ω * f₁ ω ∂μ :=
        integral_congr_ae (condExp_stronglyMeasurable_mul_of_bound hG₁ hf₁_sm hX_int 1 hf₁_norm)
  have h_split1 : (fun ω ↦ f₁ ω * (X ω - f₂ ω)) = (fun ω ↦ f₁ ω * X ω - f₁ ω * f₂ ω) := by
    ext ω; ring
  have h_split2 : (fun ω ↦ f₁ ω * (f₁ ω - f₂ ω)) = (fun ω ↦ f₁ ω * f₁ ω - f₁ ω * f₂ ω) := by
    ext ω; ring
  rw [h_split2, integral_sub hf₁f₁_int hf₁f₂_int, ← h_pull]
  rw [h_split1, integral_sub hf₁X_int hf₁f₂_int] at h_lim_le
  exact h_lim_le

/-- **Rogge's inequality** for `[0, 1]`-valued random variables: on a probability space `(Ω, μ)`,
for any two sub-σ-algebras `G₁ ≤ mΩ` and `G₂ ≤ mΩ` and any `AEStronglyMeasurable` function `X`
taking values in `[0, 1]` almost everywhere,
`∫ ω, (μ[X | G₁] ω - μ[X | G₂] ω) ^ 2 ∂μ ≤ 2 * d * (1 - d)`
where `d = sigmaAlgebraDist μ G₁ G₂`. -/
theorem integral_condExp_sub_condExp_sq_le {Ω : Type*} {G₁ G₂ : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hG₁ : G₁ ≤ mΩ) (hG₂ : G₂ ≤ mΩ) {X : Ω → ℝ}
    (hXm : AEStronglyMeasurable X μ) (hX01 : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc (0 : ℝ) 1) :
    ∫ ω, (μ[X | G₁] ω - μ[X | G₂] ω) ^ 2 ∂μ ≤
      2 * sigmaAlgebraDist μ G₁ G₂ * (1 - sigmaAlgebraDist μ G₁ G₂) := by
  let f₁ : Ω → ℝ := μ[X | G₁]
  let f₂ : Ω → ℝ := μ[X | G₂]
  have hf₁_norm : ∀ᵐ ω ∂μ, ‖f₁ ω‖ ≤ 1 := by
    filter_upwards [condExp_nonneg (m := G₁) (hX01.mono fun ω hω ↦ hω.1),
      condExp_le_nonneg_const (m := G₁) zero_le_one (hX01.mono fun ω hω ↦ hω.2)] with ω h0 h1
    simp only [Pi.zero_apply] at h0 h1
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith, h1⟩
  have hf₂_norm : ∀ᵐ ω ∂μ, ‖f₂ ω‖ ≤ 1 := by
    filter_upwards [condExp_nonneg (m := G₂) (hX01.mono fun ω hω ↦ hω.1),
      condExp_le_nonneg_const (m := G₂) zero_le_one (hX01.mono fun ω hω ↦ hω.2)] with ω h0 h1
    simp only [Pi.zero_apply] at h0 h1
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith, h1⟩
  have hf₁_int : Integrable f₁ μ := integrable_condExp
  have hf₂_int : Integrable f₂ μ := integrable_condExp
  have h_int1 : Integrable (fun ω ↦ f₁ ω * (f₁ ω - f₂ ω)) μ :=
    (hf₁_int.sub hf₂_int).bdd_mul hf₁_int.1 hf₁_norm
  have h_int2 : Integrable (fun ω ↦ f₂ ω * (f₂ ω - f₁ ω)) μ :=
    (hf₂_int.sub hf₁_int).bdd_mul hf₂_int.1 hf₂_norm
  have h_le1 := integral_mul_sub_condExp_le hG₁ hG₂ hXm hX01
  have h_le2 := integral_mul_sub_condExp_le hG₂ hG₁ hXm hX01
  rw [sigmaAlgebraDist_comm μ G₂ G₁] at h_le2
  have h_sq_eq : (fun ω ↦ (f₁ ω - f₂ ω) ^ 2) =
      fun ω ↦ f₁ ω * (f₁ ω - f₂ ω) + f₂ ω * (f₂ ω - f₁ ω) := by
    ext ω; ring
  change ∫ ω, (f₁ ω - f₂ ω) ^ 2 ∂μ ≤
    2 * sigmaAlgebraDist μ G₁ G₂ * (1 - sigmaAlgebraDist μ G₁ G₂)
  rw [h_sq_eq, integral_add h_int1 h_int2]
  linarith

/-- **Rogge's inequality** for `MemLp X ∞ μ` random variables: on a probability space `(Ω, μ)`,
for any two sub-σ-algebras `G₁ ≤ mΩ` and `G₂ ≤ mΩ` and any `X` with `MemLp X ∞ μ`,
`∫ ω, (μ[X | G₁] ω - μ[X | G₂] ω) ^ 2 ∂μ ≤ 4 * (eLpNorm X ∞ μ).toReal ^ 2 * (2 * d * (1 - d))`
where `d = sigmaAlgebraDist μ G₁ G₂`. -/
theorem integral_condExp_sub_condExp_sq_le_of_memLp_top {Ω : Type*}
    {G₁ G₂ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hG₁ : G₁ ≤ mΩ) (hG₂ : G₂ ≤ mΩ)
    {X : Ω → ℝ} (hX : MemLp X ∞ μ) :
    ∫ ω, (μ[X | G₁] ω - μ[X | G₂] ω) ^ 2 ∂μ ≤
      4 * (eLpNorm X ∞ μ).toReal ^ 2 *
        (2 * sigmaAlgebraDist μ G₁ G₂ * (1 - sigmaAlgebraDist μ G₁ G₂)) := by
  let M : ℝ := (eLpNorm X ∞ μ).toReal
  have hM_nonneg : 0 ≤ M := ENNReal.toReal_nonneg
  have hXM_ae : ∀ᵐ ω ∂μ, |X ω| ≤ M := by
    have h_ess : ∀ᵐ ω ∂μ, ‖X ω‖ₑ ≤ eLpNorm X ∞ μ := by
      rw [eLpNorm_exponent_top hX.aestronglyMeasurable]
      exact ae_le_essSup
    filter_upwards [h_ess] with ω hω
    have h_ne_top : eLpNorm X ∞ μ ≠ ⊤ := hX.eLpNorm_lt_top.ne
    have h_ofReal : ENNReal.ofReal |X ω| ≤ ENNReal.ofReal M := by
      calc
        ENNReal.ofReal |X ω| = ‖X ω‖ₑ := (Real.eNorm_eq_ofReal_abs (X ω)).symm
        _ ≤ eLpNorm X ∞ μ := hω
        _ = ENNReal.ofReal M := (ENNReal.ofReal_toReal h_ne_top).symm
    exact (ENNReal.ofReal_le_ofReal_iff hM_nonneg).1 h_ofReal
  by_cases hM : M = 0
  · have hX0 : X =ᵐ[μ] 0 := by
      filter_upwards [hXM_ae] with ω hω
      have habs : |X ω| ≤ 0 := hM ▸ hω
      exact abs_nonpos_iff.1 habs
    have hf₁0 : μ[X | G₁] =ᵐ[μ] 0 :=
      (condExp_congr_ae hX0).trans (by rw [condExp_zero])
    have hf₂0 : μ[X | G₂] =ᵐ[μ] 0 :=
      (condExp_congr_ae hX0).trans (by rw [condExp_zero])
    have h_sq0 : (fun ω ↦ (μ[X | G₁] ω - μ[X | G₂] ω) ^ 2) =ᵐ[μ] 0 := by
      filter_upwards [hf₁0, hf₂0] with ω h1 h2
      simp [h1, h2]
    have h_int0 : ∫ ω, (μ[X | G₁] ω - μ[X | G₂] ω) ^ 2 ∂μ = 0 := by
      rw [integral_congr_ae h_sq0]
      simp
    rw [h_int0]
    change 0 ≤ 4 * M ^ 2 * (2 * sigmaAlgebraDist μ G₁ G₂ * (1 - sigmaAlgebraDist μ G₁ G₂))
    rw [hM]
    norm_num
  · have hM_pos : 0 < M := lt_of_le_of_ne hM_nonneg (Ne.symm hM)
    let c : ℝ := (2 * M)⁻¹
    have hc_pos : 0 < c := by positivity
    let Y : Ω → ℝ := fun ω ↦ c * X ω + (1 / 2 : ℝ)
    have hYm : AEStronglyMeasurable Y μ :=
      (hX.aestronglyMeasurable.const_mul c).add_const (1 / 2 : ℝ)
    have hY01 : ∀ᵐ ω ∂μ, Y ω ∈ Set.Icc (0 : ℝ) 1 := by
      filter_upwards [hXM_ae] with ω hω
      obtain ⟨h_neg, h_pos⟩ := abs_le.1 hω
      have h_eq : Y ω = (X ω + M) / (2 * M) := by
        dsimp [Y, c]
        field_simp
      rw [h_eq, Set.mem_Icc]
      exact ⟨div_nonneg (by linarith) (by positivity),
        div_le_one_of_le₀ (by linarith) (by positivity)⟩
    have h_rogge := integral_condExp_sub_condExp_sq_le hG₁ hG₂ hYm hY01
    have hX_int : Integrable X μ :=
      Integrable.of_bound hX.aestronglyMeasurable M
        (hXM_ae.mono fun ω hω ↦ by simpa [Real.norm_eq_abs] using hω)
    have h_ce1 : μ[Y | G₁] =ᵐ[μ] fun ω ↦ c * μ[X | G₁] ω + (1 / 2 : ℝ) := by
      have h1 : μ[Y | G₁] =ᵐ[μ] μ[(fun ω ↦ c * X ω) | G₁] + μ[(fun _ ↦ (1 / 2 : ℝ)) | G₁] :=
        condExp_add (hX_int.const_mul c) (integrable_const _) G₁
      have h2 : μ[(fun ω ↦ c * X ω) | G₁] =ᵐ[μ] c • μ[X | G₁] :=
        condExp_smul c X G₁
      filter_upwards [h1, h2] with ω ha hb
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ha hb ⊢
      rw [ha, hb, condExp_const hG₁]
    have h_ce2 : μ[Y | G₂] =ᵐ[μ] fun ω ↦ c * μ[X | G₂] ω + (1 / 2 : ℝ) := by
      have h1 : μ[Y | G₂] =ᵐ[μ] μ[(fun ω ↦ c * X ω) | G₂] + μ[(fun _ ↦ (1 / 2 : ℝ)) | G₂] :=
        condExp_add (hX_int.const_mul c) (integrable_const _) G₂
      have h2 : μ[(fun ω ↦ c * X ω) | G₂] =ᵐ[μ] c • μ[X | G₂] :=
        condExp_smul c X G₂
      filter_upwards [h1, h2] with ω ha hb
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ha hb ⊢
      rw [ha, hb, condExp_const hG₂]
    have h_sq_ae : (fun ω ↦ (μ[Y | G₁] ω - μ[Y | G₂] ω) ^ 2) =ᵐ[μ]
        fun ω ↦ c ^ 2 * (μ[X | G₁] ω - μ[X | G₂] ω) ^ 2 := by
      filter_upwards [h_ce1, h_ce2] with ω h1 h2
      rw [h1, h2]
      ring
    rw [integral_congr_ae h_sq_ae, integral_const_mul] at h_rogge
    have h_mul : ∫ ω, (μ[X | G₁] ω - μ[X | G₂] ω) ^ 2 ∂μ =
        (4 * M ^ 2) * (c ^ 2 * ∫ ω, (μ[X | G₁] ω - μ[X | G₂] ω) ^ 2 ∂μ) := by
      dsimp [c]
      field_simp
      norm_num
    change ∫ ω, (μ[X | G₁] ω - μ[X | G₂] ω) ^ 2 ∂μ ≤
      4 * M ^ 2 * (2 * sigmaAlgebraDist μ G₁ G₂ * (1 - sigmaAlgebraDist μ G₁ G₂))
    rw [h_mul]
    exact mul_le_mul_of_nonneg_left h_rogge (by positivity)

end RoggeInequality

end MeasureTheory

/-! ### 4. Single-Event $\sigma$-Algebra Enlargement -/

namespace MeasurableSpace

/-- A subset `s` of `Ω` is measurable with respect to the single-event enlargement
`G ⊔ MeasurableSpace.generateFrom {A}` if and only if `s = (G₁ ∩ A) ∪ (G₂ ∩ Aᶜ)` for some
`G`-measurable sets `G₁` and `G₂`. -/
theorem measurableSet_sup_generateFrom_singleton_iff {Ω : Type*}
    {G : MeasurableSpace Ω} {A s : Set Ω} :
    MeasurableSet[G ⊔ MeasurableSpace.generateFrom {A}] s ↔
      ∃ G₁ G₂, MeasurableSet[G] G₁ ∧ MeasurableSet[G] G₂ ∧ s = (G₁ ∩ A) ∪ (G₂ ∩ Aᶜ) := by
  classical
  let P : Set Ω → Prop := fun u ↦
    ∃ G₁ G₂, MeasurableSet[G] G₁ ∧ MeasurableSet[G] G₂ ∧ u = (G₁ ∩ A) ∪ (G₂ ∩ Aᶜ)
  let mP : MeasurableSpace Ω :=
    { MeasurableSet' := P
      measurableSet_empty := ⟨∅, ∅, MeasurableSet.empty, MeasurableSet.empty, by simp⟩
      measurableSet_compl := by
        rintro u ⟨G₁, G₂, h₁, h₂, rfl⟩
        refine ⟨G₁ᶜ, G₂ᶜ, h₁.compl, h₂.compl, ?_⟩
        ext ω
        simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_inter_iff]
        tauto
      measurableSet_iUnion := by
        intro f hf
        choose G₁ G₂ h₁ h₂ hfeq using hf
        refine ⟨⋃ n, G₁ n, ⋃ n, G₂ n, MeasurableSet.iUnion h₁, MeasurableSet.iUnion h₂, ?_⟩
        ext ω
        simp only [Set.mem_iUnion, Set.mem_union, Set.mem_inter_iff]
        constructor
        · rintro ⟨n, hn⟩
          rw [hfeq n] at hn
          rcases hn with ⟨hG₁, hA⟩ | ⟨hG₂, hAc⟩
          · exact Or.inl ⟨⟨n, hG₁⟩, hA⟩
          · exact Or.inr ⟨⟨n, hG₂⟩, hAc⟩
        · rintro (⟨⟨n, hG₁⟩, hA⟩ | ⟨⟨n, hG₂⟩, hAc⟩)
          · exact ⟨n, by rw [hfeq n]; exact Or.inl ⟨hG₁, hA⟩⟩
          · exact ⟨n, by rw [hfeq n]; exact Or.inr ⟨hG₂, hAc⟩⟩ }
  have h_eq : G ⊔ MeasurableSpace.generateFrom {A} = mP := by
    refine le_antisymm (sup_le ?_ (generateFrom_le ?_)) ?_
    · intro u hu
      exact ⟨u, u, hu, hu, (Set.inter_union_compl u A).symm⟩
    · rintro u rfl
      exact ⟨Set.univ, ∅, @MeasurableSet.univ Ω G, @MeasurableSet.empty Ω G, by simp⟩
    · rintro u ⟨G₁, G₂, h₁, h₂, rfl⟩
      have hG_le : G ≤ G ⊔ MeasurableSpace.generateFrom {A} := le_sup_left
      have hA_le : MeasurableSpace.generateFrom {A} ≤ G ⊔ MeasurableSpace.generateFrom {A} :=
        le_sup_right
      have hA_mem : MeasurableSet[G ⊔ MeasurableSpace.generateFrom {A}] A :=
        hA_le A (measurableSet_generateFrom (Set.mem_singleton A))
      exact ((hG_le G₁ h₁).inter hA_mem).union ((hG_le G₂ h₂).inter hA_mem.compl)
  rw [h_eq]
  rfl

end MeasurableSpace

namespace MeasureTheory

section SingleEventEnlargement

private theorem symmDiff_decomp_subset_symmDiff {Ω : Type*} (G₁ G₂ A B : Set Ω) :
    (((G₁ ∩ A) ∪ (G₂ ∩ Aᶜ)) ∆ ((G₁ ∩ B) ∪ (G₂ ∩ Bᶜ))) ⊆ A ∆ B := by
  intro ω hω
  by_contra hAB
  have h_iff : ω ∈ A ↔ ω ∈ B := by
    by_cases hA : ω ∈ A <;> by_cases hB : ω ∈ B
    · exact iff_of_true hA hB
    · exact False.elim (hAB (Or.inl ⟨hA, hB⟩))
    · exact False.elim (hAB (Or.inr ⟨hB, hA⟩))
    · exact iff_of_false hA hB
  simp only [Set.mem_symmDiff, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, h_iff] at hω
  tauto

/-- For any `G`-measurable set `G'`, enlarging `G` by a measurable event `A` moves `G` by at most
`μ.real (A ∆ G')` in `MeasureTheory.sigmaAlgebraDist`. -/
theorem sigmaAlgebraDist_sup_generateFrom_singleton_le_of_measurableSet {Ω : Type*}
    {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (hG : G ≤ mΩ) {A : Set Ω} (hA : MeasurableSet A)
    {G' : Set Ω} (hG' : MeasurableSet[G] G') :
    sigmaAlgebraDist μ G (G ⊔ MeasurableSpace.generateFrom {A}) ≤ μ.real (A ∆ G') := by
  refine sigmaAlgebraDist_le μ (fun s hs ↦ ?_) (fun t ht ↦ ?_)
  · refine ⟨s, (le_sup_left : G ≤ G ⊔ MeasurableSpace.generateFrom {A}) s hs, ?_⟩
    simp
  · obtain ⟨G₁, G₂, hG₁, hG₂, rfl⟩ :=
      MeasurableSpace.measurableSet_sup_generateFrom_singleton_iff.1 ht
    refine ⟨(G₁ ∩ G') ∪ (G₂ ∩ (G')ᶜ),
      (hG₁.inter hG').union (hG₂.inter hG'.compl), ?_⟩
    have h_sub : (((G₁ ∩ G') ∪ (G₂ ∩ (G')ᶜ)) ∆ ((G₁ ∩ A) ∪ (G₂ ∩ Aᶜ))) ⊆ A ∆ G' := by
      rw [symmDiff_comm A G']
      exact symmDiff_decomp_subset_symmDiff G₁ G₂ G' A
    have h_meas : MeasurableSet (A ∆ G') := hA.symmDiff (hG G' hG')
    exact measureReal_mono h_sub (measure_ne_top μ _)

/-- Enlarging a sub-σ-algebra `G ≤ mΩ` by a measurable event `A` moves `G` by at most the
infimal symmetric-difference distance from `A` to `G`-measurable sets. -/
theorem sigmaAlgebraDist_sup_generateFrom_singleton_le {Ω : Type*} {G : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (hG : G ≤ mΩ) {A : Set Ω} (hA : MeasurableSet A) :
    sigmaAlgebraDist μ G (G ⊔ MeasurableSpace.generateFrom {A}) ≤
      ⨅ G' : {s : Set Ω // MeasurableSet[G] s}, μ.real (A ∆ G'.val) :=
  le_ciInf fun G' ↦
    sigmaAlgebraDist_sup_generateFrom_singleton_le_of_measurableSet hG hA G'.property

/-- Enlarging a sub-σ-algebra `G ≤ mΩ` by either `A` or `B` produces σ-algebras at
`MeasureTheory.sigmaAlgebraDist` distance at most `μ.real (A ∆ B)`. -/
theorem sigmaAlgebraDist_sup_generateFrom_singleton_sub_le {Ω : Type*}
    {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (hG : G ≤ mΩ) {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    sigmaAlgebraDist μ (G ⊔ MeasurableSpace.generateFrom {A})
      (G ⊔ MeasurableSpace.generateFrom {B}) ≤ μ.real (A ∆ B) := by
  refine sigmaAlgebraDist_le μ (fun s hs ↦ ?_) (fun t ht ↦ ?_)
  · obtain ⟨G₁, G₂, hG₁, hG₂, rfl⟩ :=
      MeasurableSpace.measurableSet_sup_generateFrom_singleton_iff.1 hs
    have ht_mem : MeasurableSet[G ⊔ MeasurableSpace.generateFrom {B}]
        ((G₁ ∩ B) ∪ (G₂ ∩ Bᶜ)) :=
      MeasurableSpace.measurableSet_sup_generateFrom_singleton_iff.2 ⟨G₁, G₂, hG₁, hG₂, rfl⟩
    refine ⟨(G₁ ∩ B) ∪ (G₂ ∩ Bᶜ), ht_mem, ?_⟩
    have hs_meas : MeasurableSet ((G₁ ∩ A) ∪ (G₂ ∩ Aᶜ)) :=
      ((hG G₁ hG₁).inter hA).union ((hG G₂ hG₂).inter hA.compl)
    exact measureReal_mono (symmDiff_decomp_subset_symmDiff G₁ G₂ A B) (measure_ne_top μ _)
  · obtain ⟨G₁, G₂, hG₁, hG₂, rfl⟩ :=
      MeasurableSpace.measurableSet_sup_generateFrom_singleton_iff.1 ht
    have hs_mem : MeasurableSet[G ⊔ MeasurableSpace.generateFrom {A}]
        ((G₁ ∩ A) ∪ (G₂ ∩ Aᶜ)) :=
      MeasurableSpace.measurableSet_sup_generateFrom_singleton_iff.2 ⟨G₁, G₂, hG₁, hG₂, rfl⟩
    refine ⟨(G₁ ∩ A) ∪ (G₂ ∩ Aᶜ), hs_mem, ?_⟩
    have ht_meas : MeasurableSet ((G₁ ∩ B) ∪ (G₂ ∩ Bᶜ)) :=
      ((hG G₁ hG₁).inter hB).union ((hG G₂ hG₂).inter hB.compl)
    exact measureReal_mono (symmDiff_decomp_subset_symmDiff G₁ G₂ A B) (measure_ne_top μ _)

end SingleEventEnlargement

/-! ### 5. Non-Degenerate `Fin 4` Benchmark Witness -/

section Fin4Witness

private theorem measurableSet_generateFrom_singleton_cases {Ω : Type*} {A s : Set Ω}
    (hs : MeasurableSet[MeasurableSpace.generateFrom {A}] s) :
    s = ∅ ∨ s = A ∨ s = Aᶜ ∨ s = Set.univ := by
  have hs' : MeasurableSet[⊥ ⊔ MeasurableSpace.generateFrom {A}] s := by
    rwa [bot_sup_eq]
  obtain ⟨G₁, G₂, hG₁, hG₂, rfl⟩ :=
    MeasurableSpace.measurableSet_sup_generateFrom_singleton_iff.1 hs'
  rw [MeasurableSpace.measurableSet_bot_iff] at hG₁ hG₂
  rcases hG₁ with rfl | rfl <;> rcases hG₂ with rfl | rfl
  · left; simp
  · right; right; left; simp
  · right; left; simp
  · right; right; right; simp

private abbrev fin4SingletonSigma (a : Fin 4) : MeasurableSpace (Fin 4) :=
  MeasurableSpace.generateFrom {{a}}

/-- Non-degenerate four-point benchmark witness: on `Fin 4` equipped with the uniform probability
measure `μ`, the single-atom σ-algebras `G₁ = σ({0})` and `G₂ = σ({1})` are non-nested, satisfy
`sigmaAlgebraDist μ G₁ G₂ = 1 / 4 > 0`, and satisfy Rogge's $L^2$ inequality for the $[0, 1]$-valued
random variable `X i = (i : ℝ) / 3` (with exact $L^2$ conditional-expectation discrepancy `1 / 9`
and Rogge upper bound `3 / 8`). -/
theorem sigmaAlgebraDist_fin4_witness :
    ∃ (μ : Measure (Fin 4)) (G₁ G₂ : MeasurableSpace (Fin 4)) (X : Fin 4 → ℝ),
      IsProbabilityMeasure μ ∧
      ¬ (G₁ ≤ G₂) ∧ ¬ (G₂ ≤ G₁) ∧
      0 < sigmaAlgebraDist μ G₁ G₂ ∧
      sigmaAlgebraDist μ G₁ G₂ = 1 / 4 ∧
      (∀ ω, X ω ∈ Set.Icc (0 : ℝ) 1) ∧
      ∫ ω, (μ[X | G₁] ω - μ[X | G₂] ω) ^ 2 ∂μ = 1 / 9 ∧
      ∫ ω, (μ[X | G₁] ω - μ[X | G₂] ω) ^ 2 ∂μ ≤
        2 * sigmaAlgebraDist μ G₁ G₂ * (1 - sigmaAlgebraDist μ G₁ G₂) := by
  classical
  let μ : Measure (Fin 4) := (1 / 4 : ℝ≥0∞) • Measure.count
  have hμ : IsProbabilityMeasure μ := by
    refine isProbabilityMeasure_iff.2 ?_
    rw [smul_apply, smul_eq_mul, Measure.count_univ]
    norm_num
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  let A₁ : Set (Fin 4) := {(0 : Fin 4)}
  let A₂ : Set (Fin 4) := {(1 : Fin 4)}
  have hG₁A₁ : MeasurableSet[fin4SingletonSigma 0] A₁ :=
    MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton A₁)
  have hG₂A₂ : MeasurableSet[fin4SingletonSigma 1] A₂ :=
    MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton A₂)
  have h_not_12 : ¬ (fin4SingletonSigma 0 ≤ fin4SingletonSigma 1) := by
    intro hle
    rcases measurableSet_generateFrom_singleton_cases (hle A₁ hG₁A₁) with h | h | h | h
    · have h0 : (0 : Fin 4) ∈ A₁ := rfl
      rw [h] at h0
      exact h0
    · have h0 : (0 : Fin 4) ∈ A₁ := rfl
      rw [h] at h0
      exact absurd h0 (by decide)
    · have h2 : (2 : Fin 4) ∈ A₂ᶜ := by decide
      rw [← h] at h2
      exact absurd h2 (by decide)
    · have h1 : (1 : Fin 4) ∈ (Set.univ : Set (Fin 4)) := Set.mem_univ 1
      rw [← h] at h1
      exact absurd h1 (by decide)
  have h_not_21 : ¬ (fin4SingletonSigma 1 ≤ fin4SingletonSigma 0) := by
    intro hle
    rcases measurableSet_generateFrom_singleton_cases (hle A₂ hG₂A₂) with h | h | h | h
    · have h1 : (1 : Fin 4) ∈ A₂ := rfl
      rw [h] at h1
      exact h1
    · have h1 : (1 : Fin 4) ∈ A₂ := rfl
      rw [h] at h1
      exact absurd h1 (by decide)
    · have h2 : (2 : Fin 4) ∈ A₁ᶜ := by decide
      rw [← h] at h2
      exact absurd h2 (by decide)
    · have h0 : (0 : Fin 4) ∈ (Set.univ : Set (Fin 4)) := Set.mem_univ 0
      rw [← h] at h0
      exact absurd h0 (by decide)
  have hμ_real : ∀ s : Set (Fin 4),
      μ.real s = (∑ x : Fin 4, if x ∈ s then (1 : ℝ) else 0) / 4 := by
    intro s
    rw [Measure.real, smul_apply, smul_eq_mul,
      Measure.count_apply_finite s (Set.toFinite s)]
    have h_eq : (Set.toFinite s).toFinset = Finset.univ.filter (· ∈ s) := by
      ext x; simp
    rw [h_eq, ENNReal.toReal_mul, ENNReal.toReal_natCast, Finset.card_filter, Nat.cast_sum]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    norm_num
    ring
  have h_dist_le : sigmaAlgebraDist μ (fin4SingletonSigma 0) (fin4SingletonSigma 1) ≤ 1 / 4 := by
    refine sigmaAlgebraDist_le μ (fun s hs ↦ ?_) (fun t ht ↦ ?_)
    · rcases measurableSet_generateFrom_singleton_cases hs with rfl | rfl | rfl | rfl
      · exact ⟨∅, @MeasurableSet.empty (Fin 4) (fin4SingletonSigma 1), by simp⟩
      · refine ⟨∅, @MeasurableSet.empty (Fin 4) (fin4SingletonSigma 1), ?_⟩
        rw [← Set.bot_eq_empty, symmDiff_bot, hμ_real, Fin.sum_univ_four]
        simp
      · refine ⟨Set.univ, @MeasurableSet.univ (Fin 4) (fin4SingletonSigma 1), ?_⟩
        have hsu : A₁ᶜ ∆ (Set.univ : Set (Fin 4)) = A₁ := by
          ext x; rw [Set.mem_symmDiff]; simp
        rw [hsu, hμ_real, Fin.sum_univ_four]
        simp [A₁]
      · exact ⟨Set.univ, @MeasurableSet.univ (Fin 4) (fin4SingletonSigma 1), by simp⟩
    · rcases measurableSet_generateFrom_singleton_cases ht with rfl | rfl | rfl | rfl
      · exact ⟨∅, @MeasurableSet.empty (Fin 4) (fin4SingletonSigma 0), by simp⟩
      · refine ⟨∅, @MeasurableSet.empty (Fin 4) (fin4SingletonSigma 0), ?_⟩
        rw [← Set.bot_eq_empty, bot_symmDiff, hμ_real, Fin.sum_univ_four]
        simp
      · refine ⟨Set.univ, @MeasurableSet.univ (Fin 4) (fin4SingletonSigma 0), ?_⟩
        have htu : (Set.univ : Set (Fin 4)) ∆ A₂ᶜ = A₂ := by
          ext x; rw [Set.mem_symmDiff]; simp
        rw [htu, hμ_real, Fin.sum_univ_four]
        simp [A₂]
      · exact ⟨Set.univ, @MeasurableSet.univ (Fin 4) (fin4SingletonSigma 0), by simp⟩
  have h_dist_ge :
      (1 / 4 : ℝ) ≤ sigmaAlgebraDist μ (fin4SingletonSigma 0) (fin4SingletonSigma 1) := by
    refine le_trans ?_ (iInf_symmDiff_le_sigmaAlgebraDist μ hG₁A₁)
    refine le_ciInf fun t ↦ ?_
    rcases measurableSet_generateFrom_singleton_cases t.property with h | h | h | h <;>
      rw [h, hμ_real, Fin.sum_univ_four]
    · simp [Set.mem_symmDiff, A₁]
    · simp [Set.mem_symmDiff, A₁]; norm_num
    · simp [Set.mem_symmDiff, A₁]; norm_num
    · simp [Set.mem_symmDiff, A₁]; norm_num
  have h_dist_eq :
      sigmaAlgebraDist μ (fin4SingletonSigma 0) (fin4SingletonSigma 1) = 1 / 4 :=
    le_antisymm h_dist_le h_dist_ge
  let X : Fin 4 → ℝ := fun i ↦ (i : ℝ) / 3
  have hX01 : ∀ ω : Fin 4, X ω ∈ Set.Icc (0 : ℝ) 1 := by
    intro ω
    fin_cases ω <;> simp [X] <;> norm_num
  let f₁ : Fin 4 → ℝ := fun ω ↦ if ω ∈ A₁ then 0 else 2 / 3
  let f₂ : Fin 4 → ℝ := fun ω ↦ if ω ∈ A₂ then 1 / 3 else 5 / 9
  have hf₁_meas : StronglyMeasurable[fin4SingletonSigma 0] f₁ :=
    stronglyMeasurable_const.ite hG₁A₁ stronglyMeasurable_const
  have hf₂_meas : StronglyMeasurable[fin4SingletonSigma 1] f₂ :=
    stronglyMeasurable_const.ite hG₂A₂ stronglyMeasurable_const
  have h_int_fintype : ∀ (s : Set (Fin 4)) (g : Fin 4 → ℝ),
      ∫ ω in s, g ω ∂μ = (1 / 4 : ℝ) * ∑ ω : Fin 4, if ω ∈ s then g ω else 0 := by
    intro s g
    rw [← integral_indicator MeasurableSpace.measurableSet_top,
      integral_fintype Integrable.of_finite, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    have h_sing : μ.real {ω} = 1 / 4 := by
      rw [hμ_real, Fin.sum_univ_four]
      fin_cases ω <;> simp
    rw [h_sing, smul_eq_mul]
    by_cases hω : ω ∈ s <;> simp [hω]
  have h_ce1 : f₁ =ᵐ[μ] μ[X | fin4SingletonSigma 0] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq le_top Integrable.of_finite
      (fun _ _ _ ↦ Integrable.of_finite.integrableOn) (fun s hs _ ↦ ?_)
      hf₁_meas.aestronglyMeasurable
    rw [h_int_fintype s f₁, h_int_fintype s X]
    rcases measurableSet_generateFrom_singleton_cases hs with rfl | rfl | rfl | rfl
    · simp
    · simp only [Fin.sum_univ_four, A₁, f₁, X]
      norm_num
    · simp only [Fin.sum_univ_four, A₁, f₁, X]
      norm_num
    · simp only [Fin.sum_univ_four, A₁, f₁, X]
      norm_num
  have h_ce2 : f₂ =ᵐ[μ] μ[X | fin4SingletonSigma 1] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq le_top Integrable.of_finite
      (fun _ _ _ ↦ Integrable.of_finite.integrableOn) (fun s hs _ ↦ ?_)
      hf₂_meas.aestronglyMeasurable
    rw [h_int_fintype s f₂, h_int_fintype s X]
    rcases measurableSet_generateFrom_singleton_cases hs with rfl | rfl | rfl | rfl
    · simp
    · simp only [Fin.sum_univ_four, A₂, f₂, X]
      norm_num
    · simp only [Fin.sum_univ_four, A₂, f₂, X]
      norm_num
    · simp only [Fin.sum_univ_four, A₂, f₂, X]
      norm_num
  have h_int_sq : ∫ ω, (μ[X | fin4SingletonSigma 0] ω -
      μ[X | fin4SingletonSigma 1] ω) ^ 2 ∂μ = 1 / 9 := by
    have h_ae : (fun ω ↦ (μ[X | fin4SingletonSigma 0] ω -
        μ[X | fin4SingletonSigma 1] ω) ^ 2) =ᵐ[μ]
        fun ω ↦ (f₁ ω - f₂ ω) ^ 2 := by
      filter_upwards [h_ce1, h_ce2] with ω h1 h2
      rw [← h1, ← h2]
    rw [integral_congr_ae h_ae, ← setIntegral_univ,
      h_int_fintype Set.univ (fun ω ↦ (f₁ ω - f₂ ω) ^ 2)]
    simp only [Fin.sum_univ_four, A₁, A₂, f₁, f₂]
    norm_num
  have h_rogge := integral_condExp_sub_condExp_sq_le
    (G₁ := fin4SingletonSigma 0) (G₂ := fin4SingletonSigma 1)
    (μ := μ) le_top le_top
    (Measurable.of_discrete (f := X)).aestronglyMeasurable (ae_of_all μ hX01)
  have h_pos : 0 < sigmaAlgebraDist μ (fin4SingletonSigma 0) (fin4SingletonSigma 1) := by
    rw [h_dist_eq]
    norm_num
  exact ⟨μ, fin4SingletonSigma 0, fin4SingletonSigma 1, X, hμ, h_not_12, h_not_21,
    h_pos, h_dist_eq, hX01, h_int_sq, h_rogge⟩

end Fin4Witness

end MeasureTheory
