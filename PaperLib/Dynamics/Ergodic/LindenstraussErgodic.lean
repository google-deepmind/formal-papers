module

public import PaperLib.Dynamics.Ergodic.LindenstraussMaximal
public import Mathlib.Dynamics.Ergodic.Action.Basic

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Dynamics.Ergodic.Action.Regular
import Mathlib.Dynamics.Ergodic.Function
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Group.Circle
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Lindenstrauss Pointwise Ergodic Theorem for Tempered Følner Sequences

This module proves Lindenstrauss's pointwise ergodic theorem (Lindenstrauss, *Invent. Math.* 146
(2001), Theorem 1.2) from the weak-type $(1, 1)$ maximal inequality in
`PaperLib.Dynamics.Ergodic.LindenstraussMaximal`, covering arbitrary (not necessarily
unimodular or second-countable) locally compact Borel topological groups acting measurably and
measure-preservingly on finite measure spaces:

1. **Spatial invariance & Koopman decomposition**: `MeasureTheory.integral_folnerAverage` shows
   $\int A_F f\,d\mu = \int f\,d\mu$, and Hilbert-space orthogonal projection in $L^2(\mu)$
   decomposes every integrable observable into a $G$-invariant $L^2$ component, a finite sum of
   bounded measurable simple-function coboundaries, and an arbitrarily small $L^1(\mu)$ remainder.
2. **Lindenstrauss pointwise ergodic theorems**:
   - General measure-preserving form (`MeasureTheory.tendsto_folnerAverage_ae_of_isTemperedSeq`):
     pointwise $\mu$-a.e. convergence $A_{F_n} f(x) \to \bar{f}(x)$ to a $G$-a.e.-invariant
     integrable limit $\bar{f}$ with $\int \bar{f}\,d\mu = \int f\,d\mu$.
   - Ergodic finite-measure and probability-measure forms
     (`MeasureTheory.tendsto_folnerAverage_ae_of_ergodicSMul`,
     `MeasureTheory.tendsto_folnerAverage_ae_of_ergodicSMul_prob`): $\mu$-a.e. convergence to the
     space average $\mu(X)^{-1} \int f\,d\mu$ (resp. $\int f\,d\mu$).
   - Untempered compact left Følner subsequence corollary
     (`MeasureTheory.exists_subseq_tendsto_folnerAverage_ae`) and discrete counting-measure
     specializations (`MeasureTheory.tendsto_folnerAverage_count_ae_of_isTemperedSeq`,
     `MeasureTheory.tendsto_folnerAverage_count_ae_of_ergodicSMul_prob`).
3. **Non-vacuity and sharpness witnesses**: positive ergodic witness on `Circle` and an explicit
   untempered compact left Følner sequence on `Multiplicative ℤ`.

## Main declarations

- `MeasureTheory.integral_folnerAverage`.
- `MeasureTheory.tendsto_folnerAverage_ae_of_isTemperedSeq`,
  `MeasureTheory.tendsto_folnerAverage_ae_of_ergodicSMul`,
  `MeasureTheory.tendsto_folnerAverage_ae_of_ergodicSMul_prob`,
  `MeasureTheory.exists_subseq_tendsto_folnerAverage_ae`,
  `MeasureTheory.tendsto_folnerAverage_count_ae_of_isTemperedSeq`,
  `MeasureTheory.tendsto_folnerAverage_count_ae_of_ergodicSMul_prob`.
- `MeasureTheory.exists_nontrivial_tempered_ergodic_folnerAverage_witness`,
  `MeasureTheory.exists_untempered_folnerSeq_witness`.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Pointwise InnerProductSpace Topology symmDiff

namespace MeasureTheory

/-! ### 1. Spatial invariance and Koopman orthogonal decomposition -/

section IntegralAverage

variable {G X : Type*} [MeasurableSpace G] [MeasurableSpace X] [SMul G X] [MeasurableSMul₂ G X]
  {m : Measure G} {μ : Measure X} [IsFiniteMeasure μ] [SMulInvariantMeasure G X μ]

private lemma integrable_prod_smul {F : Set G} (hF_top : m F < ⊤) {f : X → ℝ}
    (hf : Integrable f μ) :
    Integrable (fun p : G × X ↦ f (p.1 • p.2)) ((m.restrict F).prod μ) := by
  have : IsFiniteMeasure (m.restrict F) := ⟨by simpa using hF_top⟩
  have hsm : Measurable (fun p : G × X ↦ p.1 • p.2) := measurable_smul
  have hqmp : QuasiMeasurePreserving (fun p : G × X ↦ p.1 • p.2) ((m.restrict F).prod μ) μ :=
    ⟨hsm.aemeasurable, by
      refine Measure.AbsolutelyContinuous.mk fun s hs hμs ↦ ?_
      rw [Measure.map_apply hsm hs, Measure.prod_apply (hs.preimage hsm)]
      have h0 : ∀ g : G,
          μ (Prod.mk g ⁻¹' ((fun p : G × X ↦ p.1 • p.2) ⁻¹' s)) = 0 := fun g ↦ by
        change μ ((g • ·) ⁻¹' s) = 0
        rw [SMulInvariantMeasure.measure_preimage_smul g hs, hμs]
      simp only [h0, lintegral_zero]⟩
  have haesm : AEStronglyMeasurable (fun p : G × X ↦ f (p.1 • p.2)) ((m.restrict F).prod μ) :=
    hf.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp
  refine ⟨haesm, ?_⟩
  have hlint : ∫⁻ p : G × X, ‖f (p.1 • p.2)‖ₑ ∂((m.restrict F).prod μ) =
      (m F) * ∫⁻ x, ‖f x‖ₑ ∂μ := by
    rw [lintegral_prod _ haesm.eNorm]
    have h_eq : ∀ g : G, ∫⁻ x : X, ‖f (g • x)‖ₑ ∂μ = ∫⁻ x : X, ‖f x‖ₑ ∂μ := fun g ↦ by
      have hmp := measurePreserving_smul g μ
      rw [← lintegral_map' (f := fun x ↦ ‖f x‖ₑ)
        (hf.aestronglyMeasurable.eNorm.mono_ac hmp.map_eq.absolutelyContinuous)
        (measurable_const_smul g).aemeasurable, hmp.map_eq]
    simp_rw [h_eq, lintegral_const, Measure.restrict_apply_univ, mul_comm]
  rw [HasFiniteIntegral, hlint]
  exact ENNReal.mul_lt_top hF_top hf.hasFiniteIntegral

/-- Global spatial invariance of Følner averaging: for any measurable set `F ⊆ G` with
`0 < m F < ⊤` and any `f ∈ L¹(μ)`, `∫ folnerAverage m F f ∂μ = ∫ f ∂μ`. -/
theorem integral_folnerAverage {F : Set G} (hFm : MeasurableSet F) (hF_pos : 0 < m F)
    (hF_top : m F < ⊤) {f : X → ℝ} (hf : Integrable f μ) :
    ∫ x, folnerAverage m F f x ∂μ = ∫ x, f x ∂μ := by
  have : IsFiniteMeasure (m.restrict F) := ⟨by simpa using hF_top⟩
  have hcomp := integrable_prod_smul hF_top hf
  have hF_real_pos : 0 < (m F).toReal := ENNReal.toReal_pos hF_pos.ne' hF_top.ne
  calc ∫ x, folnerAverage m F f x ∂μ
      = ∫ x, (m F).toReal⁻¹ * ∫ g in F, f (g • x) ∂m ∂μ := rfl
    _ = (m F).toReal⁻¹ * ∫ x, ∫ g in F, f (g • x) ∂m ∂μ := integral_const_mul _ _
    _ = (m F).toReal⁻¹ * ∫ g in F, ∫ x, f (g • x) ∂μ ∂m := by
        congr 1; exact (integral_integral_swap hcomp).symm
    _ = (m F).toReal⁻¹ * ∫ g in F, ∫ x, f x ∂μ ∂m := by
        congr 1; refine setIntegral_congr_fun hFm fun g _ ↦ ?_
        have hmp := measurePreserving_smul g μ
        rw [← integral_map (measurable_const_smul g).aemeasurable
          (hf.aestronglyMeasurable.mono_ac hmp.map_eq.absolutelyContinuous), hmp.map_eq]
    _ = ∫ x, f x ∂μ := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, ← mul_assoc,
          inv_mul_cancel₀ hF_real_pos.ne', one_mul]

end IntegralAverage

section CoboundaryList

variable {G X : Type*} [MeasurableSpace X] [SMul G X]

private noncomputable def coboundaryListSum (l : List (G × SimpleFunc X ℝ)) (x : X) : ℝ :=
  (l.map fun p ↦ p.2 x - p.2 (p.1 • x)).sum

private lemma measurable_coboundaryListSum [MeasurableConstSMul G X]
    (l : List (G × SimpleFunc X ℝ)) : Measurable (coboundaryListSum l) := by
  induction l with
  | nil =>
      change Measurable (fun _ : X ↦ (0 : ℝ))
      exact measurable_const
  | cons p l ih =>
      have hp : Measurable (fun x ↦ p.2 x - p.2 (p.1 • x)) :=
        p.2.measurable.sub (p.2.measurable.comp (measurable_const_smul p.1))
      change Measurable (fun x ↦ (p.2 x - p.2 (p.1 • x)) + coboundaryListSum l x)
      exact hp.add ih

private lemma exists_bound_coboundaryListSum (l : List (G × SimpleFunc X ℝ)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |coboundaryListSum l x| ≤ M := by
  induction l with
  | nil => exact ⟨0, le_rfl, fun _ ↦ by simp [coboundaryListSum]⟩
  | cons p l ih =>
      obtain ⟨M₁, hM₁⟩ := p.2.exists_forall_norm_le
      obtain ⟨M₂, hM₂_nn, hM₂⟩ := ih
      let M₁' := max M₁ 0
      have hM₁' : ∀ y, |p.2 y| ≤ M₁' := fun y ↦
        (by simpa [Real.norm_eq_abs] using hM₁ y : |p.2 y| ≤ M₁).trans (le_max_left _ _)
      refine ⟨(M₁' + M₁') + M₂, add_nonneg (add_nonneg (le_max_right _ _) (le_max_right _ _))
        hM₂_nn, fun x ↦ ?_⟩
      simp only [coboundaryListSum, List.map_cons, List.sum_cons]
      have h1 : |p.2 x - p.2 (p.1 • x)| ≤ M₁' + M₁' :=
        (abs_sub _ _).trans (add_le_add (hM₁' x) (hM₁' (p.1 • x)))
      exact (abs_add_le _ _).trans (add_le_add h1 (hM₂ x))

private lemma coboundaryListSum_memLp [MeasurableConstSMul G X] (μ : Measure X)
    [IsFiniteMeasure μ] (l : List (G × SimpleFunc X ℝ)) : MemLp (coboundaryListSum l) 2 μ := by
  obtain ⟨M, _, hM⟩ := exists_bound_coboundaryListSum l
  exact MemLp.of_bound (measurable_coboundaryListSum l).aestronglyMeasurable M
    (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hM x)

private noncomputable def coboundaryListLp [MeasurableConstSMul G X] (μ : Measure X)
    [IsFiniteMeasure μ] (l : List (G × SimpleFunc X ℝ)) : Lp ℝ 2 μ :=
  (coboundaryListSum_memLp μ l).toLp (coboundaryListSum l)

private lemma coboundaryListLp_nil [MeasurableConstSMul G X] (μ : Measure X) [IsFiniteMeasure μ] :
    coboundaryListLp (G := G) μ [] = 0 := by
  apply Lp.ext
  dsimp only [coboundaryListLp]
  filter_upwards [(coboundaryListSum_memLp (G := G) μ []).coeFn_toLp,
    Lp.coeFn_zero ℝ 2 μ] with x hx h0
  simpa [coboundaryListSum] using hx.trans h0.symm

end CoboundaryList

section KoopmanDecomp

private noncomputable def koopmanOp {G X : Type*} [MeasurableSpace G] [MeasurableSpace X]
    [SMul G X] [MeasurableSMul₂ G X] (μ : Measure X) [SMulInvariantMeasure G X μ] (g : G) :
    Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 μ :=
  Lp.compMeasurePreservingₗᵢ ℝ (g • ·) (measurePreserving_smul g μ)

private noncomputable def coboundarySubmodule (G X : Type*) [Group G] [MeasurableSpace G]
    [MeasurableSpace X] [MulAction G X] [MeasurableSMul₂ G X]
    (μ : Measure X) [SMulInvariantMeasure G X μ] :
    ClosedSubmodule ℝ (Lp ℝ 2 μ) :=
  ⟨(Submodule.span ℝ {x : Lp ℝ 2 μ |
    ∃ (g : G) (ψ : Lp ℝ 2 μ), x = ψ - koopmanOp μ g ψ}).topologicalClosure, isClosed_closure⟩

variable {G X : Type*} [Group G] [MeasurableSpace G] [MeasurableSpace X] [MulAction G X]
  [MeasurableSMul₂ G X] {μ : Measure X} [IsFiniteMeasure μ] [SMulInvariantMeasure G X μ]

omit [IsFiniteMeasure μ] in
private lemma koopmanOp_coeFn (g : G) (v : Lp ℝ 2 μ) :
    (koopmanOp μ g v : X → ℝ) =ᵐ[μ] fun x ↦ (v : X → ℝ) (g • x) :=
  Lp.coeFn_compMeasurePreserving v (measurePreserving_smul g μ)

omit [IsFiniteMeasure μ] in
private lemma koopmanOp_comp (g₁ g₂ : G) (v : Lp ℝ 2 μ) :
    koopmanOp μ g₁ (koopmanOp μ g₂ v) = koopmanOp μ (g₂ * g₁) v := by
  apply Lp.ext
  have h1 := koopmanOp_coeFn g₁ (koopmanOp μ g₂ v)
  have h2 : (fun x ↦ (koopmanOp μ g₂ v : X → ℝ) (g₁ • x)) =ᵐ[μ]
      fun x ↦ (v : X → ℝ) (g₂ • (g₁ • x)) :=
    (measurePreserving_smul g₁ μ).quasiMeasurePreserving.ae_eq_comp (koopmanOp_coeFn g₂ v)
  have h3 : (fun x ↦ (v : X → ℝ) (g₂ • (g₁ • x))) =ᵐ[μ]
      fun x ↦ (v : X → ℝ) ((g₂ * g₁) • x) :=
    ae_of_all _ fun x ↦ by simp [mul_smul]
  exact h1.trans (h2.trans (h3.trans (koopmanOp_coeFn (g₂ * g₁) v).symm))

omit [IsFiniteMeasure μ] in
private lemma koopmanOp_one (v : Lp ℝ 2 μ) : koopmanOp μ (1 : G) v = v := by
  apply Lp.ext
  have h1 := koopmanOp_coeFn (1 : G) v
  have h2 : (fun x ↦ (v : X → ℝ) ((1 : G) • x)) =ᵐ[μ] (v : X → ℝ) :=
    ae_of_all _ fun x ↦ by simp
  exact h1.trans h2

omit [IsFiniteMeasure μ] in
private lemma koopmanOp_eq_self_of_mem_orthogonal {f₀ : Lp ℝ 2 μ}
    (hf₀ : f₀ ∈ (coboundarySubmodule G X μ : Submodule ℝ (Lp ℝ 2 μ))ᗮ) (g : G) :
    koopmanOp μ g f₀ = f₀ := by
  let ψ : Lp ℝ 2 μ := koopmanOp μ g f₀ - f₀
  have hcob : koopmanOp μ g⁻¹ ψ - ψ ∈ (coboundarySubmodule G X μ : Submodule ℝ (Lp ℝ 2 μ)) := by
    have hmem : ψ - koopmanOp μ g⁻¹ ψ ∈ (coboundarySubmodule G X μ : Submodule ℝ (Lp ℝ 2 μ)) :=
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨g⁻¹, ψ, rfl⟩)
    simpa only [neg_sub] using (coboundarySubmodule G X μ).neg_mem hmem
  have horth : ⟪f₀, koopmanOp μ g⁻¹ ψ - ψ⟫_ℝ = 0 := (real_inner_comm _ _).trans (hf₀ _ hcob)
  have hadj : ⟪koopmanOp μ g f₀, ψ⟫_ℝ = ⟪f₀, koopmanOp μ g⁻¹ ψ⟫_ℝ := by
    calc ⟪koopmanOp μ g f₀, ψ⟫_ℝ
        = ⟪koopmanOp μ g f₀, koopmanOp μ g (koopmanOp μ g⁻¹ ψ)⟫_ℝ := by
            rw [koopmanOp_comp, inv_mul_cancel, koopmanOp_one]
      _ = ⟪f₀, koopmanOp μ g⁻¹ ψ⟫_ℝ := (koopmanOp μ g).inner_map_map f₀ (koopmanOp μ g⁻¹ ψ)
  have hzero : ⟪ψ, ψ⟫_ℝ = 0 := by
    calc ⟪ψ, ψ⟫_ℝ
        = ⟪koopmanOp μ g f₀ - f₀, ψ⟫_ℝ := rfl
      _ = ⟪koopmanOp μ g f₀, ψ⟫_ℝ - ⟪f₀, ψ⟫_ℝ := inner_sub_left _ _ _
      _ = ⟪f₀, koopmanOp μ g⁻¹ ψ⟫_ℝ - ⟪f₀, ψ⟫_ℝ := by rw [hadj]
      _ = ⟪f₀, koopmanOp μ g⁻¹ ψ - ψ⟫_ℝ := (inner_sub_right _ _ _).symm
      _ = 0 := horth
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)

private lemma coboundaryListLp_cons (p : G × SimpleFunc X ℝ) (l : List (G × SimpleFunc X ℝ)) :
    coboundaryListLp μ (p :: l) =
      ((p.2.memLp_of_isFiniteMeasure 2 μ).toLp p.2 -
        koopmanOp μ p.1 ((p.2.memLp_of_isFiniteMeasure 2 μ).toLp p.2)) +
      coboundaryListLp μ l := by
  have hp2 := p.2.memLp_of_isFiniteMeasure 2 μ
  have heq : (coboundaryListLp μ (p :: l) : X → ℝ) =ᵐ[μ]
      (((hp2.toLp p.2 - koopmanOp μ p.1 (hp2.toLp p.2)) +
        coboundaryListLp μ l : Lp ℝ 2 μ) : X → ℝ) := by
    have h1 := (coboundaryListSum_memLp μ (p :: l)).coeFn_toLp
    have h2 := Lp.coeFn_add (hp2.toLp p.2 - koopmanOp μ p.1 (hp2.toLp p.2))
      (coboundaryListLp μ l)
    have h3 := Lp.coeFn_sub (hp2.toLp p.2) (koopmanOp μ p.1 (hp2.toLp p.2))
    have h4 := hp2.coeFn_toLp
    have h5 := koopmanOp_coeFn p.1 (hp2.toLp p.2)
    have h6 : (fun x ↦ (hp2.toLp p.2 : X → ℝ) (p.1 • x)) =ᵐ[μ] fun x ↦ p.2 (p.1 • x) :=
      (measurePreserving_smul p.1 μ).quasiMeasurePreserving.ae_eq_comp h4
    have h7 := (coboundaryListSum_memLp μ l).coeFn_toLp
    filter_upwards [h1, h2, h3, h4, h5, h6, h7] with x hx1 hx2 hx3 hx4 hx5 hx6 hx7
    change (MemLp.toLp (coboundaryListSum (p :: l)) _ : X → ℝ) x = _
    rw [hx1, hx2, Pi.add_apply, hx3, Pi.sub_apply, hx4, hx5, hx6]
    change coboundaryListSum (p :: l) x = (p.2 x - p.2 (p.1 • x)) +
      (coboundaryListLp μ l : X → ℝ) x
    rw [show (coboundaryListLp μ l : X → ℝ) x = coboundaryListSum l x from hx7]
    simp [coboundaryListSum, List.map_cons, List.sum_cons]
  exact Lp.ext heq

private lemma coboundaryListLp_append (l₁ l₂ : List (G × SimpleFunc X ℝ)) :
    coboundaryListLp μ (l₁ ++ l₂) = coboundaryListLp μ l₁ + coboundaryListLp μ l₂ := by
  induction l₁ with
  | nil => simp [coboundaryListLp_nil]
  | cons p l₁ ih =>
      rw [List.cons_append, coboundaryListLp_cons, ih, coboundaryListLp_cons, add_assoc]

private lemma coboundaryListLp_smul (c : ℝ) (l : List (G × SimpleFunc X ℝ)) :
    coboundaryListLp μ (l.map fun p ↦ (p.1, c • p.2)) = c • coboundaryListLp μ l := by
  induction l with
  | nil => simp [coboundaryListLp_nil]
  | cons p l ih =>
      simp only [List.map_cons, coboundaryListLp_cons, ih, smul_add]
      congr 1
      have hsm : ((c • p.2).memLp_of_isFiniteMeasure 2 μ).toLp (c • p.2) =
          c • ((p.2.memLp_of_isFiniteMeasure 2 μ).toLp p.2) := by
        apply Lp.ext
        have h1 := ((c • p.2).memLp_of_isFiniteMeasure 2 μ).coeFn_toLp
        have h2 := Lp.coeFn_smul c ((p.2.memLp_of_isFiniteMeasure 2 μ).toLp p.2)
        have h3 := (p.2.memLp_of_isFiniteMeasure 2 μ).coeFn_toLp
        filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
        rw [hx1, hx2, Pi.smul_apply, hx3]
        rfl
      rw [hsm, map_smul, smul_sub]

private lemma exists_list_coboundary_dist_lt {w : Lp ℝ 2 μ}
    (hw : w ∈ (coboundarySubmodule G X μ : Submodule ℝ (Lp ℝ 2 μ))) {δ : ℝ} (hδ : 0 < δ) :
    ∃ l : List (G × SimpleFunc X ℝ), ‖w - coboundaryListLp μ l‖ < δ := by
  have hw' : w ∈ closure (Submodule.span ℝ {x : Lp ℝ 2 μ |
      ∃ (g : G) (ψ : Lp ℝ 2 μ), x = ψ - koopmanOp μ g ψ} : Set (Lp ℝ 2 μ)) := hw
  rw [Metric.mem_closure_iff] at hw'
  obtain ⟨v, hv_span, hdist⟩ := hw' (δ / 2) (by positivity)
  have hspan_approx : ∀ u ∈ Submodule.span ℝ {x : Lp ℝ 2 μ |
      ∃ (g : G) (ψ : Lp ℝ 2 μ), x = ψ - koopmanOp μ g ψ},
      ∀ η : ℝ, 0 < η → ∃ l : List (G × SimpleFunc X ℝ), ‖u - coboundaryListLp μ l‖ < η := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
        intro η hη
        rcases hx with ⟨g, ψ, rfl⟩
        have hdense : Dense (Lp.simpleFunc ℝ 2 μ : Set (Lp ℝ 2 μ)) :=
          Lp.simpleFunc.dense (by norm_num)
        obtain ⟨y, hdist_y, hy_mem⟩ := Metric.dense_iff.mp hdense ψ (η / 2) (by positivity)
        rcases hy_mem with ⟨s, hs⟩
        have hy_eq : y = (s.memLp_of_isFiniteMeasure 2 μ).toLp s := by
          apply Lp.ext
          rw [← hs]
          exact (AEEqFun.coeFn_mk s s.aestronglyMeasurable).trans
            (s.memLp_of_isFiniteMeasure 2 μ).coeFn_toLp.symm
        refine ⟨[(g, s)], ?_⟩
        have hlist : coboundaryListLp μ [(g, s)] =
            (s.memLp_of_isFiniteMeasure 2 μ).toLp s -
              koopmanOp μ g ((s.memLp_of_isFiniteMeasure 2 μ).toLp s) := by
          rw [coboundaryListLp_cons, coboundaryListLp_nil, add_zero]
        rw [hlist, ← hy_eq]
        have hdiff : (ψ - koopmanOp μ g ψ) - (y - koopmanOp μ g y) =
            (ψ - y) - koopmanOp μ g (ψ - y) := by
          rw [map_sub]; abel
        rw [hdiff]
        have hnorm_op : ‖koopmanOp μ g (ψ - y)‖ = ‖ψ - y‖ := (koopmanOp μ g).norm_map _
        have hlt : ‖ψ - y‖ < η / 2 := by
          rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hdist_y
          exact hdist_y
        calc ‖(ψ - y) - koopmanOp μ g (ψ - y)‖
            ≤ ‖ψ - y‖ + ‖koopmanOp μ g (ψ - y)‖ := norm_sub_le _ _
          _ = ‖ψ - y‖ + ‖ψ - y‖ := by rw [hnorm_op]
          _ < η / 2 + η / 2 := add_lt_add hlt hlt
          _ = η := add_halves η
    | zero =>
        intro η hη
        exact ⟨[], by simpa [coboundaryListLp_nil] using hη⟩
    | add x y _ _ ihx ihy =>
        intro η hη
        obtain ⟨l₁, hl₁⟩ := ihx (η / 2) (by positivity)
        obtain ⟨l₂, hl₂⟩ := ihy (η / 2) (by positivity)
        refine ⟨l₁ ++ l₂, ?_⟩
        rw [coboundaryListLp_append,
          show (x + y) - (coboundaryListLp μ l₁ + coboundaryListLp μ l₂) =
            (x - coboundaryListLp μ l₁) + (y - coboundaryListLp μ l₂) by abel]
        exact (norm_add_le _ _).trans_lt (by linarith)
    | smul c x _ ihx =>
        intro η hη
        by_cases hc : c = 0
        · refine ⟨[], ?_⟩
          simpa [hc, coboundaryListLp_nil] using hη
        · have hc_pos : 0 < |c| := abs_pos.mpr hc
          obtain ⟨l, hl⟩ := ihx (η / |c|) (div_pos hη hc_pos)
          refine ⟨l.map (fun p ↦ (p.1, c • p.2)), ?_⟩
          rw [coboundaryListLp_smul, ← smul_sub, norm_smul, Real.norm_eq_abs]
          calc |c| * ‖x - coboundaryListLp μ l‖ < |c| * (η / |c|) :=
                mul_lt_mul_of_pos_left hl hc_pos
            _ = η := mul_div_cancel₀ η hc_pos.ne'
  obtain ⟨l, hl⟩ := hspan_approx v hv_span (δ / 2) (by positivity)
  refine ⟨l, ?_⟩
  have hdv : ‖w - v‖ < δ / 2 := by simpa [dist_eq_norm] using hdist
  calc ‖w - coboundaryListLp μ l‖
      = ‖(w - v) + (v - coboundaryListLp μ l)‖ := by congr 1; abel
    _ ≤ ‖w - v‖ + ‖v - coboundaryListLp μ l‖ := norm_add_le _ _
    _ < δ / 2 + δ / 2 := add_lt_add hdv hl
    _ = δ := add_halves δ

omit [Group G] [MeasurableSpace G] [MulAction G X] [MeasurableSMul₂ G X]
  [SMulInvariantMeasure G X μ] in
private lemma integral_abs_coeFn_le_L2 (z : Lp ℝ 2 μ) :
    ∫ x, |(z : X → ℝ) x| ∂μ ≤ (μ.real Set.univ) ^ (1 / 2 : ℝ) * ‖z‖ := by
  have hz1 : Integrable (z : X → ℝ) μ := (Lp.memLp z).integrable one_le_two
  have hle := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) (by norm_num)
    (Lp.aestronglyMeasurable z)
  have htop_r : (eLpNorm (z : X → ℝ) 2 μ * μ Set.univ ^ (1 / (1 : ℝ≥0∞).toReal -
      1 / (2 : ℝ≥0∞).toReal)) ≠ ⊤ := by
    refine ENNReal.mul_ne_top (Lp.memLp z).eLpNorm_ne_top ?_
    exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μ _)
  have htoReal := ENNReal.toReal_mono htop_r hle
  have hnorm1 : ∫ x, |(z : X → ℝ) x| ∂μ = (eLpNorm (z : X → ℝ) 1 μ).toReal := by
    rw [eLpNorm_one_eq_lintegral_eNorm hz1.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hz1,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
    simp only [Real.norm_eq_abs]
  have hnorm2 : (eLpNorm (z : X → ℝ) 2 μ).toReal = ‖z‖ := (Lp.norm_def z).symm
  have hexp : (1 : ℝ) / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal = (1 / 2 : ℝ) := by norm_num
  rw [hnorm1]
  refine htoReal.trans_eq ?_
  rw [ENNReal.toReal_mul, hnorm2, hexp, ← ENNReal.toReal_rpow]
  simp [Measure.real, mul_comm]

private lemma exists_invariant_coboundary_decomp {f : X → ℝ} (hf : Integrable f μ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (f₀ : X → ℝ) (l : List (G × SimpleFunc X ℝ)) (r : X → ℝ),
      Measurable f₀ ∧ Integrable f₀ μ ∧ (∀ g : G, (fun x ↦ f₀ (g • x)) =ᵐ[μ] f₀) ∧
      (∀ x, f x = f₀ x + coboundaryListSum l x + r x) ∧
      Integrable r μ ∧ ∫ x, |r x| ∂μ < δ := by
  have hdense1 : Dense (Lp.simpleFunc ℝ 1 μ : Set (Lp ℝ 1 μ)) :=
    Lp.simpleFunc.dense (by norm_num)
  obtain ⟨y₁, hy₁_dist, hy₁_mem⟩ :=
    Metric.dense_iff.mp hdense1 (hf.toL1 f) (δ / 2) (by positivity)
  rcases hy₁_mem with ⟨u, hu_eq⟩
  have hy₁_toL1 : y₁ = (u.integrable_of_isFiniteMeasure).toL1 u := by
    apply Lp.ext
    rw [← hu_eq]
    exact (AEEqFun.coeFn_mk u u.aestronglyMeasurable).trans
      (u.integrable_of_isFiniteMeasure).coeFn_toL1.symm
  have hL1_fu : ∫ x, |f x - u x| ∂μ < δ / 2 := by
    have hsub := hf.sub u.integrable_of_isFiniteMeasure
    have hnorm : ∫ x, |f x - u x| ∂μ = ‖hf.toL1 f - y₁‖ := by
      rw [hy₁_toL1, ← Integrable.toL1_sub, Integrable.norm_toL1_eq_lintegral_eNorm _ hsub,
        ← ofReal_integral_norm_eq_lintegral_eNorm hsub,
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
      simp [Real.norm_eq_abs]
    rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hy₁_dist
    exact hnorm ▸ hy₁_dist
  let u₂ : Lp ℝ 2 μ := (u.memLp_of_isFiniteMeasure 2 μ).toLp u
  let S := coboundarySubmodule G X μ
  let w₂ : Lp ℝ 2 μ := (S : Submodule ℝ (Lp ℝ 2 μ)).starProjection u₂
  let f₀₂ : Lp ℝ 2 μ := u₂ - w₂
  have hf₀₂_orth : f₀₂ ∈ (S : Submodule ℝ (Lp ℝ 2 μ))ᗮ :=
    Submodule.sub_starProjection_mem_orthogonal u₂
  have hw₂_mem : w₂ ∈ (S : Submodule ℝ (Lp ℝ 2 μ)) :=
    Submodule.starProjection_apply_mem (S : Submodule ℝ (Lp ℝ 2 μ)) u₂
  let f₀ : X → ℝ := (Lp.aestronglyMeasurable f₀₂).mk f₀₂
  have hf₀_meas : Measurable f₀ :=
    (Lp.aestronglyMeasurable f₀₂).stronglyMeasurable_mk.measurable
  have hf₀_ae : (f₀₂ : X → ℝ) =ᵐ[μ] f₀ := (Lp.aestronglyMeasurable f₀₂).ae_eq_mk
  have hf₀_int : Integrable f₀ μ :=
    ((Lp.memLp f₀₂).integrable one_le_two).congr hf₀_ae
  have hf₀_inv : ∀ g : G, (fun x ↦ f₀ (g • x)) =ᵐ[μ] f₀ := fun g ↦ by
    have hkp := koopmanOp_eq_self_of_mem_orthogonal hf₀₂_orth g
    have h1 : (fun x ↦ (f₀₂ : X → ℝ) (g • x)) =ᵐ[μ] (f₀₂ : X → ℝ) := by
      have hc := koopmanOp_coeFn g f₀₂
      have hkp' : (koopmanOp μ g f₀₂ : X → ℝ) =ᵐ[μ] (f₀₂ : X → ℝ) := by rw [hkp]
      exact (hc.symm.trans hkp').mono fun x hx ↦ hx
    have h2 : (fun x ↦ f₀ (g • x)) =ᵐ[μ] fun x ↦ (f₀₂ : X → ℝ) (g • x) :=
      (measurePreserving_smul g μ).quasiMeasurePreserving.ae_eq_comp hf₀_ae.symm
    exact h2.trans (h1.trans hf₀_ae)
  let c : ℝ := max ((μ.real Set.univ) ^ (1 / 2 : ℝ)) 1
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨l, hl_dist⟩ := exists_list_coboundary_dist_lt hw₂_mem (δ := δ / (2 * c)) (by positivity)
  let r : X → ℝ := fun x ↦ f x - f₀ x - coboundaryListSum l x
  have hr_int : Integrable r μ :=
    (hf.sub hf₀_int).sub ((coboundaryListSum_memLp μ l).integrable one_le_two)
  have hcob_int : Integrable ((w₂ : X → ℝ) - coboundaryListSum l) μ :=
    ((Lp.memLp w₂).integrable one_le_two).sub
      ((coboundaryListSum_memLp μ l).integrable one_le_two)
  have hr_split : (fun x ↦ |r x|) =ᵐ[μ] fun x ↦
      |(f x - u x) + ((w₂ : X → ℝ) x - coboundaryListSum l x)| := by
    have hu_ae : (u₂ : X → ℝ) =ᵐ[μ] u := (u.memLp_of_isFiniteMeasure 2 μ).coeFn_toLp
    have hf₀_sub : (f₀₂ : X → ℝ) =ᵐ[μ] (u₂ : X → ℝ) - (w₂ : X → ℝ) :=
      Lp.coeFn_sub u₂ w₂
    filter_upwards [hf₀_ae, hu_ae, hf₀_sub] with x hfx hux hsubx
    have hr_eq : r x = (f x - u x) + ((w₂ : X → ℝ) x - coboundaryListSum l x) := by
      have hf₀_eq : f₀ x = u x - (w₂ : X → ℝ) x := by
        rw [← hfx, hsubx, Pi.sub_apply, hux]
      simp only [r, hf₀_eq]
      ring
    rw [hr_eq]
  have hw_L1 : ∫ x, |(w₂ : X → ℝ) x - coboundaryListSum l x| ∂μ < δ / 2 := by
    have hdiff_ae : ((w₂ - coboundaryListLp μ l : Lp ℝ 2 μ) : X → ℝ) =ᵐ[μ]
        fun x ↦ (w₂ : X → ℝ) x - coboundaryListSum l x := by
      have h1 := Lp.coeFn_sub w₂ (coboundaryListLp μ l)
      have h2 := (coboundaryListSum_memLp μ l).coeFn_toLp
      filter_upwards [h1, h2] with x hx1 hx2
      rw [hx1, Pi.sub_apply]
      change (w₂ : X → ℝ) x - (MemLp.toLp (coboundaryListSum l) _ : X → ℝ) x = _
      rw [hx2]
    have hint_eq : ∫ x, |(w₂ : X → ℝ) x - coboundaryListSum l x| ∂μ =
        ∫ x, |((w₂ - coboundaryListLp μ l : Lp ℝ 2 μ) : X → ℝ) x| ∂μ :=
      integral_congr_ae (hdiff_ae.symm.mono fun _ h ↦ by simp [h])
    calc ∫ x, |(w₂ : X → ℝ) x - coboundaryListSum l x| ∂μ
        = ∫ x, |((w₂ - coboundaryListLp μ l : Lp ℝ 2 μ) : X → ℝ) x| ∂μ := hint_eq
      _ ≤ (μ.real Set.univ) ^ (1 / 2 : ℝ) * ‖w₂ - coboundaryListLp μ l‖ :=
          integral_abs_coeFn_le_L2 _
      _ ≤ c * ‖w₂ - coboundaryListLp μ l‖ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      _ < c * (δ / (2 * c)) := mul_lt_mul_of_pos_left hl_dist hc_pos
      _ = δ / 2 := by field_simp [hc_pos.ne']
  have hr_L1 : ∫ x, |r x| ∂μ < δ := by
    have hle_pt : ∀ x, |(f x - u x) + ((w₂ : X → ℝ) x - coboundaryListSum l x)| ≤
        |f x - u x| + |(w₂ : X → ℝ) x - coboundaryListSum l x| := fun x ↦ abs_add_le _ _
    calc ∫ x, |r x| ∂μ
        = ∫ x, |(f x - u x) + ((w₂ : X → ℝ) x - coboundaryListSum l x)| ∂μ :=
          integral_congr_ae hr_split
      _ ≤ ∫ x, |f x - u x| + |(w₂ : X → ℝ) x - coboundaryListSum l x| ∂μ :=
          integral_mono (hf.sub u.integrable_of_isFiniteMeasure |>.add hcob_int |>.abs)
            ((hf.sub u.integrable_of_isFiniteMeasure).abs.add hcob_int.abs) hle_pt
      _ = (∫ x, |f x - u x| ∂μ) + ∫ x, |(w₂ : X → ℝ) x - coboundaryListSum l x| ∂μ :=
          integral_add (hf.sub u.integrable_of_isFiniteMeasure).abs hcob_int.abs
      _ < δ / 2 + δ / 2 := add_lt_add hL1_fu hw_L1
      _ = δ := add_halves δ
  refine ⟨f₀, l, r, hf₀_meas, hf₀_int, hf₀_inv, fun x ↦ ?_, hr_int, hr_L1⟩
  simp only [r]
  ring

end KoopmanDecomp

/-! ### 2. Lindenstrauss pointwise ergodic theorem -/

section ErgodicConvergence

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] [MeasurableMul₂ G]
  {m : Measure G} [m.IsHaarMeasure] [m.Regular]
  [MeasurableSpace X] [MulAction G X] [MeasurableSMul₂ G X]
  {μ : Measure X} [IsFiniteMeasure μ] [SMulInvariantMeasure G X μ]

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [BorelSpace G] [MeasurableMul₂ G]
  [m.Regular] [SMulInvariantMeasure G X μ] in
private lemma folnerAverage_ae_eq_self_of_forall_smul_ae_eq
    {F : ℕ → Set G} (hF : IsCompactLeftFolnerSeq m F)
    {f₀ : X → ℝ} (hf₀_meas : Measurable f₀)
    (hf₀_inv : ∀ g : G, (fun x ↦ f₀ (g • x)) =ᵐ[μ] f₀) :
    ∀ᵐ x ∂μ, ∀ n : ℕ, folnerAverage m (F n) f₀ x = f₀ x := by
  rw [ae_all_iff]
  intro n
  have hFn_top : m (F n) < ⊤ := (hF.isCompact n).measure_lt_top
  have : IsFiniteMeasure (m.restrict (F n)) := ⟨by simpa using hFn_top⟩
  let bad : Set (G × X) := {p | f₀ (p.1 • p.2) ≠ f₀ p.2}
  have hbad_meas : MeasurableSet bad := by
    have heq : bad = (fun p : G × X ↦ f₀ (p.1 • p.2) - f₀ p.2) ⁻¹' ({(0 : ℝ)}ᶜ) := by
      ext p
      simp [bad, sub_eq_zero]
    rw [heq]
    exact ((hf₀_meas.comp measurable_smul).sub (hf₀_meas.comp measurable_snd))
      (measurableSet_singleton (0 : ℝ)).compl
  have hprod_zero : ((m.restrict (F n)).prod μ) bad = 0 := by
    rw [Measure.prod_apply hbad_meas]
    have h0 : ∀ g : G, μ (Prod.mk g ⁻¹' bad) = 0 := fun g ↦ ae_iff.mp (hf₀_inv g)
    simp only [h0, lintegral_zero]
  have hsymm : ∫⁻ x, (m.restrict (F n)) {g | f₀ (g • x) ≠ f₀ x} ∂μ = 0 :=
    (Measure.prod_apply_symm (μ := m.restrict (F n)) (ν := μ) hbad_meas).symm.trans hprod_zero
  have hae_slice : ∀ᵐ x ∂μ, (m.restrict (F n)) {g | f₀ (g • x) ≠ f₀ x} = 0 :=
    (lintegral_eq_zero_iff (measurable_measure_prodMk_right hbad_meas)).mp hsymm
  filter_upwards [hae_slice] with x hx
  have hcongr : (fun g ↦ f₀ (g • x)) =ᵐ[m.restrict (F n)] fun _ ↦ f₀ x := ae_iff.mpr hx
  have hFn_real_pos : 0 < (m (F n)).toReal := hF.measure_toReal_pos n
  rw [folnerAverage_apply, integral_congr_ae hcongr, setIntegral_const, smul_eq_mul,
    Measure.real, ← mul_assoc, inv_mul_cancel₀ hFn_real_pos.ne', one_mul]

omit [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
  [BorelSpace G] [MeasurableMul₂ G] [m.IsHaarMeasure] [m.Regular] [IsFiniteMeasure μ]
  [SMulInvariantMeasure G X μ] in
private lemma coboundaryListSum_folnerAverage_eq {F : Set G} (hF_top : m F < ⊤)
    (l : List (G × SimpleFunc X ℝ)) (x : X) :
    folnerAverage m F (coboundaryListSum l) x =
      (l.map fun p ↦ folnerAverage m F (fun y ↦ p.2 y - p.2 (p.1 • y)) x).sum := by
  have : IsFiniteMeasure (m.restrict F) := ⟨by simpa using hF_top⟩
  induction l with
  | nil => simp [folnerAverage_apply, coboundaryListSum]
  | cons p l ih =>
      have hm_orb : Measurable (fun g : G ↦ g • x) :=
        measurable_smul.comp (measurable_id.prodMk measurable_const)
      have hp_int : IntegrableOn (fun g ↦ p.2 (g • x) - p.2 (p.1 • (g • x))) F m := by
        obtain ⟨M, hM⟩ := p.2.exists_forall_norm_le
        have hm_orb' : Measurable (fun g : G ↦ p.1 • (g • x)) :=
          measurable_smul.comp (measurable_const.prodMk hm_orb)
        have hmp : Measurable (fun g ↦ p.2 (g • x) - p.2 (p.1 • (g • x))) :=
          (p.2.measurable.comp hm_orb).sub (p.2.measurable.comp hm_orb')
        exact (MemLp.of_bound hmp.aestronglyMeasurable (M + M) (ae_of_all _ fun g ↦ by
          simpa [Real.norm_eq_abs] using (abs_sub _ _).trans (add_le_add
            (by simpa [Real.norm_eq_abs] using hM _)
            (by simpa [Real.norm_eq_abs] using hM _)))).integrable one_le_two
      have hl_int : IntegrableOn (fun g ↦ coboundaryListSum l (g • x)) F m := by
        obtain ⟨M, _, hM⟩ := exists_bound_coboundaryListSum l
        exact (MemLp.of_bound ((measurable_coboundaryListSum l).comp
          hm_orb).aestronglyMeasurable M (ae_of_all _ fun g ↦ by
          simpa [Real.norm_eq_abs] using hM _)).integrable one_le_two
      have hsum_fn : coboundaryListSum (p :: l) =
          (fun y ↦ p.2 y - p.2 (p.1 • y)) + coboundaryListSum l := by
        ext y; simp [coboundaryListSum, List.map_cons, List.sum_cons]
      rw [hsum_fn, folnerAverage_add hp_int hl_int, ih, List.map_cons, List.sum_cons]

omit [LocallyCompactSpace G] [MeasurableMul₂ G] [m.Regular] [IsFiniteMeasure μ]
  [SMulInvariantMeasure G X μ] in
private lemma coboundaryListSum_tendsto_zero {F : ℕ → Set G}
    (hF : IsCompactLeftFolnerSeq m F) (l : List (G × SimpleFunc X ℝ)) (x : X) :
    Tendsto (fun n ↦ folnerAverage m (F n) (coboundaryListSum l) x) atTop (𝓝 0) := by
  have heq : (fun n ↦ folnerAverage m (F n) (coboundaryListSum l) x) =
      fun n ↦ (l.map fun p ↦ folnerAverage m (F n) (fun y ↦ p.2 y - p.2 (p.1 • y)) x).sum :=
    funext fun n ↦ coboundaryListSum_folnerAverage_eq (hF.isCompact n).measure_lt_top l x
  rw [heq]
  clear heq
  induction l with
  | nil => simp
  | cons p l ih =>
      simp only [List.map_cons, List.sum_cons]
      obtain ⟨M, hM⟩ := p.2.exists_forall_norm_le
      have hp_t : Tendsto (fun n ↦ folnerAverage m (F n) (fun y ↦ p.2 y - p.2 (p.1 • y)) x)
          atTop (𝓝 0) :=
        tendsto_folnerAverage_coboundary hF p.1 p.2.measurable
          (fun y ↦ by simpa [Real.norm_eq_abs] using hM y) x
      simpa using hp_t.add ih

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [BorelSpace G]
  [MeasurableMul₂ G] [m.Regular] in
private lemma ae_forall_integrableOn_folner {F : ℕ → Set G}
    (hF : IsCompactLeftFolnerSeq m F) {f : X → ℝ} (hf : Integrable f μ) :
    ∀ᵐ x ∂μ, ∀ n : ℕ, IntegrableOn (fun g ↦ f (g • x)) (F n) m := by
  rw [ae_all_iff]
  intro n
  have : IsFiniteMeasure (m.restrict (F n)) := ⟨by simpa using (hF.isCompact n).measure_lt_top⟩
  exact (integrable_prod_smul (hF.isCompact n).measure_lt_top hf).prod_left_ae

private lemma folnerAverage_maximal_ineq_iUnion
    {F : ℕ → Set G} (hF : IsCompactLeftFolnerSeq m F)
    {C : ℝ≥0} (hC : ∀ n : ℕ, m (⋃ k < n, (F k)⁻¹ * F n) ≤ (C : ℝ≥0∞) * m (F n))
    {lam : ℝ} (hlam : 0 < lam) {f : X → ℝ} (hf : Integrable f μ) :
    μ {x | ∃ k : ℕ, lam < folnerAverage m (F k) (fun y ↦ |f y|) x} ≤
      ENNReal.ofReal (((12 + 4 * (C : ℝ)) / lam) * ∫ x, |f x| ∂μ) := by
  let S : ℕ → Set X := fun N ↦ {x | ∃ k ≤ N, lam < folnerAverage m (F k) (fun y ↦ |f y|) x}
  have hunion : {x | ∃ k : ℕ, lam < folnerAverage m (F k) (fun y ↦ |f y|) x} = ⋃ N, S N := by
    ext x
    simp only [Set.mem_ofPred_eq, mem_iUnion, S]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, k, le_rfl, hk⟩, fun ⟨_, k, _, hk⟩ ↦ ⟨k, hk⟩⟩
  have hmono : Monotone S := fun a b hab x ⟨k, hk, hgt⟩ ↦ ⟨k, hk.trans hab, hgt⟩
  rw [hunion, hmono.measure_iUnion]
  exact iSup_le fun N ↦ folnerAverage_maximal_ineq hF hC N hlam hf

private lemma cauchySeq_folnerAverage_ae
    {F : ℕ → Set G} (hF : IsCompactLeftFolnerSeq m F) (hT : IsTemperedSeq m F)
    {f : X → ℝ} (hf : Integrable f μ) :
    ∀ᵐ x ∂μ, CauchySeq (fun n ↦ folnerAverage m (F n) f x) := by
  obtain ⟨C, _, hC⟩ := hT
  have h_eps : ∀ k : ℕ,
      ∀ᵐ x ∂μ, ∃ N : ℕ, ∀ m₁ ≥ N, ∀ n₁ ≥ N,
        |folnerAverage m (F m₁) f x - folnerAverage m (F n₁) f x| ≤ 1 / ((k : ℝ) + 1) := by
    intro k
    let ε : ℝ := 1 / ((k : ℝ) + 1)
    have hε : 0 < ε := by positivity
    let bad : Set X := {x | ¬ ∃ N : ℕ, ∀ m₁ ≥ N, ∀ n₁ ≥ N,
      |folnerAverage m (F m₁) f x - folnerAverage m (F n₁) f x| ≤ ε}
    change μ bad = 0
    refine le_antisymm ?_ bot_le
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    have hη_r : 0 < η.toReal ∨ η = ⊤ := by
      rcases eq_or_ne η ⊤ with rfl | htop
      · exact Or.inr rfl
      · exact Or.inl (ENNReal.toReal_pos hη.ne' htop)
    rcases hη_r with hη_pos | rfl
    · let K : ℝ := (12 + 4 * (C : ℝ)) / (ε / 4) + 1
      have hK_pos : 0 < K := by positivity
      have hK_ge : (12 + 4 * (C : ℝ)) / (ε / 4) ≤ K := by dsimp [K]; linarith
      let δ : ℝ := η.toReal / K
      have hδ_pos : 0 < δ := div_pos hη_pos hK_pos
      obtain ⟨f₀, l, r, hf₀_meas, hf₀_int, hf₀_inv, hdecomp, hr_int, hr_L1⟩ :=
        exists_invariant_coboundary_decomp (G := G) (μ := μ) hf hδ_pos
      let w := coboundaryListSum l
      have hw_int : Integrable w μ :=
        (coboundaryListSum_memLp μ l).integrable one_le_two
      have hN₀ : ∀ᵐ x ∂μ, (∀ n, IntegrableOn (fun g ↦ f₀ (g • x)) (F n) m) ∧
          (∀ n, IntegrableOn (fun g ↦ w (g • x)) (F n) m) ∧
          (∀ n, IntegrableOn (fun g ↦ r (g • x)) (F n) m) ∧
          (∀ n, folnerAverage m (F n) f₀ x = f₀ x) := by
        filter_upwards [ae_forall_integrableOn_folner hF hf₀_int,
          ae_forall_integrableOn_folner hF hw_int,
          ae_forall_integrableOn_folner hF hr_int,
          folnerAverage_ae_eq_self_of_forall_smul_ae_eq hF hf₀_meas hf₀_inv] with x h1 h2 h3 h4
        exact ⟨h1, h2, h3, h4⟩
      let N₀ : Set X := {x | ¬ ((∀ n, IntegrableOn (fun g ↦ f₀ (g • x)) (F n) m) ∧
          (∀ n, IntegrableOn (fun g ↦ w (g • x)) (F n) m) ∧
          (∀ n, IntegrableOn (fun g ↦ r (g • x)) (F n) m) ∧
          (∀ n, folnerAverage m (F n) f₀ x = f₀ x))}
      have hN₀_zero : μ N₀ = 0 := ae_iff.mp hN₀
      let E : Set X := {x | ∃ n : ℕ, ε / 4 < folnerAverage m (F n) (fun y ↦ |r y|) x}
      have hsub : bad ⊆ N₀ ∪ E := by
        intro x hx
        by_cases hx0 : x ∈ N₀
        · exact Or.inl hx0
        · refine Or.inr ?_
          by_contra hnotE
          have hgood : (∀ n, IntegrableOn (fun g ↦ f₀ (g • x)) (F n) m) ∧
              (∀ n, IntegrableOn (fun g ↦ w (g • x)) (F n) m) ∧
              (∀ n, IntegrableOn (fun g ↦ r (g • x)) (F n) m) ∧
              (∀ n, folnerAverage m (F n) f₀ x = f₀ x) := not_not.mp hx0
          have hr_le : ∀ n, |folnerAverage m (F n) r x| ≤ ε / 4 := fun n ↦ by
            have hle1 : |folnerAverage m (F n) r x| ≤
                folnerAverage m (F n) (fun y ↦ |r y|) x := abs_folnerAverage_le m (F n) r x
            have hle2 : folnerAverage m (F n) (fun y ↦ |r y|) x ≤ ε / 4 :=
              not_lt.mp fun hgt ↦ hnotE ⟨n, hgt⟩
            exact hle1.trans hle2
          have hw_t : Tendsto (fun n ↦ folnerAverage m (F n) w x) atTop (𝓝 0) :=
            coboundaryListSum_tendsto_zero hF l x
          obtain ⟨N, hN⟩ := eventually_atTop.mp (hw_t.eventually
            (Metric.ball_mem_nhds 0 (by positivity : 0 < ε / 4)))
          apply hx
          refine ⟨N, fun m₁ hm₁ n₁ hn₁ ↦ ?_⟩
          have havg_eq : ∀ n, folnerAverage m (F n) f x =
              f₀ x + folnerAverage m (F n) w x + folnerAverage m (F n) r x := fun n ↦ by
            have hf_eq : f = (f₀ + w) + r := funext hdecomp
            have h12 := (hgood.1 n).add (hgood.2.1 n)
            rw [hf_eq, folnerAverage_add h12 (hgood.2.2.1 n),
              folnerAverage_add (hgood.1 n) (hgood.2.1 n), hgood.2.2.2 n]
          have hm_w : |folnerAverage m (F m₁) w x| < ε / 4 := by
            simpa [Real.dist_eq] using hN m₁ hm₁
          have hn_w : |folnerAverage m (F n₁) w x| < ε / 4 := by
            simpa [Real.dist_eq] using hN n₁ hn₁
          rw [havg_eq m₁, havg_eq n₁]
          have hdiff : (f₀ x + folnerAverage m (F m₁) w x + folnerAverage m (F m₁) r x) -
              (f₀ x + folnerAverage m (F n₁) w x + folnerAverage m (F n₁) r x) =
              (folnerAverage m (F m₁) w x - folnerAverage m (F n₁) w x) +
                (folnerAverage m (F m₁) r x - folnerAverage m (F n₁) r x) := by ring
          rw [hdiff]
          calc |(folnerAverage m (F m₁) w x - folnerAverage m (F n₁) w x) +
                (folnerAverage m (F m₁) r x - folnerAverage m (F n₁) r x)|
              ≤ |folnerAverage m (F m₁) w x - folnerAverage m (F n₁) w x| +
                  |folnerAverage m (F m₁) r x - folnerAverage m (F n₁) r x| := abs_add_le _ _
            _ ≤ (|folnerAverage m (F m₁) w x| + |folnerAverage m (F n₁) w x|) +
                  (|folnerAverage m (F m₁) r x| + |folnerAverage m (F n₁) r x|) :=
                add_le_add (abs_sub _ _) (abs_sub _ _)
            _ ≤ (ε / 4 + ε / 4) + (ε / 4 + ε / 4) := by linarith [hr_le m₁, hr_le n₁]
            _ = ε := by ring
      have hE_le : μ E ≤ η := by
        have hm := folnerAverage_maximal_ineq_iUnion hF hC (by positivity : 0 < ε / 4) hr_int
        have hreal : ((12 + 4 * (C : ℝ)) / (ε / 4)) * ∫ x, |r x| ∂μ ≤ η.toReal := by
          calc ((12 + 4 * (C : ℝ)) / (ε / 4)) * ∫ x, |r x| ∂μ
              ≤ K * δ := mul_le_mul hK_ge hr_L1.le
                (integral_nonneg fun _ ↦ abs_nonneg _) hK_pos.le
            _ = η.toReal := mul_div_cancel₀ η.toReal hK_pos.ne'
        calc μ E ≤ ENNReal.ofReal (((12 + 4 * (C : ℝ)) / (ε / 4)) * ∫ x, |r x| ∂μ) := hm
          _ ≤ ENNReal.ofReal η.toReal := ENNReal.ofReal_le_ofReal hreal
          _ ≤ η := ENNReal.ofReal_toReal_le
      calc μ bad ≤ μ (N₀ ∪ E) := measure_mono hsub
        _ ≤ μ N₀ + μ E := measure_union_le _ _
        _ = μ E := by rw [hN₀_zero, zero_add]
        _ ≤ η := hE_le
        _ = 0 + η := (zero_add η).symm
    · simp
  rw [← ae_all_iff] at h_eps
  filter_upwards [h_eps] with x hx
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := hx k
  exact ⟨N, fun m₁ hm₁ n₁ hn₁ ↦
    (show dist (folnerAverage m (F m₁) f x) (folnerAverage m (F n₁) f x) ≤ 1 / ((k : ℝ) + 1) from
      by simpa [Real.dist_eq] using hN m₁ hm₁ n₁ hn₁).trans_lt hk⟩

omit [LocallyCompactSpace G] [MeasurableMul₂ G] [m.Regular] in
private lemma tendsto_integral_abs_folnerAverage_coboundaryListSum
    {F : ℕ → Set G} (hF : IsCompactLeftFolnerSeq m F) (l : List (G × SimpleFunc X ℝ)) :
    Tendsto (fun n ↦ ∫ x, |folnerAverage m (F n) (coboundaryListSum l) x| ∂μ) atTop (𝓝 0) := by
  let w := coboundaryListSum l
  have hw_int : Integrable w μ := (coboundaryListSum_memLp μ l).integrable one_le_two
  obtain ⟨M, _, hM⟩ := exists_bound_coboundaryListSum l
  have ht := tendsto_integral_of_dominated_convergence (fun _ ↦ M)
    (fun n ↦ continuous_abs.comp_aestronglyMeasurable
      (integrable_folnerAverage (hF.isCompact n).isClosed.measurableSet
        (hF.isCompact n).measure_lt_top hw_int).1.aestronglyMeasurable)
    (integrable_const M)
    (fun n ↦ Eventually.of_forall fun x ↦ by
      have : IsFiniteMeasure (m.restrict (F n)) :=
        ⟨by simpa using (hF.isCompact n).measure_lt_top⟩
      have hm_orb : Measurable (fun g : G ↦ g • x) :=
        measurable_smul.comp (measurable_id.prodMk measurable_const)
      have hle := (abs_folnerAverage_le m (F n) w x).trans
        (folnerAverage_mono (hF.isCompact n).isClosed.measurableSet
          ((MemLp.of_bound ((continuous_abs.measurable.comp (measurable_coboundaryListSum l)).comp
            hm_orb).aestronglyMeasurable M (ae_of_all _ fun g ↦ by
            simpa [Real.norm_eq_abs] using hM (g • x))).integrable one_le_two)
          (integrableOn_const (hs := (hF.isCompact n).measure_lt_top.ne)) (fun y ↦ hM y))
      rw [folnerAverage_const (hF.measure_pos n) (hF.measure_ne_top n) M x] at hle
      simpa [Real.norm_eq_abs] using hle)
    (Eventually.of_forall fun x ↦ by simpa using (coboundaryListSum_tendsto_zero hF l x).abs)
  simpa using ht

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableMul₂ G] [m.Regular] in
private lemma norm_toL1_folnerAverage_sub_le
    {F : ℕ → Set G} (hF : IsCompactLeftFolnerSeq m F) {f f₀ r : X → ℝ}
    {l : List (G × SimpleFunc X ℝ)} (hf₀_meas : Measurable f₀) (hf₀_int : Integrable f₀ μ)
    (hf₀_inv : ∀ g : G, (fun x ↦ f₀ (g • x)) =ᵐ[μ] f₀)
    (hdecomp : ∀ x, f x = f₀ x + coboundaryListSum l x + r x) (hr_int : Integrable r μ)
    (havg_int : ∀ n : ℕ, Integrable (folnerAverage m (F n) f) μ) (n : ℕ) :
    ‖(havg_int n).toL1 (folnerAverage m (F n) f) - hf₀_int.toL1 f₀‖ ≤
      ∫ x, |folnerAverage m (F n) (coboundaryListSum l) x| ∂μ + ∫ x, |r x| ∂μ := by
  let w := coboundaryListSum l
  have hw_int : Integrable w μ := (coboundaryListSum_memLp μ l).integrable one_le_two
  have hae_split : folnerAverage m (F n) f =ᵐ[μ]
      f₀ + folnerAverage m (F n) w + folnerAverage m (F n) r := by
    have hf0 := folnerAverage_ae_eq_self_of_forall_smul_ae_eq hF hf₀_meas hf₀_inv
    filter_upwards [ae_forall_integrableOn_folner hF hf₀_int,
      ae_forall_integrableOn_folner hF hw_int,
      ae_forall_integrableOn_folner hF hr_int, hf0] with x h1 h2 h3 h4
    have hf_eq : f = (f₀ + w) + r := funext hdecomp
    simp only [Pi.add_apply]
    rw [hf_eq, folnerAverage_add ((h1 n).add (h2 n)) (h3 n),
      folnerAverage_add (h1 n) (h2 n), h4 n]
  have hwr := (havg_int n).sub hf₀_int
  have hw_avg := (integrable_folnerAverage (hF.isCompact n).isClosed.measurableSet
    ((hF.isCompact n).measure_lt_top (μ := m)) hw_int).1
  have hr_avg := (integrable_folnerAverage (hF.isCompact n).isClosed.measurableSet
    ((hF.isCompact n).measure_lt_top (μ := m)) hr_int).1
  have hcongr : (fun x ↦ |folnerAverage m (F n) f x - f₀ x|) =ᵐ[μ]
      fun x ↦ |folnerAverage m (F n) w x + folnerAverage m (F n) r x| := by
    filter_upwards [hae_split] with x hx
    simp only [Pi.add_apply] at hx
    rw [hx]; ring_nf
  calc ‖(havg_int n).toL1 (folnerAverage m (F n) f) - hf₀_int.toL1 f₀‖
      = ∫ x, |folnerAverage m (F n) f x - f₀ x| ∂μ := by
          rw [← Integrable.toL1_sub, Integrable.norm_toL1_eq_lintegral_eNorm _ hwr,
            ← ofReal_integral_norm_eq_lintegral_eNorm hwr,
            ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
          simp [Real.norm_eq_abs]
    _ = ∫ x, |folnerAverage m (F n) w x + folnerAverage m (F n) r x| ∂μ :=
          integral_congr_ae hcongr
    _ ≤ ∫ x, |folnerAverage m (F n) w x| + |folnerAverage m (F n) r x| ∂μ :=
          integral_mono (hw_avg.add hr_avg).abs (hw_avg.abs.add hr_avg.abs)
            (fun x ↦ abs_add_le _ _)
    _ = (∫ x, |folnerAverage m (F n) w x| ∂μ) + ∫ x, |folnerAverage m (F n) r x| ∂μ :=
          integral_add hw_avg.abs hr_avg.abs
    _ ≤ (∫ x, |folnerAverage m (F n) w x| ∂μ) + ∫ x, |r x| ∂μ :=
          add_le_add le_rfl (integrable_folnerAverage (hF.isCompact n).isClosed.measurableSet
            (hF.isCompact n).measure_lt_top hr_int).2

private lemma tendsto_folnerAverage_L1_and_ae
    {F : ℕ → Set G} (hF : IsCompactLeftFolnerSeq m F) (hT : IsTemperedSeq m F)
    {f : X → ℝ} (hf : Integrable f μ) :
    let fbar : X → ℝ := fun x ↦ limUnder atTop (fun n ↦ folnerAverage m (F n) f x)
    Integrable fbar μ ∧
      (∫ y, fbar y ∂μ = ∫ y, f y ∂μ) ∧
      (∀ g : G, (fun x ↦ fbar (g • x)) =ᵐ[μ] fbar) ∧
      ∀ᵐ x ∂μ, Tendsto (fun n ↦ folnerAverage m (F n) f x) atTop (𝓝 (fbar x)) := by
  intro fbar
  have hae_conv : ∀ᵐ x ∂μ, Tendsto (fun n ↦ folnerAverage m (F n) f x) atTop (𝓝 (fbar x)) := by
    filter_upwards [cauchySeq_folnerAverage_ae hF hT hf] with x hx
    exact hx.tendsto_limUnder
  have havg_int : ∀ n : ℕ, Integrable (folnerAverage m (F n) f) μ := fun n ↦
    (integrable_folnerAverage (hF.isCompact n).isClosed.measurableSet
      (hF.isCompact n).measure_lt_top hf).1
  let avgL1 : ℕ → Lp ℝ 1 μ := fun n ↦ (havg_int n).toL1 (folnerAverage m (F n) f)
  have hcauchy_L1 : CauchySeq avgL1 := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨f₀, l, r, hf₀_meas, hf₀_int, hf₀_inv, hdecomp, hr_int, hr_L1⟩ :=
      exists_invariant_coboundary_decomp (G := G) (μ := μ) hf (δ := ε / 4) (by positivity)
    have hw_L1_t := tendsto_integral_abs_folnerAverage_coboundaryListSum (μ := μ) hF l
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hw_L1_t.eventually
      (Metric.ball_mem_nhds 0 (by positivity : 0 < ε / 4)))
    refine ⟨N, fun m₁ hm₁ n₁ hn₁ ↦ ?_⟩
    have hnorm_sub : ∀ n, ‖avgL1 n - hf₀_int.toL1 f₀‖ ≤
        ∫ x, |folnerAverage m (F n) (coboundaryListSum l) x| ∂μ + ∫ x, |r x| ∂μ := fun n ↦
      norm_toL1_folnerAverage_sub_le hF hf₀_meas hf₀_int hf₀_inv hdecomp hr_int havg_int n
    have hm_w : ∫ x, |folnerAverage m (F m₁) (coboundaryListSum l) x| ∂μ < ε / 4 := by
      have h := hN m₁ hm₁
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at h
      exact h
    have hn_w : ∫ x, |folnerAverage m (F n₁) (coboundaryListSum l) x| ∂μ < ε / 4 := by
      have h := hN n₁ hn₁
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at h
      exact h
    rw [dist_eq_norm]
    calc ‖avgL1 m₁ - avgL1 n₁‖
        = ‖(avgL1 m₁ - hf₀_int.toL1 f₀) - (avgL1 n₁ - hf₀_int.toL1 f₀)‖ := by
            congr 1; abel
      _ ≤ ‖avgL1 m₁ - hf₀_int.toL1 f₀‖ + ‖avgL1 n₁ - hf₀_int.toL1 f₀‖ := norm_sub_le _ _
      _ < (ε / 4 + ε / 4) + (ε / 4 + ε / 4) := by
            linarith [hnorm_sub m₁, hnorm_sub n₁]
      _ = ε := by ring
  obtain ⟨g_L1, hg_L1⟩ := cauchySeq_tendsto_of_complete hcauchy_L1
  have hsub_ae : ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ x ∂μ, Tendsto (fun n ↦ (avgL1 (φ n) : X → ℝ) x) atTop (𝓝 ((g_L1 : X → ℝ) x)) :=
    (tendstoInMeasure_of_tendsto_Lp hg_L1).exists_seq_tendsto_ae
  obtain ⟨φ, hφ_mono, hφ_ae⟩ := hsub_ae
  have hφ_avg_ae : ∀ n, (avgL1 (φ n) : X → ℝ) =ᵐ[μ] folnerAverage m (F (φ n)) f := fun n ↦
    (havg_int (φ n)).coeFn_toL1
  have hfbar_ae_g : fbar =ᵐ[μ] (g_L1 : X → ℝ) := by
    have h_all := ae_all_iff.mpr hφ_avg_ae
    filter_upwards [hae_conv, hφ_ae, h_all] with x hx_conv hx_φ hx_eq
    have hx_sub : Tendsto (fun n ↦ (avgL1 (φ n) : X → ℝ) x) atTop (𝓝 (fbar x)) :=
      (hx_conv.comp hφ_mono.tendsto_atTop).congr fun n ↦ (hx_eq n).symm
    exact tendsto_nhds_unique hx_sub hx_φ
  have hfbar_int : Integrable fbar μ :=
    (L1.integrable_coeFn g_L1).congr hfbar_ae_g.symm
  have hfbar_toL1 : hfbar_int.toL1 fbar = g_L1 := by
    apply Lp.ext
    exact hfbar_int.coeFn_toL1.trans hfbar_ae_g
  have hint_eq : ∫ y, fbar y ∂μ = ∫ y, f y ∂μ := by
    have h_t : Tendsto (fun n ↦ ∫ y, folnerAverage m (F n) f y ∂μ) atTop (𝓝 (∫ y, fbar y ∂μ)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hg_L1 ε hε
      refine ⟨N, fun n hn ↦ ?_⟩
      have hsub := (havg_int n).sub hfbar_int
      have hnorm_sub_eq : ∫ y, |folnerAverage m (F n) f y - fbar y| ∂μ = ‖avgL1 n - g_L1‖ := by
        change _ = ‖(havg_int n).toL1 (folnerAverage m (F n) f) - g_L1‖
        rw [← hfbar_toL1, ← Integrable.toL1_sub,
          Integrable.norm_toL1_eq_lintegral_eNorm _ hsub,
          ← ofReal_integral_norm_eq_lintegral_eNorm hsub,
          ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
        simp [Real.norm_eq_abs]
      calc dist (∫ y, folnerAverage m (F n) f y ∂μ) (∫ y, fbar y ∂μ)
          = |∫ y, (folnerAverage m (F n) f y - fbar y) ∂μ| := by
              rw [Real.dist_eq, ← integral_sub (havg_int n) hfbar_int]
        _ ≤ ∫ y, |folnerAverage m (F n) f y - fbar y| ∂μ := by
              simpa [Real.norm_eq_abs] using
                norm_integral_le_integral_norm (fun y ↦ folnerAverage m (F n) f y - fbar y)
        _ = ‖avgL1 n - g_L1‖ := hnorm_sub_eq
        _ < ε := by simpa [dist_eq_norm] using hN n hn
    have hconst : (fun n ↦ ∫ y, folnerAverage m (F n) f y ∂μ) = fun _ ↦ ∫ y, f y ∂μ :=
      funext fun n ↦ integral_folnerAverage (hF.isCompact n).isClosed.measurableSet
        (hF.measure_pos n) (hF.isCompact n).measure_lt_top hf
    rw [hconst] at h_t
    exact tendsto_nhds_unique h_t tendsto_const_nhds
  have hfbar_inv : ∀ g : G, (fun x ↦ fbar (g • x)) =ᵐ[μ] fbar := fun g ↦ by
    have hmp := measurePreserving_smul g μ
    have hfbar_g_int : Integrable (fun x ↦ fbar (g • x)) μ :=
      hmp.integrable_comp_of_integrable hfbar_int
    have hint_zero : ∫ x, |fbar (g • x) - fbar x| ∂μ = 0 := by
      refine le_antisymm ?_ (integral_nonneg fun _ ↦ abs_nonneg _)
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      obtain ⟨f₀, l, r, hf₀_meas, hf₀_int, hf₀_inv, hdecomp, hr_int, hr_L1⟩ :=
        exists_invariant_coboundary_decomp (G := G) (μ := μ) hf (δ := ε / 4) (by positivity)
      have hw_L1_t := tendsto_integral_abs_folnerAverage_coboundaryListSum (μ := μ) hF l
      have hnorm_sub : ∀ n, ‖avgL1 n - hf₀_int.toL1 f₀‖ ≤
          ∫ x, |folnerAverage m (F n) (coboundaryListSum l) x| ∂μ + ∫ x, |r x| ∂μ := fun n ↦
        norm_toL1_folnerAverage_sub_le hF hf₀_meas hf₀_int hf₀_inv hdecomp hr_int havg_int n
      have h_t_norm : Tendsto (fun n ↦ ‖avgL1 n - hf₀_int.toL1 f₀‖) atTop
          (𝓝 ‖g_L1 - hf₀_int.toL1 f₀‖) :=
        (hg_L1.sub tendsto_const_nhds).norm
      have h_t_rhs : Tendsto (fun n ↦
          ∫ x, |folnerAverage m (F n) (coboundaryListSum l) x| ∂μ + ∫ x, |r x| ∂μ)
          atTop (𝓝 (0 + ∫ x, |r x| ∂μ)) := hw_L1_t.add tendsto_const_nhds
      have hdist_f₀ : ∫ x, |fbar x - f₀ x| ∂μ ≤ ∫ x, |r x| ∂μ := by
        have hle := le_of_tendsto_of_tendsto h_t_norm h_t_rhs (Eventually.of_forall hnorm_sub)
        rw [zero_add] at hle
        have hsub := hfbar_int.sub hf₀_int
        have heq : ‖g_L1 - hf₀_int.toL1 f₀‖ = ∫ x, |fbar x - f₀ x| ∂μ := by
          rw [← hfbar_toL1, ← Integrable.toL1_sub,
            Integrable.norm_toL1_eq_lintegral_eNorm _ hsub,
            ← ofReal_integral_norm_eq_lintegral_eNorm hsub,
            ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
          simp [Real.norm_eq_abs]
        rwa [← heq]
      have hf₀_g_int : Integrable (fun x ↦ f₀ (g • x)) μ :=
        hmp.integrable_comp_of_integrable hf₀_int
      have htri : ∀ x, |fbar (g • x) - fbar x| ≤
          |fbar (g • x) - f₀ (g • x)| + |f₀ (g • x) - f₀ x| + |f₀ x - fbar x| := fun x ↦ by
        calc |fbar (g • x) - fbar x|
            = |(fbar (g • x) - f₀ (g • x)) + (f₀ (g • x) - f₀ x) + (f₀ x - fbar x)| := by
                congr 1; ring
          _ ≤ |(fbar (g • x) - f₀ (g • x)) + (f₀ (g • x) - f₀ x)| + |f₀ x - fbar x| :=
                abs_add_le _ _
          _ ≤ |fbar (g • x) - f₀ (g • x)| + |f₀ (g • x) - f₀ x| + |f₀ x - fbar x| :=
                add_le_add (abs_add_le _ _) le_rfl
      have hmid_zero : ∫ x, |f₀ (g • x) - f₀ x| ∂μ = 0 :=
        integral_eq_zero_of_ae ((hf₀_inv g).mono fun x hx ↦ by simp [hx])
      have hshift_eq : ∫ x, |fbar (g • x) - f₀ (g • x)| ∂μ = ∫ x, |fbar x - f₀ x| ∂μ := by
        rw [← integral_map (f := fun y ↦ |fbar y - f₀ y|)
          (measurable_const_smul g).aemeasurable
          (((hfbar_int.sub hf₀_int).abs.aestronglyMeasurable).mono_ac
            hmp.map_eq.absolutelyContinuous), hmp.map_eq]
      have hrhs_int : Integrable (fun x ↦
          |fbar (g • x) - f₀ (g • x)| + |f₀ (g • x) - f₀ x| + |f₀ x - fbar x|) μ :=
        ((hfbar_g_int.sub hf₀_g_int).abs.add (hf₀_g_int.sub hf₀_int).abs).add
          (hf₀_int.sub hfbar_int).abs
      exact (calc ∫ x, |fbar (g • x) - fbar x| ∂μ
          ≤ ∫ x, (|fbar (g • x) - f₀ (g • x)| + |f₀ (g • x) - f₀ x| + |f₀ x - fbar x|) ∂μ :=
            integral_mono (hfbar_g_int.sub hfbar_int).abs hrhs_int htri
        _ = (∫ x, |fbar (g • x) - f₀ (g • x)| ∂μ) + (∫ x, |f₀ (g • x) - f₀ x| ∂μ) +
              ∫ x, |f₀ x - fbar x| ∂μ := by
            rw [integral_add (f := fun x ↦ |fbar (g • x) - f₀ (g • x)| + |f₀ (g • x) - f₀ x|)
                (g := fun x ↦ |f₀ x - fbar x|)
                ((hfbar_g_int.sub hf₀_g_int).abs.add (hf₀_g_int.sub hf₀_int).abs)
                (hf₀_int.sub hfbar_int).abs,
              integral_add (f := fun x ↦ |fbar (g • x) - f₀ (g • x)|)
                (g := fun x ↦ |f₀ (g • x) - f₀ x|)
                (hfbar_g_int.sub hf₀_g_int).abs (hf₀_g_int.sub hf₀_int).abs]
        _ = 2 * ∫ x, |fbar x - f₀ x| ∂μ := by
            rw [hshift_eq, hmid_zero, add_zero,
              show (fun x ↦ |f₀ x - fbar x|) = fun x ↦ |fbar x - f₀ x| from
                funext fun x ↦ abs_sub_comm _ _,
              two_mul]
        _ ≤ 2 * ∫ x, |r x| ∂μ := mul_le_mul_of_nonneg_left hdist_f₀ (by norm_num)
        _ < 2 * (ε / 4) := mul_lt_mul_of_pos_left hr_L1 (by norm_num)
        _ ≤ ε := by linarith).le
    have hae0 : (fun x ↦ |fbar (g • x) - fbar x|) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ abs_nonneg _)
        (hfbar_g_int.sub hfbar_int).abs).mp hint_zero
    filter_upwards [hae0] with x hx
    exact sub_eq_zero.mp (abs_eq_zero.mp hx)
  exact ⟨hfbar_int, hint_eq, hfbar_inv, hae_conv⟩

/-- **Lindenstrauss pointwise ergodic theorem (general measure-preserving form)**: for any
tempered compact left Følner sequence `(F n)` on a locally compact Borel group `G` acting
measurably and measure-preservingly on a finite measure space `(X, μ)`, and any `f ∈ L¹(μ)`,
there exists a `G`-a.e.-invariant integrable limit `f̄ : X → ℝ` with `∫ f̄ ∂μ = ∫ f ∂μ` such that
`folnerAverage m (F n) f x → f̄ x` for `μ`-almost every `x : X`. -/
theorem tendsto_folnerAverage_ae_of_isTemperedSeq
    {F : ℕ → Set G} (hF : IsCompactLeftFolnerSeq m F) (hT : IsTemperedSeq m F)
    {f : X → ℝ} (hf : Integrable f μ) :
    ∃ fbar : X → ℝ, Integrable fbar μ ∧
      (∀ g : G, (fun x ↦ fbar (g • x)) =ᵐ[μ] fbar) ∧
      ∫ x, fbar x ∂μ = ∫ x, f x ∂μ ∧
      ∀ᵐ x ∂μ, Tendsto (fun n ↦ folnerAverage m (F n) f x) atTop (𝓝 (fbar x)) := by
  have h := tendsto_folnerAverage_L1_and_ae hF hT hf
  exact ⟨fun x ↦ limUnder atTop (fun n ↦ folnerAverage m (F n) f x),
    h.1, h.2.2.1, h.2.1, h.2.2.2⟩

end ErgodicConvergence

section ErgodicSMulConvergence

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] [MeasurableMul₂ G]
  {m : Measure G} [m.IsHaarMeasure] [m.Regular]
  [MeasurableSpace X] [MulAction G X] [MeasurableSMul₂ G X]
  {μ : Measure X} [IsFiniteMeasure μ]

/-- **Lindenstrauss pointwise ergodic theorem (ergodic finite-measure form)**: if in addition the
action `G ↷ (X, μ)` is ergodic (`[ErgodicSMul G X μ]`), then for every `f ∈ L¹(μ)`,
`folnerAverage m (F n) f x → ⨍ y, f y ∂μ` for `μ`-almost every `x : X`. -/
theorem tendsto_folnerAverage_ae_of_ergodicSMul [ErgodicSMul G X μ]
    {F : ℕ → Set G} (hF : IsCompactLeftFolnerSeq m F) (hT : IsTemperedSeq m F)
    {f : X → ℝ} (hf : Integrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ folnerAverage m (F n) f x) atTop (𝓝 (⨍ y, f y ∂μ)) := by
  rcases eq_or_ne μ 0 with rfl | hμ0
  · simp
  · have hμ_univ0 : μ Set.univ ≠ 0 := by
      intro h0
      exact hμ0 (Measure.measure_univ_eq_zero.mp h0)
    have hX : Nonempty X := by
      by_contra hne
      rw [not_nonempty_iff] at hne
      exact hμ0 (Measure.eq_zero_of_isEmpty μ)
    obtain ⟨fbar, hfbar_int, hfbar_inv, hfbar_avg, hae⟩ :=
      tendsto_folnerAverage_ae_of_isTemperedSeq hF hT hf
    let g := hfbar_int.aestronglyMeasurable.mk fbar
    have hg_meas : Measurable g := hfbar_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    have hfg : fbar =ᵐ[μ] g := hfbar_int.aestronglyMeasurable.ae_eq_mk
    have hg_inv : ∀ γ : G, (fun x ↦ g (γ • x)) =ᵐ[μ] g := fun γ ↦ by
      have h1 : (fun x ↦ g (γ • x)) =ᵐ[μ] fun x ↦ fbar (γ • x) :=
        (measurePreserving_smul γ μ).quasiMeasurePreserving.ae_eq_comp hfg.symm
      exact h1.trans ((hfbar_inv γ).trans hfg)
    have hsep : ∃ c : ℝ, g =ᵐ[μ] const X c :=
      exists_eventuallyEq_const_of_forall_separating MeasurableSet fun U hU ↦ by
        have hev :=
          aeconst_of_forall_preimage_smul_ae_eq G (hg_meas hU).nullMeasurableSet fun γ ↦ by
            filter_upwards [hg_inv γ] with x hx
            simp [hx]
        rcases Filter.eventuallyEmptyOrUniv_iff.mp hev with h_in | h_out
        · exact Or.inl (h_in.mono fun x hx ↦ hx)
        · exact Or.inr (h_out.mono fun x hx ↦ hx)
    obtain ⟨c, hc⟩ := hsep
    have hfbar_c : fbar =ᵐ[μ] const X c := hfg.trans hc
    have hμ_pos : μ.real Set.univ ≠ 0 := by
      rw [Ne, measureReal_def, ENNReal.toReal_eq_zero_iff, not_or]
      exact ⟨hμ_univ0, measure_ne_top μ _⟩
    have hc_eq : c = ⨍ y, f y ∂μ := by
      have hint : ∫ y, f y ∂μ = μ.real Set.univ * c := by
        calc ∫ y, f y ∂μ = ∫ y, fbar y ∂μ := hfbar_avg.symm
          _ = ∫ y, c ∂μ := integral_congr_ae hfbar_c
          _ = μ.real Set.univ * c := by rw [integral_const, smul_eq_mul]
      rw [average_eq, smul_eq_mul, hint, inv_mul_cancel_left₀ hμ_pos]
    filter_upwards [hae, hfbar_c] with x hx hfx
    rwa [hfx, const_apply, hc_eq] at hx

/-- **Lindenstrauss pointwise ergodic theorem (ergodic probability-measure form)**: on an ergodic
probability space `(X, μ)`, `folnerAverage m (F n) f x → ∫ y, f y ∂μ` for `μ`-a.e. `x : X`. -/
theorem tendsto_folnerAverage_ae_of_ergodicSMul_prob [IsProbabilityMeasure μ] [ErgodicSMul G X μ]
    {F : ℕ → Set G} (hF : IsCompactLeftFolnerSeq m F) (hT : IsTemperedSeq m F)
    {f : X → ℝ} (hf : Integrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ folnerAverage m (F n) f x) atTop (𝓝 (∫ y, f y ∂μ)) := by
  simpa only [average_eq_integral] using tendsto_folnerAverage_ae_of_ergodicSMul hF hT hf

end ErgodicSMulConvergence

section DiscreteAndSubseq

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] [MeasurableMul₂ G]
  {m : Measure G} [m.IsHaarMeasure] [m.Regular]
  [MeasurableSpace X] [MulAction G X] [MeasurableSMul₂ G X]
  {μ : Measure X} [IsFiniteMeasure μ] [SMulInvariantMeasure G X μ]

/-- **Untempered Følner subsequence ergodic theorem**: every compact left Følner sequence `(F n)`
admits a strictly increasing subsequence `(F (φ n))` along which pointwise ergodic convergence holds
almost everywhere for any `f ∈ L¹(μ)`. -/
theorem exists_subseq_tendsto_folnerAverage_ae
    {F : ℕ → Set G} (hF : IsCompactLeftFolnerSeq m F) {f : X → ℝ} (hf : Integrable f μ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ fbar : X → ℝ, Integrable fbar μ ∧
        (∀ g : G, (fun x ↦ fbar (g • x)) =ᵐ[μ] fbar) ∧
        ∫ x, fbar x ∂μ = ∫ x, f x ∂μ ∧
        ∀ᵐ x ∂μ, Tendsto (fun n ↦ folnerAverage m (F (φ n)) f x) atTop (𝓝 (fbar x)) := by
  obtain ⟨φ, hφ_mono, hT⟩ := hF.exists_tempered_subseq
  have hF_sub : IsCompactLeftFolnerSeq m (F ∘ φ) := hF.comp_tendsto hφ_mono.tendsto_atTop
  obtain ⟨fbar, h1, h2, h3, h4⟩ := tendsto_folnerAverage_ae_of_isTemperedSeq hF_sub hT hf
  exact ⟨φ, hφ_mono, fbar, h1, h2, h3, h4⟩

private lemma discrete_count_isHaarMeasure {G₁ : Type*} [Group G₁] [TopologicalSpace G₁]
    [DiscreteTopology G₁] [MeasurableSpace G₁] [BorelSpace G₁] :
    (Measure.count : Measure G₁).IsHaarMeasure := by
  have hfin : IsFiniteMeasureOnCompacts (Measure.count : Measure G₁) :=
    ⟨fun _ hK ↦ (Measure.count_apply_lt_top).mpr hK.finite_of_discrete⟩
  have hmul : (Measure.count : Measure G₁).IsMulLeftInvariant := by
    refine ⟨fun g ↦ ?_⟩
    ext s _
    rw [Measure.map_apply (measurable_const_mul g) (isOpen_discrete s).measurableSet,
      Measure.count_apply (isOpen_discrete _).measurableSet,
      Measure.count_apply (isOpen_discrete s).measurableSet,
      show (g * ·) ⁻¹' s = (g⁻¹ * ·) '' s by
        ext x; exact ⟨fun hx ↦ ⟨g * x, hx, by simp⟩,
          fun ⟨y, hy, hyx⟩ ↦ by subst hyx; simpa using hy⟩,
      (mul_right_injective g⁻¹).encard_image s]
  have hop : (Measure.count : Measure G₁).IsOpenPosMeasure :=
    ⟨fun U _ hUne ↦ by
      obtain ⟨x, hx⟩ := hUne
      have h1 : (0 : ℝ≥0∞) < Measure.count ({x} : Set G₁) := by
        rw [Measure.count_singleton]
        exact one_pos
      exact (h1.trans_le (measure_mono (Set.singleton_subset_iff.mpr hx))).ne'⟩
  exact ⟨⟩

private lemma discrete_count_regular {G₁ : Type*} [TopologicalSpace G₁] [DiscreteTopology G₁]
    [MeasurableSpace G₁] [BorelSpace G₁] :
    (Measure.count : Measure G₁).Regular := by
  classical
  have hfin : IsFiniteMeasureOnCompacts (Measure.count : Measure G₁) :=
    ⟨fun _ hK ↦ (Measure.count_apply_lt_top).mpr hK.finite_of_discrete⟩
  have hout : (Measure.count : Measure G₁).OuterRegular :=
    ⟨fun A _ _ hA ↦ ⟨A, Set.Subset.rfl, isOpen_discrete A, hA⟩⟩
  refine ⟨fun U _ r hr ↦ ?_⟩
  by_cases hUfin : U.Finite
  · exact ⟨U, Set.Subset.rfl, hUfin.isCompact, hr⟩
  · have : Infinite U := Set.infinite_coe_iff.mpr hUfin
    have hr_top : r < ⊤ := hr.trans_le le_top
    obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hr_top.ne
    obtain ⟨Ksub, hKcard⟩ := Infinite.exists_subset_card_eq U N
    let Kf : Finset G₁ := Ksub.map ⟨Subtype.val, Subtype.coe_injective⟩
    refine ⟨(Kf : Set G₁), ?_, Kf.finite_toSet.isCompact, ?_⟩
    · intro x hx
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hx) with ⟨u, _, rfl⟩
      exact u.property
    · rw [Measure.count_apply_finset, Finset.card_map, hKcard]
      exact hN

private lemma folnerAverage_count_eq {G₁ X₁ : Type*} [MeasurableSpace G₁]
    [MeasurableSingletonClass G₁] [SMul G₁ X₁] (F : Finset G₁) (f : X₁ → ℝ) (x : X₁) :
    folnerAverage (Measure.count : Measure G₁) (F : Set G₁) f x =
      ((F.card : ℝ)⁻¹ * ∑ g ∈ F, f (g • x)) := by
  have h_int_on : IntegrableOn (fun g ↦ f (g • x)) (F : Set G₁) Measure.count := by
    rw [← (F : Set G₁).biUnion_of_singleton, integrableOn_finite_biUnion F.finite_toSet]
    exact fun _ _ ↦ integrableOn_singleton (hx := by simp)
  rw [folnerAverage_apply, Measure.count_apply_finset, ENNReal.toReal_natCast,
    setIntegral_finset F h_int_on]
  simp

/-- Discrete specialization of Lindenstrauss's pointwise ergodic theorem for counting measure on a
discrete group `G` and a tempered sequence of nonempty finite Følner subsets `(F n)`. -/
theorem tendsto_folnerAverage_count_ae_of_isTemperedSeq
    {G₁ X₁ : Type*} [Group G₁] [TopologicalSpace G₁] [DiscreteTopology G₁]
    [IsTopologicalGroup G₁] [MeasurableSpace G₁] [BorelSpace G₁] [MeasurableMul₂ G₁]
    [MeasurableSpace X₁] [MulAction G₁ X₁] [MeasurableSMul₂ G₁ X₁]
    {μ₁ : Measure X₁} [IsFiniteMeasure μ₁] [SMulInvariantMeasure G₁ X₁ μ₁]
    {F : ℕ → Finset G₁} (hF : IsCompactLeftFolnerSeq Measure.count (fun n ↦ (F n : Set G₁)))
    (hT : IsTemperedSeq Measure.count (fun n ↦ (F n : Set G₁)))
    {f : X₁ → ℝ} (hf : Integrable f μ₁) :
    ∃ fbar : X₁ → ℝ, Integrable fbar μ₁ ∧
      (∀ g : G₁, (fun x ↦ fbar (g • x)) =ᵐ[μ₁] fbar) ∧
      ∫ x, fbar x ∂μ₁ = ∫ x, f x ∂μ₁ ∧
      ∀ᵐ x ∂μ₁, Tendsto (fun n ↦ ((F n).card : ℝ)⁻¹ * ∑ g ∈ F n, f (g • x)) atTop
        (𝓝 (fbar x)) := by
  obtain ⟨fbar, h1, h2, h3, h4⟩ :=
    @tendsto_folnerAverage_ae_of_isTemperedSeq G₁ X₁ _ _ _ _ _ _ _ _ Measure.count
      discrete_count_isHaarMeasure discrete_count_regular _ _ _ μ₁ _ _ (fun n ↦ (F n : Set G₁))
      hF hT f hf
  refine ⟨fbar, h1, h2, h3, ?_⟩
  filter_upwards [h4] with x hx
  simpa only [folnerAverage_count_eq] using hx

/-- Discrete ergodic probability specialization of Lindenstrauss's pointwise ergodic theorem for
counting measure on a discrete group `G₁`. -/
theorem tendsto_folnerAverage_count_ae_of_ergodicSMul_prob
    {G₁ X₁ : Type*} [Group G₁] [TopologicalSpace G₁] [DiscreteTopology G₁]
    [IsTopologicalGroup G₁] [MeasurableSpace G₁] [BorelSpace G₁] [MeasurableMul₂ G₁]
    [MeasurableSpace X₁] [MulAction G₁ X₁] [MeasurableSMul₂ G₁ X₁]
    {μ₁ : Measure X₁} [IsProbabilityMeasure μ₁] [ErgodicSMul G₁ X₁ μ₁]
    {F : ℕ → Finset G₁} (hF : IsCompactLeftFolnerSeq Measure.count (fun n ↦ (F n : Set G₁)))
    (hT : IsTemperedSeq Measure.count (fun n ↦ (F n : Set G₁)))
    {f : X₁ → ℝ} (hf : Integrable f μ₁) :
    ∀ᵐ x ∂μ₁, Tendsto (fun n ↦ ((F n).card : ℝ)⁻¹ * ∑ g ∈ F n, f (g • x)) atTop
      (𝓝 (∫ y, f y ∂μ₁)) := by
  have h4 :=
    @tendsto_folnerAverage_ae_of_ergodicSMul_prob G₁ X₁ _ _ _ _ _ _ _ _ Measure.count
      discrete_count_isHaarMeasure discrete_count_regular _ _ _ μ₁ _ _ _
      (fun n ↦ (F n : Set G₁)) hF hT f hf
  filter_upwards [h4] with x hx
  simpa only [folnerAverage_count_eq] using hx

end DiscreteAndSubseq

/-! ### 3. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Non-vacuity witness: on `Circle` acting on itself by left multiplication equipped with its
normalized Haar probability measure `m := Measure.haarMeasure ⊤`, the sequence
`fun _ ↦ Set.univ` is a tempered compact left Følner sequence, the action is ergodic, and
`f z := Complex.re (z : ℂ) + 1` has `∫ f ∂m ≠ 0` and converges `m`-a.e. to `∫ f ∂m`. -/
theorem exists_nontrivial_tempered_ergodic_folnerAverage_witness :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : MeasurableSpace G) (_ : BorelSpace G) (_ : Nontrivial G)
      (m μ : Measure G) (_ : IsProbabilityMeasure μ) (_ : ErgodicSMul G G μ)
      (F : ℕ → Set G) (f : G → ℝ),
      IsCompactLeftFolnerSeq m F ∧ IsTemperedSeq m F ∧ Integrable f μ ∧ ∫ x, f x ∂μ ≠ 0 ∧
      ∀ᵐ x ∂μ, Tendsto (fun n ↦ folnerAverage m (F n) f x) atTop (𝓝 (∫ y, f y ∂μ)) := by
  let m : Measure Circle := Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts Circle)
  have hm_prob : IsProbabilityMeasure m := ⟨Measure.haarMeasure_self⟩
  let F : ℕ → Set Circle := fun _ ↦ Set.univ
  have hF : IsCompactLeftFolnerSeq m F := by
    refine ⟨fun _ ↦ isCompact_univ, fun _ ↦ by simp [F], fun K _ hKne ↦ ?_⟩
    have hKu : K * Set.univ = Set.univ := by
      ext y
      obtain ⟨k, hk⟩ := hKne
      exact ⟨fun _ ↦ Set.mem_univ y,
        fun _ ↦ Set.mem_mul.mpr ⟨k, hk, k⁻¹ * y, Set.mem_univ _, by simp⟩⟩
    simp [F, hKu]
  have hT : IsTemperedSeq m F := by
    refine ⟨1, one_pos, fun n ↦ ?_⟩
    rw [ENNReal.coe_one, one_mul]
    exact measure_mono (Set.subset_univ _)
  let f : Circle → ℝ := fun z ↦ (z : ℂ).re + 1
  have hf_cont : Continuous f :=
    (Complex.continuous_re.comp continuous_subtypeVal).add continuous_const
  have hf : Integrable f m :=
    hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have hint_pos : 0 < ∫ x, f x ∂m := by
    have hnn : ∀ z : Circle, 0 ≤ f z := fun z ↦ by
      have hre : -1 ≤ (z : ℂ).re := by
        simpa using neg_le_of_abs_le (Complex.abs_re_le_norm (z : ℂ))
      linarith [show f z = (z : ℂ).re + 1 from rfl]
    exact integral_pos_of_integrable_nonneg_ne_zero hf_cont hf hnn (x := 1) (by simp [f])
  refine ⟨Circle, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨⟨1, -1, fun h ↦ by have := congr_arg Subtype.val h; norm_num at this⟩⟩,
    m, m, hm_prob, inferInstance, F, f, hF, hT, hf, hint_pos.ne', ?_⟩
  exact tendsto_folnerAverage_ae_of_ergodicSMul_prob hF hT hf

/-- Sharpness witness: on the discrete group `G := Multiplicative ℤ` equipped with counting measure,
`F n := {-(n+1)^2} ∪ [1, n+1)` is a compact left Følner sequence that is NOT tempered. -/
theorem exists_untempered_folnerSeq_witness :
    ∃ F : ℕ → Finset (Multiplicative ℤ),
      IsCompactLeftFolnerSeq (Measure.count : Measure (Multiplicative ℤ))
        (fun n ↦ (F n : Set (Multiplicative ℤ))) ∧
      ¬ IsTemperedSeq (Measure.count : Measure (Multiplicative ℤ))
        (fun n ↦ (F n : Set (Multiplicative ℤ))) := by
  let a : ℕ → ℤ := fun n ↦ -(((n : ℤ) + 1) ^ 2)
  let I : ℕ → Finset ℤ := fun n ↦ Finset.Ico 1 ((n : ℤ) + 1)
  let F₀ : ℕ → Finset ℤ := fun n ↦ insert (a n) (I n)
  let F : ℕ → Finset (Multiplicative ℤ) := fun n ↦ (F₀ n).image Multiplicative.ofAdd
  have ha_not : ∀ n, a n ∉ I n := fun n ha ↦ by
    rw [Finset.mem_Ico] at ha
    have hneg : a n < 0 := by
      have : (0 : ℤ) < ((n : ℤ) + 1) ^ 2 := by positivity
      linarith [show a n = -(((n : ℤ) + 1) ^ 2) from rfl]
    omega
  have hF₀_card : ∀ n, (F₀ n).card = n + 1 := fun n ↦ by
    change (insert (a n) (I n)).card = n + 1
    rw [Finset.card_insert_of_notMem (ha_not n)]
    have hI : (I n).card = n := by simp [I]
    rw [hI]
  have hF_card : ∀ n, (F n).card = n + 1 := fun n ↦ by
    change ((F₀ n).image Multiplicative.ofAdd).card = n + 1
    rw [Finset.card_image_of_injective _ Multiplicative.ofAdd.injective, hF₀_card]
  have hF : IsCompactLeftFolnerSeq (Measure.count : Measure (Multiplicative ℤ))
      (fun n ↦ (F n : Set (Multiplicative ℤ))) := by
    refine ⟨fun n ↦ (F n).finite_toSet.isCompact, fun n ↦ ?_, fun K hKc hKne ↦ ?_⟩
    · rw [Measure.count_apply_finset, hF_card]; exact Nat.cast_pos.mpr (Nat.succ_pos n)
    · have hKf : K.Finite := hKc.finite_of_discrete
      let Kfin : Finset (Multiplicative ℤ) := hKf.toFinset
      let K₀ : Finset ℤ := Kfin.image Multiplicative.toAdd
      obtain ⟨k₀, hk₀⟩ := hKne
      have hk₀_mem : Multiplicative.toAdd k₀ ∈ K₀ :=
        Finset.mem_image_of_mem _ (hKf.mem_toFinset.mpr hk₀)
      let B : ℤ := ∑ z ∈ K₀, |z|
      have hB_nn : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have hB : ∀ z ∈ K₀, |z| ≤ B := fun z hz ↦
        Finset.single_le_sum (f := fun w ↦ |w|) (fun _ _ ↦ abs_nonneg _) hz
      let C₀ : ℝ := (K₀.card : ℝ) + 1 + ((Finset.Ico (1 - B) (1 + B)).card : ℝ) +
        ((2 * B).toNat : ℝ) + 1
      have hsd_le : ∀ n : ℕ,
          (Measure.count (symmDiff (K * (F n : Set (Multiplicative ℤ)))
            (F n : Set (Multiplicative ℤ)))).toReal ≤ C₀ := fun n ↦ by
        let U₀ : Finset ℤ := (K₀.biUnion fun z ↦ ({z + a n} : Finset ℤ)) ∪
          (insert (a n) (Finset.Ico (1 - B) (1 + B) ∪
            Finset.Ico ((n : ℤ) + 1 - B) ((n : ℤ) + 1 + B)))
        let U : Finset (Multiplicative ℤ) := U₀.image Multiplicative.ofAdd
        have hsub : symmDiff (K * (F n : Set (Multiplicative ℤ)))
            (F n : Set (Multiplicative ℤ)) ⊆ (U : Set (Multiplicative ℤ)) := by
          intro x hx
          rw [Set.mem_symmDiff] at hx
          suffices hx0 : Multiplicative.toAdd x ∈ U₀ by
            exact Finset.mem_coe.mpr (Finset.mem_image.mpr
              ⟨Multiplicative.toAdd x, hx0, ofAdd_toAdd x⟩)
          rcases hx with ⟨⟨k, hk, f, hf, rfl⟩, hnot⟩ | ⟨hf, hnot⟩
          · have hk0 : Multiplicative.toAdd k ∈ K₀ :=
              Finset.mem_image_of_mem _ (hKf.mem_toFinset.mpr hk)
            change f ∈ (F n : Set (Multiplicative ℤ)) at hf
            rw [Finset.mem_coe] at hf
            simp only [F, Finset.mem_image] at hf
            rcases hf with ⟨w, hw, hwf⟩
            have hxk : Multiplicative.toAdd (k * f) = Multiplicative.toAdd k + w := by
              rw [← hwf, toAdd_mul, toAdd_ofAdd]
            rw [hxk]
            rcases Finset.mem_insert.mp hw with rfl | hwI
            · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨_, hk0, by simp⟩)
            · have hnotF₀ : Multiplicative.toAdd k + w ∉ F₀ n := fun hin ↦ hnot <| by
                change k * f ∈ (F n : Set (Multiplicative ℤ))
                rw [Finset.mem_coe]
                simp only [F, Finset.mem_image]
                exact ⟨_, hin, by rw [ofAdd_add, ofAdd_toAdd, hwf]⟩
              have hnotI : Multiplicative.toAdd k + w ∉ I n :=
                fun hin ↦ hnotF₀ (Finset.mem_insert_of_mem hin)
              rw [Finset.mem_Ico] at hwI hnotI
              have hBk := abs_le.mp (hB _ hk0)
              refine Finset.mem_union_right _ (Finset.mem_insert_of_mem ?_)
              by_cases hlt : Multiplicative.toAdd k + w < 1
              · refine Finset.mem_union_left _ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
              · refine Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
          · change x ∈ (F n : Set (Multiplicative ℤ)) at hf
            rw [Finset.mem_coe] at hf
            simp only [F, Finset.mem_image] at hf
            rcases hf with ⟨w, hw, rfl⟩
            rw [toAdd_ofAdd]
            rcases Finset.mem_insert.mp hw with rfl | hwI
            · exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
            · have hnotI : w - Multiplicative.toAdd k₀ ∉ I n := fun hin ↦ hnot <| by
                refine Set.mem_mul.mpr ⟨k₀, hk₀, Multiplicative.ofAdd (w - Multiplicative.toAdd k₀),
                  ?_, ?_⟩
                · rw [Finset.mem_coe]
                  simp only [F, Finset.mem_image]
                  exact ⟨_, Finset.mem_insert_of_mem hin, rfl⟩
                · rw [← ofAdd_toAdd k₀, ← ofAdd_add]
                  congr 1
                  simp [add_sub_cancel]
              rw [Finset.mem_Ico] at hwI hnotI
              have hBk := abs_le.mp (hB _ hk₀_mem)
              refine Finset.mem_union_right _ (Finset.mem_insert_of_mem ?_)
              by_cases hlt : w - Multiplicative.toAdd k₀ < 1
              · refine Finset.mem_union_left _ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
              · refine Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
        have hm_le : Measure.count (symmDiff (K * (F n : Set (Multiplicative ℤ)))
            (F n : Set (Multiplicative ℤ))) ≤ (U.card : ℝ≥0∞) := by
          calc Measure.count (symmDiff (K * (F n : Set (Multiplicative ℤ)))
                (F n : Set (Multiplicative ℤ)))
              ≤ Measure.count (U : Set (Multiplicative ℤ)) := measure_mono hsub
            _ = (U.card : ℝ≥0∞) := Measure.count_apply_finset U
        have hU_card : (U.card : ℝ) ≤ C₀ := by
          have h1 : U.card ≤ U₀.card := Finset.card_image_le
          have h2 : U₀.card ≤ (K₀.biUnion fun z ↦ ({z + a n} : Finset ℤ)).card +
              (insert (a n) (Finset.Ico (1 - B) (1 + B) ∪
                Finset.Ico ((n : ℤ) + 1 - B) ((n : ℤ) + 1 + B))).card :=
            Finset.card_union_le _ _
          have h3 : (K₀.biUnion fun z ↦ ({z + a n} : Finset ℤ)).card ≤ K₀.card := by
            simpa using Finset.card_biUnion_le (s := K₀) (t := fun z ↦ ({z + a n} : Finset ℤ))
          have h4 : (insert (a n) (Finset.Ico (1 - B) (1 + B) ∪
                Finset.Ico ((n : ℤ) + 1 - B) ((n : ℤ) + 1 + B))).card ≤
              1 + ((Finset.Ico (1 - B) (1 + B)).card +
                (Finset.Ico ((n : ℤ) + 1 - B) ((n : ℤ) + 1 + B)).card) :=
            (Finset.card_insert_le _ _).trans (by
              have hu := Finset.card_union_le (Finset.Ico (1 - B) (1 + B))
                (Finset.Ico ((n : ℤ) + 1 - B) ((n : ℤ) + 1 + B))
              omega)
          have h5 : (Finset.Ico ((n : ℤ) + 1 - B) ((n : ℤ) + 1 + B)).card = (2 * B).toNat := by
            rw [Int.card_Ico]; congr 1; ring
          have hle_nat : U.card ≤ K₀.card + (1 + (Finset.Ico (1 - B) (1 + B)).card +
              (2 * B).toNat) := h1.trans (h2.trans (Nat.add_le_add h3 (by rw [← h5]; omega)))
          have hle_r : (U.card : ℝ) ≤ (K₀.card : ℝ) +
              ((1 : ℝ) + ((Finset.Ico (1 - B) (1 + B)).card : ℝ) + ((2 * B).toNat : ℝ)) := by
            exact_mod_cast hle_nat
          linarith [show C₀ = (K₀.card : ℝ) + 1 + ((Finset.Ico (1 - B) (1 + B)).card : ℝ) +
            ((2 * B).toNat : ℝ) + 1 from rfl]
        exact (ENNReal.toReal_mono (ENNReal.natCast_ne_top _) hm_le).trans
          (by simpa using hU_card)
      have hratio : ∀ n : ℕ,
          (Measure.count (symmDiff (K * (F n : Set (Multiplicative ℤ)))
            (F n : Set (Multiplicative ℤ)))).toReal /
            (Measure.count (F n : Set (Multiplicative ℤ))).toReal ≤
            C₀ / ((n : ℝ) + 1) := fun n ↦ by
        have hden : (Measure.count (F n : Set (Multiplicative ℤ))).toReal = (n : ℝ) + 1 := by
          rw [Measure.count_apply_finset, hF_card, ENNReal.toReal_natCast]; push_cast; ring
        rw [hden]
        exact div_le_div_of_nonneg_right (hsd_le n) (by positivity)
      have h0 : Tendsto (fun n : ℕ ↦ C₀ / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun n ↦ ?_) hratio
      exact div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  refine ⟨F, hF, ?_⟩
  rintro ⟨C, _, hC⟩
  have hC_real : ∀ n : ℕ,
      (((Finset.range n).biUnion fun k ↦ (F k)⁻¹ * F n).card : ℝ) ≤
        (C : ℝ) * ((F n).card : ℝ) := fun n ↦ by
    have hbi : (⋃ k < n, ((F k : Set (Multiplicative ℤ))⁻¹ * (F n : Set (Multiplicative ℤ)))) =
        (((Finset.range n).biUnion fun k ↦ (F k)⁻¹ * F n : Finset (Multiplicative ℤ)) :
          Set (Multiplicative ℤ)) := by
      ext x
      simp only [mem_iUnion, Set.mem_mul, Set.mem_inv, Finset.mem_coe, Finset.coe_biUnion,
        Finset.mem_range, Finset.mem_mul, Finset.mem_inv]
      constructor
      · rintro ⟨k, hk, a, ha, b, hb, rfl⟩; exact ⟨k, hk, a, ⟨a⁻¹, ha, inv_inv a⟩, b, hb, rfl⟩
      · rintro ⟨k, hk, a, ⟨y, hy, rfl⟩, b, hb, rfl⟩
        exact ⟨k, hk, y⁻¹, by simpa using hy, b, hb, rfl⟩
    have hle := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (by simp [Measure.count_apply_finset])) (hC n)
    rwa [hbi, Measure.count_apply_finset, Measure.count_apply_finset, ENNReal.toReal_mul,
      ENNReal.coe_toReal, ENNReal.toReal_natCast, ENNReal.toReal_natCast] at hle
  obtain ⟨m, hm⟩ := exists_nat_gt (3 * (C : ℝ) + 2)
  have hm_ge : 2 ≤ m := by
    have hgt : (1 : ℝ) < (m : ℝ) := by linarith [show (0 : ℝ) ≤ (C : ℝ) from C.coe_nonneg]
    have hnat : 1 < m := by exact_mod_cast hgt
    omega
  let n : ℕ := 2 * m
  let block : ℕ → Finset (Multiplicative ℤ) := fun k ↦
    (Finset.Ico 1 ((m : ℤ) + 1)).image fun j ↦ Multiplicative.ofAdd (((k : ℤ) + 1) ^ 2 + j)
  let S : Finset (Multiplicative ℤ) := (Finset.Ico m n).biUnion block
  have hS_sub : S ⊆ (Finset.range n).biUnion fun k ↦ (F k)⁻¹ * F n := by
    intro x hx; rw [Finset.mem_biUnion] at hx ⊢
    rcases hx with ⟨k, hk, hxk⟩; rw [Finset.mem_Ico] at hk; rw [Finset.mem_image] at hxk
    rcases hxk with ⟨j, hj, rfl⟩; rw [Finset.mem_Ico] at hj
    refine ⟨k, Finset.mem_range.mpr hk.2, Finset.mem_mul.mpr ?_⟩
    refine ⟨(Multiplicative.ofAdd (a k))⁻¹, Finset.mem_inv.mpr ?_,
      Multiplicative.ofAdd j, ?_, ?_⟩
    · exact ⟨Multiplicative.ofAdd (a k),
        Finset.mem_image.mpr ⟨a k, Finset.mem_insert_self _ _, rfl⟩, rfl⟩
    · exact Finset.mem_image.mpr
        ⟨j, Finset.mem_insert_of_mem (Finset.mem_Ico.mpr ⟨hj.1, by omega⟩), rfl⟩
    · rw [← ofAdd_neg, ← ofAdd_add]; congr 1
  have hdisj : Set.PairwiseDisjoint (Finset.Ico m n : Set ℕ) block := by
    intro k₁ hk₁ k₂ hk₂ hne; rw [Finset.coe_Ico, Set.mem_Ico] at hk₁ hk₂
    change Disjoint (block k₁) (block k₂); rw [Finset.disjoint_left]
    intro x hx₁ hx₂; rw [Finset.mem_image] at hx₁ hx₂
    rcases hx₁ with ⟨j₁, hj₁, rfl⟩; rcases hx₂ with ⟨j₂, hj₂, heq⟩
    rw [Finset.mem_Ico] at hj₁ hj₂; have heq' := Multiplicative.ofAdd.injective heq
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hk_le : (k₁ : ℤ) + 1 ≤ k₂ := by omega
      have hsq : ((k₁ : ℤ) + 1) ^ 2 + j₁ < ((k₂ : ℤ) + 1) ^ 2 + j₂ := by nlinarith
      omega
    · have hk_le : (k₂ : ℤ) + 1 ≤ k₁ := by omega
      have hsq : ((k₂ : ℤ) + 1) ^ 2 + j₂ < ((k₁ : ℤ) + 1) ^ 2 + j₁ := by nlinarith
      omega
  have hS_card : S.card = m * m := by
    rw [Finset.card_biUnion hdisj]
    have hbc : ∀ k ∈ Finset.Ico m n, (block k).card = m := fun k _ ↦ by
      change ((Finset.Ico 1 ((m : ℤ) + 1)).image _).card = m
      rw [Finset.card_image_of_injective _ (fun j₁ j₂ h ↦ by
        have := Multiplicative.ofAdd.injective h; omega)]
      simp
    rw [Finset.sum_congr rfl hbc, Finset.sum_const, Nat.card_Ico]
    simp [n, two_mul]
  have hm_sq : ((m : ℝ) * m) ≤ (C : ℝ) * (2 * m + 1) := by
    have h1 : (S.card : ℝ) ≤ (((Finset.range n).biUnion fun k ↦ (F k)⁻¹ * F n).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hS_sub
    have h2 := h1.trans (hC_real n)
    rw [hS_card, hF_card n] at h2
    simpa [n] using h2
  have hm_lt : (C : ℝ) * (2 * m + 1) < (m : ℝ) * m := by
    have hm_r : (2 : ℝ) ≤ m := by exact_mod_cast hm_ge
    calc (C : ℝ) * (2 * m + 1)
        ≤ (C : ℝ) * (3 * m) := mul_le_mul_of_nonneg_left (by linarith) C.coe_nonneg
      _ = (3 * (C : ℝ)) * m := by ring
      _ < m * m := mul_lt_mul_of_pos_right (by linarith) (by positivity)
  linarith

end Witnesses

end MeasureTheory
