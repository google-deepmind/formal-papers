module

public import PaperLib.Analysis.IntegralOperator.Multiplier
public import PaperLib.Analysis.IntegralOperator.RegularKernel
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.Topology.MetricSpace.Polish

/-!
# Separable-Kernel Integral Operators and $\sigma$-Finite Two-Set $L^p$ Uniqueness

This module develops finite-rank separable integral operators on $L^p$ spaces across all Hölder
conjugate exponents $1 \le p, q \le \infty$ together with $\sigma$-finite two-set $L^p$–$L^q$
uniqueness and separability tools:

1. **$\sigma$-finite two-set $L^p$–$L^q$ integral equality and product/separability helpers**:
   Hölder integrability on restricted sets (`integrableOn_mul_of_memLp`,
   `integrableOn_mul_of_memLp'`), characterization of $\int_{G_1} f x\,d\mu = \int_{G_2} g x\,d\mu$
   for all $x \in L^p(\mu; \mathbb{R})$ on $\sigma$-finite spaces across all $1 \le p, q \le \infty$
   including $p = \infty$ (`forall_lp_setIntegral_eq_iff_of_sigmaFinite`,
   `forall_lp_setIntegral_eq_zero_iff_of_sigmaFinite`), Fubini slice equivalence for a.e. strongly
   measurable product kernels (`ae_eq_prod_iff_ae_ae`), and countable-dense reduction for continuous
   finite-coordinate families (`ae_forall_of_forall_ae_of_fin_coords`).
2. **Continuous $L^p$ restriction norm bound and finite-rank separable integral operators**:
   the contractive norm bound `norm_LpToLpRestrictCLM_le` for `MeasureTheory.LpToLpRestrictCLM`
   onto $L^p(\mu|_G)$, finite-rank separable
   integral operators `separableKernelCLM` and domain-restricted separable operators
   `restrictedSeparableKernelCLM` with sum/integral representations and operator-norm bounds,
   Fubini composition (`coeFn_restrictedSeparableKernelCLM_comp`), recursive iterated coefficients
   `iteratedSepCoeff`, power representation (`coeFn_restrictedSeparableKernelCLM_pow_succ`), and
   polynomial functional calculus (`coeFn_aeval_restrictedSeparableKernelCLM`,
   `coeFn_aeval_sum_monomial_restrictedSeparableKernelCLM`).
3. **Concrete positive and negative witnesses on $(\mathbb{R}, \mathrm{volume})$**:
   an explicit rank-2 idempotent separable integral operator on $[0, 1]$ satisfying $A^2 = A \neq 0$
   (`rankTwoProjectionUnitIcc_idempotent`, `rankTwoProjectionUnitIcc_ne_zero`), and a sharp
   counterexample showing that `forall_lp_setIntegral_eq_iff_of_sigmaFinite` fails without
   `[SigmaFinite μ]` (`not_forall_lp_setIntegral_eq_iff_top_measure`).

## Main declarations

* `MeasureTheory.integrableOn_mul_of_memLp`, `MeasureTheory.integrableOn_mul_of_memLp'`:
  Hölder integrability on a restricted set $G$.
* `MeasureTheory.forall_lp_setIntegral_eq_iff_of_sigmaFinite`,
  `MeasureTheory.forall_lp_setIntegral_eq_zero_iff_of_sigmaFinite`:
  two-set and one-set $L^p$–$L^q$ integral equality characterizations on $\sigma$-finite spaces.
* `MeasureTheory.ae_eq_prod_iff_ae_ae`:
  product a.e. equality iff $\mu$-a.e. slice $\nu$-a.e. equality for a.e. strongly measurable maps.
* `MeasureTheory.ae_forall_of_forall_ae_of_fin_coords`:
  swapping $\forall x \in \iota$ inside $\forall^{\mathrm{a.e.}} t$ for continuous functions of
  finite coordinates $\Phi \colon \iota \to \mathbb{R}^M$.
* `MeasureTheory.norm_LpToLpRestrictCLM_le`:
  contractive operator-norm bound `‖LpToLpRestrictCLM α E 𝕜 μ p G‖ ≤ 1`.
* `MeasureTheory.separableKernelCLM`, `MeasureTheory.separableKernelCLM_def`,
  `MeasureTheory.coeFn_separableKernelCLM_sum`, `MeasureTheory.coeFn_separableKernelCLM`,
  `MeasureTheory.norm_separableKernelCLM_le`:
  finite-rank separable integral operators $L^p(\nu; \mathbb{K}) \to L^p(\mu; \mathbb{K})$.
* `MeasureTheory.restrictedSeparableKernelCLM`, `MeasureTheory.restrictedSeparableKernelCLM_def`,
  `MeasureTheory.coeFn_restrictedSeparableKernelCLM_sum`,
  `MeasureTheory.coeFn_restrictedSeparableKernelCLM`,
  `MeasureTheory.norm_restrictedSeparableKernelCLM_le`,
  `MeasureTheory.coeFn_restrictedSeparableKernelCLM_comp`,
  `MeasureTheory.iteratedSepCoeff`, `MeasureTheory.iteratedSepCoeff_zero`,
  `MeasureTheory.iteratedSepCoeff_succ`,
  `MeasureTheory.coeFn_restrictedSeparableKernelCLM_pow_succ`,
  `MeasureTheory.coeFn_aeval_restrictedSeparableKernelCLM`,
  `MeasureTheory.coeFn_aeval_sum_monomial_restrictedSeparableKernelCLM`:
  domain-restricted separable integral operators, composition, powers, and polynomial calculus.
* `MeasureTheory.rankTwoProjectionUnitIcc`,
  `MeasureTheory.rankTwoProjectionUnitIcc_idempotent`,
  `MeasureTheory.rankTwoProjectionUnitIcc_ne_zero`,
  `MeasureTheory.not_forall_lp_setIntegral_eq_iff_top_measure`:
  concrete positive and negative witnesses on $\mathbb{R}$.

## References

* Domingos Djinja, Sergei Silvestrov, Alex Behakanira Tumwesigye, *Representations of polynomial
  covariance type commutation relations by linear integral operators with separable kernels in
  $L_p$*, arXiv:2305.04144 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped ENNReal Polynomial

namespace MeasureTheory

/-! ### Section 1: Two-set $L^p$–$L^q$ integral equality and product/separability helpers -/

section SigmaFiniteUniqueness

variable {α β 𝕜 E : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}

/-- Hölder integrability on a restricted set `G`: if `f ∈ L^q(μ|_G)` and `x ∈ L^p(μ)` with `p, q`
Hölder conjugate (`1 ≤ p, q ≤ ∞`), then `t ↦ f t * x t` is integrable on `G`. -/
theorem integrableOn_mul_of_memLp [RCLike 𝕜] {p q : ℝ≥0∞} [ENNReal.HolderConjugate p q]
    {f : α → 𝕜} {G : Set α} (hf : MemLp f q (μ.restrict G)) (x : Lp 𝕜 p μ) :
    IntegrableOn (fun t ↦ f t * x t) G μ :=
  memLp_one_iff_integrable.1 (hf.fun_mul ((Lp.memLp x).restrict G))

/-- Symmetric Hölder integrability on a restricted set `G`: if `f ∈ L^p(μ|_G)` and `g ∈ L^q(μ|_G)`
with `p, q` Hölder conjugate, then `t ↦ f t * g t` is integrable on `G`. -/
theorem integrableOn_mul_of_memLp' [RCLike 𝕜] {p q : ℝ≥0∞} [ENNReal.HolderConjugate p q]
    {f g : α → 𝕜} {G : Set α} (hf : MemLp f p (μ.restrict G)) (hg : MemLp g q (μ.restrict G)) :
    IntegrableOn (fun t ↦ f t * g t) G μ :=
  memLp_one_iff_integrable.1 (hf.fun_mul hg)

private theorem setIntegral_mul_indicatorConstLp_one (p : ℝ≥0∞) {S T : Set α}
    (hT : MeasurableSet T) (hμT : μ T ≠ ∞) (f : α → ℝ) :
    ∫ t in S, f t * (indicatorConstLp p hT hμT (1 : ℝ)) t ∂μ = ∫ t in S ∩ T, f t ∂μ := by
  have h_ae : (fun t ↦ f t * (indicatorConstLp p hT hμT (1 : ℝ)) t) =ᵐ[μ.restrict S]
      T.indicator f := by
    filter_upwards [ae_restrict_of_ae
      (indicatorConstLp_coeFn (p := p) (hs := hT) (hμs := hμT) (c := (1 : ℝ)))] with t ht
    rw [ht]
    by_cases h : t ∈ T <;> simp [h]
  rw [integral_congr_ae h_ae, setIntegral_indicator hT]

private theorem integrableOn_inter_of_memLp (p : ℝ≥0∞) {q : ℝ≥0∞} [ENNReal.HolderConjugate p q]
    {f : α → ℝ} {G T : Set α} (hT : MeasurableSet T) (hμT : μ T ≠ ∞)
    (hf : MemLp f q (μ.restrict G)) : IntegrableOn f (G ∩ T) μ := by
  set x : Lp ℝ p μ := indicatorConstLp p hT hμT (1 : ℝ)
  have hfx : IntegrableOn (fun t ↦ f t * x t) G μ := integrableOn_mul_of_memLp hf x
  have h_ae : (fun t ↦ f t * x t) =ᵐ[μ.restrict G] T.indicator f := by
    filter_upwards [ae_restrict_of_ae
      (indicatorConstLp_coeFn (p := p) (hs := hT) (hμs := hμT) (c := (1 : ℝ)))] with t ht
    rw [ht]
    by_cases h : t ∈ T <;> simp [h]
  simpa only [Set.inter_comm] using
    (integrableOn_indicator_iff hT.nullMeasurableSet).mp (hfx.congr_fun_ae h_ae)

private theorem ae_eq_zero_of_forall_subset_setIntegral_eq_zero [SigmaFinite μ] {S : Set α}
    (hS : MeasurableSet S) {h : α → ℝ}
    (hint : ∀ T : Set α, MeasurableSet T → μ T ≠ ∞ → T ⊆ S → IntegrableOn h T μ)
    (hzero : ∀ T : Set α, MeasurableSet T → μ T ≠ ∞ → T ⊆ S → ∫ t in T, h t ∂μ = 0) :
    h =ᵐ[μ.restrict S] 0 := by
  have hn : ∀ n : ℕ, h =ᵐ[μ.restrict (S ∩ spanningSets μ n)] 0 := by
    intro n
    have hBm : MeasurableSet (spanningSets μ n) := measurableSet_spanningSets μ n
    have hBμ : μ (spanningSets μ n) < ∞ := measure_spanningSets_lt_top μ n
    have hSn_m : MeasurableSet (S ∩ spanningSets μ n) := hS.inter hBm
    have hSn_μ : μ (S ∩ spanningSets μ n) ≠ ∞ :=
      ((measure_mono Set.inter_subset_right).trans_lt hBμ).ne
    have hInt : Integrable h (μ.restrict (S ∩ spanningSets μ n)) :=
      hint (S ∩ spanningSets μ n) hSn_m hSn_μ Set.inter_subset_left
    refine hInt.ae_eq_zero_of_forall_setIntegral_eq_zero fun U hU _ ↦ ?_
    rw [Measure.restrict_restrict hU, Set.inter_comm U (S ∩ spanningSets μ n)]
    refine hzero ((S ∩ spanningSets μ n) ∩ U) (hSn_m.inter hU) ?_
      (Set.inter_subset_left.trans Set.inter_subset_left)
    exact ((measure_mono Set.inter_subset_left).trans_lt hSn_μ.lt_top).ne
  change ∀ᵐ t ∂(μ.restrict S), h t = 0
  rw [ae_restrict_iff' hS]
  have hall : ∀ᵐ t ∂μ, ∀ n : ℕ, t ∈ S ∩ spanningSets μ n → h t = 0 :=
    ae_all_iff.mpr fun n ↦
      (ae_restrict_iff' (hS.inter (measurableSet_spanningSets μ n))).mp (hn n)
  filter_upwards [hall] with t ht htS
  obtain ⟨n, htn⟩ := Set.mem_iUnion.mp ((iUnion_spanningSets μ).symm ▸ Set.mem_univ t)
  exact ht n ⟨htS, htn⟩

/-- Two-set $L^p$–$L^q$ integral equality characterization on a $\sigma$-finite measure space,
valid for all Hölder conjugate exponents $1 \le p, q \le \infty$ (including $p = \infty$):
for measurable sets `G₁, G₂` and `f ∈ L^q(μ|_G₁)`, `g ∈ L^q(μ|_G₂)`,
`∫ t in G₁, f t * x t ∂μ = ∫ t in G₂, g t * x t ∂μ` holds for all `x : Lp ℝ p μ` if and only if
`f =ᵐ g` on `G₁ ∩ G₂`, `f =ᵐ 0` on `G₁ \ (G₁ ∩ G₂)`, and `g =ᵐ 0` on `G₂ \ (G₁ ∩ G₂)`. -/
theorem forall_lp_setIntegral_eq_iff_of_sigmaFinite [SigmaFinite μ] {p q : ℝ≥0∞}
    [ENNReal.HolderConjugate p q] {G₁ G₂ : Set α} (hG₁ : MeasurableSet G₁)
    (hG₂ : MeasurableSet G₂) {f g : α → ℝ} (hf : MemLp f q (μ.restrict G₁))
    (hg : MemLp g q (μ.restrict G₂)) :
    (∀ x : Lp ℝ p μ, ∫ t in G₁, f t * x t ∂μ = ∫ t in G₂, g t * x t ∂μ) ↔
      (f =ᵐ[μ.restrict (G₁ ∩ G₂)] g) ∧
      (f =ᵐ[μ.restrict (G₁ \ (G₁ ∩ G₂))] 0) ∧
      (g =ᵐ[μ.restrict (G₂ \ (G₁ ∩ G₂))] 0) := by
  constructor
  · intro h_eq
    have h_inter : ∀ {T : Set α}, MeasurableSet T → μ T ≠ ∞ →
        ∫ t in G₁ ∩ T, f t ∂μ = ∫ t in G₂ ∩ T, g t ∂μ := by
      intro T hT hμT
      have hT_eq := h_eq (indicatorConstLp p hT hμT (1 : ℝ))
      rwa [setIntegral_mul_indicatorConstLp_one p hT hμT f,
        setIntegral_mul_indicatorConstLp_one p hT hμT g] at hT_eq
    refine ⟨?_, ?_, ?_⟩
    · rw [← sub_ae_eq_zero]
      refine ae_eq_zero_of_forall_subset_setIntegral_eq_zero (hG₁.inter hG₂)
        (fun T hT hμT hsub ↦ ?_) (fun T hT hμT hsub ↦ ?_)
      · have h1 : G₁ ∩ T = T := Set.inter_eq_right.mpr (hsub.trans Set.inter_subset_left)
        have h2 : G₂ ∩ T = T := Set.inter_eq_right.mpr (hsub.trans Set.inter_subset_right)
        exact (h1 ▸ integrableOn_inter_of_memLp p hT hμT hf).sub
          (h2 ▸ integrableOn_inter_of_memLp p hT hμT hg)
      · have h1 : G₁ ∩ T = T := Set.inter_eq_right.mpr (hsub.trans Set.inter_subset_left)
        have h2 : G₂ ∩ T = T := Set.inter_eq_right.mpr (hsub.trans Set.inter_subset_right)
        change ∫ t in T, (f t - g t) ∂μ = 0
        rw [integral_sub (h1 ▸ integrableOn_inter_of_memLp p hT hμT hf)
          (h2 ▸ integrableOn_inter_of_memLp p hT hμT hg), sub_eq_zero]
        simpa only [h1, h2] using h_inter hT hμT
    · refine ae_eq_zero_of_forall_subset_setIntegral_eq_zero (hG₁.diff (hG₁.inter hG₂))
        (fun T hT hμT hsub ↦ ?_) (fun T hT hμT hsub ↦ ?_)
      · have h1 : G₁ ∩ T = T := Set.inter_eq_right.mpr (hsub.trans Set.sdiff_subset)
        exact h1 ▸ integrableOn_inter_of_memLp p hT hμT hf
      · have h1 : G₁ ∩ T = T := Set.inter_eq_right.mpr (hsub.trans Set.sdiff_subset)
        have h2 : G₂ ∩ T = ∅ := by
          ext t
          simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
          intro ht2 htT
          exact (hsub htT).2 ⟨(hsub htT).1, ht2⟩
        simpa only [h1, h2, Measure.restrict_empty, integral_zero_measure] using h_inter hT hμT
    · refine ae_eq_zero_of_forall_subset_setIntegral_eq_zero (hG₂.diff (hG₁.inter hG₂))
        (fun T hT hμT hsub ↦ ?_) (fun T hT hμT hsub ↦ ?_)
      · have h2 : G₂ ∩ T = T := Set.inter_eq_right.mpr (hsub.trans Set.sdiff_subset)
        exact h2 ▸ integrableOn_inter_of_memLp p hT hμT hg
      · have h2 : G₂ ∩ T = T := Set.inter_eq_right.mpr (hsub.trans Set.sdiff_subset)
        have h1 : G₁ ∩ T = ∅ := by
          ext t
          simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
          intro ht1 htT
          exact (hsub htT).2 ⟨ht1, (hsub htT).1⟩
        simpa only [h1, h2, Measure.restrict_empty, integral_zero_measure] using
          (h_inter hT hμT).symm
  · rintro ⟨h_inter, hf0, hg0⟩ x
    have hfx : IntegrableOn (fun t ↦ f t * x t) G₁ μ := integrableOn_mul_of_memLp hf x
    have hgx : IntegrableOn (fun t ↦ g t * x t) G₂ μ := integrableOn_mul_of_memLp hg x
    have hG₁_eq : G₁ = (G₁ ∩ G₂) ∪ (G₁ \ (G₁ ∩ G₂)) :=
      (Set.union_sdiff_cancel Set.inter_subset_left).symm
    have hG₂_eq : G₂ = (G₁ ∩ G₂) ∪ (G₂ \ (G₁ ∩ G₂)) :=
      (Set.union_sdiff_cancel Set.inter_subset_right).symm
    have h1 : ∫ t in G₁, f t * x t ∂μ = ∫ t in G₁ ∩ G₂, f t * x t ∂μ := by
      conv_lhs => rw [hG₁_eq]
      rw [setIntegral_union disjoint_sdiff_self_right (hG₁.diff (hG₁.inter hG₂))
        (hfx.mono_set Set.inter_subset_left) (hfx.mono_set Set.sdiff_subset)]
      have hzero : (fun t ↦ f t * x t) =ᵐ[μ.restrict (G₁ \ (G₁ ∩ G₂))] 0 := by
        filter_upwards [hf0] with t ht
        simp [ht]
      rw [integral_eq_zero_of_ae hzero, add_zero]
    have h2 : ∫ t in G₂, g t * x t ∂μ = ∫ t in G₁ ∩ G₂, g t * x t ∂μ := by
      conv_lhs => rw [hG₂_eq]
      rw [setIntegral_union disjoint_sdiff_self_right (hG₂.diff (hG₁.inter hG₂))
        (hgx.mono_set Set.inter_subset_right) (hgx.mono_set Set.sdiff_subset)]
      have hzero : (fun t ↦ g t * x t) =ᵐ[μ.restrict (G₂ \ (G₁ ∩ G₂))] 0 := by
        filter_upwards [hg0] with t ht
        simp [ht]
      rw [integral_eq_zero_of_ae hzero, add_zero]
    rw [h1, h2]
    refine integral_congr_ae ?_
    filter_upwards [h_inter] with t ht
    rw [ht]

/-- Single-set specialization of `forall_lp_setIntegral_eq_iff_of_sigmaFinite`: on a $\sigma$-finite
measure space, `∫ t in G₁, f t * x t ∂μ = 0` for all `x : Lp ℝ p μ` if and only if
`f =ᵐ[μ.restrict G₁] 0`. -/
theorem forall_lp_setIntegral_eq_zero_iff_of_sigmaFinite [SigmaFinite μ] {p q : ℝ≥0∞}
    [ENNReal.HolderConjugate p q] {G₁ : Set α} (hG₁ : MeasurableSet G₁) {f : α → ℝ}
    (hf : MemLp f q (μ.restrict G₁)) :
    (∀ x : Lp ℝ p μ, ∫ t in G₁, f t * x t ∂μ = 0) ↔ f =ᵐ[μ.restrict G₁] 0 := by
  have h := forall_lp_setIntegral_eq_iff_of_sigmaFinite (p := p) hG₁ hG₁ hf
    (MemLp.zero : MemLp (0 : α → ℝ) q (μ.restrict G₁))
  have hempty : ∀ u v : α → ℝ, u =ᵐ[(0 : Measure α)] v := by
    intro u v
    simp [Filter.EventuallyEq]
  simpa only [Set.inter_self, Set.sdiff_self, Measure.restrict_empty, hempty, and_true,
    Pi.zero_apply, zero_mul, integral_zero] using h

/-- Fubini slice equivalence for a.e. equality: for two a.e. strongly measurable functions
`F₁, F₂ : α → β → E` on a product of $\sigma$-finite measure spaces, `uncurry F₁ =ᵐ uncurry F₂`
on `μ.prod ν` if and only if `F₁ t =ᵐ[ν] F₂ t` for `μ`-a.e. `t`. -/
theorem ae_eq_prod_iff_ae_ae [SigmaFinite μ] [SigmaFinite ν] [NormedAddCommGroup E]
    {F₁ F₂ : α → β → E} (hF₁ : AEStronglyMeasurable (Function.uncurry F₁) (μ.prod ν))
    (hF₂ : AEStronglyMeasurable (Function.uncurry F₂) (μ.prod ν)) :
    (Function.uncurry F₁ =ᵐ[μ.prod ν] Function.uncurry F₂) ↔ ∀ᵐ t ∂μ, F₁ t =ᵐ[ν] F₂ t := by
  have _ := ‹SigmaFinite μ›
  set G₁ := hF₁.mk (Function.uncurry F₁)
  set G₂ := hF₂.mk (Function.uncurry F₂)
  have h1 : Function.uncurry F₁ =ᵐ[μ.prod ν] G₁ := hF₁.ae_eq_mk
  have h2 : Function.uncurry F₂ =ᵐ[μ.prod ν] G₂ := hF₂.ae_eq_mk
  have hp : MeasurableSet {z : α × β | G₁ z = G₂ z} := by
    have heq : {z : α × β | G₁ z = G₂ z} = (fun z ↦ ‖G₁ z - G₂ z‖) ⁻¹' {0} := by
      ext z
      simp [sub_eq_zero]
    rw [heq]
    exact (hF₁.stronglyMeasurable_mk.sub hF₂.stronglyMeasurable_mk).norm.measurable
      (measurableSet_singleton 0)
  have hprod : (G₁ =ᵐ[μ.prod ν] G₂) ↔
      ∀ᵐ t ∂μ, (fun s ↦ G₁ (t, s)) =ᵐ[ν] (fun s ↦ G₂ (t, s)) :=
    Measure.ae_prod_iff_ae_ae hp
  have hs1 : ∀ᵐ t ∂μ, F₁ t =ᵐ[ν] (fun s ↦ G₁ (t, s)) := Measure.ae_ae_of_ae_prod h1
  have hs2 : ∀ᵐ t ∂μ, F₂ t =ᵐ[ν] (fun s ↦ G₂ (t, s)) := Measure.ae_ae_of_ae_prod h2
  constructor
  · intro h
    have hG : G₁ =ᵐ[μ.prod ν] G₂ := (h1.symm.trans h).trans h2
    filter_upwards [hs1, hs2, hprod.mp hG] with t ht1 ht2 htG
    exact (ht1.trans htG).trans ht2.symm
  · intro h
    have hG : ∀ᵐ t ∂μ, (fun s ↦ G₁ (t, s)) =ᵐ[ν] (fun s ↦ G₂ (t, s)) := by
      filter_upwards [hs1, hs2, h] with t ht1 ht2 htF
      exact (ht1.symm.trans htF).trans ht2
    exact (h1.trans (hprod.mpr hG)).trans h2.symm

/-- Countable-dense reduction for continuous finite-coordinate families: if `Φ : ι → (Fin M → ℝ)`
and `F, G : α → (Fin M → ℝ) → ℝ` are continuous in the second variable for every `t : α`, then
`(∀ x : ι, ∀ᵐ t ∂μ, F t (Φ x) = G t (Φ x))` implies
`∀ᵐ t ∂μ, ∀ x : ι, F t (Φ x) = G t (Φ x)`. -/
theorem ae_forall_of_forall_ae_of_fin_coords {ι : Type*} {M : ℕ} {Φ : ι → (Fin M → ℝ)}
    {F G : α → (Fin M → ℝ) → ℝ} (hF : ∀ t, Continuous (F t)) (hG : ∀ t, Continuous (G t))
    (h : ∀ x : ι, ∀ᵐ t ∂μ, F t (Φ x) = G t (Φ x)) :
    ∀ᵐ t ∂μ, ∀ x : ι, F t (Φ x) = G t (Φ x) := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (Set.range Φ)
  have : Countable D := hDc.to_subtype
  have hD : ∀ᵐ t ∂μ, ∀ d : D, F t d.val = G t d.val := by
    refine ae_all_iff.mpr fun d ↦ ?_
    obtain ⟨x, hx⟩ := d.val.property
    simpa only [hx] using h x
  filter_upwards [hD] with t ht x
  let f₁ : Set.range Φ → ℝ := fun y ↦ F t y.val
  let f₂ : Set.range Φ → ℝ := fun y ↦ G t y.val
  have hf₁ : Continuous f₁ := (hF t).comp continuous_subtypeVal
  have hf₂ : Continuous f₂ := (hG t).comp continuous_subtypeVal
  have heq : f₁ = f₂ := hf₁.ext_on hDd hf₂ fun y hy ↦ ht ⟨y, hy⟩
  exact congr_fun heq ⟨Φ x, Set.mem_range_self x⟩

end SigmaFiniteUniqueness

/-! ### Section 2: `LpToLpRestrictCLM` norm bound and finite-rank separable integral operators -/

section RestrictCLM

variable (α E 𝕜 : Type*) [MeasurableSpace α] [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  (μ : Measure α) (p : ℝ≥0∞) [Fact (1 ≤ p)] (G : Set α)

/-- `MeasureTheory.LpToLpRestrictCLM` is a contraction: `‖LpToLpRestrictCLM α E 𝕜 μ p G‖ ≤ 1`. -/
theorem norm_LpToLpRestrictCLM_le : ‖LpToLpRestrictCLM α E 𝕜 μ p G‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

end RestrictCLM

section SeparableKernel

variable {α β ι 𝕜 : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} [RCLike 𝕜] {p q : ℝ≥0∞}
  [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]

/-- Finite-rank separable integral operator `u ↦ ∑ i ∈ s, (∫ y, c i y * u y ∂ν) • a i` from
`Lp 𝕜 p ν` to `Lp 𝕜 p μ` for Hölder conjugate exponents `1 ≤ p, q ≤ ∞`. -/
@[expose]
def separableKernelCLM (s : Finset ι) {a : ι → α → 𝕜} {c : ι → β → 𝕜}
    (ha : ∀ i ∈ s, MemLp (a i) p μ) (hc : ∀ i ∈ s, MemLp (c i) q ν) :
    Lp 𝕜 p ν →L[𝕜] Lp 𝕜 p μ :=
  s.attach.sum fun i ↦ rankOneKernelCLM (ha i.val i.property) (hc i.val i.property)

/-- Definitional unfolding lemma for `MeasureTheory.separableKernelCLM`. -/
theorem separableKernelCLM_def (s : Finset ι) {a : ι → α → 𝕜} {c : ι → β → 𝕜}
    (ha : ∀ i ∈ s, MemLp (a i) p μ) (hc : ∀ i ∈ s, MemLp (c i) q ν) :
    separableKernelCLM s ha hc =
      s.attach.sum fun i ↦ rankOneKernelCLM (ha i.val i.property) (hc i.val i.property) :=
  rfl

/-- `separableKernelCLM` acts almost everywhere as the finite sum
`x ↦ ∑ i ∈ s, a i x * ∫ y, c i y * u y ∂ν`. -/
theorem coeFn_separableKernelCLM_sum (s : Finset ι) {a : ι → α → 𝕜} {c : ι → β → 𝕜}
    (ha : ∀ i ∈ s, MemLp (a i) p μ) (hc : ∀ i ∈ s, MemLp (c i) q ν) (u : Lp 𝕜 p ν) :
    (separableKernelCLM s ha hc u : α → 𝕜) =ᵐ[μ]
      fun x ↦ ∑ i ∈ s, a i x * ∫ y, c i y * u y ∂ν := by
  have hterm : ∀ i : s,
      ((rankOneKernelCLM (ha i.val i.property) (hc i.val i.property) u : Lp 𝕜 p μ) : α → 𝕜) =ᵐ[μ]
        fun x ↦ a i.val x * ∫ y, c i.val y * u y ∂ν := by
    intro i
    filter_upwards [Lp.coeFn_smul (∫ y, c i.val y * u y ∂ν) ((ha i.val i.property).toLp (a i.val)),
      (ha i.val i.property).coeFn_toLp] with x h1 h2
    rw [rankOneKernelCLM_apply, h1, Pi.smul_apply, h2, smul_eq_mul, mul_comm]
  have hall : ∀ᵐ x ∂μ, ∀ i ∈ s.attach,
      (rankOneKernelCLM (ha i.val i.property) (hc i.val i.property) u : Lp 𝕜 p μ) x =
        a i.val x * ∫ y, c i.val y * u y ∂ν :=
    (Finset.eventually_all (I := s.attach)).mpr fun i _ ↦ hterm i
  rw [separableKernelCLM_def, sum_apply]
  filter_upwards [Lp.coeFn_fun_finsetSum s.attach
    (fun i ↦ rankOneKernelCLM (ha i.val i.property) (hc i.val i.property) u), hall] with x hsum hi
  rw [hsum, Finset.sum_congr rfl hi, Finset.sum_attach s (fun i ↦ a i x * ∫ y, c i y * u y ∂ν)]

/-- `separableKernelCLM` acts almost everywhere as the integral operator with separable kernel
`(x, y) ↦ ∑ i ∈ s, a i x * c i y`. -/
theorem coeFn_separableKernelCLM (s : Finset ι) {a : ι → α → 𝕜} {c : ι → β → 𝕜}
    (ha : ∀ i ∈ s, MemLp (a i) p μ) (hc : ∀ i ∈ s, MemLp (c i) q ν) (u : Lp 𝕜 p ν) :
    (separableKernelCLM s ha hc u : α → 𝕜) =ᵐ[μ]
      fun x ↦ ∫ y, (∑ i ∈ s, a i x * c i y) * u y ∂ν := by
  filter_upwards [coeFn_separableKernelCLM_sum s ha hc u] with x hx
  rw [hx]
  have hint : ∀ i ∈ s, Integrable (fun y ↦ (a i x * c i y) * u y) ν :=
    fun i hi ↦ integrable_rankOne_mul (hc i hi) u x
  calc ∑ i ∈ s, a i x * ∫ y, c i y * u y ∂ν
      = ∑ i ∈ s, ∫ y, (a i x * c i y) * u y ∂ν := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← integral_const_mul]
          exact integral_congr_ae (.of_forall fun _ ↦ (mul_assoc _ _ _).symm)
    _ = ∫ y, ∑ i ∈ s, (a i x * c i y) * u y ∂ν := (integral_finsetSum s hint).symm
    _ = ∫ y, (∑ i ∈ s, a i x * c i y) * u y ∂ν := by
          refine integral_congr_ae (.of_forall fun y ↦ ?_)
          dsimp only
          rw [Finset.sum_mul]

/-- Operator-norm bound for `separableKernelCLM`. -/
theorem norm_separableKernelCLM_le (s : Finset ι) {a : ι → α → 𝕜} {c : ι → β → 𝕜}
    (ha : ∀ i ∈ s, MemLp (a i) p μ) (hc : ∀ i ∈ s, MemLp (c i) q ν) :
    ‖separableKernelCLM s ha hc‖ ≤ ∑ i ∈ s, (eLpNorm (a i) p μ * eLpNorm (c i) q ν).toReal := by
  rw [separableKernelCLM_def]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i ∈ s.attach, ‖rankOneKernelCLM (ha i.val i.property) (hc i.val i.property)‖
      ≤ ∑ i ∈ s.attach, (eLpNorm (a i.val) p μ * eLpNorm (c i.val) q ν).toReal :=
          Finset.sum_le_sum fun i _ ↦ norm_rankOneKernelCLM_le (ha i.val i.property)
              (hc i.val i.property)
    _ = ∑ i ∈ s, (eLpNorm (a i) p μ * eLpNorm (c i) q ν).toReal :=
          Finset.sum_attach s (fun i ↦ (eLpNorm (a i) p μ * eLpNorm (c i) q ν).toReal)

end SeparableKernel

section RestrictedSeparableKernel

variable {α ι 𝕜 : Type*} [MeasurableSpace α] {μ : Measure α} [RCLike 𝕜]
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]

/-- Domain-restricted finite-rank separable integral operator on `Lp 𝕜 p μ` induced by
`a i ∈ L^p(μ)` and `c i ∈ L^q(μ|_G)` for `i ∈ s`. -/
@[expose]
def restrictedSeparableKernelCLM {G : Set α} (s : Finset ι) {a c : ι → α → 𝕜}
    (ha : ∀ i ∈ s, MemLp (a i) p μ) (hc : ∀ i ∈ s, MemLp (c i) q (μ.restrict G)) :
    Lp 𝕜 p μ →L[𝕜] Lp 𝕜 p μ :=
  separableKernelCLM s ha hc ∘L LpToLpRestrictCLM α 𝕜 𝕜 μ p G

/-- Definitional unfolding lemma for `MeasureTheory.restrictedSeparableKernelCLM`. -/
theorem restrictedSeparableKernelCLM_def {G : Set α} (s : Finset ι) {a c : ι → α → 𝕜}
    (ha : ∀ i ∈ s, MemLp (a i) p μ) (hc : ∀ i ∈ s, MemLp (c i) q (μ.restrict G)) :
    restrictedSeparableKernelCLM s ha hc =
      separableKernelCLM s ha hc ∘L LpToLpRestrictCLM α 𝕜 𝕜 μ p G :=
  rfl

/-- `restrictedSeparableKernelCLM` acts almost everywhere as the finite sum
`x ↦ ∑ i ∈ s, a i x * ∫ y in G, c i y * u y ∂μ`. -/
theorem coeFn_restrictedSeparableKernelCLM_sum {G : Set α} (s : Finset ι) {a c : ι → α → 𝕜}
    (ha : ∀ i ∈ s, MemLp (a i) p μ) (hc : ∀ i ∈ s, MemLp (c i) q (μ.restrict G))
    (u : Lp 𝕜 p μ) :
    (restrictedSeparableKernelCLM s ha hc u : α → 𝕜) =ᵐ[μ]
      fun x ↦ ∑ i ∈ s, a i x * ∫ y in G, c i y * u y ∂μ := by
  rw [restrictedSeparableKernelCLM_def, ContinuousLinearMap.comp_apply]
  filter_upwards [coeFn_separableKernelCLM_sum s ha hc
    (LpToLpRestrictCLM α 𝕜 𝕜 μ p G u)] with x hx
  rw [hx]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [LpToLpRestrictCLM_coeFn 𝕜 G u] with y hy
  rw [hy]

/-- `restrictedSeparableKernelCLM` acts almost everywhere as the set integral
`x ↦ ∫ y in G, (∑ i ∈ s, a i x * c i y) * u y ∂μ`. -/
theorem coeFn_restrictedSeparableKernelCLM {G : Set α} (s : Finset ι) {a c : ι → α → 𝕜}
    (ha : ∀ i ∈ s, MemLp (a i) p μ) (hc : ∀ i ∈ s, MemLp (c i) q (μ.restrict G))
    (u : Lp 𝕜 p μ) :
    (restrictedSeparableKernelCLM s ha hc u : α → 𝕜) =ᵐ[μ]
      fun x ↦ ∫ y in G, (∑ i ∈ s, a i x * c i y) * u y ∂μ := by
  rw [restrictedSeparableKernelCLM_def, ContinuousLinearMap.comp_apply]
  filter_upwards [coeFn_separableKernelCLM s ha hc
    (LpToLpRestrictCLM α 𝕜 𝕜 μ p G u)] with x hx
  rw [hx]
  refine integral_congr_ae ?_
  filter_upwards [LpToLpRestrictCLM_coeFn 𝕜 G u] with y hy
  rw [hy]

/-- Operator-norm bound for `restrictedSeparableKernelCLM`. -/
theorem norm_restrictedSeparableKernelCLM_le {G : Set α} (s : Finset ι) {a c : ι → α → 𝕜}
    (ha : ∀ i ∈ s, MemLp (a i) p μ) (hc : ∀ i ∈ s, MemLp (c i) q (μ.restrict G)) :
    ‖restrictedSeparableKernelCLM s ha hc‖ ≤
      ∑ i ∈ s, (eLpNorm (a i) p μ * eLpNorm (c i) q (μ.restrict G)).toReal := by
  rw [restrictedSeparableKernelCLM_def]
  calc ‖separableKernelCLM s ha hc ∘L LpToLpRestrictCLM α 𝕜 𝕜 μ p G‖
      ≤ ‖separableKernelCLM s ha hc‖ * ‖LpToLpRestrictCLM α 𝕜 𝕜 μ p G‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (∑ i ∈ s, (eLpNorm (a i) p μ * eLpNorm (c i) q (μ.restrict G)).toReal) * 1 :=
          mul_le_mul (norm_separableKernelCLM_le s ha hc)
            (norm_LpToLpRestrictCLM_le α 𝕜 𝕜 μ p G)
            (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
    _ = ∑ i ∈ s, (eLpNorm (a i) p μ * eLpNorm (c i) q (μ.restrict G)).toReal := mul_one _

/-- Sum-expansion composition formula for two domain-restricted separable integral operators. -/
theorem coeFn_restrictedSeparableKernelCLM_comp_sum {ιA ιB : Type*} {G_A G_B : Set α}
    (sA : Finset ιA) {aA cA : ιA → α → 𝕜}
    (haA : ∀ i ∈ sA, MemLp (aA i) p μ) (hcA : ∀ i ∈ sA, MemLp (cA i) q (μ.restrict G_A))
    (sB : Finset ιB) {aB cB : ιB → α → 𝕜}
    (haB : ∀ j ∈ sB, MemLp (aB j) p μ) (hcB : ∀ j ∈ sB, MemLp (cB j) q (μ.restrict G_B))
    (u : Lp 𝕜 p μ) :
    ((restrictedSeparableKernelCLM sA haA hcA ∘L
        restrictedSeparableKernelCLM sB haB hcB) u : α → 𝕜) =ᵐ[μ]
      fun t ↦ ∑ i ∈ sA, aA i t *
        ∑ j ∈ sB, (∫ τ in G_A, cA i τ * aB j τ ∂μ) * ∫ s in G_B, cB j s * u s ∂μ := by
  set B := restrictedSeparableKernelCLM sB haB hcB
  rw [ContinuousLinearMap.comp_apply]
  filter_upwards [coeFn_restrictedSeparableKernelCLM_sum sA haA hcA (B u)] with t ht
  rw [ht]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  congr 1
  have hBu : ∫ τ in G_A, cA i τ * (B u) τ ∂μ =
      ∫ τ in G_A, ∑ j ∈ sB, (cA i τ * aB j τ) * ∫ s in G_B, cB j s * u s ∂μ ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (coeFn_restrictedSeparableKernelCLM_sum sB haB hcB u)]
      with τ hτ
    rw [hτ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_assoc]
  rw [hBu, integral_finsetSum]
  · refine Finset.sum_congr rfl fun j _ ↦ integral_mul_const _ _
  · intro j hj
    have hca : IntegrableOn (fun τ ↦ cA i τ * aB j τ) G_A μ :=
      (integrableOn_mul_of_memLp' ((haB j hj).restrict G_A) (hcA i hi)).congr_fun_ae
        (.of_forall fun τ ↦ mul_comm _ _)
    exact hca.mul_const _

/-- Fubini composition formula for `A ∘L B` on `G_A, G_B`: composing two domain-restricted
separable integral operators produces the iterated kernel integral over `G_B` and `G_A`. -/
theorem coeFn_restrictedSeparableKernelCLM_comp {ιA ιB : Type*} {G_A G_B : Set α}
    (sA : Finset ιA) {aA cA : ιA → α → 𝕜}
    (haA : ∀ i ∈ sA, MemLp (aA i) p μ) (hcA : ∀ i ∈ sA, MemLp (cA i) q (μ.restrict G_A))
    (sB : Finset ιB) {aB cB : ιB → α → 𝕜}
    (haB : ∀ j ∈ sB, MemLp (aB j) p μ) (hcB : ∀ j ∈ sB, MemLp (cB j) q (μ.restrict G_B))
    (u : Lp 𝕜 p μ) :
    ((restrictedSeparableKernelCLM sA haA hcA ∘L
        restrictedSeparableKernelCLM sB haB hcB) u : α → 𝕜) =ᵐ[μ]
      fun t ↦ ∫ s in G_B,
        (∫ τ in G_A, (∑ i ∈ sA, aA i t * cA i τ) * (∑ j ∈ sB, aB j τ * cB j s) ∂μ) *
          u s ∂μ := by
  filter_upwards [coeFn_restrictedSeparableKernelCLM_comp_sum sA haA hcA sB haB hcB u] with t ht
  rw [ht]
  have hca_int : ∀ i ∈ sA, ∀ j ∈ sB, IntegrableOn (fun τ ↦ cA i τ * aB j τ) G_A μ :=
    fun i hi j hj ↦ (integrableOn_mul_of_memLp' ((haB j hj).restrict G_A) (hcA i hi)).congr_fun_ae
      (.of_forall fun τ ↦ mul_comm _ _)
  have hinner : ∀ s : α,
      (∫ τ in G_A, (∑ i ∈ sA, aA i t * cA i τ) * (∑ j ∈ sB, aB j τ * cB j s) ∂μ) * u s =
        ∑ i ∈ sA, ∑ j ∈ sB,
          (aA i t * ∫ τ in G_A, cA i τ * aB j τ ∂μ) * (cB j s * u s) := by
    intro s
    have hprod : (fun τ ↦ (∑ i ∈ sA, aA i t * cA i τ) * (∑ j ∈ sB, aB j τ * cB j s)) =
        fun τ ↦ ∑ i ∈ sA, ∑ j ∈ sB, (aA i t * cB j s) * (cA i τ * aB j τ) := by
      ext τ
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hprod, integral_finsetSum, Finset.sum_mul]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [integral_finsetSum, Finset.sum_mul]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [integral_const_mul]
        ring
      · exact fun j hj ↦ (hca_int i hi j hj).const_mul _
    · exact fun i hi ↦ integrable_finsetSum sB fun j hj ↦ (hca_int i hi j hj).const_mul _
  simp_rw [hinner]
  rw [integral_finsetSum]
  · refine Finset.sum_congr (M := 𝕜) rfl fun i _ ↦ ?_
    rw [integral_finsetSum, Finset.mul_sum]
    · refine Finset.sum_congr (M := 𝕜) rfl fun j _ ↦ ?_
      rw [integral_const_mul, mul_assoc]
    · exact fun j hj ↦ (integrableOn_mul_of_memLp (hcB j hj) u).const_mul _
  · exact fun i _ ↦ integrable_finsetSum sB fun j hj ↦
      (integrableOn_mul_of_memLp (hcB j hj) u).const_mul _

/-- Recursive `m`-th separable scalar coefficient of an iterated restricted separable integral
operator: `iteratedSepCoeff μ G s a c u 0 i = ∫ y in G, c i y * u y ∂μ` and
`iteratedSepCoeff μ G s a c u (m + 1) i =
∑ j ∈ s, (∫ τ in G, c i τ * a j τ ∂μ) * iteratedSepCoeff μ G s a c u m j`. -/
@[expose]
def iteratedSepCoeff (μ : Measure α) (G : Set α) (s : Finset ι) (a c : ι → α → 𝕜)
    (u : α → 𝕜) : ℕ → ι → 𝕜
  | 0, i => ∫ y in G, c i y * u y ∂μ
  | m + 1, i => ∑ j ∈ s, (∫ τ in G, c i τ * a j τ ∂μ) * iteratedSepCoeff μ G s a c u m j

@[simp, grind =]
theorem iteratedSepCoeff_zero (μ : Measure α) (G : Set α) (s : Finset ι) (a c : ι → α → 𝕜)
    (u : α → 𝕜) (i : ι) :
    iteratedSepCoeff μ G s a c u 0 i = ∫ y in G, c i y * u y ∂μ :=
  rfl

@[simp, grind =]
theorem iteratedSepCoeff_succ (μ : Measure α) (G : Set α) (s : Finset ι) (a c : ι → α → 𝕜)
    (u : α → 𝕜) (m : ℕ) (i : ι) :
    iteratedSepCoeff μ G s a c u (m + 1) i =
      ∑ j ∈ s, (∫ τ in G, c i τ * a j τ ∂μ) * iteratedSepCoeff μ G s a c u m j :=
  rfl

/-- Iterated power representation for `restrictedSeparableKernelCLM`: `(A ^ (m + 1)) u` agrees
almost everywhere with `t ↦ ∑ i ∈ s, a i t * iteratedSepCoeff μ G s a c u m i`. -/
theorem coeFn_restrictedSeparableKernelCLM_pow_succ {G : Set α} (s : Finset ι)
    {a c : ι → α → 𝕜} (ha : ∀ i ∈ s, MemLp (a i) p μ)
    (hc : ∀ i ∈ s, MemLp (c i) q (μ.restrict G)) (m : ℕ) (u : Lp 𝕜 p μ) :
    (((restrictedSeparableKernelCLM s ha hc ^ (m + 1)) u : Lp 𝕜 p μ) : α → 𝕜) =ᵐ[μ]
      fun t ↦ ∑ i ∈ s, a i t * iteratedSepCoeff μ G s a c u m i := by
  set A := restrictedSeparableKernelCLM s ha hc
  induction m with
  | zero =>
    simpa only [zero_add, pow_one, iteratedSepCoeff_zero] using
      coeFn_restrictedSeparableKernelCLM_sum s ha hc u
  | succ m ih =>
    have hpow : (A ^ (m + 2)) u = A ((A ^ (m + 1)) u) := by
      rw [pow_succ']
      rfl
    rw [hpow]
    filter_upwards [coeFn_restrictedSeparableKernelCLM_sum s ha hc ((A ^ (m + 1)) u)] with t ht
    rw [ht]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    congr 1
    have hint : ∫ τ in G, c i τ * ((A ^ (m + 1)) u) τ ∂μ =
        ∫ τ in G, ∑ j ∈ s, (c i τ * a j τ) * iteratedSepCoeff μ G s a c u m j ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae ih] with τ hτ
      rw [hτ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_assoc]
    rw [hint, integral_finsetSum, iteratedSepCoeff_succ]
    · refine Finset.sum_congr rfl fun j _ ↦ integral_mul_const _ _
    · intro j hj
      have hca : IntegrableOn (fun τ ↦ c i τ * a j τ) G μ :=
        (integrableOn_mul_of_memLp' ((ha j hj).restrict G) (hc i hi)).congr_fun_ae
          (.of_forall fun τ ↦ mul_comm _ _)
      exact hca.mul_const _

/-- Polynomial functional calculus for a finite sum of positive-degree monomials evaluated at
`restrictedSeparableKernelCLM`. -/
theorem coeFn_aeval_sum_monomial_succ_restrictedSeparableKernelCLM {G : Set α} (s : Finset ι)
    {a c : ι → α → 𝕜} (ha : ∀ i ∈ s, MemLp (a i) p μ)
    (hc : ∀ i ∈ s, MemLp (c i) q (μ.restrict G)) (t : Finset ℕ) (b : ℕ → 𝕜) (u : Lp 𝕜 p μ) :
    ((Polynomial.aeval (restrictedSeparableKernelCLM s ha hc)
        (∑ k ∈ t, Polynomial.monomial (k + 1) (b k)) u : Lp 𝕜 p μ) : α → 𝕜) =ᵐ[μ]
      fun x ↦ ∑ k ∈ t, b k * ∑ i ∈ s, a i x * iteratedSepCoeff μ G s a c u k i := by
  set A := restrictedSeparableKernelCLM s ha hc
  have haeval : Polynomial.aeval A (∑ k ∈ t, Polynomial.monomial (k + 1) (b k)) u =
      ∑ k ∈ t, b k • ((A ^ (k + 1)) u) := by
    rw [map_sum, sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      smul_apply]
  have hterm : ∀ k ∈ t,
      ((b k • ((A ^ (k + 1)) u) : Lp 𝕜 p μ) : α → 𝕜) =ᵐ[μ]
        fun x ↦ b k * ∑ i ∈ s, a i x * iteratedSepCoeff μ G s a c u k i := by
    intro k _
    filter_upwards [Lp.coeFn_smul (b k) ((A ^ (k + 1)) u),
      coeFn_restrictedSeparableKernelCLM_pow_succ s ha hc k u] with x h1 h2
    rw [h1, Pi.smul_apply, smul_eq_mul, h2]
  have hall : ∀ᵐ x ∂μ, ∀ k ∈ t,
      (b k • ((A ^ (k + 1)) u) : Lp 𝕜 p μ) x =
        b k * ∑ i ∈ s, a i x * iteratedSepCoeff μ G s a c u k i :=
    (Finset.eventually_all (I := t)).mpr hterm
  rw [haeval]
  filter_upwards [Lp.coeFn_fun_finsetSum t (fun k ↦ b k • ((A ^ (k + 1)) u)), hall] with x hsum hk
  rw [hsum, Finset.sum_congr rfl hk]

/-- Polynomial functional calculus for a sum of monomials
`∑ k ∈ Finset.range (N + 1), Polynomial.monomial k (b k)` evaluated at
`restrictedSeparableKernelCLM`. -/
theorem coeFn_aeval_sum_monomial_restrictedSeparableKernelCLM {G : Set α} (s : Finset ι)
    {a c : ι → α → 𝕜} (ha : ∀ i ∈ s, MemLp (a i) p μ)
    (hc : ∀ i ∈ s, MemLp (c i) q (μ.restrict G)) (N : ℕ) (b : ℕ → 𝕜) (u : Lp 𝕜 p μ) :
    ((Polynomial.aeval (restrictedSeparableKernelCLM s ha hc)
        (∑ k ∈ Finset.range (N + 1), Polynomial.monomial k (b k)) u : Lp 𝕜 p μ) : α → 𝕜) =ᵐ[μ]
      fun x ↦ b 0 * u x +
        ∑ k ∈ Finset.range N, b (k + 1) * ∑ i ∈ s, a i x * iteratedSepCoeff μ G s a c u k i := by
  set A := restrictedSeparableKernelCLM s ha hc
  have hsplit : (∑ k ∈ Finset.range (N + 1), Polynomial.monomial k (b k)) =
      Polynomial.C (b 0) + ∑ k ∈ Finset.range N, Polynomial.monomial (k + 1) (b (k + 1)) := by
    rw [Finset.sum_range_succ', add_comm]
    rfl
  have haeval : Polynomial.aeval A (∑ k ∈ Finset.range (N + 1), Polynomial.monomial k (b k)) u =
      b 0 • u +
        Polynomial.aeval A (∑ k ∈ Finset.range N, Polynomial.monomial (k + 1) (b (k + 1))) u := by
    rw [hsplit, map_add, add_apply, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
      smul_apply, one_apply_eq_self]
  rw [haeval]
  filter_upwards [Lp.coeFn_add (b 0 • u)
      (Polynomial.aeval A (∑ k ∈ Finset.range N, Polynomial.monomial (k + 1) (b (k + 1))) u),
    Lp.coeFn_smul (b 0) u,
    coeFn_aeval_sum_monomial_succ_restrictedSeparableKernelCLM s ha hc
      (Finset.range N) (fun k ↦ b (k + 1)) u] with x hadd hsmul hsum
  rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hsum]

/-- Polynomial functional calculus `Polynomial.aeval A F u` for an arbitrary polynomial `F : 𝕜[X]`
evaluated at `A = restrictedSeparableKernelCLM s ha hc`. -/
theorem coeFn_aeval_restrictedSeparableKernelCLM {G : Set α} (s : Finset ι)
    {a c : ι → α → 𝕜} (ha : ∀ i ∈ s, MemLp (a i) p μ)
    (hc : ∀ i ∈ s, MemLp (c i) q (μ.restrict G)) (F : 𝕜[X]) (u : Lp 𝕜 p μ) :
    ((Polynomial.aeval (restrictedSeparableKernelCLM s ha hc) F u : Lp 𝕜 p μ) : α → 𝕜) =ᵐ[μ]
      fun x ↦ F.coeff 0 * u x +
        ∑ k ∈ Finset.range F.natDegree,
          F.coeff (k + 1) * ∑ i ∈ s, a i x * iteratedSepCoeff μ G s a c u k i := by
  simpa only [← F.as_sum_range] using
    coeFn_aeval_sum_monomial_restrictedSeparableKernelCLM s ha hc F.natDegree F.coeff u

/-- Polynomial functional calculus `Polynomial.aeval A F u` grouped by the left separable
functions `a i`. -/
theorem coeFn_aeval_restrictedSeparableKernelCLM' {G : Set α} (s : Finset ι)
    {a c : ι → α → 𝕜} (ha : ∀ i ∈ s, MemLp (a i) p μ)
    (hc : ∀ i ∈ s, MemLp (c i) q (μ.restrict G)) (F : 𝕜[X]) (u : Lp 𝕜 p μ) :
    ((Polynomial.aeval (restrictedSeparableKernelCLM s ha hc) F u : Lp 𝕜 p μ) : α → 𝕜) =ᵐ[μ]
      fun x ↦ F.coeff 0 * u x +
        ∑ i ∈ s, a i x * ∑ k ∈ Finset.range F.natDegree,
          F.coeff (k + 1) * iteratedSepCoeff μ G s a c u k i := by
  filter_upwards [coeFn_aeval_restrictedSeparableKernelCLM s ha hc F u] with x hx
  rw [hx]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

end RestrictedSeparableKernel

/-! ### Section 3: Concrete positive and negative witnesses on $(\mathbb{R}, \mathrm{volume})$ -/

section Witnesses

private def witnessHalfSet (i : Fin 2) : Set ℝ :=
  if i = 0 then Set.Ico 0 (1 / 2) else Set.Icc (1 / 2) 1

private theorem witnessHalfSet_measurable (i : Fin 2) : MeasurableSet (witnessHalfSet i) := by
  fin_cases i
  · exact measurableSet_Ico
  · exact measurableSet_Icc

private theorem witnessHalfSet_subset_Icc (i : Fin 2) :
    witnessHalfSet i ⊆ Set.Icc (0 : ℝ) 1 := by
  fin_cases i
  · exact Set.Ico_subset_Icc_self.trans (Set.Icc_subset_Icc_right (by norm_num))
  · exact Set.Icc_subset_Icc_left (by norm_num)

private theorem witnessHalfSet_volume (i : Fin 2) :
    (volume : Measure ℝ) (witnessHalfSet i) = ENNReal.ofReal (1 / 2) := by
  fin_cases i
  · change (volume : Measure ℝ) (Set.Ico 0 (1 / 2)) = ENNReal.ofReal (1 / 2)
    rw [Real.volume_Ico, sub_zero]
  · change (volume : Measure ℝ) (Set.Icc (1 / 2) 1) = ENNReal.ofReal (1 / 2)
    rw [Real.volume_Icc]
    norm_num

private def witnessLeftFun (i : Fin 2) : ℝ → ℝ :=
  (witnessHalfSet i).indicator (fun _ ↦ 1)

private def witnessRightFun (i : Fin 2) : ℝ → ℝ :=
  (witnessHalfSet i).indicator (fun _ ↦ 2)

private theorem witnessLeftFun_memLp (p : ℝ≥0∞) (i : Fin 2) :
    MemLp (witnessLeftFun i) p (volume : Measure ℝ) :=
  memLp_indicator_const p (witnessHalfSet_measurable i).nullMeasurableSet (1 : ℝ)
    (Or.inr (by rw [witnessHalfSet_volume]; exact ENNReal.ofReal_ne_top))

private theorem witnessRightFun_memLp (q : ℝ≥0∞) (i : Fin 2) :
    MemLp (witnessRightFun i) q ((volume : Measure ℝ).restrict (Set.Icc 0 1)) :=
  memLp_indicator_const q (witnessHalfSet_measurable i).nullMeasurableSet (2 : ℝ)
    (Or.inr (by
      rw [Measure.restrict_apply (witnessHalfSet_measurable i),
        Set.inter_eq_left.mpr (witnessHalfSet_subset_Icc i), witnessHalfSet_volume]
      exact ENNReal.ofReal_ne_top))

private theorem witness_gram_eq (i j : Fin 2) :
    ∫ τ in Set.Icc (0 : ℝ) 1, witnessRightFun i τ * witnessLeftFun j τ ∂volume =
      if i = j then 1 else 0 := by
  have hdiag : ∀ k : Fin 2,
      ∫ τ in Set.Icc (0 : ℝ) 1, witnessRightFun k τ * witnessLeftFun k τ ∂volume = 1 := by
    intro k
    have hfun : (fun τ ↦ witnessRightFun k τ * witnessLeftFun k τ) =
        (witnessHalfSet k).indicator (fun _ ↦ (2 : ℝ)) := by
      ext τ
      by_cases hτ : τ ∈ witnessHalfSet k <;> simp [witnessRightFun, witnessLeftFun, hτ]
    rw [hfun, setIntegral_indicator (witnessHalfSet_measurable k),
      Set.inter_eq_right.mpr (witnessHalfSet_subset_Icc k), setIntegral_const,
      Measure.real, witnessHalfSet_volume k, ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]
    norm_num
  have hdisj : Disjoint (witnessHalfSet 0) (witnessHalfSet 1) := by
    rw [Set.disjoint_left]
    intro τ h0 h1
    change τ ∈ Set.Ico (0 : ℝ) (1 / 2) at h0
    change τ ∈ Set.Icc (1 / 2 : ℝ) 1 at h1
    linarith [h0.2, h1.1]
  fin_cases i <;> fin_cases j
  · exact hdiag 0
  · have hzero : ∀ τ, witnessRightFun 0 τ * witnessLeftFun 1 τ = 0 := by
      intro τ
      by_cases h0 : τ ∈ witnessHalfSet 0
      · have h1 : τ ∉ witnessHalfSet 1 := Set.disjoint_left.1 hdisj h0
        simp [witnessRightFun, witnessLeftFun, h0, h1]
      · simp [witnessRightFun, h0]
    simp [hzero]
  · have hzero : ∀ τ, witnessRightFun 1 τ * witnessLeftFun 0 τ = 0 := by
      intro τ
      by_cases h1 : τ ∈ witnessHalfSet 1
      · have h0 : τ ∉ witnessHalfSet 0 := Set.disjoint_right.1 hdisj h1
        simp [witnessRightFun, witnessLeftFun, h0, h1]
      · simp [witnessRightFun, h1]
    simp [hzero]
  · exact hdiag 1

/-- Concrete positive witness: a rank-2 separable integral projection on `[0, 1]` acting on
`Lp ℝ p volume` for any Hölder conjugate `1 ≤ p, q ≤ ∞`. -/
def rankTwoProjectionUnitIcc {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q] :
    Lp ℝ p (volume : Measure ℝ) →L[ℝ] Lp ℝ p (volume : Measure ℝ) :=
  restrictedSeparableKernelCLM (G := Set.Icc (0 : ℝ) 1) (Finset.univ : Finset (Fin 2))
    (fun i _ ↦ witnessLeftFun_memLp p i) (fun i _ ↦ witnessRightFun_memLp q i)

/-- Positive witness property: `rankTwoProjectionUnitIcc` is idempotent (`A ^ 2 = A`). -/
theorem rankTwoProjectionUnitIcc_idempotent {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [ENNReal.HolderConjugate p q] :
    (rankTwoProjectionUnitIcc (p := p) (q := q)) ^ 2 =
      rankTwoProjectionUnitIcc (p := p) (q := q) := by
  refine ContinuousLinearMap.ext fun u ↦ Lp.ext ?_
  have hcoeff : ∀ i : Fin 2,
      iteratedSepCoeff (volume : Measure ℝ) (Set.Icc 0 1) Finset.univ
          witnessLeftFun witnessRightFun u 1 i =
        iteratedSepCoeff (volume : Measure ℝ) (Set.Icc 0 1) Finset.univ
          witnessLeftFun witnessRightFun u 0 i := by
    intro i
    rw [iteratedSepCoeff_succ]
    simp_rw [witness_gram_eq i]
    simp
  have h2 : (((rankTwoProjectionUnitIcc (p := p) (q := q) ^ 2) u :
      Lp ℝ p (volume : Measure ℝ)) : ℝ → ℝ) =ᵐ[volume]
      fun t ↦ ∑ i : Fin 2, witnessLeftFun i t *
        iteratedSepCoeff (volume : Measure ℝ) (Set.Icc 0 1) Finset.univ
          witnessLeftFun witnessRightFun u 1 i :=
    coeFn_restrictedSeparableKernelCLM_pow_succ (G := Set.Icc (0 : ℝ) 1) Finset.univ
      (fun i _ ↦ witnessLeftFun_memLp p i) (fun i _ ↦ witnessRightFun_memLp q i) 1 u
  have h1 : (((rankTwoProjectionUnitIcc (p := p) (q := q) ^ 1) u :
      Lp ℝ p (volume : Measure ℝ)) : ℝ → ℝ) =ᵐ[volume]
      fun t ↦ ∑ i : Fin 2, witnessLeftFun i t *
        iteratedSepCoeff (volume : Measure ℝ) (Set.Icc 0 1) Finset.univ
          witnessLeftFun witnessRightFun u 0 i :=
    coeFn_restrictedSeparableKernelCLM_pow_succ (G := Set.Icc (0 : ℝ) 1) Finset.univ
      (fun i _ ↦ witnessLeftFun_memLp p i) (fun i _ ↦ witnessRightFun_memLp q i) 0 u
  rw [pow_one] at h1
  filter_upwards [h2, h1] with t ht2 ht1
  rw [ht2, ht1]
  simp_rw [hcoeff]

/-- Positive witness property: `rankTwoProjectionUnitIcc` fixes the indicator function of
`[0, 1/2)` and hence is nonzero (`A ≠ 0`). -/
theorem rankTwoProjectionUnitIcc_ne_zero {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [ENNReal.HolderConjugate p q] :
    rankTwoProjectionUnitIcc (p := p) (q := q) ≠ 0 := by
  intro hA
  have hμ0 : (volume : Measure ℝ) (witnessHalfSet 0) ≠ ∞ := by
    rw [witnessHalfSet_volume]
    exact ENNReal.ofReal_ne_top
  set u₀ : Lp ℝ p (volume : Measure ℝ) :=
    indicatorConstLp p (witnessHalfSet_measurable 0) hμ0 (1 : ℝ)
  have hu₀_ae : (u₀ : ℝ → ℝ) =ᵐ[volume] witnessLeftFun 0 :=
    indicatorConstLp_coeFn
  have hAu₀ : ((rankTwoProjectionUnitIcc (p := p) (q := q) u₀ :
      Lp ℝ p (volume : Measure ℝ)) : ℝ → ℝ) =ᵐ[volume] witnessLeftFun 0 := by
    filter_upwards [coeFn_restrictedSeparableKernelCLM_sum (G := Set.Icc (0 : ℝ) 1) Finset.univ
      (fun i _ ↦ witnessLeftFun_memLp p i) (fun i _ ↦ witnessRightFun_memLp q i) u₀] with t ht
    rw [rankTwoProjectionUnitIcc, ht]
    have hint : ∀ i : Fin 2,
        ∫ y in Set.Icc (0 : ℝ) 1, witnessRightFun i y * u₀ y ∂volume =
          if i = 0 then 1 else 0 := by
      intro i
      rw [integral_congr_ae (ae_restrict_of_ae (hu₀_ae.mono fun y hy ↦ by rw [hy])),
        witness_gram_eq i 0]
    simp [hint]
  have hzero : witnessLeftFun 0 =ᵐ[volume] (0 : ℝ → ℝ) := by
    have hAu₀_zero : rankTwoProjectionUnitIcc (p := p) (q := q) u₀ = 0 := by
      rw [hA, zero_apply]
    exact hAu₀.symm.trans (hAu₀_zero ▸ Lp.coeFn_zero ℝ p volume)
  have hnull : (volume : Measure ℝ) (witnessHalfSet 0) = 0 := by
    refine measure_mono_null (fun t ht ↦ ?_) (ae_iff.mp hzero)
    simp [witnessLeftFun, ht]
  rw [witnessHalfSet_volume] at hnull
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / 2) := ENNReal.ofReal_pos.mpr (by norm_num)
  exact hpos.ne' hnull

/-- Negative witness: `forall_lp_setIntegral_eq_iff_of_sigmaFinite` fails without `[SigmaFinite μ]`,
as witnessed on `(ℝ, ⊤)` for `p = 1, q = ∞`, `G₁ = G₂ = Set.univ`, `f = 1`, `g = 0`. -/
theorem not_forall_lp_setIntegral_eq_iff_top_measure :
    ¬ ((∀ x : Lp ℝ 1 (⊤ : Measure ℝ),
        ∫ t in Set.univ, (1 : ℝ) * x t ∂(⊤ : Measure ℝ) =
          ∫ t in Set.univ, (0 : ℝ) * x t ∂(⊤ : Measure ℝ)) ↔
      ((fun _ : ℝ ↦ (1 : ℝ)) =ᵐ[(⊤ : Measure ℝ).restrict (Set.univ ∩ Set.univ)]
        (fun _ : ℝ ↦ (0 : ℝ))) ∧
      ((fun _ : ℝ ↦ (1 : ℝ)) =ᵐ[(⊤ : Measure ℝ).restrict (Set.univ \ (Set.univ ∩ Set.univ))]
        0) ∧
      ((fun _ : ℝ ↦ (0 : ℝ)) =ᵐ[(⊤ : Measure ℝ).restrict (Set.univ \ (Set.univ ∩ Set.univ))]
        0)) := by
  intro hiff
  have hlhs : ∀ x : Lp ℝ 1 (⊤ : Measure ℝ),
      ∫ t in Set.univ, (1 : ℝ) * x t ∂(⊤ : Measure ℝ) =
        ∫ t in Set.univ, (0 : ℝ) * x t ∂(⊤ : Measure ℝ) := by
    intro x
    have hx0 : ∀ t : ℝ, x t = 0 := by
      intro t
      by_contra hxt
      have hpos : (0 : ℝ≥0∞) < ‖x t‖ₑ := eNorm_pos.mpr hxt
      have hmarkov := Lp.mul_meas_ge_le_pow_eNorm' x one_ne_zero ENNReal.one_ne_top ‖x t‖ₑ
      have hne : {y : ℝ | ‖x t‖ₑ ≤ ‖x y‖ₑ}.Nonempty := ⟨t, by simp⟩
      have htop : (⊤ : Measure ℝ) {y : ℝ | ‖x t‖ₑ ≤ ‖x y‖ₑ} = ⊤ := by
        change (⊤ : OuterMeasure ℝ) {y : ℝ | ‖x t‖ₑ ≤ ‖x y‖ₑ} = ⊤
        exact OuterMeasure.top_apply hne
      rw [htop, ENNReal.toReal_one, ENNReal.rpow_one, ENNReal.rpow_one,
        ENNReal.mul_top hpos.ne'] at hmarkov
      exact (not_le_of_gt ENNReal.ofReal_lt_top) hmarkov
    simp [hx0]
  have hae : (fun _ : ℝ ↦ (1 : ℝ)) =ᵐ[(⊤ : Measure ℝ)] (fun _ : ℝ ↦ (0 : ℝ)) := by
    simpa only [Set.inter_self, Measure.restrict_univ] using (hiff.mp hlhs).1
  have hnull : (⊤ : Measure ℝ) Set.univ = 0 := by
    refine measure_mono_null (fun t _ ↦ ?_) (ae_iff.mp hae)
    simp
  have htop : (⊤ : Measure ℝ) Set.univ = ⊤ := by
    change (⊤ : OuterMeasure ℝ) Set.univ = ⊤
    exact OuterMeasure.top_apply Set.univ_nonempty
  rw [htop] at hnull
  exact ENNReal.top_ne_zero hnull

end Witnesses

end MeasureTheory
