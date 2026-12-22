/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Ergodic.FockMixing
public import PaperLib.Dynamics.Ergodic.GroupSystem
public import PaperLib.Dynamics.Ergodic.PoissonChaos
public import Mathlib.Data.List.TFAE
public import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv
public import TauCeti.Probability.PointProcess.Poisson.Basic
public import TauCeti.Probability.PointProcess.Poisson.Construction

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Measure.GiryMonad

/-!
# Poisson Suspensions: Product Fock Isometry and Ergodic Characterization

Builds the diagonal product Wiener–Itô–Poisson symmetric Fock unitary equivalence
$\mathcal{F}_s(L^2(L, \ell; \mathbb{C}) \oplus_2 L^2(L, \ell; \mathbb{C})) \simeq_{\ell_i}
L^2(\ell^* \otimes \ell^*; \mathbb{C})$ atop `PaperLib.Dynamics.Ergodic.PoissonChaos` and
proves the **Marchat–Grabinsky–Roy–Avraham-Re'em characterization** of ergodicity and weak mixing
for Poisson suspensions of measure-preserving group actions indexed by an arbitrary group $G$.

## Main declarations

- Re-exported from `PaperLib.Dynamics.Ergodic.PoissonChaos`:
  `MeasureTheory.measurePreserving_map_poissonLaw`, `MeasureTheory.map_comp_map_ae_eq_id`,
  `MeasureTheory.poissonFockEquiv`, `MeasureTheory.poissonFockEquiv_vacuum`,
  `MeasureTheory.poissonFockEquiv_indicatorConst`, `MeasureTheory.poissonFockEquiv_intertwines`.
- `MeasureTheory.poissonProdFockEquiv`, `MeasureTheory.poissonProdFockEquiv_vacuum`,
  `MeasureTheory.prod_map_comp_ae_eq_id`, `MeasureTheory.poissonProdFockEquiv_intertwines`:
  product Fock equivalence and diagonal Koopman intertwining.
- `MeasureTheory.poissonSuspension_tfae`, `MeasureTheory.poissonSuspension_tfae_of_inv`,
  `MeasureTheory.isNullFamily_iff_poissonSuspension_ergodic`,
  `MeasureTheory.isNullFamily_iff_poissonSuspension_weaklyMixing`,
  `MeasureTheory.isNullFamily_iff_poissonSuspension_weaklyMixing_of_inv`,
  `MeasureTheory.isNullFamily_smul_iff_poissonSuspension_weaklyMixing`:
  equivalence between nullity on `(L, ℓ)`, ergodicity, and weak mixing of the suspension.
- `MeasureTheory.exists_nontrivial_poissonSuspension_weaklyMixing`,
  `MeasureTheory.exists_nontrivial_poissonSuspension_not_ergodic`:
  `[Nontrivial]` separation witnesses.

## References

* Howard H. Yang, Ahmed Arafa, Tony Q. S. Quek, H. Vincent Poor, *Spatiotemporal Analysis for
  Age of Information in Random Access Networks under Last-Come First-Serve with Replacement
  Protocol*, arXiv:2109.08825 (2021) (source licensed under CC BY 4.0).
-/

noncomputable section

open Complex Filter Function MeasureTheory PaperLib ProbabilityTheory Set Submodule
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal

namespace MeasureTheory

/-! ### 1. Product Wiener–Itô–Poisson Fock Unitary Equivalence -/

section ProductFockEquivalence

private lemma memLp_two_of_sq {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {f : α → E} (hf : AEStronglyMeasurable f μ)
    (hsq : Integrable (fun x ↦ ‖f x‖ ^ 2) μ) : MemLp f 2 μ := by
  rw [← memLp_norm_iff hf]; exact (memLp_two_iff_integrable_sq hf.norm).mpr (by simpa using hsq)

private def prodWickFun {L : Type*} [MeasurableSpace L] (ℓ : Measure L)
    (P Q : PoissonPartition L ℓ) (p : Measure L × Measure L) : ℂ :=
  poissonWickFun ℓ P.sets P.coeff p.1 * poissonWickFun ℓ Q.sets Q.coeff p.2

private lemma memLp_prodWickFun {L : Type*} [MeasurableSpace L] (ℓ : Measure L) [SigmaFinite ℓ]
    (P Q : PoissonPartition L ℓ) :
    MemLp (prodWickFun ℓ P Q) 2 (ℓ.poissonLaw.prod ℓ.poissonLaw) := by
  have h1 := memLp_poissonWickFun P.measurable P.measure_lt_top P.disjoint P.coeff
  have h2 := memLp_poissonWickFun Q.measurable Q.measure_lt_top Q.disjoint Q.coeff
  exact memLp_two_of_sq
    ((h1.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
      (h2.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd))
    ((h1.norm.integrable_sq.mul_prod h2.norm.integrable_sq).congr (Eventually.of_forall fun p ↦ by
      simp only [prodWickFun, norm_mul, mul_pow]))

private def prodWickLp {L : Type*} [MeasurableSpace L] (ℓ : Measure L) [SigmaFinite ℓ]
    (P Q : PoissonPartition L ℓ) : Lp ℂ 2 (ℓ.poissonLaw.prod ℓ.poissonLaw) :=
  (memLp_prodWickFun ℓ P Q).toLp (prodWickFun ℓ P Q)

private lemma prodWickLp_coeFn_ae {L : Type*} [MeasurableSpace L] (ℓ : Measure L)
    [SigmaFinite ℓ] (P Q : PoissonPartition L ℓ) :
    (⇑(prodWickLp ℓ P Q) : Measure L × Measure L → ℂ) =ᵐ[ℓ.poissonLaw.prod ℓ.poissonLaw]
      prodWickFun ℓ P Q :=
  (memLp_prodWickFun ℓ P Q).coeFn_toLp

private def prodStepVec {L : Type*} [MeasurableSpace L] (ℓ : Measure L)
    (P Q : PoissonPartition L ℓ) : WithLp 2 (Lp ℂ 2 ℓ × Lp ℂ 2 ℓ) :=
  WithLp.toLp 2 (P.step, Q.step)

private lemma inner_prodWickLp {L : Type*} [MeasurableSpace L] (ℓ : Measure L) [SigmaFinite ℓ]
    (P₁ Q₁ P₂ Q₂ : PoissonPartition L ℓ) :
    ⟪prodWickLp ℓ P₁ Q₁, prodWickLp ℓ P₂ Q₂⟫_ℂ =
      ⟪SymmetricFock.expVec (prodStepVec ℓ P₁ Q₁),
        SymmetricFock.expVec (prodStepVec ℓ P₂ Q₂)⟫_ℂ := by
  rw [SymmetricFock.inner_expVec, prodStepVec, prodStepVec, WithLp.prod_inner_apply,
    Complex.exp_add, ← inner_poissonPartition_wick P₁ P₂, ← inner_poissonPartition_wick Q₁ Q₂,
    L2.inner_def, L2.inner_def, L2.inner_def]
  let f₁ := fun θ₁ ↦
    starRingEnd ℂ (poissonWickFun ℓ P₁.sets P₁.coeff θ₁) * poissonWickFun ℓ P₂.sets P₂.coeff θ₁
  let f₂ := fun θ₂ ↦
    starRingEnd ℂ (poissonWickFun ℓ Q₁.sets Q₁.coeff θ₂) * poissonWickFun ℓ Q₂.sets Q₂.coeff θ₂
  have hae1 : (fun θ₁ ↦ ⟪P₁.wick θ₁, P₂.wick θ₁⟫_ℂ) =ᵐ[ℓ.poissonLaw] f₁ := by
    filter_upwards [P₁.wick_coeFn_ae, P₂.wick_coeFn_ae] with θ₁ h1 h2
    rw [h1, h2, RCLike.inner_apply, mul_comm]
  have hae2 : (fun θ₂ ↦ ⟪Q₁.wick θ₂, Q₂.wick θ₂⟫_ℂ) =ᵐ[ℓ.poissonLaw] f₂ := by
    filter_upwards [Q₁.wick_coeFn_ae, Q₂.wick_coeFn_ae] with θ₂ h1 h2
    rw [h1, h2, RCLike.inner_apply, mul_comm]
  have hae12 : (fun p : Measure L × Measure L ↦ ⟪prodWickLp ℓ P₁ Q₁ p, prodWickLp ℓ P₂ Q₂ p⟫_ℂ)
      =ᵐ[ℓ.poissonLaw.prod ℓ.poissonLaw] fun p ↦ f₁ p.1 * f₂ p.2 := by
    filter_upwards [prodWickLp_coeFn_ae ℓ P₁ Q₁, prodWickLp_coeFn_ae ℓ P₂ Q₂] with p h1 h2
    rw [h1, h2, prodWickFun, prodWickFun, RCLike.inner_apply, map_mul]; simp only [f₁, f₂]; ring
  rw [integral_congr_ae hae12, integral_congr_ae hae1, integral_congr_ae hae2,
    (integral_prod_mul f₁ f₂).symm]

private lemma memLp_integral_right {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ : Measure Ω₁} {ν : Measure Ω₂} [SFinite μ] [IsProbabilityMeasure ν]
    {H : Ω₁ × Ω₂ → ℂ} (hH : MemLp H 2 (μ.prod ν)) :
    MemLp (fun ω₁ ↦ ∫ ω₂, H (ω₁, ω₂) ∂ν) 2 μ := by
  have hmeas := hH.aestronglyMeasurable.integral_prod_right'; refine memLp_two_of_sq hmeas ?_
  have hH_sq := hH.norm.integrable_sq
  obtain ⟨G, hG_meas, hG_eq⟩ := hH.aestronglyMeasurable
  obtain ⟨S, hS_sub, hS_meas, hS_zero⟩ := exists_measurable_superset_of_null (ae_iff.mp hG_eq)
  have hae_slice : ∀ᵐ ω₁ ∂μ, ν (Prod.mk ω₁ ⁻¹' S) = 0 :=
    (lintegral_eq_zero_iff' (measurable_measure_prodMk_left hS_meas).aemeasurable).mp
      (by rw [← Measure.prod_apply hS_meas, hS_zero])
  have hae_int : ∀ᵐ ω₁ ∂μ,
      Integrable (fun ω₂ ↦ H (ω₁, ω₂)) ν ∧ Integrable (fun ω₂ ↦ ‖H (ω₁, ω₂)‖ ^ 2) ν := by
    filter_upwards [hae_slice, hH_sq.prod_right_ae] with ω₁ hω₁_null hω₁
    have hm : (fun ω₂ ↦ H (ω₁, ω₂)) =ᵐ[ν] fun ω₂ ↦ G (ω₁, ω₂) :=
      ae_iff.mpr (measure_mono_null (fun _ h ↦ hS_sub h) hω₁_null)
    exact ⟨(memLp_two_of_sq ⟨fun ω₂ ↦ G (ω₁, ω₂),
      hG_meas.comp_measurable measurable_prodMk_left, hm⟩ hω₁).integrable one_le_two, hω₁⟩
  refine hH_sq.integral_prod_left.mono' (hmeas.norm.pow 2) ?_
  filter_upwards [hae_int] with ω₁ ⟨h1, h2⟩; rw [Real.norm_of_nonneg (sq_nonneg _)]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 2).trans ?_
  let g : Ω₂ → ℝ := fun ω₂ ↦ ‖H (ω₁, ω₂)‖; let m : ℝ := ∫ ω₂, g ω₂ ∂ν
  have hnonneg : 0 ≤ ∫ ω₂, (g ω₂ - m) ^ 2 ∂ν := integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : ∫ ω₂, (g ω₂ - m) ^ 2 ∂ν = (∫ ω₂, g ω₂ ^ 2 ∂ν) - m ^ 2 := by
    rw [integral_congr_ae (Eventually.of_forall fun ω₂ ↦
        show (g ω₂ - m) ^ 2 = (g ω₂ ^ 2 - 2 * m * g ω₂) + m ^ 2 from by ring),
      @integral_add _ _ _ _ _ _ (fun ω₂ ↦ g ω₂ ^ 2 - 2 * m * g ω₂) (fun _ ↦ m ^ 2)
        (h2.sub (h1.norm.const_mul (2 * m))) (integrable_const (m ^ 2)),
      @integral_sub _ _ _ _ _ _ (fun ω₂ ↦ g ω₂ ^ 2) (fun ω₂ ↦ 2 * m * g ω₂)
        h2 (h1.norm.const_mul (2 * m)),
      integral_const_mul, integral_const, probReal_univ, one_smul]
    change (∫ ω₂, g ω₂ ^ 2 ∂ν) - 2 * m * m + m ^ 2 = _; ring
  change m ^ 2 ≤ ∫ ω₂, g ω₂ ^ 2 ∂ν; linarith

private lemma memLp_integral_left {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ : Measure Ω₁} {ν : Measure Ω₂} [IsProbabilityMeasure μ] [SFinite ν]
    {H : Ω₁ × Ω₂ → ℂ} (hH : MemLp H 2 (μ.prod ν)) :
    MemLp (fun ω₂ ↦ ∫ ω₁, H (ω₁, ω₂) ∂μ) 2 ν :=
  memLp_integral_right (hH.comp_measurePreserving Measure.measurePreserving_swap)

private lemma ae_eq_zero_of_toLp_eq_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {g : Ω → ℂ} (hg : MemLp g 2 μ) (h0 : hg.toLp g = 0) : g =ᵐ[μ] 0 := by
  filter_upwards [hg.coeFn_toLp, Lp.coeFn_zero ℂ 2 μ] with ω h1 h2
  exact h1.symm.trans (by rw [h0]; exact h2)

private lemma dense_span_expVec_prodStepVec {L : Type*} [MeasurableSpace L] (ℓ : Measure L) :
    Dense (Submodule.span ℂ
      (Set.range (fun p : PoissonPartition L ℓ × PoissonPartition L ℓ ↦
        SymmetricFock.expVec (prodStepVec ℓ p.1 p.2))) :
      Set (SymmetricFock.SymFock (WithLp 2 (Lp ℂ 2 ℓ × Lp ℂ 2 ℓ)))) := by
  refine dense_span_expVec_of_dense_range
    (fun p : PoissonPartition L ℓ × PoissonPartition L ℓ ↦ prodStepVec ℓ p.1 p.2) fun x ↦ ?_
  rcases x with ⟨⟨x₁, x₂⟩⟩; rw [Metric.mem_closure_iff]; intro ε hε
  obtain ⟨_, ⟨P, rfl⟩, hP⟩ := Metric.mem_closure_iff.mp (dense_span_poissonPartition_step ℓ x₁)
    (ε / 2) (half_pos hε)
  obtain ⟨_, ⟨Q, rfl⟩, hQ⟩ := Metric.mem_closure_iff.mp (dense_span_poissonPartition_step ℓ x₂)
    (ε / 2) (half_pos hε)
  refine ⟨prodStepVec ℓ P Q, Set.mem_range_self (P, Q), ?_⟩
  rw [dist_eq_norm, WithLp.prod_norm_eq_of_L2]
  have hsq_le : ‖(WithLp.toLp 2 (x₁, x₂) - prodStepVec ℓ P Q).fst‖ ^ 2 +
      ‖(WithLp.toLp 2 (x₁, x₂) - prodStepVec ℓ P Q).snd‖ ^ 2 ≤
      (dist x₁ P.step + dist x₂ Q.step) ^ 2 := by
    rw [show ‖(WithLp.toLp 2 (x₁, x₂) - prodStepVec ℓ P Q).fst‖ = dist x₁ P.step from
        (dist_eq_norm x₁ P.step).symm,
      show ‖(WithLp.toLp 2 (x₁, x₂) - prodStepVec ℓ P Q).snd‖ = dist x₂ Q.step from
        (dist_eq_norm x₂ Q.step).symm]
    nlinarith [dist_nonneg (x := x₁) (y := P.step), dist_nonneg (x := x₂) (y := Q.step)]
  exact (Real.sqrt_le_sqrt hsq_le).trans_eq
    (Real.sqrt_sq (add_nonneg dist_nonneg dist_nonneg)) |>.trans_lt (by linarith)

private lemma memLp_fourier_wick_mul_fst {L : Type*} [MeasurableSpace L] (ℓ : Measure L)
    [SigmaFinite ℓ] (F : Lp ℂ 2 (ℓ.poissonLaw.prod ℓ.poissonLaw))
    {m₁ : ℕ} (A₁ : Fin m₁ → Set L) (hA₁ : ∀ i, MeasurableSet (A₁ i)) (t₁ : Fin m₁ → ℝ) :
    MemLp (fun p : Measure L × Measure L ↦
      starRingEnd ℂ (poissonWickFun ℓ A₁ (poissonFourierCoeff t₁) p.1) * F p)
      2 (ℓ.poissonLaw.prod ℓ.poissonLaw) := by
  obtain ⟨M, hM⟩ := exists_bound_norm_star_poissonWickFun_fourier ℓ A₁ t₁
  have htop : MemLp (fun p : Measure L × Measure L ↦
      starRingEnd ℂ (poissonWickFun ℓ A₁ (poissonFourierCoeff t₁) p.1))
      ⊤ (ℓ.poissonLaw.prod ℓ.poissonLaw) :=
    memLp_top_of_bound ((continuous_star.measurable.comp ((measurable_poissonWickFun ℓ hA₁
      (poissonFourierCoeff t₁)).comp measurable_fst)).aestronglyMeasurable)
      M (Eventually.of_forall fun p ↦ hM p.1)
  exact (htop.mul (Lp.memLp F)).ae_eq (Eventually.of_forall fun _ ↦ rfl)

private lemma integral_star_wick_prod_left {L : Type*} [MeasurableSpace L] {ℓ : Measure L}
    [SigmaFinite ℓ] (F : Lp ℂ 2 (ℓ.poissonLaw.prod ℓ.poissonLaw))
    (hF : F ∈ (Submodule.span ℂ
      (Set.range (fun p : PoissonPartition L ℓ × PoissonPartition L ℓ ↦ prodWickLp ℓ p.1 p.2)))ᗮ)
    {m₁ : ℕ} (A₁ : Fin m₁ → Set L) (hA₁ : ∀ i, MeasurableSet (A₁ i))
    (hfin₁ : ∀ i, ℓ (A₁ i) < ⊤) (hdisj₁ : Pairwise (Disjoint on A₁)) (t₁ : Fin m₁ → ℝ) :
    ∀ᵐ θ₂ ∂ℓ.poissonLaw, ∫ θ₁,
      starRingEnd ℂ (poissonWickFun ℓ A₁ (poissonFourierCoeff t₁) θ₁) *
        F (θ₁, θ₂) ∂ℓ.poissonLaw = 0 := by
  have hF_orth : ∀ P Q : PoissonPartition L ℓ, ⟪prodWickLp ℓ P Q, F⟫_ℂ = 0 :=
    fun P Q ↦ hF _ (Submodule.subset_span ⟨(P, Q), rfl⟩)
  have hH_memLp := memLp_fourier_wick_mul_fst ℓ F A₁ hA₁ t₁
  let P : PoissonPartition L ℓ := ⟨m₁, A₁, hA₁, hfin₁, hdisj₁, poissonFourierCoeff t₁⟩
  let G₂ := fun θ₂ ↦
    ∫ θ₁, starRingEnd ℂ (poissonWickFun ℓ A₁ (poissonFourierCoeff t₁) θ₁) *
      F (θ₁, θ₂) ∂ℓ.poissonLaw
  have hG₂_memLp : MemLp G₂ 2 ℓ.poissonLaw := memLp_integral_left hH_memLp
  refine ae_eq_zero_of_toLp_eq_zero hG₂_memLp
    (eq_zero_of_integral_star_poissonWickFun_eq_zero _ fun m₂ A₂ hA₂ hfin₂ hdisj₂ t₂ ↦ ?_)
  let Q : PoissonPartition L ℓ := ⟨m₂, A₂, hA₂, hfin₂, hdisj₂, poissonFourierCoeff t₂⟩
  have hsnd : MeasurePreserving Prod.snd (ℓ.poissonLaw.prod ℓ.poissonLaw) ℓ.poissonLaw :=
    ⟨measurable_snd, by simp [Measure.map_snd_prod]⟩
  have hmul_memLp :=
    (memLp_poissonWickFun hA₂ hfin₂ hdisj₂ (poissonFourierCoeff t₂)).comp_measurePreserving hsnd
  have hmeas : AEStronglyMeasurable (fun p : Measure L × Measure L ↦
      starRingEnd ℂ (poissonWickFun ℓ Q.sets Q.coeff p.2) *
        (starRingEnd ℂ (poissonWickFun ℓ A₁ (poissonFourierCoeff t₁) p.1) * F p))
      (ℓ.poissonLaw.prod ℓ.poissonLaw) :=
    (continuous_star.measurable.comp ((measurable_poissonWickFun ℓ hA₂
      (poissonFourierCoeff t₂)).comp measurable_snd)).aestronglyMeasurable.mul
      hH_memLp.aestronglyMeasurable
  have hinter_int :=
    (hmul_memLp.integrable_mul hH_memLp).mono hmeas (Eventually.of_forall fun p ↦ by simp [Q])
  calc
    ∫ θ₂, starRingEnd ℂ (poissonWickFun ℓ A₂ (poissonFourierCoeff t₂) θ₂) *
        hG₂_memLp.toLp G₂ θ₂ ∂ℓ.poissonLaw
      = ∫ θ₂, starRingEnd ℂ (poissonWickFun ℓ Q.sets Q.coeff θ₂) * G₂ θ₂ ∂ℓ.poissonLaw := by
          refine integral_congr_ae ?_; filter_upwards [hG₂_memLp.coeFn_toLp] with θ₂ hG; rw [hG]
    _ = ∫ θ₂, ∫ θ₁, starRingEnd ℂ (poissonWickFun ℓ Q.sets Q.coeff θ₂) *
          (starRingEnd ℂ (poissonWickFun ℓ A₁ (poissonFourierCoeff t₁) θ₁) *
            F (θ₁, θ₂)) ∂ℓ.poissonLaw ∂ℓ.poissonLaw :=
          integral_congr_ae (Eventually.of_forall fun θ₂ ↦ (integral_const_mul _ _).symm)
    _ = ∫ p : Measure L × Measure L, starRingEnd ℂ (poissonWickFun ℓ Q.sets Q.coeff p.2) *
            (starRingEnd ℂ (poissonWickFun ℓ A₁ (poissonFourierCoeff t₁) p.1) * F p)
          ∂(ℓ.poissonLaw.prod ℓ.poissonLaw) := (integral_prod_symm _ hinter_int).symm
    _ = ⟪prodWickLp ℓ P Q, F⟫_ℂ := by
          rw [L2.inner_def]; refine integral_congr_ae ?_
          filter_upwards [prodWickLp_coeFn_ae ℓ P Q] with p hp
          rw [hp, prodWickFun, RCLike.inner_apply, map_mul]; ring
    _ = 0 := hF_orth P Q

private lemma dense_span_prodWickLp {L : Type*} [MeasurableSpace L] (ℓ : Measure L)
    [SigmaFinite ℓ] :
    Dense (Submodule.span ℂ
      (Set.range (fun p : PoissonPartition L ℓ × PoissonPartition L ℓ ↦ prodWickLp ℓ p.1 p.2)) :
      Set (Lp ℂ 2 (ℓ.poissonLaw.prod ℓ.poissonLaw))) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro F hF; have hF_memLp := Lp.memLp F
  have hF_int : Integrable (⇑F) (ℓ.poissonLaw.prod ℓ.poissonLaw) := hF_memLp.integrable one_le_two
  have hrect : ∀ A₁ A₂ : Set (Measure L), MeasurableSet A₁ → MeasurableSet A₂ →
      ∫ p in A₁ ×ˢ A₂, F p ∂(ℓ.poissonLaw.prod ℓ.poissonLaw) = 0 := by
    intro A₁ A₂ hA₁ hA₂
    let H₂ : Measure L × Measure L → ℂ := fun p ↦ A₂.indicator (fun _ ↦ (1 : ℂ)) p.2 * F p
    have htop : MemLp (fun p : Measure L × Measure L ↦ A₂.indicator (fun _ ↦ (1 : ℂ)) p.2)
        ⊤ (ℓ.poissonLaw.prod ℓ.poissonLaw) :=
      memLp_top_of_bound ((Measurable.indicator measurable_const hA₂).comp
        measurable_snd).aestronglyMeasurable 1
        (Eventually.of_forall fun p ↦ by by_cases hp : p.2 ∈ A₂ <;> simp [hp])
    let K : Measure L → ℂ := fun θ₁ ↦ ∫ θ₂, H₂ (θ₁, θ₂) ∂ℓ.poissonLaw
    have hK_eq : ∀ θ₁, K θ₁ = ∫ θ₂ in A₂, F (θ₁, θ₂) ∂ℓ.poissonLaw := fun θ₁ ↦ by
      rw [← integral_indicator hA₂]; exact integral_congr_ae (Eventually.of_forall fun θ₂ ↦ by
        by_cases hθ₂ : θ₂ ∈ A₂ <;> simp [H₂, hθ₂])
    have hK_memLp : MemLp K 2 ℓ.poissonLaw := memLp_integral_right (htop.mul hF_memLp)
    have hK_zero : hK_memLp.toLp K = 0 := by
      refine eq_zero_of_integral_star_poissonWickFun_eq_zero _
        fun m₁ A₁' hA₁' hfin₁' hdisj₁' t₁ ↦ ?_
      let Φ : Measure L × Measure L → ℂ := fun p ↦ A₂.indicator
        (fun θ₂ ↦ starRingEnd ℂ (poissonWickFun ℓ A₁' (poissonFourierCoeff t₁) p.1) *
          F (p.1, θ₂)) p.2
      have hΦ_int : Integrable Φ (ℓ.poissonLaw.prod ℓ.poissonLaw) :=
        ((htop.mul (memLp_fourier_wick_mul_fst ℓ F A₁' hA₁' t₁)).ae_eq (Eventually.of_forall
          fun ⟨_, θ₂⟩ ↦ by by_cases hθ₂ : θ₂ ∈ A₂ <;> simp [Φ, hθ₂])).integrable one_le_two
      have h1 : (∫ θ₁, starRingEnd ℂ (poissonWickFun ℓ A₁' (poissonFourierCoeff t₁) θ₁) *
          K θ₁ ∂ℓ.poissonLaw) = ∫ θ₁, ∫ θ₂, Φ (θ₁, θ₂) ∂ℓ.poissonLaw ∂ℓ.poissonLaw := by
        refine integral_congr_ae (Eventually.of_forall fun θ₁ ↦ ?_)
        dsimp only; rw [hK_eq θ₁, ← integral_const_mul, ← integral_indicator hA₂]
      have h2 : (∫ θ₂, ∫ θ₁, Φ (θ₁, θ₂) ∂ℓ.poissonLaw ∂ℓ.poissonLaw) =
          ∫ θ₂ in A₂, ∫ θ₁, starRingEnd ℂ (poissonWickFun ℓ A₁' (poissonFourierCoeff t₁) θ₁) *
              F (θ₁, θ₂) ∂ℓ.poissonLaw ∂ℓ.poissonLaw := by
        rw [← integral_indicator hA₂]; refine integral_congr_ae (Eventually.of_forall fun θ₂ ↦ ?_)
        by_cases hθ₂ : θ₂ ∈ A₂
        · rw [Set.indicator_of_mem hθ₂]
          exact integral_congr_ae (Eventually.of_forall fun θ₁ ↦ by simp [Φ, hθ₂])
        · rw [Set.indicator_of_notMem hθ₂]
          exact integral_eq_zero_of_ae (Eventually.of_forall fun θ₁ ↦ by simp [Φ, hθ₂])
      have hint_K : ∫ θ₁, starRingEnd ℂ (poissonWickFun ℓ A₁' (poissonFourierCoeff t₁) θ₁) *
          K θ₁ ∂ℓ.poissonLaw = 0 := by
        rw [h1, ← integral_prod Φ hΦ_int, integral_prod_symm Φ hΦ_int, h2]
        refine setIntegral_eq_zero_of_ae_eq_zero ?_
        filter_upwards [integral_star_wick_prod_left F hF A₁' hA₁' hfin₁' hdisj₁' t₁]
          with θ₂ hθ₂ _; exact hθ₂
      refine (integral_congr_ae ?_).symm.trans hint_K
      filter_upwards [hK_memLp.coeFn_toLp] with θ₁ hKθ; rw [hKθ]
    have hK_ae := ae_eq_zero_of_toLp_eq_zero hK_memLp hK_zero
    calc
      ∫ p in A₁ ×ˢ A₂, F p ∂(ℓ.poissonLaw.prod ℓ.poissonLaw)
        = ∫ θ₁ in A₁, K θ₁ ∂ℓ.poissonLaw :=
            (setIntegral_prod (⇑F) (hF_int.integrableOn (s := A₁ ×ˢ A₂))).trans
              (setIntegral_congr_fun hA₁ fun θ₁ _ ↦ (hK_eq θ₁).symm)
      _ = ∫ _ in A₁, (0 : ℂ) ∂ℓ.poissonLaw := setIntegral_congr_ae hA₁ (hK_ae.mono fun _ h _ ↦ h)
      _ = 0 := by simp
  refine lp_eq_zero_of_piSystem _ generateFrom_prod.symm isPiSystem_prod F hF_int ?_ ?_
  · rintro _ ⟨A₁, hA₁, A₂, hA₂, rfl⟩; exact hrect A₁ A₂ hA₁ hA₂
  · simpa [Set.univ_prod_univ] using hrect Set.univ Set.univ MeasurableSet.univ MeasurableSet.univ

private def poissonProdFockEquivPair {L : Type*} [MeasurableSpace L] (ℓ : Measure L)
    [SigmaFinite ℓ] :
    {e : SymmetricFock.SymFock (WithLp 2 (Lp ℂ 2 ℓ × Lp ℂ 2 ℓ)) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (ℓ.poissonLaw.prod ℓ.poissonLaw) //
      ∀ p : PoissonPartition L ℓ × PoissonPartition L ℓ,
        e (SymmetricFock.expVec (prodStepVec ℓ p.1 p.2)) = prodWickLp ℓ p.1 p.2} :=
  linearIsometryEquivOfDenseFamily
    (fun p : PoissonPartition L ℓ × PoissonPartition L ℓ ↦
      SymmetricFock.expVec (prodStepVec ℓ p.1 p.2))
    (fun p : PoissonPartition L ℓ × PoissonPartition L ℓ ↦ prodWickLp ℓ p.1 p.2)
    (fun p q ↦ (inner_prodWickLp ℓ p.1 p.2 q.1 q.2).symm)
    (dense_span_expVec_prodStepVec ℓ)
    (dense_span_prodWickLp ℓ)

/-- **Product Wiener–Itô–Poisson symmetric Fock unitary equivalence**: for any `σ`-finite measure
space `(L, ℓ)`, the symmetric Fock space over `WithLp 2 (Lp ℂ 2 ℓ × Lp ℂ 2 ℓ)` is unitarily
equivalent to `Lp ℂ 2 (ℓ.poissonLaw.prod ℓ.poissonLaw)`. -/
public def poissonProdFockEquiv {L : Type*} [MeasurableSpace L] (ℓ : Measure L) [SigmaFinite ℓ] :
    SymmetricFock.SymFock (WithLp 2 (Lp ℂ 2 ℓ × Lp ℂ 2 ℓ)) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (ℓ.poissonLaw.prod ℓ.poissonLaw) :=
  (poissonProdFockEquivPair ℓ).val

private lemma poissonProdFockEquiv_apply_partition {L : Type*} [MeasurableSpace L] (ℓ : Measure L)
    [SigmaFinite ℓ] (P Q : PoissonPartition L ℓ) :
    poissonProdFockEquiv ℓ (SymmetricFock.expVec (prodStepVec ℓ P Q)) = prodWickLp ℓ P Q :=
  (poissonProdFockEquivPair ℓ).property (P, Q)

/-- `poissonProdFockEquiv` maps the vacuum vector `SymmetricFock.vacuum` to the constant function
`Lp.const 2 (ℓ.poissonLaw.prod ℓ.poissonLaw) (1 : ℂ)`. -/
@[simp]
public theorem poissonProdFockEquiv_vacuum {L : Type*} [MeasurableSpace L] (ℓ : Measure L)
    [SigmaFinite ℓ] :
    poissonProdFockEquiv ℓ SymmetricFock.vacuum =
      Lp.const 2 (ℓ.poissonLaw.prod ℓ.poissonLaw) (1 : ℂ) := by
  let P := PoissonPartition.empty L ℓ
  have hstep : prodStepVec ℓ P P = 0 := by
    apply (WithLp.equiv 2 (Lp ℂ 2 ℓ × Lp ℂ 2 ℓ)).injective
    ext1 <;> simp [prodStepVec, P]
  have hwick : prodWickLp ℓ P P = Lp.const 2 (ℓ.poissonLaw.prod ℓ.poissonLaw) (1 : ℂ) := by
    apply Lp.ext
    filter_upwards [prodWickLp_coeFn_ae ℓ P P,
      Lp.coeFn_const 2 (ℓ.poissonLaw.prod ℓ.poissonLaw) (1 : ℂ)] with p h1 h2
    rw [h1, h2, prodWickFun, poissonWickFun_empty, poissonWickFun_empty, mul_one]; rfl
  rw [← SymmetricFock.expVec_zero_vec, ← hstep, poissonProdFockEquiv_apply_partition ℓ P P, hwick]

/-- Diagonal pushforward along a.e. inverse maps yields a.e. inverse transformations on
`(Measure L × Measure L, ℓ.poissonLaw.prod ℓ.poissonLaw)`. -/
public theorem prod_map_comp_ae_eq_id {L : Type*} [MeasurableSpace L] {ℓ : Measure L}
    [SigmaFinite ℓ] {f₁ f₂ : L → L} (hf₁ : MeasurePreserving f₁ ℓ ℓ)
    (hf₂ : MeasurePreserving f₂ ℓ ℓ) (hcomp : f₁ ∘ f₂ =ᵐ[ℓ] id) :
    ((fun p : Measure L × Measure L ↦ (p.1.map f₁, p.2.map f₁)) ∘
      (fun p : Measure L × Measure L ↦ (p.1.map f₂, p.2.map f₂))) =ᵐ[
        ℓ.poissonLaw.prod ℓ.poissonLaw] id := by
  have hae := map_comp_map_ae_eq_id hf₁ hf₂ hcomp
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hae,
    Measure.quasiMeasurePreserving_snd.ae hae] with p hp1 hp2
  exact Prod.ext hp1 hp2

private lemma prodSusp_mp {L : Type*} [MeasurableSpace L] {ℓ : Measure L} [SigmaFinite ℓ]
    {f : L → L} (hf : MeasurePreserving f ℓ ℓ) :
    MeasurePreserving (fun p : Measure L × Measure L ↦ (p.1.map f, p.2.map f))
      (ℓ.poissonLaw.prod ℓ.poissonLaw) (ℓ.poissonLaw.prod ℓ.poissonLaw) :=
  (measurePreserving_map_poissonLaw hf).prod (measurePreserving_map_poissonLaw hf)

/-- **Product Koopman intertwining of `poissonProdFockEquiv`**: diagonal second quantization on
`SymmetricFock.SymFock (WithLp 2 (Lp ℂ 2 ℓ × Lp ℂ 2 ℓ))` corresponds under `poissonProdFockEquiv`
to the diagonal product Koopman operator on `Lp ℂ 2 (ℓ.poissonLaw.prod ℓ.poissonLaw)`. -/
public theorem poissonProdFockEquiv_intertwines {L : Type*} [MeasurableSpace L] (ℓ : Measure L)
    [SigmaFinite ℓ] {f₁ f₂ : L → L} (hf₁ : MeasurePreserving f₁ ℓ ℓ)
    (hf₂ : MeasurePreserving f₂ ℓ ℓ) (hcomp : f₁ ∘ f₂ =ᵐ[ℓ] id)
    (Φ : SymmetricFock.SymFock (WithLp 2 (Lp ℂ 2 ℓ × Lp ℂ 2 ℓ))) :
    poissonProdFockEquiv ℓ
        (_root_.SymmetricFock.secondQuantUnitary
          ((Lp.compMeasurePreservingₗᵢEquiv (E := ℂ) (p := (2 : ℝ≥0∞)) ℂ hf₁ hf₂
            hcomp).withLpProdCongr 2
            (Lp.compMeasurePreservingₗᵢEquiv (E := ℂ) (p := (2 : ℝ≥0∞)) ℂ hf₁ hf₂ hcomp)) Φ) =
      Lp.compMeasurePreservingₗᵢEquiv (E := ℂ) (p := (2 : ℝ≥0∞)) ℂ
        ((measurePreserving_map_poissonLaw hf₁).prod (measurePreserving_map_poissonLaw hf₁))
        ((measurePreserving_map_poissonLaw hf₂).prod (measurePreserving_map_poissonLaw hf₂))
        (prod_map_comp_ae_eq_id hf₁ hf₂ hcomp)
        (poissonProdFockEquiv ℓ Φ) := by
  let U := Lp.compMeasurePreservingₗᵢEquiv (E := ℂ) (p := (2 : ℝ≥0∞)) ℂ hf₁ hf₂ hcomp
  let U_prod := Lp.compMeasurePreservingₗᵢEquiv (E := ℂ) (p := (2 : ℝ≥0∞)) ℂ
    (prodSusp_mp hf₁) (prodSusp_mp hf₂) (prod_map_comp_ae_eq_id hf₁ hf₂ hcomp)
  let T₁ := (poissonProdFockEquiv ℓ).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (_root_.SymmetricFock.secondQuantUnitary
      (U.withLpProdCongr 2 U)).toContinuousLinearEquiv.toContinuousLinearMap
  let T₂ := U_prod.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (poissonProdFockEquiv ℓ).toContinuousLinearEquiv.toContinuousLinearMap
  refine DFunLike.congr_fun (ContinuousLinearMap.ext_on
    (dense_span_expVec_prodStepVec ℓ) (f := T₁) (g := T₂) ?_) Φ
  rintro _ ⟨⟨P, Q⟩, rfl⟩
  let P' := P.preimage hf₁; let Q' := Q.preimage hf₁
  change poissonProdFockEquiv ℓ
      (_root_.SymmetricFock.secondQuantUnitary (U.withLpProdCongr 2 U)
        (SymmetricFock.expVec (prodStepVec ℓ P Q))) =
    U_prod (poissonProdFockEquiv ℓ (SymmetricFock.expVec (prodStepVec ℓ P Q)))
  have hstep_prod : (U.withLpProdCongr 2 U) (prodStepVec ℓ P Q) = prodStepVec ℓ P' Q' := by
    apply (WithLp.equiv 2 (Lp ℂ 2 ℓ × Lp ℂ 2 ℓ)).injective
    ext1 <;> exact comp_poissonPartition_step hf₁ hf₂ hcomp _
  have hwick_prod : U_prod (prodWickLp ℓ P Q) = prodWickLp ℓ P' Q' := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreservingₗᵢEquiv (E := ℂ) (p := (2 : ℝ≥0∞)) ℂ
        (prodSusp_mp hf₁) (prodSusp_mp hf₂) (prod_map_comp_ae_eq_id hf₁ hf₂ hcomp)
        (prodWickLp ℓ P Q),
      (prodSusp_mp hf₁).quasiMeasurePreserving.ae_eq_comp (prodWickLp_coeFn_ae ℓ P Q),
      prodWickLp_coeFn_ae ℓ P' Q'] with p hp1 hp2 hp3
    simp only [Function.comp_apply] at hp1 hp2
    rw [hp1, hp2, hp3, prodWickFun, prodWickFun,
      compMeasurePreserving_poissonWickFun hf₁ P p.1,
      compMeasurePreserving_poissonWickFun hf₁ Q p.2]
  rw [_root_.SymmetricFock.secondQuantUnitary_expVec, hstep_prod,
    poissonProdFockEquiv_apply_partition ℓ P' Q',
    poissonProdFockEquiv_apply_partition ℓ P Q, hwick_prod]

end ProductFockEquivalence

/-! ### 2. Marchat–Grabinsky–Roy–Avraham-Re'em Ergodic and Weak-Mixing Characterizations -/

section ErgodicCharacterization

/-- **Sufficiency of nullity for weak mixing of Poisson suspensions (general family with right
inverses)**. -/
public theorem IsNullFamily.poissonSuspension_weaklyMixing_of_inv {Θ L : Type*}
    [MeasurableSpace L] {ℓ : Measure L} [SigmaFinite ℓ] {T : Θ → L → L}
    (hT : IsFamilyMeasurePreserving T ℓ)
    (hinv : ∀ θ, ∃ S : L → L, MeasurePreserving S ℓ ℓ ∧ T θ ∘ S =ᵐ[ℓ] id)
    (hnull : IsNullFamily T ℓ) :
    IsFamilyWeaklyMixing (fun θ (θm : Measure L) ↦ θm.map (T θ)) ℓ.poissonLaw := by
  let P := ℓ.poissonLaw.prod ℓ.poissonLaw
  let T_susp : Θ → Measure L → Measure L := fun θ θm ↦ θm.map (T θ)
  have hT_susp : IsFamilyMeasurePreserving T_susp ℓ.poissonLaw :=
    fun θ ↦ measurePreserving_map_poissonLaw (hT θ)
  let T_prod : Θ → Measure L × Measure L → Measure L × Measure L :=
    fun θ p ↦ (T_susp θ p.1, T_susp θ p.2)
  have hT_prod : IsFamilyMeasurePreserving T_prod P := hT_susp.prod hT_susp
  refine ⟨hT_prod, fun E hE hE_inv ↦ ?_⟩
  let f : Lp ℂ 2 P := indicatorConstLp 2 hE (measure_ne_top P E) (1 : ℂ)
  let S : Θ → L → L := fun θ ↦ (hinv θ).choose
  have hS_mp : ∀ θ, MeasurePreserving (S θ) ℓ ℓ := fun θ ↦ (hinv θ).choose_spec.1
  have hTS_id : ∀ θ, T θ ∘ S θ =ᵐ[ℓ] id := fun θ ↦ (hinv θ).choose_spec.2
  let U : Θ → (Lp ℂ 2 ℓ ≃ₗᵢ[ℂ] Lp ℂ 2 ℓ) := fun θ ↦
    Lp.compMeasurePreservingₗᵢEquiv (E := ℂ) (p := (2 : ℝ≥0∞)) ℂ (hT θ) (hS_mp θ) (hTS_id θ)
  let U_prod : Θ → (Lp ℂ 2 P ≃ₗᵢ[ℂ] Lp ℂ 2 P) := fun θ ↦
    Lp.compMeasurePreservingₗᵢEquiv (E := ℂ) (p := (2 : ℝ≥0∞)) ℂ
      (prodSusp_mp (hT θ)) (prodSusp_mp (hS_mp θ))
      (prod_map_comp_ae_eq_id (hT θ) (hS_mp θ) (hTS_id θ))
  have hf_inv : ∀ θ, U_prod θ f = f := fun θ ↦ by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreservingₗᵢEquiv (E := ℂ) (p := (2 : ℝ≥0∞)) ℂ
        (prodSusp_mp (hT θ)) (prodSusp_mp (hS_mp θ))
        (prod_map_comp_ae_eq_id (hT θ) (hS_mp θ) (hTS_id θ)) f,
      (hT_prod θ).quasiMeasurePreserving.ae_eq_comp
        (indicatorConstLp_coeFn (E := ℂ) (p := 2) (hs := hE)
          (hμs := measure_ne_top P E) (c := (1 : ℂ))),
      indicatorConstLp_coeFn (E := ℂ) (p := 2) (hs := hE)
        (hμs := measure_ne_top P E) (c := (1 : ℂ)),
      hE_inv θ] with p hp1 hp2 hp3 hpE
    simp only [Function.comp_apply, T_prod, T_susp] at hp1 hp2
    change (⇑(U_prod θ f) : _ → ℂ) p = (⇑f : _ → ℂ) p
    rw [hp1, show (⇑f : _ → ℂ) (p.1.map (T θ), p.2.map (T θ)) = _ from hp2,
      show (⇑f : _ → ℂ) p = _ from hp3]
    have hiff : T_prod θ p ∈ E ↔ p ∈ E := hpE
    by_cases hp : p ∈ E
    · rw [Set.indicator_of_mem hp, Set.indicator_of_mem (hiff.mpr hp)]
    · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem (fun h ↦ hp (hiff.mp h))]
  let Φ := (poissonProdFockEquiv ℓ).symm f
  have hΦ_inv :
      ∀ θ, _root_.SymmetricFock.secondQuantUnitary ((U θ).withLpProdCongr 2 (U θ)) Φ = Φ :=
    fun θ ↦ by
      apply (poissonProdFockEquiv ℓ).injective
      rw [poissonProdFockEquiv_intertwines ℓ (hT θ) (hS_mp θ) (hTS_id θ) Φ,
        LinearIsometryEquiv.apply_symm_apply, hf_inv θ]
  have hU_no_fin : PaperLib.SymmetricFock.HasNoFiniteDimInvariantSubspace U := fun W _ hW_inv ↦
    hnull.no_nontrivial_finiteDimensional_invariant_subspace hT W fun θ w hw ↦ by
      simpa [U, Lp.compMeasurePreservingₗᵢEquiv_apply] using hW_inv θ w hw
  obtain ⟨c, hc⟩ :=
    PaperLib.SymmetricFock.mem_span_vacuum_of_invariant_symFock_prod U hU_no_fin hΦ_inv
  have hf_eq : f = c • Lp.const 2 P (1 : ℂ) := by
    rw [show f = poissonProdFockEquiv ℓ Φ from (LinearIsometryEquiv.apply_symm_apply _ _).symm,
      hc, map_smul, poissonProdFockEquiv_vacuum]
  have hae_ind : (fun p : Measure L × Measure L ↦ E.indicator (fun _ ↦ (1 : ℂ)) p) =ᵐ[P]
      fun _ ↦ c := by
    filter_upwards [indicatorConstLp_coeFn (E := ℂ) (p := 2) (hs := hE)
        (hμs := measure_ne_top P E) (c := (1 : ℂ)),
      hf_eq ▸ Lp.coeFn_smul c (Lp.const 2 P (1 : ℂ)), Lp.coeFn_const 2 P (1 : ℂ)] with p hp1 hp2 hp3
    rw [← hp1, hp2, Pi.smul_apply, hp3, Function.const_apply, smul_eq_mul, mul_one]
  by_cases hc0 : c = 0
  · left; rw [hc0] at hae_ind
    refine measure_mono_null (fun p hpE ↦ ?_) (ae_iff.mp hae_ind); simp [hpE]
  · right; refine measure_mono_null (fun p hpEc ↦ ?_) (ae_iff.mp hae_ind)
    have hpE : p ∉ E := hpEc; simp [hpE, Ne.symm hc0]

/-- **Necessity of nullity for ergodicity of Poisson suspensions**. -/
public theorem IsFamilyErgodic.isNullFamily_of_poissonSuspension {Θ L : Type*} [MeasurableSpace L]
    {ℓ : Measure L} [SigmaFinite ℓ] {T : Θ → L → L} (hT : IsFamilyMeasurePreserving T ℓ)
    (herg : IsFamilyErgodic (fun θ (θm : Measure L) ↦ θm.map (T θ)) ℓ.poissonLaw) :
    IsNullFamily T ℓ := by
  intro A hA hA_inv; by_contra hne; push Not at hne; rcases hne with ⟨hA0, hAtop⟩
  have hAfin : ℓ A < ⊤ := lt_top_iff_ne_top.mpr hAtop
  let E : Set (Measure L) := {θm : Measure L | θm A = 0}
  have hE : MeasurableSet E := (Measure.measurable_coe hA) (measurableSet_singleton 0)
  have hE_inv : ∀ θ, (fun θm : Measure L ↦ θm.map (T θ)) ⁻¹' E =ᵐ[ℓ.poissonLaw] E := by
    intro θ; let D := symmDiff (T θ ⁻¹' A) A
    have hD_meas : MeasurableSet D := ((hT θ).measurable hA).symmDiff hA
    have hD_null : ℓ D = 0 := by
      refine measure_mono_null (fun x hxD ↦ ?_) (ae_iff.mp (hA_inv θ))
      rw [Set.mem_symmDiff, Set.mem_preimage] at hxD; rw [Set.mem_ofPred_eq]
      exact fun hx ↦ by have hiff : x ∈ T θ ⁻¹' A ↔ x ∈ A := hx; tauto
    have hlint : ∫⁻ θm : Measure L, θm D ∂ℓ.poissonLaw = 0 := by
      rw [← Measure.join_apply hD_meas, Measure.join_poissonLaw, hD_null]
    filter_upwards
      [(lintegral_eq_zero_iff' (Measure.measurable_coe hD_meas).aemeasurable).mp hlint]
      with θm hθm
    have hae_eq : (T θ ⁻¹' A : Set L) =ᵐ[θm] A := by
      change ∀ᵐ x ∂θm, x ∈ T θ ⁻¹' A ↔ x ∈ A; rw [ae_iff]
      refine measure_mono_null (fun x hx ↦ ?_) hθm
      rw [Set.mem_symmDiff, Set.mem_preimage]; by_cases h1 : T θ x ∈ A <;> simp_all
    change ((θm.map (T θ)) A = 0) ↔ (θm A = 0)
    rw [Measure.map_apply (hT θ).measurable hA, measure_congr hae_eq]
  have hlaw := (Measure.isPoissonRandomMeasure_poissonLaw ℓ).hasLaw hA hAfin
  have hprob : ℓ.poissonLaw E = ENNReal.ofReal (Real.exp (- (ℓ A).toNNReal)) := by
    have hmap0 : Measure.map (fun θm : Measure L ↦ θm A) ℓ.poissonLaw {0} = ℓ.poissonLaw E := by
      rw [show E = (fun θm : Measure L ↦ θm A) ⁻¹' {0} from rfl,
        Measure.map_apply (Measure.measurable_coe hA) (measurableSet_singleton 0)]
    have hmap_eq : Measure.map (fun θm : Measure L ↦ θm A) ℓ.poissonLaw =
        Measure.map (Nat.cast : ℕ → ℝ≥0∞) (poissonMeasure (ℓ A).toNNReal) := hlaw.map_eq
    rw [← hmap0, hmap_eq,
      Measure.map_apply Measurable.of_discrete (measurableSet_singleton 0),
      show ((Nat.cast : ℕ → ℝ≥0∞) ⁻¹' {0} : Set ℕ) = {0} from by ext n; simp,
      poissonMeasure_singleton]; simp
  have hr_pos : 0 < ((ℓ A).toNNReal : ℝ) := NNReal.coe_pos.mpr (ENNReal.toNNReal_pos hA0 hAfin.ne)
  rcases herg.2 E hE hE_inv with h0 | hc0
  · exact (ne_of_gt (ENNReal.ofReal_pos.mpr (Real.exp_pos _))) (hprob ▸ h0)
  · have hadd := measure_add_measure_compl hE (μ := ℓ.poissonLaw)
    rw [hc0, add_zero, measure_univ] at hadd
    exact (ne_of_lt (ENNReal.ofReal_lt_one.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hr_pos))))
      (hprob ▸ hadd)

/-- **Marchat–Grabinsky–Roy–Avraham-Re'em TFAE characterization (general family with a.e. right
inverses)**. -/
public theorem poissonSuspension_tfae_of_inv {Θ L : Type*} [MeasurableSpace L]
    {ℓ : Measure L} [SigmaFinite ℓ] {T : Θ → L → L}
    (hT : IsFamilyMeasurePreserving T ℓ)
    (hinv : ∀ θ, ∃ S : L → L, MeasurePreserving S ℓ ℓ ∧ T θ ∘ S =ᵐ[ℓ] id) :
    [ IsNullFamily T ℓ, IsFamilyErgodic (fun θ (θm : Measure L) ↦ θm.map (T θ)) ℓ.poissonLaw,
      IsFamilyWeaklyMixing (fun θ (θm : Measure L) ↦ θm.map (T θ)) ℓ.poissonLaw ].TFAE := by
  tfae_have 1 → 3 := fun h ↦ h.poissonSuspension_weaklyMixing_of_inv hT hinv
  tfae_have 3 → 2 := fun h ↦ h.isFamilyErgodic
  tfae_have 2 → 1 := fun h ↦ h.isNullFamily_of_poissonSuspension hT; tfae_finish

/-- Equivalence between `IsNullFamily T ℓ` and weak mixing of the Poisson suspension. -/
public theorem isNullFamily_iff_poissonSuspension_weaklyMixing_of_inv {Θ L : Type*}
    [MeasurableSpace L] {ℓ : Measure L} [SigmaFinite ℓ] {T : Θ → L → L}
    (hT : IsFamilyMeasurePreserving T ℓ)
    (hinv : ∀ θ, ∃ S : L → L, MeasurePreserving S ℓ ℓ ∧ T θ ∘ S =ᵐ[ℓ] id) :
    IsNullFamily T ℓ ↔
      IsFamilyWeaklyMixing (fun θ (θm : Measure L) ↦ θm.map (T θ)) ℓ.poissonLaw :=
  (poissonSuspension_tfae_of_inv hT hinv).out 1 3

/-- **Marchat–Grabinsky–Roy–Avraham-Re'em TFAE characterization for arbitrary groups**. -/
public theorem poissonSuspension_tfae {G L : Type*} [Group G] [MeasurableSpace L]
    {ℓ : Measure L} [SigmaFinite ℓ] {T : G → L → L}
    (hT_mp : ∀ g, MeasurePreserving (T g) ℓ ℓ)
    (hT_one : T 1 =ᵐ[ℓ] id) (hT_mul : ∀ g h, T (g * h) =ᵐ[ℓ] T g ∘ T h) :
    [ IsNullFamily T ℓ, IsFamilyErgodic (fun g (θ : Measure L) ↦ θ.map (T g)) ℓ.poissonLaw,
      IsFamilyWeaklyMixing (fun g (θ : Measure L) ↦ θ.map (T g)) ℓ.poissonLaw ].TFAE :=
  poissonSuspension_tfae_of_inv hT_mp
    fun g ↦ ⟨T g⁻¹, hT_mp g⁻¹, (hT_mul g g⁻¹).symm.trans (by simpa using hT_one)⟩

/-- Ergodicity of the Poisson suspension of a measure-preserving `G`-action is equivalent to
`IsNullFamily T ℓ`. -/
public theorem isNullFamily_iff_poissonSuspension_ergodic {G L : Type*} [Group G]
    [MeasurableSpace L] {ℓ : Measure L} [SigmaFinite ℓ] {T : G → L → L}
    (hT_mp : ∀ g, MeasurePreserving (T g) ℓ ℓ)
    (hT_one : T 1 =ᵐ[ℓ] id) (hT_mul : ∀ g h, T (g * h) =ᵐ[ℓ] T g ∘ T h) :
    IsNullFamily T ℓ ↔ IsFamilyErgodic (fun g (θ : Measure L) ↦ θ.map (T g)) ℓ.poissonLaw :=
  (poissonSuspension_tfae hT_mp hT_one hT_mul).out 1 2

/-- Weak mixing of the Poisson suspension of a measure-preserving `G`-action is equivalent to
`IsNullFamily T ℓ`. -/
public theorem isNullFamily_iff_poissonSuspension_weaklyMixing {G L : Type*} [Group G]
    [MeasurableSpace L] {ℓ : Measure L} [SigmaFinite ℓ] {T : G → L → L}
    (hT_mp : ∀ g, MeasurePreserving (T g) ℓ ℓ)
    (hT_one : T 1 =ᵐ[ℓ] id) (hT_mul : ∀ g h, T (g * h) =ᵐ[ℓ] T g ∘ T h) :
    IsNullFamily T ℓ ↔
      IsFamilyWeaklyMixing (fun g (θ : Measure L) ↦ θ.map (T g)) ℓ.poissonLaw :=
  (poissonSuspension_tfae hT_mp hT_one hT_mul).out 1 3

/-- Specialization of `isNullFamily_iff_poissonSuspension_weaklyMixing` to
`SMulInvariantMeasure`. -/
public theorem isNullFamily_smul_iff_poissonSuspension_weaklyMixing {G L : Type*}
    [Group G] [MeasurableSpace L] [MulAction G L] [MeasurableConstSMul G L]
    (ℓ : Measure L) [SigmaFinite ℓ] [SMulInvariantMeasure G L ℓ] :
    IsNullFamily (fun (g : G) (x : L) ↦ g • x) ℓ ↔
      IsFamilyWeaklyMixing (fun (g : G) (θ : Measure L) ↦ θ.map (fun x ↦ g • x))
        ℓ.poissonLaw :=
  isNullFamily_iff_poissonSuspension_weaklyMixing
    (fun g ↦ measurePreserving_smul g ℓ)
    (Eventually.of_forall fun x ↦ one_smul G x)
    (fun g h ↦ Eventually.of_forall fun x ↦ mul_smul g h x)

end ErgodicCharacterization

/-! ### 3. `[Nontrivial]` Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- `[Nontrivial]` positive witness: the translation action of `Multiplicative ℤ` on
`(ℤ, Measure.count)` is a null action whose Poisson suspension is weakly mixing. -/
public theorem exists_nontrivial_poissonSuspension_weaklyMixing :
    ∃ (G L : Type) (_ : Group G) (_ : MeasurableSpace L) (ℓ : Measure L)
      (_ : SigmaFinite ℓ) (T : G → L → L) (_ : Nontrivial (Measure L)),
      (∀ g, MeasurePreserving (T g) ℓ ℓ) ∧ T 1 =ᵐ[ℓ] id ∧
        (∀ g h, T (g * h) =ᵐ[ℓ] T g ∘ T h) ∧
        IsFamilyWeaklyMixing (fun g (θ : Measure L) ↦ θ.map (T g)) ℓ.poissonLaw := by
  let T : Multiplicative ℤ → ℤ → ℤ := fun g x ↦ Multiplicative.toAdd g + x
  have hmp : ∀ g, MeasurePreserving (T g) Measure.count Measure.count :=
    fun g ↦ measurePreserving_add_left Measure.count (Multiplicative.toAdd g)
  have hone : T 1 =ᵐ[Measure.count] id := Eventually.of_forall fun x ↦ by simp [T]
  have hmul : ∀ g h, T (g * h) =ᵐ[Measure.count] T g ∘ T h :=
    fun g h ↦ Eventually.of_forall fun x ↦ by simp [T, add_assoc]
  have hnull : IsNullFamily T Measure.count := by
    intro A _ hinv
    rcases A.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · exact Or.inl measure_empty
    · right; suffices huniv : A = Set.univ by rw [huniv, Measure.count_univ]; simp
      ext y; simp only [Set.mem_univ, iff_true]; let g := Multiplicative.ofAdd (y - x₀)
      have hzero : Measure.count {x : ℤ | ¬ (x ∈ T g ⁻¹' A ↔ x ∈ A)} = 0 := by
        rw [← ae_iff]; exact hinv g
      by_contra hy
      have hmem : x₀ ∈ {x : ℤ | ¬ (x ∈ T g ⁻¹' A ↔ x ∈ A)} := by simp [T, g, hy, hx₀]
      have h1 : (1 : ℝ≥0∞) ≤ 0 := by
        calc (1 : ℝ≥0∞) = Measure.count ({x₀} : Set ℤ) := (Measure.count_singleton x₀).symm
          _ ≤ Measure.count {x : ℤ | ¬ (x ∈ T g ⁻¹' A ↔ x ∈ A)} :=
              measure_mono (Set.singleton_subset_iff.mpr hmem)
          _ = 0 := hzero
      exact one_ne_zero (nonpos_iff_eq_zero.mp h1)
  have hnontriv : Nontrivial (Measure ℤ) := ⟨⟨0, Measure.dirac 0, fun h ↦ by
    have h0 := congrArg (fun μ : Measure ℤ ↦ μ Set.univ) h; simp at h0⟩⟩
  exact ⟨Multiplicative ℤ, ℤ, inferInstance, inferInstance, Measure.count, inferInstance, T,
    hnontriv, hmp, hone, hmul,
    (isNullFamily_iff_poissonSuspension_weaklyMixing hmp hone hmul).mp hnull⟩

/-- `[Nontrivial]` negative sharpness witness: the trivial action on `(ℝ, Measure.dirac 0)` is
measure-preserving but not null, so its Poisson suspension is not ergodic. -/
public theorem exists_nontrivial_poissonSuspension_not_ergodic :
    ∃ (G L : Type) (_ : Group G) (_ : MeasurableSpace L) (ℓ : Measure L)
      (_ : SigmaFinite ℓ) (T : G → L → L) (_ : Nontrivial (Measure L)),
      (∀ g, MeasurePreserving (T g) ℓ ℓ) ∧ T 1 =ᵐ[ℓ] id ∧
        (∀ g h, T (g * h) =ᵐ[ℓ] T g ∘ T h) ∧
        ¬ IsFamilyErgodic (fun g (θ : Measure L) ↦ θ.map (T g)) ℓ.poissonLaw := by
  let ℓ : Measure ℝ := Measure.dirac 0; let T : Multiplicative ℤ → ℝ → ℝ := fun _ x ↦ x
  have hmp : ∀ g, MeasurePreserving (T g) ℓ ℓ := fun _ ↦ MeasurePreserving.id ℓ
  have hone : T 1 =ᵐ[ℓ] id := EventuallyEq.rfl
  have hmul : ∀ g h, T (g * h) =ᵐ[ℓ] T g ∘ T h := fun _ _ ↦ EventuallyEq.rfl
  have hnot_null : ¬ IsNullFamily T ℓ := by
    intro hnull; have heval : ℓ {(0 : ℝ)} = 1 := Measure.dirac_apply_of_mem (Set.mem_singleton 0)
    rcases hnull {(0 : ℝ)} (measurableSet_singleton 0) (fun _ ↦ Filter.EventuallyEqSet.rfl) with
      h0 | htop
    · exact one_ne_zero (heval ▸ h0)
    · exact ENNReal.one_ne_top (heval ▸ htop)
  have hnontriv : Nontrivial (Measure ℝ) := ⟨⟨0, Measure.dirac 0, fun h ↦ by
    have h0 := congrArg (fun μ : Measure ℝ ↦ μ Set.univ) h; simp at h0⟩⟩
  exact ⟨Multiplicative ℤ, ℝ, inferInstance, inferInstance, ℓ, inferInstance, T, hnontriv,
    hmp, hone, hmul,
    mt (isNullFamily_iff_poissonSuspension_ergodic hmp hone hmul).mpr hnot_null⟩

end Witnesses

end MeasureTheory
