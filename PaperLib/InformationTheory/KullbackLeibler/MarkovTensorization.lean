module

public import PaperLib.InformationTheory.KullbackLeibler.Transport
public import Mathlib.Analysis.Normed.Lp.PiLp
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Kernel.Basic
import TauCeti.Probability.Kernel.Composition.MeasureCompProd
import TauCeti.Probability.Kernel.Composition.Power

/-!
# Markov Chain Trajectory Tensorization of $T_1$ Transportation–Entropy Inequalities

This module develops unconditional Bobkov–Götze duality, finite-prefix trajectory Markov kernels,
and Djellout–Guillin–Wu trajectory tensorization of Marton's `L¹` transportation–entropy
inequality `T₁`:

1. **Unconditional Bobkov–Götze duality and Lipschitz variance bound**:
   `InformationTheory.HasTransportEntropy.hasFiniteMoment_one` removes the `L¹`-moment
   assumption from `hasTransportEntropy_iff_forall_lipschitzWith_hasSubgaussianMGF`, yielding
   `InformationTheory.hasTransportEntropy_iff_forall_lipschitzWith_hasSubgaussianMGF'`,
   `InformationTheory.HasTransportEntropy.hasSubgaussianMGF_of_lipschitzWith'`,
   `InformationTheory.HasTransportEntropy.integrable_of_lipschitzWith`,
   `InformationTheory.HasTransportEntropy.memLp_of_lipschitzWith`, and
   `InformationTheory.HasTransportEntropy.variance_le_of_lipschitzWith` (`Var[f; μ] ≤ c * K ^ 2`).
2. **Finite-prefix trajectory kernels and Markov path-law identification**:
   `ProbabilityTheory.Kernel.trajPrefixKernel` constructs the `N`-step trajectory kernel
   `X → Measure (Fin N → X)` recursively via kernel composition-product `⊗ₖ`, and
   `ProbabilityTheory.Kernel.trajPrefixKernel_eq_map_markovChainLaw_succ`,
   `ProbabilityTheory.Kernel.map_markovChainLaw_prefix_eq`,
   `ProbabilityTheory.Kernel.markovChainLaw_map_shift`, and
   `ProbabilityTheory.Kernel.markovChainLaw_map_pair_add` identify its laws with the
   finite-dimensional marginals of `TauCeti.Probability.markovChainLaw`.
3. **Djellout–Guillin–Wu trajectory tensorization of `T₁`**:
   under uniform one-step `T₁(c)` (`∀ x, HasTransportEntropy (κ x) c`) and `1`-Wasserstein
   contraction (`W₁(κ x, κ y) ≤ γ d(x, y)`), simultaneous induction on the horizon `N` establishes
   the Lipschitz and sub-Gaussian MGF bounds on `PiLp 1 (fun _ : Fin N ↦ X)` with recursive
   constants `dgwLipschitzConst γ N` and `dgwSubgaussianConst c γ N`.

## Main declarations

* `InformationTheory.HasTransportEntropy.hasFiniteMoment_one`,
  `InformationTheory.hasTransportEntropy_iff_forall_lipschitzWith_hasSubgaussianMGF'`,
  `InformationTheory.HasTransportEntropy.hasSubgaussianMGF_of_lipschitzWith'`,
  `InformationTheory.HasTransportEntropy.integrable_of_lipschitzWith`,
  `InformationTheory.HasTransportEntropy.memLp_of_lipschitzWith`,
  `InformationTheory.HasTransportEntropy.memLp_two_of_lipschitzWith`,
  `InformationTheory.HasTransportEntropy.variance_le_of_lipschitzWith`.
* `ProbabilityTheory.Kernel.trajPrefixKernel`, `ProbabilityTheory.Kernel.markovChainLaw_map_shift`,
  `ProbabilityTheory.Kernel.markovChainLaw_map_shift_add`,
  `ProbabilityTheory.Kernel.trajPrefixKernel_eq_map_markovChainLaw_succ`,
  `ProbabilityTheory.Kernel.map_markovChainLaw_prefix_eq`,
  `ProbabilityTheory.Kernel.markovChainLaw_map_pair_add`.
* `ProbabilityTheory.Kernel.dgwLipschitzConst`, `ProbabilityTheory.Kernel.dgwSubgaussianConst`,
  `ProbabilityTheory.Kernel.dgw_trajPrefixKernel_lipschitz_and_hasSubgaussianMGF`,
  `ProbabilityTheory.Kernel.hasTransportEntropy_trajPrefixKernel`,
  `ProbabilityTheory.Kernel.hasTransportEntropy_markovChainLaw_prefix_succ`.

## References

* Muhammad Abdullah Naeem, Miroslav Pajic, *Transportation-Inequalities, Lyapunov Stability and
  Sampling for Dynamical Systems on Continuous State Space*, arXiv:2205.12448 (2022) (source
  licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Real Filter Set
open scoped ENNReal NNReal Topology

namespace InformationTheory

/-! ### Unconditional Bobkov–Götze duality and Lipschitz variance bound -/

section UnconditionalBobkovGotze

variable {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [OpensMeasurableSpace X]

/-- Every probability measure satisfying Marton's `L¹` transportation–entropy inequality
`HasTransportEntropy ν c` automatically has a finite first moment
(`TauCeti.HasFiniteMoment 1 ν`). -/
theorem HasTransportEntropy.hasFiniteMoment_one {ν : Measure X} [IsProbabilityMeasure ν]
    {c : ℝ≥0} (hT : HasTransportEntropy ν c) : TauCeti.HasFiniteMoment 1 ν := by
  obtain ⟨x₀⟩ := ν.nonempty_of_neZero
  have huniv : (⋃ n : ℕ, Metric.ball x₀ ((n : ℝ) + 1)) = univ := by
    ext x; simp only [mem_iUnion, Metric.mem_ball, mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_gt (dist x₀ x); exact ⟨n, by rw [dist_comm]; linarith⟩
  have hex : ∃ n : ℕ, ν (Metric.ball x₀ ((n : ℝ) + 1)) ≠ 0 := by
    by_contra! hzero
    have hnull : ν univ = 0 := by rw [← huniv, measure_iUnion_null_iff]; exact hzero
    rw [measure_univ] at hnull; exact one_ne_zero hnull
  obtain ⟨n, hn⟩ := hex
  set B : Set X := Metric.ball x₀ ((n : ℝ) + 1)
  have hB_meas : MeasurableSet B := Metric.isOpen_ball.measurableSet
  set μ : Measure X := (ν B)⁻¹ • ν.restrict B
  have hμ_prob : IsProbabilityMeasure μ := ⟨by
    rw [smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hn (measure_ne_top ν B)⟩
  have hμ_ae : ∀ᵐ y ∂μ, y ∈ B := by
    rw [ae_iff, smul_apply, smul_eq_mul, Measure.restrict_apply' hB_meas]
    have hempty : {a : X | a ∉ B} ∩ B = ∅ := by ext x; simp
    rw [hempty, measure_empty, mul_zero]
  have hμ_mom : TauCeti.HasFiniteMoment 1 μ :=
    TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded x₀ Metric.isBounded_ball hμ_ae
  have hμ_eq_wd : μ = ν.withDensity (B.indicator fun _ ↦ (ν B)⁻¹) := by
    ext s hs
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply hs, withDensity_apply _ hs,
      ← lintegral_indicator hs, Set.indicator_indicator, lintegral_indicator (hs.inter hB_meas),
      setLIntegral_const]
  have hac : μ ≪ ν := by rw [hμ_eq_wd]; exact withDensity_absolutelyContinuous _ _
  have hrn : μ.rnDeriv ν =ᵐ[ν] B.indicator fun _ ↦ (ν B)⁻¹ := by
    rw [hμ_eq_wd]; exact Measure.rnDeriv_withDensity ν (measurable_const.indicator hB_meas)
  have hllr_ae : llr μ ν =ᵐ[μ] fun _ ↦ Real.log ((ν B)⁻¹).toReal := by
    filter_upwards [hac.ae_le hrn, hμ_ae] with x hx hxB; simp [llr, hx, Set.indicator_of_mem hxB]
  have hW_μν : TauCeti.wassersteinEDist 1 μ ν ≠ ∞ := by
    have hkl : klDiv μ ν ≠ ∞ := klDiv_ne_top hac ((integrable_const _).congr hllr_ae.symm)
    have hsq := hT.wassersteinEDist_sq_le μ hkl
    intro htop; rw [htop, ENNReal.top_pow two_ne_zero, top_le_iff] at hsq
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top 2) ENNReal.coe_ne_top)
      hkl hsq
  have hW_x₀μ : TauCeti.wassersteinEDist 1 (Measure.dirac x₀) μ ≠ ∞ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_dirac_ne_top measurable_edist x₀ μ).mp hμ_mom
  have hW_x₀ν : TauCeti.wassersteinEDist 1 (Measure.dirac x₀) ν ≠ ∞ := by
    have htri := TauCeti.wassersteinEDist_triangle_dirac measurable_edist le_rfl ν μ x₀
    rw [TauCeti.wassersteinEDist_comm measurable_edist 1 ν (Measure.dirac x₀),
      TauCeti.wassersteinEDist_comm measurable_edist 1 ν μ,
      TauCeti.wassersteinEDist_comm measurable_edist 1 μ (Measure.dirac x₀)] at htri
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hW_μν, hW_x₀μ⟩) htri
  exact (TauCeti.hasFiniteMoment_iff_wassersteinEDist_dirac_ne_top measurable_edist x₀ ν).mpr
    hW_x₀ν

/-- Unconditional Bobkov–Götze sub-Gaussian MGF bound for `K`-Lipschitz observables under
`HasTransportEntropy ν c`, with no separate finite-moment hypothesis. -/
theorem HasTransportEntropy.hasSubgaussianMGF_of_lipschitzWith' {ν : Measure X}
    [IsProbabilityMeasure ν] {c K : ℝ≥0} (hT : HasTransportEntropy ν c)
    {f : X → ℝ} (hf : LipschitzWith K f) :
    HasSubgaussianMGF (fun x ↦ f x - ∫ y, f y ∂ν) (K ^ 2 * c) ν :=
  hT.hasSubgaussianMGF_of_lipschitzWith hT.hasFiniteMoment_one hf

/-- Every `K`-Lipschitz real observable is integrable against a probability measure satisfying
`HasTransportEntropy ν c`. -/
theorem HasTransportEntropy.integrable_of_lipschitzWith {ν : Measure X}
    [IsProbabilityMeasure ν] {c K : ℝ≥0} (hT : HasTransportEntropy ν c)
    {f : X → ℝ} (hf : LipschitzWith K f) : Integrable f ν :=
  hT.hasFiniteMoment_one.integrable_of_lipschitzWith hf

/-- Every `K`-Lipschitz real observable belongs to `Lᵖ(ν)` for all finite exponents `p : ℝ≥0`
under `HasTransportEntropy ν c`. -/
theorem HasTransportEntropy.memLp_of_lipschitzWith {ν : Measure X}
    [IsProbabilityMeasure ν] {c K : ℝ≥0} (hT : HasTransportEntropy ν c)
    {f : X → ℝ} (hf : LipschitzWith K f) (p : ℝ≥0) : MemLp f p ν := by
  convert MemLp.add ((hT.hasSubgaussianMGF_of_lipschitzWith' hf).memLp p)
    (memLp_const (∫ y, f y ∂ν)) using 1; ext x; simp

/-- Every `K`-Lipschitz real observable belongs to `L²(ν)` under `HasTransportEntropy ν c`. -/
theorem HasTransportEntropy.memLp_two_of_lipschitzWith {ν : Measure X}
    [IsProbabilityMeasure ν] {c K : ℝ≥0} (hT : HasTransportEntropy ν c)
    {f : X → ℝ} (hf : LipschitzWith K f) : MemLp f 2 ν := by
  simpa using hT.memLp_of_lipschitzWith hf 2

/-- **Unconditional Bobkov–Götze duality**: on a second-countable standard Borel pseudometric
space, `HasTransportEntropy ν c` is equivalent to `c`-sub-Gaussianity of all centered
`1`-Lipschitz observables, without a separate `L¹`-moment hypothesis. -/
theorem hasTransportEntropy_iff_forall_lipschitzWith_hasSubgaussianMGF'
    [StandardBorelSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {c : ℝ≥0} :
    HasTransportEntropy ν c ↔
      ∀ f : X → ℝ, LipschitzWith 1 f →
        HasSubgaussianMGF (fun x ↦ f x - ∫ y, f y ∂ν) c ν := by
  refine ⟨fun hT ↦ (hasTransportEntropy_iff_forall_lipschitzWith_hasSubgaussianMGF
    hT.hasFiniteMoment_one).mp hT, fun hsub ↦ ?_⟩
  obtain ⟨x₀⟩ := ν.nonempty_of_neZero
  have hd_int : Integrable (fun x ↦ dist x₀ x) ν := by
    have h0 := (hsub (fun x ↦ dist x₀ x) (LipschitzWith.dist_right x₀)).integrable
    exact (h0.add (integrable_const (∫ y, dist x₀ y ∂ν))).congr (.of_forall fun x ↦ by simp)
  have hmom : TauCeti.HasFiniteMoment 1 ν :=
    TauCeti.hasFiniteMoment_def.mpr ⟨x₀, memLp_dist_iff_memLp_edist.mp
      (memLp_one_iff_integrable.mpr (hd_int.congr (.of_forall fun x ↦ dist_comm x₀ x)))⟩
  exact (hasTransportEntropy_iff_forall_lipschitzWith_hasSubgaussianMGF hmom).mpr hsub

private lemma two_le_exp_add_exp_neg (u : ℝ) : 2 ≤ Real.exp u + Real.exp (-u) := by
  have hsq : 0 ≤ (Real.exp (u / 2) - Real.exp (-(u / 2))) ^ 2 := sq_nonneg _
  have h1 : Real.exp (u / 2) ^ 2 = Real.exp u := by rw [sq, ← Real.exp_add]; ring_nf
  have h2 : Real.exp (-(u / 2)) ^ 2 = Real.exp (-u) := by rw [sq, ← Real.exp_add]; ring_nf
  have h3 : Real.exp (u / 2) * Real.exp (-(u / 2)) = 1 := by rw [← Real.exp_add]; simp
  nlinarith

private lemma sq_le_exp_add_exp_neg_sub_two_nonneg {u : ℝ} (hu : 0 ≤ u) :
    u ^ 2 ≤ Real.exp u + Real.exp (-u) - 2 := by
  let g₁ : ℝ → ℝ := fun x ↦ Real.exp x - Real.exp (-x) - 2 * x
  let g₂ : ℝ → ℝ := fun x ↦ Real.exp x + Real.exp (-x) - 2 - x ^ 2
  have hexp_neg : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (-Real.exp (-x)) x :=
    fun x ↦ by simpa using (hasDerivAt_neg x).exp
  have hg₁_deriv : ∀ x : ℝ, HasDerivAt g₁ (Real.exp x + Real.exp (-x) - 2) x := fun x ↦ by
    convert ((Real.hasDerivAt_exp x).sub (hexp_neg x)).sub
      (by simpa using (hasDerivAt_id x).const_mul (2 : ℝ)) using 1; ring
  have hg₁_mono : MonotoneOn g₁ (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun x _ ↦ (hg₁_deriv x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (hg₁_deriv x).differentiableAt.differentiableWithinAt)
    (fun x _ ↦ by rw [(hg₁_deriv x).deriv]; linarith [two_le_exp_add_exp_neg x])
  have hg₂_deriv : ∀ x : ℝ, HasDerivAt g₂ (g₁ x) x := fun x ↦ by
    convert (((Real.hasDerivAt_exp x).add (hexp_neg x)).sub (hasDerivAt_const x 2)).sub
      (by simpa using hasDerivAt_pow 2 x) using 1; dsimp only [g₁]; ring
  have hg₂_mono : MonotoneOn g₂ (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun x _ ↦ (hg₂_deriv x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (hg₂_deriv x).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by
      rw [(hg₂_deriv x).deriv]; have h0 : g₁ 0 = 0 := by simp [g₁]
      have hx_pos : (0 : ℝ) < x := mem_Ioi.mp (interior_Ici (a := (0 : ℝ)) ▸ hx)
      simpa [h0] using hg₁_mono (by simp : (0 : ℝ) ∈ Ici 0) hx_pos.le hx_pos.le)
  have hge := hg₂_mono (by simp : (0 : ℝ) ∈ Ici 0) hu hu
  have h0 : g₂ 0 = 0 := by norm_num [g₂]
  rw [h0] at hge; dsimp [g₂] at hge; linarith

private lemma sq_le_exp_add_exp_neg_sub_two (u : ℝ) :
    u ^ 2 ≤ Real.exp u + Real.exp (-u) - 2 := by
  rcases le_or_gt 0 u with hu | hu
  · exact sq_le_exp_add_exp_neg_sub_two_nonneg hu
  · have h := sq_le_exp_add_exp_neg_sub_two_nonneg (neg_nonneg.mpr hu.le)
    simp only [neg_sq, neg_neg] at h; linarith

/-- **Lipschitz variance bound under `T₁`**: if `μ` satisfies `HasTransportEntropy μ c` and
`f : X → ℝ` is `K`-Lipschitz, then `ProbabilityTheory.variance f μ ≤ c * K ^ 2`. -/
theorem HasTransportEntropy.variance_le_of_lipschitzWith {μ : Measure X}
    [IsProbabilityMeasure μ] {c K : ℝ≥0} (hT : HasTransportEntropy μ c)
    {f : X → ℝ} (hf : LipschitzWith K f) :
    ProbabilityTheory.variance f μ ≤ (c : ℝ) * (K : ℝ) ^ 2 := by
  let g : X → ℝ := fun x ↦ f x - ∫ y, f y ∂μ
  have hsub := hT.hasSubgaussianMGF_of_lipschitzWith' hf
  have hvar : ProbabilityTheory.variance f μ = ∫ x, g x ^ 2 ∂μ :=
    ProbabilityTheory.variance_eq_integral hf.continuous.aemeasurable
  have hg_sq_int : Integrable (fun x ↦ g x ^ 2) μ := (hsub.memLp 2).integrable_sq
  let a : ℝ := (c : ℝ) * (K : ℝ) ^ 2 / 2
  have hbound : ∀ t : ℝ, 0 < t →
      ProbabilityTheory.variance f μ ≤ 2 * ((Real.exp (a * t) - 1) / t) := by
    intro t ht
    have hpos_int := hsub.integrable_exp_mul (Real.sqrt t)
    have hneg_int := hsub.integrable_exp_mul (-Real.sqrt t)
    have hsum_int : Integrable (fun x ↦
        Real.exp (Real.sqrt t * g x) + Real.exp ((-Real.sqrt t) * g x)) μ := hpos_int.add hneg_int
    have hint_le : ∫ x, t * g x ^ 2 ∂μ ≤
        ∫ x, (Real.exp (Real.sqrt t * g x) + Real.exp ((-Real.sqrt t) * g x) - 2) ∂μ :=
      integral_mono (hg_sq_int.const_mul t) (hsum_int.sub (integrable_const 2)) fun x ↦ by
        have hsq : t * g x ^ 2 = (Real.sqrt t * g x) ^ 2 := by rw [mul_pow, Real.sq_sqrt ht.le]
        rw [hsq]; simpa [neg_mul] using sq_le_exp_add_exp_neg_sub_two (Real.sqrt t * g x)
    rw [integral_const_mul, integral_sub hsum_int (integrable_const 2),
      integral_add hpos_int hneg_int, integral_const, probReal_univ,
      smul_eq_mul, one_mul] at hint_le
    have hmgf_pos : ∫ x, Real.exp (Real.sqrt t * g x) ∂μ ≤ Real.exp (a * t) := by
      have h1 := hsub.mgf_le (Real.sqrt t); rw [mgf] at h1
      refine h1.trans_eq ?_; congr 1
      simp only [NNReal.coe_mul, NNReal.coe_pow, a]; rw [Real.sq_sqrt ht.le]; ring
    have hmgf_neg : ∫ x, Real.exp ((-Real.sqrt t) * g x) ∂μ ≤ Real.exp (a * t) := by
      have h1 := hsub.mgf_le (-Real.sqrt t); rw [mgf] at h1
      refine h1.trans_eq ?_; congr 1
      simp only [NNReal.coe_mul, NNReal.coe_pow, a, neg_sq]; rw [Real.sq_sqrt ht.le]; ring
    rw [hvar, ← mul_div_assoc, le_div_iff₀ ht]; linarith
  have hderiv : HasDerivAt (fun t : ℝ ↦ Real.exp (a * t)) a 0 := by
    simpa [a] using ((hasDerivAt_id (0 : ℝ)).const_mul a).exp
  have htend_nhds : Tendsto (fun t : ℝ ↦ (Real.exp (a * t) - 1) / t) (𝓝[≠] 0) (𝓝 a) := by
    simpa [sub_eq_add_neg, div_eq_inv_mul] using hderiv.tendsto_slope_zero
  have htend_gt : Tendsto (fun t : ℝ ↦ 2 * ((Real.exp (a * t) - 1) / t)) (𝓝[>] 0) (𝓝 (2 * a)) :=
    (htend_nhds.mono_left (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)).const_mul 2
  have h2a : 2 * a = (c : ℝ) * (K : ℝ) ^ 2 := by dsimp [a]; ring
  rw [← h2a]; exact ge_of_tendsto htend_gt (eventually_mem_nhdsWithin.mono fun t ht ↦ hbound t ht)

end UnconditionalBobkovGotze

end InformationTheory

namespace ProbabilityTheory.Kernel

/-! ### Finite-prefix trajectory kernels and Markov path-law identification -/

section TrajectoryKernel

variable {X : Type*} [MeasurableSpace X]

private lemma measurable_finCons {N : ℕ} :
    Measurable (fun p : X × (Fin N → X) ↦ (Fin.cons p.1 p.2 : Fin (N + 1) → X)) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  refine Fin.cases ?_ ?_ i
  · simpa using measurable_fst
  · intro j; exact (measurable_pi_apply j).comp measurable_snd

/-- Recursive `N`-step trajectory Markov kernel `trajPrefixKernel κ N : Kernel X (Fin N → X)`,
sending a starting state `x : X` to the joint law of `(X_1, …, X_N)` along a Markov chain with
transition kernel `κ`. -/
@[expose] noncomputable def trajPrefixKernel (κ : Kernel X X) [IsMarkovKernel κ] :
    (N : ℕ) → Kernel X (Fin N → X)
  | 0 => Kernel.const X (Measure.dirac Fin.elim0)
  | N + 1 => (κ ⊗ₖ Kernel.prodMkLeft X (trajPrefixKernel κ N)).map (fun p ↦ Fin.cons p.1 p.2)

/-- Unfolding of `trajPrefixKernel` at horizon `0`. -/
@[simp] theorem trajPrefixKernel_zero (κ : Kernel X X) [IsMarkovKernel κ] :
    trajPrefixKernel κ 0 = Kernel.const X (Measure.dirac Fin.elim0) := rfl

/-- Unfolding of `trajPrefixKernel` at successor horizon `N + 1`. -/
@[simp] theorem trajPrefixKernel_succ (κ : Kernel X X) [IsMarkovKernel κ] (N : ℕ) :
    trajPrefixKernel κ (N + 1) =
      (κ ⊗ₖ Kernel.prodMkLeft X (trajPrefixKernel κ N)).map (fun p ↦ Fin.cons p.1 p.2) := rfl

/-- For every horizon `N`, `trajPrefixKernel κ N` is a Markov kernel. -/
instance instIsMarkovKernelTrajPrefixKernel (κ : Kernel X X) [IsMarkovKernel κ] (N : ℕ) :
    IsMarkovKernel (trajPrefixKernel κ N) := by
  induction N with
  | zero => rw [trajPrefixKernel_zero]; infer_instance
  | succ N ih =>
    rw [trajPrefixKernel_succ]
    have hih : IsMarkovKernel (trajPrefixKernel κ N) := ih
    exact Kernel.IsMarkovKernel.map
      (κ ⊗ₖ Kernel.prodMkLeft X (trajPrefixKernel κ N)) measurable_finCons

private lemma eq_dirac_prod_of_map_fst_eq_dirac {Y : Type*} [MeasurableSpace Y]
    {μ : Measure (X × Y)} [IsProbabilityMeasure μ] {x : X}
    (hfst : μ.map Prod.fst = Measure.dirac x) : μ = (Measure.dirac x).prod (μ.map Prod.snd) := by
  have _ : IsProbabilityMeasure (μ.map Prod.snd) :=
    ⟨by rw [Measure.map_apply measurable_snd MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  refine (Measure.prod_eq (μ := Measure.dirac x) (ν := μ.map Prod.snd) fun s t hs ht ↦ ?_).symm
  by_cases hx : x ∈ s
  · have hpre : μ (Prod.fst ⁻¹' sᶜ) = 0 := by
      rw [← Measure.map_apply measurable_fst hs.compl, hfst,
        Measure.dirac_apply' _ hs.compl, Set.indicator_of_notMem (by simp [hx])]
    have hcompl : μ (sᶜ ×ˢ t) = 0 := measure_mono_null (fun p hp ↦ hp.1) hpre
    have huniv : μ (univ ×ˢ t) = (μ.map Prod.snd) t := by
      rw [Measure.map_apply measurable_snd ht, Set.univ_prod]
    have hsum : μ ((s ×ˢ t) ∪ (sᶜ ×ˢ t)) = μ (s ×ˢ t) + μ (sᶜ ×ˢ t) :=
      measure_union (Set.disjoint_prod.mpr (Or.inl disjoint_compl_right)) (hs.compl.prod ht)
    rw [← Set.union_prod, Set.union_compl_self, huniv, hcompl, add_zero] at hsum
    rw [hsum, Measure.dirac_apply_of_mem hx, one_mul]
  · have hpre : μ (Prod.fst ⁻¹' s) = 0 := by
      rw [← Measure.map_apply measurable_fst hs, hfst,
        Measure.dirac_apply' _ hs, Set.indicator_of_notMem hx]
    have hzero : μ (s ×ˢ t) = 0 := measure_mono_null (fun p hp ↦ hp.1) hpre
    rw [hzero, Measure.dirac_apply' _ hs, Set.indicator_of_notMem hx, zero_mul]

private lemma dirac_compProd_eq_prod {Y : Type*} [MeasurableSpace Y]
    (x : X) (η : Kernel X Y) [IsSFiniteKernel η] :
    (Measure.dirac x) ⊗ₘ η = (Measure.dirac x).prod (η x) := by
  ext s hs
  rw [Measure.compProd_apply hs, Measure.prod_apply hs,
    lintegral_dirac' x (Kernel.measurable_kernel_prodMk_left hs),
    lintegral_dirac' x (measurable_measure_prodMk_left hs)]

/-- **Time-shift property of homogeneous Markov chains**: pushing forward
`TauCeti.Probability.markovChainLaw ν κ` along the one-step time shift `ω ↦ (n ↦ ω (n + 1))`
gives `TauCeti.Probability.markovChainLaw (κ ∘ₘ ν) κ`. -/
theorem markovChainLaw_map_shift (κ : Kernel X X) [IsMarkovKernel κ]
    (ν : Measure X) [IsFiniteMeasure ν] :
    (TauCeti.Probability.markovChainLaw ν κ).map (fun ω n ↦ ω (n + 1)) =
      TauCeti.Probability.markovChainLaw (κ ∘ₘ ν) κ := by
  have hshift_meas : Measurable (fun ω : ℕ → X ↦ fun n : ℕ ↦ ω (n + 1)) :=
    measurable_pi_iff.mpr fun n ↦ measurable_pi_apply (n + 1)
  refine Measure.eq_markovChainLaw (κ := κ) (ν := κ ∘ₘ ν) ?_ ?_
  · rw [Measure.map_map (measurable_pi_apply 0) hshift_meas]
    simp [Function.comp_def]
  · intro n
    have hlast_n : Measurable (fun w : Fin (n + 1) → X ↦ w (Fin.last n)) :=
      measurable_pi_apply (Fin.last n)
    have hlast_n1 : Measurable (fun w : Fin (n + 2) → X ↦ w (Fin.last (n + 1))) :=
      measurable_pi_apply (Fin.last (n + 1))
    have htail : Measurable (Fin.tail : (Fin (n + 2) → X) → (Fin (n + 1) → X)) :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.succ
    have hcomap : κ.comap (fun w : Fin (n + 2) → X ↦ w (Fin.last (n + 1))) hlast_n1 =
        (κ.comap (fun w : Fin (n + 1) → X ↦ w (Fin.last n)) hlast_n).comap Fin.tail htail := by
      ext w s _; simp [Kernel.comap_apply, Fin.tail, Fin.succ_last]
    have hpref_n1 : Measurable (fun x : ℕ → X ↦ fun i : Fin (n + 1) ↦ x i.val) :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val
    have hm1 : Measurable (fun y : ℕ → X ↦ ((fun i : Fin (n + 1) ↦ y i.val), y (n + 1))) :=
      hpref_n1.prodMk (measurable_pi_apply (n + 1))
    have hm2 : Measurable (fun ω : ℕ → X ↦ ((fun i : Fin (n + 2) ↦ ω i.val), ω (n + 2))) :=
      (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val).prodMk (measurable_pi_apply (n + 2))
    have h1 : ((TauCeti.Probability.markovChainLaw ν κ).map (fun ω n ↦ ω (n + 1))).map
          (fun y ↦ ((fun i : Fin (n + 1) ↦ y i.val), y (n + 1))) =
        ((TauCeti.Probability.markovChainLaw ν κ).map
          (fun ω ↦ ((fun i : Fin (n + 2) ↦ ω i.val), ω (n + 2)))).map (Prod.map Fin.tail id) := by
      rw [Measure.map_map hm1 hshift_meas, Measure.map_map (htail.prodMap measurable_id) hm2]
      congr 1
    rw [h1, TauCeti.Probability.markovChainLaw_map_prefix_succ_eq_compProd ν κ (n + 1), hcomap,
      Measure.map_prodMap_compProd_comap _ _ htail, Measure.map_map htail
        (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val),
      Measure.map_map hpref_n1 hshift_meas]; rfl

/-- Iterated `n`-step time-shift property of homogeneous Markov chains: pushing forward
`TauCeti.Probability.markovChainLaw ν κ` along `ω ↦ (m ↦ ω (m + n))` yields
`TauCeti.Probability.markovChainLaw ((κ ^ n) ∘ₘ ν) κ`. -/
theorem markovChainLaw_map_shift_add (κ : Kernel X X) [IsMarkovKernel κ]
    (ν : Measure X) [IsFiniteMeasure ν] (n : ℕ) :
    (TauCeti.Probability.markovChainLaw ν κ).map (fun ω m ↦ ω (m + n)) =
      TauCeti.Probability.markovChainLaw ((κ ^ n) ∘ₘ ν) κ := by
  induction n with
  | zero => simp [Kernel.one_def]
  | succ n ih =>
    have hcomp : (fun ω : ℕ → X ↦ fun m : ℕ ↦ ω (m + (n + 1))) =
        (fun ω : ℕ → X ↦ fun m : ℕ ↦ ω (m + 1)) ∘ (fun ω : ℕ → X ↦ fun m : ℕ ↦ ω (m + n)) := by
      ext ω m; simp only [Function.comp_apply]; congr 1; omega
    have hm1 : Measurable (fun ω : ℕ → X ↦ fun m : ℕ ↦ ω (m + 1)) :=
      measurable_pi_iff.mpr fun m ↦ measurable_pi_apply (m + 1)
    have hmn : Measurable (fun ω : ℕ → X ↦ fun m : ℕ ↦ ω (m + n)) :=
      measurable_pi_iff.mpr fun m ↦ measurable_pi_apply (m + n)
    have hmap : (TauCeti.Probability.markovChainLaw ν κ).map
          ((fun ω : ℕ → X ↦ fun m : ℕ ↦ ω (m + 1)) ∘ (fun ω : ℕ → X ↦ fun m : ℕ ↦ ω (m + n))) =
        ((TauCeti.Probability.markovChainLaw ν κ).map
          (fun ω : ℕ → X ↦ fun m : ℕ ↦ ω (m + n))).map
          (fun ω : ℕ → X ↦ fun m : ℕ ↦ ω (m + 1)) := (Measure.map_map hm1 hmn).symm
    rw [hcomp, hmap, ih, markovChainLaw_map_shift, Measure.comp_assoc,
      add_comm n 1, pow_add, pow_one]

private lemma comp_dirac_eq (κ : Kernel X X) (x : X) :
    κ ∘ₘ Measure.dirac x = κ x := by
  ext s hs; rw [Measure.bind_apply hs κ.aemeasurable, lintegral_dirac' x (κ.measurable_coe hs)]

private lemma map_markovChainLaw_prefix_of_dirac_eq (κ : Kernel X X) [IsMarkovKernel κ]
    {N : ℕ} {η : Kernel X (Fin N → X)} [IsSFiniteKernel η]
    (hη : ∀ y : X, η y = (TauCeti.Probability.markovChainLaw (Measure.dirac y) κ).map
      (fun ω (i : Fin N) ↦ ω (i.val + 1)))
    (ν : Measure X) [IsProbabilityMeasure ν] :
    (TauCeti.Probability.markovChainLaw ν κ).map (fun ω (i : Fin (N + 1)) ↦ ω i.val) =
      (ν ⊗ₘ η).map (fun p ↦ Fin.cons p.1 p.2) := by
  have hm_pref : Measurable (fun ω : ℕ → X ↦ fun i : Fin (N + 1) ↦ ω i.val) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val
  have hdirac : ∀ y : X, (TauCeti.Probability.markovChainLaw (Measure.dirac y) κ).map
        (fun ω (i : Fin (N + 1)) ↦ ω i.val) =
      ((Measure.dirac y) ⊗ₘ η).map (fun p ↦ Fin.cons p.1 p.2) := by
    intro y
    have hmeas_pair : Measurable (fun ω : ℕ → X ↦ (ω 0, fun j : Fin N ↦ ω (j.val + 1))) :=
      (measurable_pi_apply 0).prodMk (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (j.val + 1))
    have hfst : ((TauCeti.Probability.markovChainLaw (Measure.dirac y) κ).map
        (fun ω ↦ (ω 0, fun j : Fin N ↦ ω (j.val + 1)))).map Prod.fst = Measure.dirac y := by
      rw [Measure.map_map measurable_fst hmeas_pair]
      exact TauCeti.Probability.markovChainLaw_map_eval_zero (Measure.dirac y) κ
    have hsnd : ((TauCeti.Probability.markovChainLaw (Measure.dirac y) κ).map
        (fun ω ↦ (ω 0, fun j : Fin N ↦ ω (j.val + 1)))).map Prod.snd = η y := by
      rw [Measure.map_map measurable_snd hmeas_pair, hη y]; rfl
    have hpair_eq : (TauCeti.Probability.markovChainLaw (Measure.dirac y) κ).map
        (fun ω ↦ (ω 0, fun j : Fin N ↦ ω (j.val + 1))) = (Measure.dirac y) ⊗ₘ η := by
      rw [eq_dirac_prod_of_map_fst_eq_dirac hfst, hsnd, dirac_compProd_eq_prod]
    rw [← hpair_eq, Measure.map_map measurable_finCons hmeas_pair]
    congr 1; ext ω i; refine Fin.cases ?_ ?_ i <;> simp
  ext s hs
  rw [Measure.markovChainLaw_eq_comp, Measure.map_comp _ _ hm_pref,
    Measure.bind_apply hs ((κ.markovChainKernel.map _).measurable.aemeasurable),
    Measure.map_apply measurable_finCons hs,
    Measure.compProd_apply (hs.preimage measurable_finCons)]
  refine lintegral_congr fun y ↦ ?_
  rw [Kernel.map_apply _ hm_pref, Kernel.markovChainKernel_apply, hdirac y,
    Measure.map_apply measurable_finCons hs, dirac_compProd_eq_prod,
    Measure.prod_apply (hs.preimage measurable_finCons),
    lintegral_dirac' y (measurable_measure_prodMk_left (hs.preimage measurable_finCons))]

/-- Identification of `trajPrefixKernel κ N x` with the law of `(X_1, …, X_N)` under the
Markov chain started at `x`. -/
theorem trajPrefixKernel_eq_map_markovChainLaw_succ (κ : Kernel X X) [IsMarkovKernel κ]
    (x : X) (N : ℕ) :
    trajPrefixKernel κ N x =
      (TauCeti.Probability.markovChainLaw (Measure.dirac x) κ).map
        (fun ω (i : Fin N) ↦ ω (i.val + 1)) := by
  induction N generalizing x with
  | zero =>
    rw [trajPrefixKernel_zero, Kernel.const_apply]
    have hfun : (fun _ : ℕ → X ↦ fun i : Fin 0 ↦ i.elim0) =
        (fun ω (i : Fin 0) ↦ ω (i.val + 1)) := by ext ω i; exact i.elim0
    rw [← hfun, Measure.map_const, measure_univ, one_smul]
  | succ N ih =>
    have hm1 : Measurable (fun ω : ℕ → X ↦ fun i : Fin (N + 1) ↦ ω i.val) :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val
    have hm2 : Measurable (fun ω : ℕ → X ↦ fun n : ℕ ↦ ω (n + 1)) :=
      measurable_pi_iff.mpr fun n ↦ measurable_pi_apply (n + 1)
    rw [trajPrefixKernel_succ, Kernel.map_apply _ measurable_finCons,
      Kernel.compProd_apply_eq_compProd_sectR, Kernel.sectR_prodMkLeft,
      ← map_markovChainLaw_prefix_of_dirac_eq κ ih (κ x), ← comp_dirac_eq κ x,
      ← markovChainLaw_map_shift κ (Measure.dirac x), Measure.map_map hm1 hm2]; rfl

/-- Identification of the `(N + 1)`-coordinate prefix law `(X_0, …, X_N)` of
`TauCeti.Probability.markovChainLaw ν κ` with `(ν ⊗ₘ trajPrefixKernel κ N).map (Fin.cons)`. -/
theorem map_markovChainLaw_prefix_eq (κ : Kernel X X) [IsMarkovKernel κ]
    (ν : Measure X) [IsProbabilityMeasure ν] (N : ℕ) :
    (TauCeti.Probability.markovChainLaw ν κ).map (fun ω (i : Fin (N + 1)) ↦ ω i.val) =
      (ν ⊗ₘ trajPrefixKernel κ N).map (fun p ↦ Fin.cons p.1 p.2) :=
  map_markovChainLaw_prefix_of_dirac_eq κ
    (fun y ↦ trajPrefixKernel_eq_map_markovChainLaw_succ κ y N) ν

/-- Two-time joint marginal `(X_n, X_{n + k})` of a homogeneous Markov chain with initial law `ν`
equals `((κ ^ n) ∘ₘ ν) ⊗ₘ (κ ^ k)`. -/
theorem markovChainLaw_map_pair_add (κ : Kernel X X) [IsMarkovKernel κ]
    (ν : Measure X) [IsProbabilityMeasure ν] (n k : ℕ) :
    (TauCeti.Probability.markovChainLaw ν κ).map (fun ω ↦ (ω n, ω (n + k))) =
      ((κ ^ n) ∘ₘ ν) ⊗ₘ (κ ^ k) := by
  have hzero : ∀ (μ : Measure X) [IsProbabilityMeasure μ],
      (TauCeti.Probability.markovChainLaw μ κ).map (fun ω ↦ (ω 0, ω k)) = μ ⊗ₘ (κ ^ k) := by
    intro μ _
    have hm_pair : Measurable (fun ω : ℕ → X ↦ (ω 0, ω k)) :=
      (measurable_pi_apply 0).prodMk (measurable_pi_apply k)
    have hdirac : ∀ x : X, (TauCeti.Probability.markovChainLaw (Measure.dirac x) κ).map
          (fun ω ↦ (ω 0, ω k)) = (Measure.dirac x) ⊗ₘ (κ ^ k) := by
      intro x
      have hfst : ((TauCeti.Probability.markovChainLaw (Measure.dirac x) κ).map
          (fun ω ↦ (ω 0, ω k))).map Prod.fst = Measure.dirac x := by
        rw [Measure.map_map measurable_fst hm_pair]
        exact TauCeti.Probability.markovChainLaw_map_eval_zero (Measure.dirac x) κ
      have hsnd : ((TauCeti.Probability.markovChainLaw (Measure.dirac x) κ).map
          (fun ω ↦ (ω 0, ω k))).map Prod.snd = (κ ^ k) x := by
        rw [Measure.map_map measurable_snd hm_pair]
        exact (Measure.markovChainLaw_map_eval (Measure.dirac x) κ k).trans (comp_dirac_eq _ x)
      rw [eq_dirac_prod_of_map_fst_eq_dirac hfst, hsnd, dirac_compProd_eq_prod]
    ext s hs
    rw [Measure.markovChainLaw_eq_comp, Measure.map_comp _ _ hm_pair,
      Measure.bind_apply hs ((κ.markovChainKernel.map _).measurable.aemeasurable),
      Measure.compProd_apply hs]
    refine lintegral_congr fun x ↦ ?_
    rw [Kernel.map_apply _ hm_pair, Kernel.markovChainKernel_apply, hdirac x,
      dirac_compProd_eq_prod, Measure.prod_apply hs,
      lintegral_dirac' x (measurable_measure_prodMk_left hs)]
  have hshift := markovChainLaw_map_shift_add κ ν n
  have hcomp : (fun ω : ℕ → X ↦ (ω n, ω (n + k))) =
      (fun ω' : ℕ → X ↦ (ω' 0, ω' k)) ∘ (fun ω : ℕ → X ↦ fun m : ℕ ↦ ω (m + n)) := by
    funext ω; exact Prod.ext (by simp) (by simp [Nat.add_comm])
  have hm_pair : Measurable (fun ω' : ℕ → X ↦ (ω' 0, ω' k)) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply k)
  have hm_shift : Measurable (fun ω : ℕ → X ↦ fun m : ℕ ↦ ω (m + n)) :=
    measurable_pi_iff.mpr fun m ↦ measurable_pi_apply (m + n)
  have hmap : (TauCeti.Probability.markovChainLaw ν κ).map
        ((fun ω' : ℕ → X ↦ (ω' 0, ω' k)) ∘ (fun ω : ℕ → X ↦ fun m : ℕ ↦ ω (m + n))) =
      ((TauCeti.Probability.markovChainLaw ν κ).map
        (fun ω : ℕ → X ↦ fun m : ℕ ↦ ω (m + n))).map
        (fun ω' : ℕ → X ↦ (ω' 0, ω' k)) := (Measure.map_map hm_pair hm_shift).symm
  rw [hcomp, hmap, hshift]
  exact hzero ((κ ^ n : Kernel X X) ∘ₘ ν)

end TrajectoryKernel

/-! ### Djellout–Guillin–Wu trajectory tensorization of $T_1$ -/

section DjelloutGuillinWu

/-- Recursive Lipschitz constant `W_N` in the Djellout–Guillin–Wu trajectory tensorization
recurrence: `W_0 = 0` and `W_{N + 1} = γ * (1 + W_N)`. -/
@[expose] def dgwLipschitzConst (γ : ℝ≥0) : ℕ → ℝ≥0
  | 0 => 0
  | N + 1 => γ * (1 + dgwLipschitzConst γ N)

/-- Unfolding of `dgwLipschitzConst` at `0`. -/
@[simp] theorem dgwLipschitzConst_zero (γ : ℝ≥0) : dgwLipschitzConst γ 0 = 0 := rfl

/-- Unfolding of `dgwLipschitzConst` at `N + 1`. -/
@[simp] theorem dgwLipschitzConst_succ (γ : ℝ≥0) (N : ℕ) :
    dgwLipschitzConst γ (N + 1) = γ * (1 + dgwLipschitzConst γ N) := rfl

/-- Recursive sub-Gaussian variance constant `V_N` in the Djellout–Guillin–Wu trajectory
tensorization recurrence: `V_0 = 0` and `V_{N + 1} = V_N + c * (1 + W_N) ^ 2`. -/
@[expose] def dgwSubgaussianConst (c γ : ℝ≥0) : ℕ → ℝ≥0
  | 0 => 0
  | N + 1 => dgwSubgaussianConst c γ N + c * (1 + dgwLipschitzConst γ N) ^ 2

/-- Unfolding of `dgwSubgaussianConst` at `0`. -/
@[simp] theorem dgwSubgaussianConst_zero (c γ : ℝ≥0) : dgwSubgaussianConst c γ 0 = 0 := rfl

/-- Unfolding of `dgwSubgaussianConst` at `N + 1`. -/
@[simp] theorem dgwSubgaussianConst_succ (c γ : ℝ≥0) (N : ℕ) :
    dgwSubgaussianConst c γ (N + 1) =
      dgwSubgaussianConst c γ N + c * (1 + dgwLipschitzConst γ N) ^ 2 := rfl

/-- Explicit finite geometric sum formula `W_N = ∑ k ∈ Finset.range N, γ ^ (k + 1)`. -/
theorem dgwLipschitzConst_eq_sum (γ : ℝ≥0) (N : ℕ) :
    dgwLipschitzConst γ N = ∑ k ∈ Finset.range N, γ ^ (k + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [dgwLipschitzConst_succ, ih, Finset.sum_range_succ', pow_one, mul_add, mul_one,
      Finset.mul_sum, add_comm]
    exact congr_arg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ by ring) rfl

/-- Closed-form geometric ratio formula `(W_N : ℝ) = γ * (1 - γ ^ N) / (1 - γ)` for `γ ≠ 1`. -/
theorem coe_dgwLipschitzConst_eq {γ : ℝ≥0} (hγ : (γ : ℝ) ≠ 1) (N : ℕ) :
    (dgwLipschitzConst γ N : ℝ) = (γ : ℝ) * (1 - (γ : ℝ) ^ N) / (1 - (γ : ℝ)) := by
  have hsub : (1 : ℝ) - (γ : ℝ) ≠ 0 := sub_ne_zero.mpr hγ.symm
  induction N with
  | zero => simp
  | succ N ih =>
    rw [dgwLipschitzConst_succ, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_one, ih]
    field_simp
    ring

/-- Uniform upper bound `W_N ≤ γ / (1 - γ)` for `γ < 1`. -/
theorem coe_dgwLipschitzConst_le {γ : ℝ≥0} (hγ : γ < 1) (N : ℕ) :
    (dgwLipschitzConst γ N : ℝ) ≤ (γ : ℝ) / (1 - (γ : ℝ)) := by
  have hγ_lt : (γ : ℝ) < 1 := hγ
  rw [coe_dgwLipschitzConst_eq hγ_lt.ne]
  exact div_le_div_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (sub_le_self 1 (pow_nonneg γ.coe_nonneg N))
      γ.coe_nonneg).trans_eq (mul_one _))
    (sub_pos.mpr hγ_lt).le

/-- Uniform upper bound `1 + W_N ≤ 1 / (1 - γ)` for `γ < 1`. -/
theorem one_add_coe_dgwLipschitzConst_le {γ : ℝ≥0} (hγ : γ < 1) (N : ℕ) :
    1 + (dgwLipschitzConst γ N : ℝ) ≤ 1 / (1 - (γ : ℝ)) := by
  have hpos : (0 : ℝ) < 1 - (γ : ℝ) := sub_pos.mpr hγ
  calc 1 + (dgwLipschitzConst γ N : ℝ) ≤ 1 + (γ : ℝ) / (1 - (γ : ℝ)) := by
        linarith [coe_dgwLipschitzConst_le hγ N]
    _ = 1 / (1 - (γ : ℝ)) := by field_simp; ring

/-- Linear-in-horizon upper bound `V_N ≤ N * c / (1 - γ) ^ 2` for `γ < 1`. -/
theorem coe_dgwSubgaussianConst_le (c : ℝ≥0) {γ : ℝ≥0} (hγ : γ < 1) (N : ℕ) :
    (dgwSubgaussianConst c γ N : ℝ) ≤ (N : ℝ) * (c : ℝ) / (1 - (γ : ℝ)) ^ 2 := by
  have hpos : (0 : ℝ) < 1 - (γ : ℝ) := sub_pos.mpr hγ
  induction N with
  | zero => simp
  | succ N ih =>
    rw [dgwSubgaussianConst_succ, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_pow,
      NNReal.coe_add, NNReal.coe_one, Nat.cast_succ]
    have hsq := pow_le_pow_left₀ (by positivity) (one_add_coe_dgwLipschitzConst_le hγ N) 2
    calc (dgwSubgaussianConst c γ N : ℝ) + (c : ℝ) * (1 + (dgwLipschitzConst γ N : ℝ)) ^ 2
        ≤ (N : ℝ) * (c : ℝ) / (1 - (γ : ℝ)) ^ 2 + (c : ℝ) * (1 / (1 - (γ : ℝ))) ^ 2 :=
          add_le_add ih (mul_le_mul_of_nonneg_left hsq c.coe_nonneg)
      _ = ((N : ℝ) + 1) * (c : ℝ) / (1 - (γ : ℝ)) ^ 2 := by field_simp

/-- Monotonicity of `dgwSubgaussianConst c γ N` in the horizon `N`. -/
theorem dgwSubgaussianConst_mono (c γ : ℝ≥0) {M N : ℕ} (hMN : M ≤ N) :
    dgwSubgaussianConst c γ M ≤ dgwSubgaussianConst c γ N := by
  induction hMN with
  | refl => exact le_rfl
  | step _ ih => rw [dgwSubgaussianConst_succ]; exact ih.trans le_self_add

private lemma opensMeasurableSpace_piLp (X : Type*) [TopologicalSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X] (N : ℕ) :
    OpensMeasurableSpace (PiLp 1 (fun _ : Fin N ↦ X)) where
  borel_le := by
    change @borel (WithLp 1 (Fin N → X)) (Pi.topologicalSpace.induced WithLp.ofLp) ≤
      (MeasurableSpace.pi).comap WithLp.ofLp
    rw [borel_comap]; exact MeasurableSpace.comap_mono (Pi.opensMeasurableSpace.borel_le)

private lemma standardBorelSpace_piLp (X : Type*) [MeasurableSpace X]
    [StandardBorelSpace X] (N : ℕ) :
    StandardBorelSpace (PiLp 1 (fun _ : Fin N ↦ X)) where
  polish := by
    let u := upgradeStandardBorel (Fin N → X)
    let τ : TopologicalSpace (PiLp 1 (fun _ : Fin N ↦ X)) :=
      TopologicalSpace.induced WithLp.ofLp u.toTopologicalSpace
    refine ⟨τ, @BorelSpace.mk _ τ _ ?_, ?_⟩
    · change (MeasurableSpace.pi).comap WithLp.ofLp =
        @borel (WithLp 1 (Fin N → X)) (TopologicalSpace.induced WithLp.ofLp u.toTopologicalSpace)
      rw [borel_comap, ← eq_borel_upgradeStandardBorel (Fin N → X)]
    · exact @Equiv.polishSpace_induced _ _ u.toTopologicalSpace u.toPolishSpace
        (WithLp.equiv 1 (Fin N → X))

private lemma dist_toLp_finCons (X : Type*) [PseudoMetricSpace X] (N : ℕ)
    (x₁ x₁' : X) (w w' : PiLp 1 (fun _ : Fin N ↦ X)) :
    dist (WithLp.toLp 1 (Fin.cons (α := fun _ ↦ X) x₁ (WithLp.ofLp w)))
      (WithLp.toLp 1 (Fin.cons (α := fun _ ↦ X) x₁' (WithLp.ofLp w'))) =
      dist x₁ x₁' + dist w w' := by
  rw [PiLp.dist_eq_sum (by norm_num), PiLp.dist_eq_sum (by norm_num), Fin.sum_univ_succ]; simp

private lemma lipschitzWith_abs_comp {α : Type*} [PseudoMetricSpace α] {K : ℝ≥0} {f : α → ℝ}
    (hf : LipschitzWith K f) : LipschitzWith K (fun x ↦ |f x|) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa only [Real.dist_eq] using
      (abs_abs_sub_abs_le_abs_sub (f x) (f y)).trans
        (by rw [← Real.dist_eq]; exact hf.dist_le_mul x y)

private lemma abs_integral_sub_integral_le_of_wassersteinEDist_one_le {X : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {K M : ℝ≥0} {f : X → ℝ}
    (hf : LipschitzWith K f) (hμ : Integrable f μ) (hν : Integrable f ν)
    (hW : TauCeti.wassersteinEDist 1 μ ν ≤ (M : ℝ≥0∞)) :
    |∫ z, f z ∂μ - ∫ z, f z ∂ν| ≤ (K : ℝ) * (M : ℝ) := by
  by_cases hK : K = 0
  · subst hK
    have hconst : ∀ z₁ z₂ : X, f z₁ = f z₂ := fun z₁ z₂ ↦ by
      have hd := hf.dist_le_mul z₁ z₂
      simp only [NNReal.coe_zero, zero_mul, dist_le_zero] at hd
      exact hd
    obtain ⟨z₀⟩ := μ.nonempty_of_neZero
    have h1 : ∫ z, f z ∂μ = f z₀ := by
      rw [integral_congr_ae (.of_forall fun z ↦ hconst z z₀), integral_const, probReal_univ,
        smul_eq_mul, one_mul]
    have h2 : ∫ z, f z ∂ν = f z₀ := by
      rw [integral_congr_ae (.of_forall fun z ↦ hconst z z₀), integral_const, probReal_univ,
        smul_eq_mul, one_mul]
    simp [h1, h2]
  · have hK_pos : (0 : ℝ) < (K : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hK)
    let g : X → ℝ := fun z ↦ (K : ℝ)⁻¹ * f z
    have hg : LipschitzWith 1 g := LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ by
      rw [NNReal.coe_one, one_mul, Real.dist_eq, ← mul_sub, abs_mul,
        abs_of_pos (inv_pos.mpr hK_pos), ← Real.dist_eq, inv_mul_le_iff₀ hK_pos]
      exact hf.dist_le_mul z₁ z₂
    have hpos_le : (K : ℝ)⁻¹ * (∫ z, f z ∂μ - ∫ z, f z ∂ν) ≤ (M : ℝ) := by
      have h1 := (TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hg
        (hμ.const_mul _) (hν.const_mul _)).trans hW
      rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_ofReal_iff M.coe_nonneg] at h1
      simpa [g, integral_const_mul, mul_sub] using h1
    have hneg_le : -((K : ℝ)⁻¹ * (∫ z, f z ∂μ - ∫ z, f z ∂ν)) ≤ (M : ℝ) := by
      have h1 := (TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hg.neg
        (hμ.const_mul _).neg (hν.const_mul _).neg).trans hW
      rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_ofReal_iff M.coe_nonneg] at h1
      simp only [g, Pi.neg_apply, integral_neg, integral_const_mul] at h1
      linarith
    have habs : |(K : ℝ)⁻¹ * (∫ z, f z ∂μ - ∫ z, f z ∂ν)| ≤ (M : ℝ) :=
      abs_le.mpr ⟨by linarith, hpos_le⟩
    rwa [abs_mul, abs_of_pos (inv_pos.mpr hK_pos), inv_mul_le_iff₀ hK_pos] at habs

private lemma hasSubgaussianMGF_compProd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {η : Kernel α β} [IsMarkovKernel η]
    {X : α → ℝ} {Y : α → β → ℝ} {cX cY : ℝ≥0}
    (hX_meas : Measurable X) (hY_meas : Measurable (Function.uncurry Y))
    (hX : ProbabilityTheory.HasSubgaussianMGF X cX μ)
    (hY : ∀ a, ProbabilityTheory.HasSubgaussianMGF (Y a) cY (η a)) :
    ProbabilityTheory.HasSubgaussianMGF
      (fun p : α × β ↦ X p.1 + Y p.1 p.2) (cX + cY) (μ ⊗ₘ η) := by
  have hint : ∀ t : ℝ, Integrable (fun p : α × β ↦ Real.exp (t * (X p.1 + Y p.1 p.2))) (μ ⊗ₘ η) :=
    fun t ↦ by
    have heq : (fun p : α × β ↦ Real.exp (t * (X p.1 + Y p.1 p.2))) =
        (fun p : α × β ↦ Real.exp (t * X p.1)) * (fun p : α × β ↦ Real.exp (t * Y p.1 p.2)) := by
      funext p; rw [Pi.mul_apply, mul_add, Real.exp_add]
    rw [heq]
    have h1 : MemLp (fun p : α × β ↦ Real.exp (t * X p.1)) 2 (μ ⊗ₘ η) :=
      (hX.memLp_exp_mul t 2).comp_measurePreserving ⟨measurable_fst, Measure.fst_compProd μ η⟩
    have h2 : MemLp (fun p : α × β ↦ Real.exp (t * Y p.1 p.2)) 2 (μ ⊗ₘ η) := by
      have hm2 : Measurable (fun p : α × β ↦ Real.exp (t * Y p.1 p.2)) :=
        Real.measurable_exp.comp (measurable_const.mul hY_meas)
      rw [memLp_two_iff_integrable_sq hm2.aestronglyMeasurable]
      have hsq_eq : (fun p : α × β ↦ Real.exp (t * Y p.1 p.2) ^ 2) =
          Function.uncurry (fun a b ↦ Real.exp ((2 * t) * Y a b)) := by
        funext p; rw [Function.uncurry_apply_pair, ← exp_natCast_mul]; congr 1; ring
      have hm_sq : Measurable (Function.uncurry (fun a b ↦ Real.exp ((2 * t) * Y a b))) :=
        Real.measurable_exp.comp (measurable_const.mul hY_meas)
      rw [hsq_eq, Measure.integrable_compProd_iff hm_sq.aestronglyMeasurable]
      refine ⟨.of_forall fun a ↦ (hY a).integrable_exp_mul (2 * t), ?_⟩
      refine Integrable.mono' (integrable_const (Real.exp ((cY : ℝ) * (2 * t) ^ 2 / 2)))
        hm_sq.norm.stronglyMeasurable.integral_kernel_prod_right'.aestronglyMeasurable
        (.of_forall fun a ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have hnorm : ∫ b, ‖Real.exp ((2 * t) * Y a b)‖ ∂(η a) = mgf (Y a) (η a) (2 * t) := by
        rw [mgf]
        refine integral_congr_ae (.of_forall fun b ↦ ?_)
        dsimp only; rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      simp only [Function.uncurry_apply_pair, hnorm]; exact (hY a).mgf_le (2 * t)
    exact h1.integrable_mul h2
  refine ⟨hint, fun t ↦ ?_⟩
  rw [mgf, Measure.integral_compProd (hint t)]
  have hinner : ∀ a : α, ∫ b, Real.exp (t * (X a + Y a b)) ∂(η a) =
      Real.exp (t * X a) * mgf (Y a) (η a) t := fun a ↦ by
    have heq : (fun b ↦ Real.exp (t * (X a + Y a b))) =
        fun b ↦ Real.exp (t * X a) * Real.exp (t * Y a b) := by
      funext b; rw [mul_add, Real.exp_add]
    rw [heq, integral_const_mul, mgf]
  simp_rw [hinner]
  have hm_exp : Measurable (Function.uncurry fun a b ↦ Real.exp (t * Y a b)) :=
    Real.measurable_exp.comp (measurable_const.mul hY_meas)
  have hmgf_meas : Measurable (fun a : α ↦ mgf (Y a) (η a) t) := by
    simpa only [mgf, Function.uncurry_apply_pair] using
      hm_exp.stronglyMeasurable.integral_kernel_prod_right'.measurable
  have hlhs_int : Integrable (fun a : α ↦ Real.exp (t * X a) * mgf (Y a) (η a) t) μ := by
    refine ((hX.integrable_exp_mul t).mul_const (Real.exp ((cY : ℝ) * t ^ 2 / 2))).mono'
      ((Real.measurable_exp.comp
        (measurable_const.mul hX_meas)).mul hmgf_meas).aestronglyMeasurable
      (.of_forall fun a ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg mgf_nonneg]
    exact mul_le_mul_of_nonneg_left ((hY a).mgf_le t) (Real.exp_pos _).le
  calc ∫ a, Real.exp (t * X a) * mgf (Y a) (η a) t ∂μ
      ≤ ∫ a, Real.exp (t * X a) * Real.exp ((cY : ℝ) * t ^ 2 / 2) ∂μ :=
        integral_mono hlhs_int
          ((hX.integrable_exp_mul t).mul_const (Real.exp ((cY : ℝ) * t ^ 2 / 2))) fun a ↦
            mul_le_mul_of_nonneg_left ((hY a).mgf_le t) (Real.exp_pos _).le
    _ = mgf X μ t * Real.exp ((cY : ℝ) * t ^ 2 / 2) := by rw [integral_mul_const, mgf]
    _ ≤ Real.exp ((cX : ℝ) * t ^ 2 / 2) * Real.exp ((cY : ℝ) * t ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right (hX.mgf_le t) (Real.exp_pos _).le
    _ = Real.exp (((cX + cY : ℝ≥0) : ℝ) * t ^ 2 / 2) := by
        rw [← Real.exp_add, NNReal.coe_add]; ring_nf

private lemma hasSubgaussianMGF_map {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {Y : Ω → Ω'} {X : Ω' → ℝ} {c : ℝ≥0}
    (hY : Measurable Y) (hX : Measurable X) (h : ProbabilityTheory.HasSubgaussianMGF (X ∘ Y) c μ) :
    ProbabilityTheory.HasSubgaussianMGF X c (μ.map Y) := by
  rw [← ProbabilityTheory.HasSubgaussianMGF.id_map_iff hX.aemeasurable, Measure.map_map hX hY]
  exact (ProbabilityTheory.HasSubgaussianMGF.id_map_iff (hX.comp hY).aemeasurable).mpr h

/-- **Djellout–Guillin–Wu simultaneous trajectory tensorization**: under uniform one-step
`T₁(c)` (`∀ x, HasTransportEntropy (κ x) c`) and `1`-Wasserstein contraction
(`W₁(κ x, κ y) ≤ γ d(x, y)`), for every horizon `N : ℕ`, every `a₀ : ℝ≥0`, and every
`a₀`-Lipschitz observable `f : PiLp 1 (fun _ : Fin N ↦ X) → ℝ`:
1. `y ↦ ∫ w, f w ∂((trajPrefixKernel κ N y).map (WithLp.toLp 1))` is `LipschitzWith (a₀ * W_N)`,
2. `w ↦ f w - ∫ z, f z ∂((trajPrefixKernel κ N x).map (WithLp.toLp 1))` has sub-Gaussian MGF
   with parameter `a₀ ^ 2 * V_N` under `(trajPrefixKernel κ N x).map (WithLp.toLp 1)`. -/
theorem dgw_trajPrefixKernel_lipschitz_and_hasSubgaussianMGF {X : Type*}
    [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (κ : Kernel X X) [IsMarkovKernel κ] {c γ : ℝ≥0}
    (hT : ∀ x, InformationTheory.HasTransportEntropy (κ x) c)
    (hW : ∀ x y, TauCeti.wassersteinEDist 1 (κ x) (κ y) ≤ (γ : ℝ≥0∞) * edist x y) (N : ℕ) :
    (∀ {a₀ : ℝ≥0} {f : PiLp 1 (fun _ : Fin N ↦ X) → ℝ}, LipschitzWith a₀ f →
      LipschitzWith (a₀ * dgwLipschitzConst γ N)
        (fun y ↦ ∫ w, f w ∂((trajPrefixKernel κ N y).map (WithLp.toLp 1)))) ∧
    (∀ (x : X) {a₀ : ℝ≥0} {f : PiLp 1 (fun _ : Fin N ↦ X) → ℝ}, LipschitzWith a₀ f →
      ProbabilityTheory.HasSubgaussianMGF
        (fun w ↦ f w - ∫ z, f z ∂((trajPrefixKernel κ N x).map (WithLp.toLp 1)))
        (a₀ ^ 2 * dgwSubgaussianConst c γ N) ((trajPrefixKernel κ N x).map (WithLp.toLp 1))) := by
  have _ : ∀ M : ℕ, OpensMeasurableSpace (PiLp 1 (fun _ : Fin M ↦ X)) :=
    opensMeasurableSpace_piLp X
  induction N with
  | zero =>
    have hmap0 : ∀ y : X, (trajPrefixKernel κ 0 y).map (WithLp.toLp 1) =
        Measure.dirac (WithLp.toLp 1 Fin.elim0) := fun y ↦ by
      rw [trajPrefixKernel_zero, Kernel.const_apply,
        Measure.map_dirac' (WithLp.measurable_toLp 1 (Fin 0 → X))]
    refine ⟨fun {a₀ f} hf ↦ ?_, fun x {a₀ f} hf ↦ ?_⟩
    · have hint : (fun y : X ↦ ∫ w, f w ∂((trajPrefixKernel κ 0 y).map (WithLp.toLp 1))) =
          fun _ ↦ f (WithLp.toLp 1 Fin.elim0) := by
        funext y; rw [hmap0 y, integral_dirac' _ _ hf.continuous.stronglyMeasurable]
      rw [hint, dgwLipschitzConst_zero, mul_zero]; exact LipschitzWith.const _
    · have hzero : (fun w : PiLp 1 (fun _ : Fin 0 ↦ X) ↦
          f w - ∫ z, f z ∂((trajPrefixKernel κ 0 x).map (WithLp.toLp 1))) = fun _ ↦ 0 := by
        funext w; rw [hmap0 x, integral_dirac' _ _ hf.continuous.stronglyMeasurable,
          Subsingleton.elim w (WithLp.toLp 1 Fin.elim0), sub_self]
      rw [hzero, dgwSubgaussianConst_zero, mul_zero]
      exact ProbabilityTheory.HasSubgaussianMGF.fun_zero
  | succ N ih =>
    obtain ⟨ih_lip, ih_sub⟩ := ih
    let ηN : Kernel X (PiLp 1 (fun _ : Fin N ↦ X)) := (trajPrefixKernel κ N).map (WithLp.toLp 1)
    have hηN_apply : ∀ y : X, ηN y = (trajPrefixKernel κ N y).map (WithLp.toLp 1) :=
      fun y ↦ Kernel.map_apply _ (WithLp.measurable_toLp 1 (Fin N → X)) y
    have hηN_markov : IsMarkovKernel ηN := ⟨fun y ↦ by rw [hηN_apply y]; infer_instance⟩
    let consLp : X × PiLp 1 (fun _ : Fin N ↦ X) → PiLp 1 (fun _ : Fin (N + 1) ↦ X) :=
      fun p ↦ WithLp.toLp 1 (Fin.cons (α := fun _ ↦ X) p.1 (WithLp.ofLp p.2))
    have hconsLp_meas : Measurable consLp := (WithLp.measurable_toLp 1 _).comp
      (measurable_finCons.comp (measurable_id.prodMap (WithLp.measurable_ofLp 1 _)))
    have hμ_succ : ∀ y : X, (trajPrefixKernel κ (N + 1) y).map (WithLp.toLp 1) =
        ((κ y) ⊗ₘ ηN).map consLp := by
      intro y
      rw [trajPrefixKernel_succ, Kernel.map_apply _ measurable_finCons,
        Kernel.compProd_apply_eq_compProd_sectR, Kernel.sectR_prodMkLeft,
        Measure.map_map (WithLp.measurable_toLp 1 _) measurable_finCons]
      have hcomp_eq : (WithLp.toLp 1 ∘ fun p : X × (Fin N → X) ↦ Fin.cons p.1 p.2) =
          consLp ∘ Prod.map id (WithLp.toLp 1) := by funext p; rfl
      rw [hcomp_eq, ← Measure.map_map hconsLp_meas
        (measurable_id.prodMap (WithLp.measurable_toLp 1 _))]
      congr 1; ext s hs
      rw [Measure.map_apply (measurable_id.prodMap (WithLp.measurable_toLp 1 _)) hs,
        Measure.compProd_apply (hs.preimage (measurable_id.prodMap (WithLp.measurable_toLp 1 _))),
        Measure.compProd_apply hs]
      refine lintegral_congr fun x₁ ↦ ?_
      rw [hηN_apply x₁, Measure.map_apply (WithLp.measurable_toLp 1 _)
        (hs.preimage measurable_prodMk_left)]; rfl
    have hg_lip_gen : ∀ {b₀ : ℝ≥0} {g : PiLp 1 (fun _ : Fin (N + 1) ↦ X) → ℝ}, LipschitzWith b₀ g →
        LipschitzWith (b₀ * (1 + dgwLipschitzConst γ N))
          (fun x₁ ↦ ∫ w, g (consLp (x₁, w)) ∂(ηN x₁)) := by
      intro b₀ g hg
      let G : X → PiLp 1 (fun _ : Fin N ↦ X) → ℝ := fun x₁ w ↦ g (consLp (x₁, w))
      have hG_w : ∀ x₁ : X, LipschitzWith b₀ (G x₁) := fun x₁ ↦
        LipschitzWith.of_dist_le_mul fun w w' ↦ (hg.dist_le_mul _ _).trans_eq (by
          dsimp [consLp]; rw [dist_toLp_finCons, dist_self, zero_add])
      have hG_x : ∀ w : PiLp 1 (fun _ : Fin N ↦ X), LipschitzWith b₀ (fun x₁ ↦ G x₁ w) :=
        fun w ↦ LipschitzWith.of_dist_le_mul fun x₁ x₁' ↦ (hg.dist_le_mul _ _).trans_eq (by
          dsimp [consLp]; rw [dist_toLp_finCons, dist_self, add_zero])
      have hG_int : ∀ x₁ : X, Integrable (G x₁) (ηN x₁) := fun x₁ ↦ by
        rw [hηN_apply x₁]
        exact ((ih_sub x₁ (hG_w x₁)).integrable.add (integrable_const _)).congr
          (.of_forall fun w ↦ sub_add_cancel (G x₁ w)
            (∫ z, G x₁ z ∂((trajPrefixKernel κ N x₁).map (WithLp.toLp 1))))
      have hG_cross : ∀ x₁ x₁' : X, Integrable (G x₁') (ηN x₁) := fun x₁ x₁' ↦ by
        refine ((hG_int x₁).norm.add (integrable_const ((b₀ : ℝ) * dist x₁' x₁))).mono'
          (hG_w x₁').continuous.aestronglyMeasurable (.of_forall fun w ↦ ?_)
        rw [Real.norm_eq_abs, Pi.add_apply, Real.norm_eq_abs]
        have hd : |G x₁' w - G x₁ w| ≤ (b₀ : ℝ) * dist x₁' x₁ := by
          rw [← Real.dist_eq]; exact (hG_x w).dist_le_mul x₁' x₁
        linarith [abs_sub_abs_le_abs_sub (G x₁' w) (G x₁ w)]
      refine LipschitzWith.of_dist_le_mul fun x₁ x₁' ↦ ?_
      rw [Real.dist_eq]
      have hsplit : ∫ w, G x₁ w ∂(ηN x₁) - ∫ w, G x₁' w ∂(ηN x₁) +
          (∫ w, G x₁' w ∂(ηN x₁) - ∫ w, G x₁' w ∂(ηN x₁')) =
          ∫ w, G x₁ w ∂(ηN x₁) - ∫ w, G x₁' w ∂(ηN x₁') := sub_add_sub_cancel _ _ _
      rw [← hsplit]; refine (abs_add_le _ _).trans ?_
      have ht1 : |∫ w, G x₁ w ∂(ηN x₁) - ∫ w, G x₁' w ∂(ηN x₁)| ≤ (b₀ : ℝ) * dist x₁ x₁' := by
        rw [← integral_sub (hG_int x₁) (hG_cross x₁ x₁')]
        refine (abs_integral_le_integral_abs).trans ?_
        calc ∫ w, |G x₁ w - G x₁' w| ∂(ηN x₁) ≤ ∫ _, (b₀ : ℝ) * dist x₁ x₁' ∂(ηN x₁) :=
              integral_mono ((hG_int x₁).sub (hG_cross x₁ x₁')).abs (integrable_const _)
                fun w ↦ by rw [← Real.dist_eq]; exact (hG_x w).dist_le_mul x₁ x₁'
          _ = (b₀ : ℝ) * dist x₁ x₁' := by
              rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
      have ht2 : |∫ w, G x₁' w ∂(ηN x₁) - ∫ w, G x₁' w ∂(ηN x₁')| ≤
          ((b₀ * dgwLipschitzConst γ N : ℝ≥0) : ℝ) * dist x₁ x₁' := by
        simpa only [hηN_apply, Real.dist_eq] using (ih_lip (hG_w x₁')).dist_le_mul x₁ x₁'
      have hsum : (b₀ : ℝ) * dist x₁ x₁' + ((b₀ * dgwLipschitzConst γ N : ℝ≥0) : ℝ) * dist x₁ x₁' =
          ((b₀ * (1 + dgwLipschitzConst γ N) : ℝ≥0) : ℝ) * dist x₁ x₁' := by push_cast; ring
      linarith
    have hint_eq : ∀ {a₀ : ℝ≥0} {f : PiLp 1 (fun _ : Fin (N + 1) ↦ X) → ℝ}, LipschitzWith a₀ f →
        ∀ y : X, ∫ u, f u ∂((trajPrefixKernel κ (N + 1) y).map (WithLp.toLp 1)) =
          ∫ x₁, (∫ w, f (consLp (x₁, w)) ∂(ηN x₁)) ∂(κ y) := by
      intro a₀ f hf y
      rw [hμ_succ y, integral_map hconsLp_meas.aemeasurable hf.continuous.aestronglyMeasurable]
      have hcomp_int : Integrable (f ∘ consLp) ((κ y) ⊗ₘ ηN) := by
        rw [Measure.integrable_compProd_iff
          (hf.continuous.measurable.comp hconsLp_meas).aestronglyMeasurable]
        refine ⟨.of_forall fun x₁ ↦ ?_, ?_⟩
        · rw [hηN_apply x₁]
          have hFw : LipschitzWith a₀ (fun w ↦ f (consLp (x₁, w))) :=
            LipschitzWith.of_dist_le_mul fun w w' ↦ (hf.dist_le_mul _ _).trans_eq (by
              dsimp [consLp]; rw [dist_toLp_finCons, dist_self, zero_add])
          exact ((ih_sub x₁ hFw).integrable.add (integrable_const _)).congr
            (.of_forall fun w ↦ sub_add_cancel (f (consLp (x₁, w)))
              (∫ z, f (consLp (x₁, z)) ∂((trajPrefixKernel κ N x₁).map (WithLp.toLp 1))))
        · simpa only [Function.comp_apply, Real.norm_eq_abs] using
            (hT y).integrable_of_lipschitzWith (hg_lip_gen (lipschitzWith_abs_comp hf))
      simpa only [Function.comp_apply] using Measure.integral_compProd hcomp_int
    refine ⟨fun {a₀ f} hf ↦ ?_, fun x {a₀ f} hf ↦ ?_⟩
    · let g : X → ℝ := fun x₁ ↦ ∫ w, f (consLp (x₁, w)) ∂(ηN x₁)
      have hint_eq' :
          (fun y : X ↦ ∫ u, f u ∂((trajPrefixKernel κ (N + 1) y).map (WithLp.toLp 1))) =
          fun y ↦ ∫ x₁, g x₁ ∂(κ y) := funext (hint_eq hf)
      rw [hint_eq', dgwLipschitzConst_succ]
      refine LipschitzWith.of_dist_le_mul fun y y' ↦ ?_
      rw [Real.dist_eq]
      have hle := abs_integral_sub_integral_le_of_wassersteinEDist_one_le (hg_lip_gen hf)
        ((hT y).integrable_of_lipschitzWith (hg_lip_gen hf))
        ((hT y').integrable_of_lipschitzWith (hg_lip_gen hf))
        (M := γ * nnDist y y')
        ((hW y y').trans_eq (by rw [ENNReal.coe_mul, coe_nnreal_ennreal_nnDist]))
      have hmul : ((a₀ * (1 + dgwLipschitzConst γ N) : ℝ≥0) : ℝ) *
          ((γ * nnDist y y' : ℝ≥0) : ℝ) =
          ((a₀ * (γ * (1 + dgwLipschitzConst γ N)) : ℝ≥0) : ℝ) * dist y y' := by
        simp only [NNReal.coe_mul, coe_nnDist]; ring
      rwa [hmul] at hle
    · let g : X → ℝ := fun x₁ ↦ ∫ w, f (consLp (x₁, w)) ∂(ηN x₁)
      have hX_sub : ProbabilityTheory.HasSubgaussianMGF (fun x₁ ↦ g x₁ - ∫ x₁', g x₁' ∂(κ x))
          ((a₀ * (1 + dgwLipschitzConst γ N)) ^ 2 * c) (κ x) :=
        (hT x).hasSubgaussianMGF_of_lipschitzWith' (hg_lip_gen hf)
      have hY_sub : ∀ x₁ : X, ProbabilityTheory.HasSubgaussianMGF
          (fun w ↦ f (consLp (x₁, w)) - g x₁) (a₀ ^ 2 * dgwSubgaussianConst c γ N) (ηN x₁) := by
        intro x₁
        have hF_lip_w : LipschitzWith a₀ (fun w ↦ f (consLp (x₁, w))) :=
          LipschitzWith.of_dist_le_mul fun w w' ↦ (hf.dist_le_mul _ _).trans_eq (by
            dsimp [consLp]; rw [dist_toLp_finCons, dist_self, zero_add])
        dsimp only [g]
        rw [hηN_apply x₁]
        exact ih_sub x₁ hF_lip_w
      have hX_meas : Measurable (fun x₁ : X ↦ g x₁ - ∫ x₁', g x₁' ∂(κ x)) :=
        (hg_lip_gen hf).continuous.measurable.sub measurable_const
      have hY_meas : Measurable (Function.uncurry (fun x₁ w ↦ f (consLp (x₁, w)) - g x₁)) :=
        (hf.continuous.measurable.comp hconsLp_meas).sub
          ((hg_lip_gen hf).continuous.measurable.comp measurable_fst)
      have hprod_sub := hasSubgaussianMGF_compProd hX_meas hY_meas hX_sub hY_sub
      have hvar_eq :
          ((a₀ * (1 + dgwLipschitzConst γ N)) ^ 2 * c + a₀ ^ 2 * dgwSubgaussianConst c γ N) =
          a₀ ^ 2 * dgwSubgaussianConst c γ (N + 1) := by rw [dgwSubgaussianConst_succ]; ring
      have hfun_eq : (fun p : X × PiLp 1 (fun _ : Fin N ↦ X) ↦
          (g p.1 - ∫ x₁', g x₁' ∂(κ x)) + (f (consLp (p.1, p.2)) - g p.1)) =
          (fun u ↦ f u - ∫ z, f z ∂((trajPrefixKernel κ (N + 1) x).map (WithLp.toLp 1))) ∘
            consLp := by
        funext p; simp only [Function.comp_apply, hint_eq hf x]; ring
      rw [hvar_eq, hfun_eq] at hprod_sub
      have hres := hasSubgaussianMGF_map hconsLp_meas
        (hf.continuous.measurable.sub measurable_const) hprod_sub
      rwa [← hμ_succ x] at hres

/-- **Trajectory `T₁` inequality for `trajPrefixKernel`**: for every `x : X` and horizon `N : ℕ`,
`(trajPrefixKernel κ N x).map (WithLp.toLp 1)` satisfies `HasTransportEntropy` with constant
`dgwSubgaussianConst c γ N`. -/
theorem hasTransportEntropy_trajPrefixKernel {X : Type*}
    [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [StandardBorelSpace X] (κ : Kernel X X) [IsMarkovKernel κ] {c γ : ℝ≥0}
    (hT : ∀ x, InformationTheory.HasTransportEntropy (κ x) c)
    (hW : ∀ x y, TauCeti.wassersteinEDist 1 (κ x) (κ y) ≤ (γ : ℝ≥0∞) * edist x y)
    (x : X) (N : ℕ) :
    InformationTheory.HasTransportEntropy ((trajPrefixKernel κ N x).map (WithLp.toLp 1))
      (dgwSubgaussianConst c γ N) := by
  have _ : OpensMeasurableSpace (PiLp 1 (fun _ : Fin N ↦ X)) := opensMeasurableSpace_piLp X N
  have _ : StandardBorelSpace (PiLp 1 (fun _ : Fin N ↦ X)) := standardBorelSpace_piLp X N
  refine InformationTheory.hasTransportEntropy_iff_forall_lipschitzWith_hasSubgaussianMGF'.mpr
    fun f hf ↦ ?_
  simpa using (dgw_trajPrefixKernel_lipschitz_and_hasSubgaussianMGF κ hT hW N).2 x hf

/-- **Trajectory `T₁` inequality for `markovChainLaw`**: started at `x : X`, the `N`-step
trajectory `(X_1, …, X_N)` in `PiLp 1 (fun _ : Fin N ↦ X)` satisfies `HasTransportEntropy`
with constant `dgwSubgaussianConst c γ N`. -/
theorem hasTransportEntropy_markovChainLaw_prefix_succ {X : Type*}
    [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [StandardBorelSpace X] (κ : Kernel X X) [IsMarkovKernel κ] {c γ : ℝ≥0}
    (hT : ∀ x, InformationTheory.HasTransportEntropy (κ x) c)
    (hW : ∀ x y, TauCeti.wassersteinEDist 1 (κ x) (κ y) ≤ (γ : ℝ≥0∞) * edist x y)
    (x : X) (N : ℕ) :
    InformationTheory.HasTransportEntropy
      ((TauCeti.Probability.markovChainLaw (Measure.dirac x) κ).map
        (fun ω ↦ WithLp.toLp 1 (fun i : Fin N ↦ ω (i.val + 1))))
      (dgwSubgaussianConst c γ N) := by
  have heq : (TauCeti.Probability.markovChainLaw (Measure.dirac x) κ).map
      (fun ω ↦ WithLp.toLp 1 (fun i : Fin N ↦ ω (i.val + 1))) =
      (trajPrefixKernel κ N x).map (WithLp.toLp 1) := by
    rw [trajPrefixKernel_eq_map_markovChainLaw_succ κ x N,
      Measure.map_map (WithLp.measurable_toLp 1 _)
        (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (i.val + 1))]; rfl
  rw [heq]; exact hasTransportEntropy_trajPrefixKernel κ hT hW x N

end DjelloutGuillinWu

end ProbabilityTheory.Kernel
