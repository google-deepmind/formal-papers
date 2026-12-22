module

public import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.OneDimIto
public import Mathlib.LinearAlgebra.Dimension.Free

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Finite-Dimensional Multidimensional Covariation and Chain-Rule Local Integrability

Foundational covariation, pathwise cross-variation, and chain-rule local Brownian integrability
infrastructure for multidimensional continuous Brownian semimartingales driven by an independent
filtered Brownian family `hB : ProbabilityTheory.IsFilteredIndepPreBrownian ℱ B P` on a raw
filtration `ℱ` (without right-continuity or null-completion hypotheses):

1. **Linearity, congruence, and locality of `multiLocalItoIntegral`**:
   `multiLocalItoIntegral_add_ae_eq`, `multiLocalItoIntegral_sub_ae_eq`,
   `multiLocalItoIntegral_congr_ae_eq`, and `multiLocalItoIntegral_eq_zero_on_event_ae`.
2. **Joint covariation in probability and subsequence pathwise cross-variation**:
   convergence in `P`-measure of discrete covariation sums for pairs of `multiLocalItoIntegral`
   processes (`tendstoInMeasure_covariationSum_multiLocalItoIntegral`) and simultaneous subsequence
   pathwise quadratic and weighted cross-variation across finite semimartingale families
   (`exists_strictMono_ae_quadVar_and_cross_semimartingale`).
3. **Chain-rule local Brownian integrability on `κ → ℝ` and finite-dimensional normed spaces `E`**:
   `locallyBrownianIntegrable_fderiv_pi_comp`,
   `locallyBrownianIntegrable_fderiv_pi_comp_predictable`,
   `locallyBrownianIntegrable_fderiv_pi_comp_on`,
   `locallyBrownianIntegrable_fderiv_pi_comp_on_predictable`,
   `locallyBrownianIntegrable_fderiv_finiteDim_comp`,
   `locallyBrownianIntegrable_fderiv_finiteDim_comp_predictable`,
   `locallyBrownianIntegrable_fderiv_finiteDim_comp_on`, and
   `locallyBrownianIntegrable_fderiv_finiteDim_comp_on_predictable`.
4. **Domain-authentic two-dimensional Wiener witness**:
   `exists_covariationSum_multiLocalItoIntegral_witness` on `piGluedWienerProcess (Fin 2)`.

## Main declarations

* `ProbabilityTheory.IsFilteredIndepPreBrownian`:
  `multiLocalItoIntegral_add_ae_eq`, `multiLocalItoIntegral_sub_ae_eq`,
  `multiLocalItoIntegral_congr_ae_eq`, `multiLocalItoIntegral_eq_zero_on_event_ae`,
  `tendstoInMeasure_covariationSum_multiLocalItoIntegral`,
  `exists_strictMono_ae_quadVar_and_cross_semimartingale`.
* `ProbabilityTheory`:
  `locallyBrownianIntegrable_fderiv_pi_comp`,
  `locallyBrownianIntegrable_fderiv_pi_comp_predictable`,
  `locallyBrownianIntegrable_fderiv_pi_comp_on`,
  `locallyBrownianIntegrable_fderiv_pi_comp_on_predictable`,
  `locallyBrownianIntegrable_fderiv_finiteDim_comp`,
  `locallyBrownianIntegrable_fderiv_finiteDim_comp_predictable`,
  `locallyBrownianIntegrable_fderiv_finiteDim_comp_on`,
  `locallyBrownianIntegrable_fderiv_finiteDim_comp_on_predictable`,
  `exists_covariationSum_multiLocalItoIntegral_witness`.

## References

* Kevin Kamm, Stefano Pagliarani, Andrea Pascucci, *On the Stochastic Magnus Expansion and Its
  Application to SPDEs*, arXiv:2001.01098 (2020) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

/-! ### Section 1: Joint covariation and subsequence pathwise cross-variation -/

section JointCovariationAndCrossVariation

private lemma nnvolume_restrict_Iic_eq_Ioc (t : ℝ≥0) :
    nnvolume.restrict (Iic t) = nnvolume.restrict (Ioc 0 t) := by
  rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc]; rfl

private lemma integral_Iic_eq_Ioc {f : ℝ≥0 → ℝ} (t : ℝ≥0) :
    ∫ s in Iic t, f s ∂nnvolume = ∫ s in Ioc 0 t, f s ∂nnvolume := by
  rw [nnvolume_restrict_Iic_eq_Ioc]

private lemma integrableOn_Iic_iff_Ioc {f : ℝ≥0 → ℝ} (t : ℝ≥0) :
    IntegrableOn f (Iic t) nnvolume ↔ IntegrableOn f (Ioc 0 t) nnvolume := by
  simp only [IntegrableOn, nnvolume_restrict_Iic_eq_Ioc]

private lemma tendstoInMeasure_sub_div_four {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f₁ f₂ : ℕ → Ω → ℝ} {g₁ g₂ : Ω → ℝ}
    (h₁ : TendstoInMeasure P f₁ atTop g₁) (h₂ : TendstoInMeasure P f₂ atTop g₂) :
    TendstoInMeasure P (fun n ω ↦ (f₁ n ω - f₂ n ω) / 4) atTop
      (fun ω ↦ (g₁ ω - g₂ ω) / 4) := by
  rw [tendstoInMeasure_iff_norm] at h₁ h₂ ⊢; intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (h₁ (2 * ε) (by positivity)).add (h₂ (2 * ε) (by positivity)))
    (fun _ ↦ zero_le) fun n ↦ (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)
  simp only [Set.mem_union, Set.mem_ofPred_eq, Real.norm_eq_abs] at hω ⊢
  by_contra hnot; push Not at hnot
  have htri : |(f₁ n ω - f₂ n ω) / 4 - (g₁ ω - g₂ ω) / 4| ≤
      (|f₁ n ω - g₁ ω| + |f₂ n ω - g₂ ω|) / 4 := by
    rw [show (f₁ n ω - f₂ n ω) / 4 - (g₁ ω - g₂ ω) / 4 =
        ((f₁ n ω - g₁ ω) - (f₂ n ω - g₂ ω)) / 4 by ring,
      abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4)]
    exact div_le_div_of_nonneg_right (abs_sub _ _) (by positivity)
  linarith [hnot.1, hnot.2]

private lemma exists_joint_localizing_finite {α Ω : Type*} [Finite α] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {H : α → ℝ≥0 → Ω → ℝ}
    (hH : ∀ a, LocallyBrownianIntegrable ℱ P (H a)) :
    ∃ ν : ℕ → Ω → WithTop ℝ≥0, (∀ R, IsStoppingTime ℱ (ν R)) ∧ Monotone ν ∧
      (∀ u : ℝ≥0, ∀ᵐ ω ∂P, ∃ R, (u : WithTop ℝ≥0) < ν R ω) ∧
      ∀ R a, BrownianIntegrable ℱ P
        (fun s ω ↦ if (s : WithTop ℝ≥0) ≤ ν R ω then H a s ω else 0) := by
  classical
  have := Fintype.ofFinite α
  choose τ hτ_loc hτ_mono _ hτ_bi using fun a ↦
    (hH a).exists_isLocalizingSequence_brownianIntegrable
  let ν : ℕ → Ω → WithTop ℝ≥0 := fun R ω ↦ Finset.univ.inf fun a ↦ τ a R ω
  have hlt_inf_iff {R : ℕ} {ω : Ω} {u : WithTop ℝ≥0} :
      u < ν R ω ↔ u < ⊤ ∧ ∀ a : α, u < τ a R ω := by
    by_cases hu : u = ⊤
    · subst hu; simp [not_top_lt]
    · simp only [hu, lt_top_iff_ne_top, ne_eq, not_false_eq_true, true_and]
      refine ⟨fun h a ↦ h.trans_le (Finset.inf_le (Finset.mem_univ a)), fun h ↦ ?_⟩
      by_cases hne : (Finset.univ : Finset α).Nonempty
      · obtain ⟨a₀, _, ha₀⟩ := Finset.exists_min_image Finset.univ (fun a ↦ τ a R ω) hne
        have hinf : ν R ω = τ a₀ R ω := le_antisymm (Finset.inf_le (Finset.mem_univ a₀))
          (Finset.le_inf fun a _ ↦ ha₀ a (Finset.mem_univ a))
        exact hinf.symm ▸ h a₀
      · have hempty := Finset.not_nonempty_iff_eq_empty.mp hne
        dsimp only [ν]; rw [hempty, Finset.inf_empty]; exact lt_top_iff_ne_top.mpr hu
  have hν_st (R : ℕ) : IsStoppingTime ℱ (ν R) := fun t ↦ by
    have heq : {ω | ν R ω ≤ (t : WithTop ℝ≥0)} = ⋃ a : α, {ω | τ a R ω ≤ (t : WithTop ℝ≥0)} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      refine ⟨fun h ↦ by_contra fun hno ↦ ?_, fun ⟨a, ha⟩ ↦
        (Finset.inf_le (Finset.mem_univ a)).trans ha⟩
      push Not at hno
      exact (hlt_inf_iff.mpr ⟨WithTop.coe_lt_top t, hno⟩).not_ge h
    rw [heq]; exact MeasurableSet.iUnion fun a ↦ (hτ_loc a).isStoppingTime R t
  refine ⟨ν, hν_st, fun _ _ hle ω ↦ Finset.le_inf fun a _ ↦
      (Finset.inf_le (Finset.mem_univ a)).trans (hτ_mono a hle ω), fun u ↦ ?_, fun R a ↦ ?_⟩
  · filter_upwards [ae_all_iff.mpr fun a ↦ (hτ_loc a).tendsto_top] with ω hω
    have hev : ∀ a : α, ∀ᶠ R in atTop, (u : WithTop ℝ≥0) < τ a R ω := fun a ↦
      (tendsto_order.mp (hω a)).1 _ (WithTop.coe_lt_top u)
    obtain ⟨R, hR⟩ := (Filter.eventually_all.mpr hev).exists
    exact ⟨R, hlt_inf_iff.mpr ⟨WithTop.coe_lt_top u, hR⟩⟩
  · rw [show (fun (s : ℝ≥0) ω ↦ if (s : WithTop ℝ≥0) ≤ ν R ω then H a s ω else 0) =
        fun (s : ℝ≥0) ω ↦ if (s : WithTop ℝ≥0) ≤ ν R ω then
          (if (s : WithTop ℝ≥0) ≤ τ a R ω then H a s ω else 0) else 0 by
      ext s ω; by_cases h : (s : WithTop ℝ≥0) ≤ ν R ω
      · rw [ite_eq_left h, ite_eq_left h,
          ite_eq_left (h.trans (Finset.inf_le (f := fun b ↦ τ b R ω) (Finset.mem_univ a)))]
      · rw [ite_eq_right h, ite_eq_right h]]
    exact (hτ_bi a R).ite_le (hν_st R)

private lemma indepMultiIto_add_indist {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B σ₁ σ₂ : ι → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hσ₁ : ∀ i, BrownianIntegrable ℱ P (σ₁ i)) (hσ₂ : ∀ i, BrownianIntegrable ℱ P (σ₂ i)) :
    indepMultiIto hB (fun i ↦ σ₁ i + σ₂ i) ≡ᵐ[P] indepMultiIto hB σ₁ + indepMultiIto hB σ₂ := by
  filter_upwards [ae_all_iff.mpr fun i ↦
    (hB.coord_isFilteredPreBrownianReal i).itoIntegral_add_indist (hc i) (hσ₁ i) (hσ₂ i)]
    with ω hω t
  simp only [indepMultiIto_apply, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ hω i t

private lemma indepMultiIto_sub_indist {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B σ₁ σ₂ : ι → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hσ₁ : ∀ i, BrownianIntegrable ℱ P (σ₁ i)) (hσ₂ : ∀ i, BrownianIntegrable ℱ P (σ₂ i)) :
    indepMultiIto hB (fun i ↦ σ₁ i - σ₂ i) ≡ᵐ[P] indepMultiIto hB σ₁ - indepMultiIto hB σ₂ := by
  filter_upwards [ae_all_iff.mpr fun i ↦
    (hB.coord_isFilteredPreBrownianReal i).itoIntegral_sub_indist (hc i) (hσ₁ i) (hσ₂ i)]
    with ω hω t
  simp only [indepMultiIto_apply, Pi.sub_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ hω i t

private lemma integrableOn_mul_of_sq {f g : ℝ≥0 → ℝ} {S : ℝ≥0}
    (hf : IntegrableOn (fun s ↦ (f s) ^ 2) (Ioc 0 S) nnvolume)
    (hg : IntegrableOn (fun s ↦ (g s) ^ 2) (Ioc 0 S) nnvolume)
    (hfg : IntegrableOn (fun s ↦ (f s + g s) ^ 2) (Ioc 0 S) nnvolume) :
    IntegrableOn (fun s ↦ f s * g s) (Ioc 0 S) nnvolume := by
  have h : Integrable (fun s ↦ ((f s + g s) ^ 2 - (f s) ^ 2 - (g s) ^ 2) / 2)
      (nnvolume.restrict (Ioc 0 S)) := ((hfg.sub hf).sub hg).div_const 2
  exact h.congr ((ae_restrict_mem measurableSet_Ioc).mono fun s _ ↦ by dsimp only; ring)

private lemma tendstoInMeasure_covariationSum_indepMultiIto_pair
    {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B σ₁ σ₂ : ι → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hσ₁ : ∀ i, BrownianIntegrable ℱ P (σ₁ i)) (hσ₂ : ∀ i, BrownianIntegrable ℱ P (σ₂ i))
    {u : ℝ≥0} {N : ℕ → ℕ} {π : ∀ n, Fin (N n + 1) → ℝ≥0} (hπ : ∀ n, IsGridPartition u (π n))
    (hmesh : Tendsto (fun n ↦ (partitionMesh (π n) : ℝ)) atTop (𝓝 0)) :
    TendstoInMeasure P
      (fun n ω ↦ covariationSum (fun s ↦ indepMultiIto hB σ₁ s ω)
        (fun s ↦ indepMultiIto hB σ₂ s ω) (π n))
      atTop (fun ω ↦ ∫ s in Iic u, (∑ i : ι, σ₁ i s ω * σ₂ i s ω) ∂nnvolume) := by
  have := hB.isProbabilityMeasure
  have hσ_add : ∀ i, BrownianIntegrable ℱ P (σ₁ i + σ₂ i) := fun i ↦ (hσ₁ i).add (hσ₂ i)
  have hσ_sub : ∀ i, BrownianIntegrable ℱ P (σ₁ i - σ₂ i) := fun i ↦ (hσ₁ i).sub (hσ₂ i)
  have hplus := hB.tendstoInMeasure_covariationSum_indepMultiIto hc hσ_add hπ hmesh
  have hminus := hB.tendstoInMeasure_covariationSum_indepMultiIto hc hσ_sub hπ hmesh
  have hpol := tendstoInMeasure_sub_div_four hplus hminus
  refine (hpol.congr_left fun n ↦ ?_).congr_right ?_
  · filter_upwards [indepMultiIto_add_indist hB hc hσ₁ hσ₂,
      indepMultiIto_sub_indist hB hc hσ₁ hσ₂] with ω hadd hsub
    have hc_add : covariationSum (fun s ↦ indepMultiIto hB (fun i ↦ σ₁ i + σ₂ i) s ω)
        (fun s ↦ indepMultiIto hB (fun i ↦ σ₁ i + σ₂ i) s ω) (π n) =
        covariationSum (fun s ↦ indepMultiIto hB σ₁ s ω + indepMultiIto hB σ₂ s ω)
          (fun s ↦ indepMultiIto hB σ₁ s ω + indepMultiIto hB σ₂ s ω) (π n) := by
      simp only [covariationSum_def]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hadd _, hadd _]; rfl
    have hc_sub : covariationSum (fun s ↦ indepMultiIto hB (fun i ↦ σ₁ i - σ₂ i) s ω)
        (fun s ↦ indepMultiIto hB (fun i ↦ σ₁ i - σ₂ i) s ω) (π n) =
        covariationSum (fun s ↦ indepMultiIto hB σ₁ s ω - indepMultiIto hB σ₂ s ω)
          (fun s ↦ indepMultiIto hB σ₁ s ω - indepMultiIto hB σ₂ s ω) (π n) := by
      simp only [covariationSum_def]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hsub _, hsub _]; rfl
    rw [hc_add, hc_sub]
    exact (covariationSum_eq_polarization
      (fun s ↦ indepMultiIto hB σ₁ s ω) (fun s ↦ indepMultiIto hB σ₂ s ω) (π n)).symm
  · filter_upwards [ae_all_iff.mpr fun i ↦ (hσ₁ i).locallyBrownianIntegrable.ae_integrableOn_sq,
      ae_all_iff.mpr fun i ↦ (hσ₂ i).locallyBrownianIntegrable.ae_integrableOn_sq,
      ae_all_iff.mpr fun i ↦ (hσ_add i).locallyBrownianIntegrable.ae_integrableOn_sq,
      ae_all_iff.mpr fun i ↦ (hσ_sub i).locallyBrownianIntegrable.ae_integrableOn_sq]
      with ω hsq₁ hsq₂ hsqP hsqM
    dsimp only [Pi.add_apply, Pi.sub_apply] at hsqP hsqM
    simp only [multiItoQuadVar_apply, itoQuadVar_apply, Pi.add_apply, Pi.sub_apply]
    rw [← Finset.sum_sub_distrib, Finset.sum_div, integral_Iic_eq_Ioc,
      integral_finsetSum Finset.univ fun i _ ↦
        integrableOn_mul_of_sq (hsq₁ i u) (hsq₂ i u) (hsqP i u)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← integral_sub (hsqP i u) (hsqM i u), ← integral_div]
    exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by ring

private lemma exists_strictMono_ae_quadVar_pi_seq
    {κ ι Ω : Type*} [Countable κ] [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {σ : ℕ → κ → ι → ℝ≥0 → Ω → ℝ} (hσ : ∀ R a i, BrownianIntegrable ℱ P (σ R a i))
    {T : ℝ≥0} {N : ℕ → ℕ} {grid : ∀ m : ℕ, Fin (N m + 1) → ℝ≥0}
    (hgrid : ∀ m, IsGridPartition T (grid m))
    (hmesh : Tendsto (fun m ↦ (partitionMesh (grid m) : ℝ)) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ω ∂P,
      ∀ R : ℕ, ∀ a c : κ,
        ∃ (hg_self : ∀ S : ℝ≥0,
            IntegrableOn (fun s ↦ ∑ i : ι, (σ R a i s ω) ^ 2) (Ioc 0 S) nnvolume)
          (hg_add : ∀ S : ℝ≥0, IntegrableOn
            (fun s ↦ ∑ i : ι, (σ R a i s ω + σ R c i s ω) ^ 2) (Ioc 0 S) nnvolume)
          (hg_sub : ∀ S : ℝ≥0, IntegrableOn
            (fun s ↦ ∑ i : ι, (σ R a i s ω - σ R c i s ω) ^ 2) (Ioc 0 S) nnvolume),
          HasPathwiseQuadVarAlong
            (fun r ↦ indepMultiIto hB (σ R a) r.toNNReal ω)
            (densityStieltjes (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hg_self)
            0 T atTop (fun m k ↦ (grid (φ m) k : ℝ)) ∧
          HasPathwiseQuadVarAlong
            (fun r ↦ indepMultiIto hB (σ R a) r.toNNReal ω +
              indepMultiIto hB (σ R c) r.toNNReal ω)
            (densityStieltjes (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hg_add)
            0 T atTop (fun m k ↦ (grid (φ m) k : ℝ)) ∧
          HasPathwiseQuadVarAlong
            (fun r ↦ indepMultiIto hB (σ R a) r.toNNReal ω -
              indepMultiIto hB (σ R c) r.toNNReal ω)
            (densityStieltjes (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hg_sub)
            0 T atTop (fun m k ↦ (grid (φ m) k : ℝ)) := by
  have := hB.isProbabilityMeasure
  let Q_rat := {q : ℚ // (q : ℝ) ∈ Icc 0 (T : ℝ)}
  let idx_u : Unit ⊕ Q_rat → ℝ≥0
    | Sum.inl () => T
    | Sum.inr q => ⟨q.val, q.property.1⟩
  have hidx_le : ∀ x : Unit ⊕ Q_rat, idx_u x ≤ T
    | Sum.inl () => le_rfl
    | Sum.inr q => NNReal.coe_le_coe.mp q.property.2
  let σ_tag : ℕ × (κ × κ) × Fin 3 → ι → ℝ≥0 → Ω → ℝ
    | ⟨R, ⟨a, _⟩, 0⟩, i => σ R a i
    | ⟨R, ⟨a, c⟩, 1⟩, i => σ R a i + σ R c i
    | ⟨R, ⟨a, c⟩, 2⟩, i => σ R a i - σ R c i
  have hσ_tag : ∀ p : ℕ × (κ × κ) × Fin 3, ∀ i, BrownianIntegrable ℱ P (σ_tag p i)
    | ⟨R, ⟨a, _⟩, 0⟩, i => hσ R a i
    | ⟨R, ⟨a, c⟩, 1⟩, i => (hσ R a i).add (hσ R c i)
    | ⟨R, ⟨a, c⟩, 2⟩, i => (hσ R a i).sub (hσ R c i)
  have hsq_tag (p : ℕ × (κ × κ) × Fin 3) : ∀ᵐ ω ∂P, ∀ S : ℝ≥0,
      IntegrableOn (fun s ↦ ∑ i : ι, (σ_tag p i s ω) ^ 2) (Ioc 0 S) nnvolume := by
    filter_upwards [ae_all_iff.mpr fun i ↦
      (hσ_tag p i).locallyBrownianIntegrable.ae_integrableOn_sq] with ω hω S
    exact integrable_finsetSum Finset.univ fun i _ ↦ hω i S
  have hQ_ae (p : ℕ × (κ × κ) × Fin 3) (u : ℝ≥0) : multiItoQuadVar (σ_tag p) u =ᵐ[P]
      fun ω ↦ ∫ s in Ioc 0 u, (∑ i : ι, (σ_tag p i s ω) ^ 2) ∂nnvolume := by
    filter_upwards [ae_all_iff.mpr fun i ↦
      (hσ_tag p i).locallyBrownianIntegrable.ae_integrableOn_sq] with ω hω
    simp only [multiItoQuadVar_apply, itoQuadVar_apply]
    exact (integral_finsetSum Finset.univ fun i _ ↦ hω i u).symm
  let f : (ℕ × (κ × κ) × Fin 3) × (Unit ⊕ Q_rat) → ℕ → Ω → ℝ := fun ⟨p, x⟩ m ω ↦
    covariationSum (fun s ↦ indepMultiIto hB (σ_tag p) s ω)
      (fun s ↦ indepMultiIto hB (σ_tag p) s ω) (fun k ↦ min (grid m k) (idx_u x))
  let lim : (ℕ × (κ × κ) × Fin 3) × (Unit ⊕ Q_rat) → Ω → ℝ := fun ⟨p, x⟩ ω ↦
    ∫ s in Ioc 0 (idx_u x), (∑ i : ι, (σ_tag p i s ω) ^ 2) ∂nnvolume
  obtain ⟨φ, hφ, hae⟩ := exists_strictMono_ae_forall_countable (f := f) (g := lim) fun ⟨p, x⟩ ↦
    (hB.tendstoInMeasure_covariationSum_indepMultiIto hc (hσ_tag p)
      (fun m ↦ isGridPartition_min (hidx_le x) (hgrid m))
      (squeeze_zero (fun _ ↦ NNReal.coe_nonneg _)
        (fun m ↦ NNReal.coe_le_coe.mpr (partitionMesh_min_le (hgrid m).monotone (idx_u x)))
        hmesh)).congr_right (hQ_ae p (idx_u x))
  refine ⟨φ, hφ, ?_⟩
  filter_upwards [ae_all_iff.mpr fun p ↦ hB.ae_continuous_indepMultiIto hc (hσ_tag p),
    ae_all_iff.mpr hsq_tag, hae,
    ae_all_iff.mpr fun R : ℕ ↦ ae_all_iff.mpr fun a : κ ↦ ae_all_iff.mpr fun c : κ ↦
      (indepMultiIto_add_indist hB hc (hσ R a) (hσ R c)).and
        (indepMultiIto_sub_indist hB hc (hσ R a) (hσ R c))]
    with ω hcM hsq hlim hadd_sub R a c
  have hqv_tag (p : ℕ × (κ × κ) × Fin 3) :
      HasPathwiseQuadVarAlong (fun r ↦ indepMultiIto hB (σ_tag p) r.toNNReal ω)
        (densityStieltjes (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (hsq p))
        0 T atTop (fun m k ↦ (grid (φ m) k : ℝ)) := by
    refine hasPathwiseQuadVarAlong_of_clipped_covariationSum (hcM p)
      (continuous_densityStieltjes _ (hsq p)) (by simp) (fun m ↦ hgrid (φ m))
      (hmesh.comp hφ.tendsto_atTop) ?_ ?_
    · simpa only [f, lim, idx_u, densityStieltjes_apply, Real.toNNReal_coe] using
        hlim ⟨p, Sum.inl ()⟩
    · intro q hq
      have hq_nn : (⟨q, hq.1⟩ : ℝ≥0) = (q : ℝ).toNNReal := by ext; simp [hq.1]
      simpa only [f, lim, idx_u, hq_nn, densityStieltjes_apply] using hlim ⟨p, Sum.inr ⟨q, hq⟩⟩
  refine ⟨hsq ⟨R, ⟨a, c⟩, 0⟩, hsq ⟨R, ⟨a, c⟩, 1⟩, hsq ⟨R, ⟨a, c⟩, 2⟩, hqv_tag ⟨R, ⟨a, c⟩, 0⟩,
    hasPathwiseQuadVarAlong_congr_Icc (hqv_tag ⟨R, ⟨a, c⟩, 1⟩)
      (fun r _ ↦ (hadd_sub R a c).1 r.toNNReal),
    hasPathwiseQuadVarAlong_congr_Icc (hqv_tag ⟨R, ⟨a, c⟩, 2⟩)
      (fun r _ ↦ (hadd_sub R a c).2 r.toNNReal)⟩

private lemma hasPathwiseQuadVarAlong_and_cross_semimartingale
    {ι : Type*} [Fintype ι] {X Y MX MY bX bY : ℝ≥0 → ℝ} {σX σY : ι → ℝ≥0 → ℝ} {t : ℝ≥0}
    {N : ℕ → ℕ} {τ : ∀ k, Fin (N k + 1) → ℝ}
    (hbX : IntegrableOn bX (Iic t) nnvolume) (hbY : IntegrableOn bY (Iic t) nnvolume)
    (hX_eq : ∀ s ≤ t, X s = X 0 + MX s + ∫ u in Iic s, bX u ∂nnvolume)
    (hY_eq : ∀ s ≤ t, Y s = Y 0 + MY s + ∫ u in Iic s, bY u ∂nnvolume)
    (hgX : ∀ S : ℝ≥0, IntegrableOn (fun s ↦ ∑ i : ι, (σX i s) ^ 2) (Ioc 0 S) nnvolume)
    (hgP : ∀ S : ℝ≥0, IntegrableOn (fun s ↦ ∑ i : ι, (σX i s + σY i s) ^ 2) (Ioc 0 S) nnvolume)
    (hgM : ∀ S : ℝ≥0, IntegrableOn (fun s ↦ ∑ i : ι, (σX i s - σY i s) ^ 2) (Ioc 0 S) nnvolume)
    (hqvX : HasPathwiseQuadVarAlong (fun r ↦ MX r.toNNReal)
      (densityStieltjes (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hgX) 0 (t : ℝ) atTop τ)
    (hqvP : HasPathwiseQuadVarAlong (fun r ↦ MX r.toNNReal + MY r.toNNReal)
      (densityStieltjes (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hgP) 0 (t : ℝ) atTop τ)
    (hqvM : HasPathwiseQuadVarAlong (fun r ↦ MX r.toNNReal - MY r.toNNReal)
      (densityStieltjes (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hgM) 0 (t : ℝ) atTop τ) :
    HasPathwiseQuadVarAlong (fun r ↦ X r.toNNReal)
      (densityStieltjes (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hgX) 0 (t : ℝ) atTop τ ∧
    ∀ h : ℝ → ℝ, ContinuousOn h (Icc 0 (t : ℝ)) →
      Tendsto (fun k ↦ ∑ l : Fin (N k), h (τ k l.castSucc) *
        ((X (τ k l.succ).toNNReal - X (τ k l.castSucc).toNNReal) *
          (Y (τ k l.succ).toNNReal - Y (τ k l.castSucc).toNNReal)))
        atTop (𝓝 (∫ s in Ioc 0 t, h (s : ℝ) * (∑ i : ι, σX i s * σY i s) ∂nnvolume)) := by
  have hbX_ioc := (integrableOn_Iic_iff_Ioc t).mp hbX
  have hbY_ioc := (integrableOn_Iic_iff_Ioc t).mp hbY
  have hAX := continuousOn_and_bv_real_integral (X 0) hbX_ioc
  have hA_add := continuousOn_and_bv_real_integral (X 0 + Y 0) (hbX_ioc.add hbY_ioc)
  have hA_sub := continuousOn_and_bv_real_integral (X 0 - Y 0) (hbX_ioc.sub hbY_ioc)
  have hXr (r : ℝ) (hr : r ∈ Icc 0 (t : ℝ)) :
      X r.toNNReal = MX r.toNNReal + (X 0 + ∫ u in Ioc 0 (min r.toNNReal t), bX u ∂nnvolume) := by
    have hr_le := Real.toNNReal_le_iff_le_coe.mpr hr.2
    rw [hX_eq r.toNNReal hr_le, min_eq_left hr_le, integral_Iic_eq_Ioc]; ring
  have hYr (r : ℝ) (hr : r ∈ Icc 0 (t : ℝ)) :
      Y r.toNNReal = MY r.toNNReal + (Y 0 + ∫ u in Ioc 0 (min r.toNNReal t), bY u ∂nnvolume) := by
    have hr_le := Real.toNNReal_le_iff_le_coe.mpr hr.2
    rw [hY_eq r.toNNReal hr_le, min_eq_left hr_le, integral_Iic_eq_Ioc]; ring
  have hqv_add : HasPathwiseQuadVarAlong (fun r ↦ X r.toNNReal + Y r.toNNReal)
      (densityStieltjes (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hgP) 0 (t : ℝ) atTop τ :=
    hasPathwiseQuadVarAlong_congr_Icc
      (hqvP.add_of_boundedVariationOn t.coe_nonneg hA_add.1 hA_add.2) fun r hr ↦ by
        have hr_le := Real.toNNReal_le_iff_le_coe.mpr hr.2
        dsimp only [Pi.add_apply]
        rw [hXr r hr, hYr r hr, min_eq_left hr_le,
          integral_add (hbX_ioc.mono_set (Ioc_subset_Ioc_right hr_le))
            (hbY_ioc.mono_set (Ioc_subset_Ioc_right hr_le))]
        ring
  have hqv_sub : HasPathwiseQuadVarAlong (fun r ↦ X r.toNNReal - Y r.toNNReal)
      (densityStieltjes (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hgM) 0 (t : ℝ) atTop τ :=
    hasPathwiseQuadVarAlong_congr_Icc
      (hqvM.add_of_boundedVariationOn t.coe_nonneg hA_sub.1 hA_sub.2) fun r hr ↦ by
        have hr_le := Real.toNNReal_le_iff_le_coe.mpr hr.2
        dsimp only [Pi.add_apply, Pi.sub_apply]
        rw [hXr r hr, hYr r hr, min_eq_left hr_le,
          integral_sub (hbX_ioc.mono_set (Ioc_subset_Ioc_right hr_le))
            (hbY_ioc.mono_set (Ioc_subset_Ioc_right hr_le))]
        ring
  refine ⟨hasPathwiseQuadVarAlong_congr_Icc
      (hqvX.add_of_boundedVariationOn t.coe_nonneg hAX.1 hAX.2) fun r hr ↦ (hXr r hr).symm,
    fun h hh ↦ ?_⟩
  have hlimP := (hasPathwiseQuadVarAlong_iff.mp hqv_add).2.2.2.2 h hh
  have hlimM := (hasPathwiseQuadVarAlong_iff.mp hqv_sub).2.2.2.2 h hh
  rw [setIntegral_densityStieltjes_eq _ hgP t hh] at hlimP
  rw [setIntegral_densityStieltjes_eq _ hgM t hh] at hlimM
  have hdiff := (hlimP.sub hlimM).div_const 4
  have hmul_int {f : ℝ≥0 → ℝ} (hf : IntegrableOn f (Ioc 0 t) nnvolume) :
      IntegrableOn (fun s : ℝ≥0 ↦ h (s : ℝ) * f s) (Ioc 0 t) nnvolume := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hh
    have hh_nn : ContinuousOn (fun s : ℝ≥0 ↦ h (s : ℝ)) (Icc 0 t) :=
      hh.comp NNReal.continuous_coe.continuousOn fun s hs ↦
        ⟨NNReal.coe_nonneg s, NNReal.coe_le_coe.mpr hs.2⟩
    refine (hf.norm.const_mul C).mono'
      (((hh_nn.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc).mul
        hf.aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
        have hCs : |h (s : ℝ)| ≤ C := by
          simpa [Real.norm_eq_abs] using
            hC (s : ℝ) ⟨NNReal.coe_nonneg s, NNReal.coe_le_coe.mpr hs.2⟩
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right hCs (abs_nonneg _))
  have hint_eq :
      ((∫ s in Ioc 0 t, h (s : ℝ) * (∑ i : ι, (σX i s + σY i s) ^ 2) ∂nnvolume) -
        (∫ s in Ioc 0 t, h (s : ℝ) * (∑ i : ι, (σX i s - σY i s) ^ 2) ∂nnvolume)) / 4 =
      ∫ s in Ioc 0 t, h (s : ℝ) * (∑ i : ι, σX i s * σY i s) ∂nnvolume := by
    rw [← integral_sub (hmul_int (hgP t)) (hmul_int (hgM t)), ← integral_div]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hint_eq] at hdiff
  refine hdiff.congr fun k ↦ ?_
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

namespace ProbabilityTheory.IsFilteredIndepPreBrownian

section

variable {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ}

/-- Indistinguishability additivity of `multiLocalItoIntegral` for two locally Brownian-integrable
integrand families `H, G : ι → ℝ≥0 → Ω → ℝ`. -/
theorem multiLocalItoIntegral_add_ae_eq (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {H G : ι → ℝ≥0 → Ω → ℝ}
    (hH : ∀ i, LocallyBrownianIntegrable ℱ P (H i))
    (hG : ∀ i, LocallyBrownianIntegrable ℱ P (G i)) :
    multiLocalItoIntegral hB (fun i ↦ H i + G i) ≡ᵐ[P]
      multiLocalItoIntegral hB H + multiLocalItoIntegral hB G := by
  filter_upwards [ae_all_iff.mpr fun i ↦
    (hB.coord_isFilteredPreBrownianReal i).localItoIntegral_add_indist (hc i) (hH i) (hG i)]
    with ω hω t
  simp only [multiLocalItoIntegral_apply, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ hω i t

/-- Indistinguishability subtractivity of `multiLocalItoIntegral` for two locally
Brownian-integrable integrand families `H, G : ι → ℝ≥0 → Ω → ℝ`. -/
theorem multiLocalItoIntegral_sub_ae_eq (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {H G : ι → ℝ≥0 → Ω → ℝ}
    (hH : ∀ i, LocallyBrownianIntegrable ℱ P (H i))
    (hG : ∀ i, LocallyBrownianIntegrable ℱ P (G i)) :
    multiLocalItoIntegral hB (fun i ↦ H i - G i) ≡ᵐ[P]
      multiLocalItoIntegral hB H - multiLocalItoIntegral hB G := by
  filter_upwards [ae_all_iff.mpr fun i ↦
    (hB.coord_isFilteredPreBrownianReal i).localItoIntegral_sub_indist (hc i) (hH i) (hG i)]
    with ω hω t
  simp only [multiLocalItoIntegral_apply, Pi.sub_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ hω i t

/-- Indistinguishability congruence of `multiLocalItoIntegral` when `H i` and strongly predictable
`G i` agree `nnvolume`-a.e. on `(0, T]` for `P`-almost every `ω` at every horizon `T`. -/
theorem multiLocalItoIntegral_congr_ae_eq (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {H G : ι → ℝ≥0 → Ω → ℝ}
    (hH : ∀ i, LocallyBrownianIntegrable ℱ P (H i))
    (hG_pred : ∀ i, IsStronglyPredictable ℱ (G i))
    (heq : ∀ i (T : ℝ≥0), ∀ᵐ ω ∂P, ∀ᵐ s ∂nnvolume.restrict (Ioc 0 T), H i s ω = G i s ω) :
    multiLocalItoIntegral hB H ≡ᵐ[P] multiLocalItoIntegral hB G := by
  filter_upwards [ae_all_iff.mpr fun i ↦
    (hB.coord_isFilteredPreBrownianReal i).localItoIntegral_congr_indist
      (hc i) (hH i) (hG_pred i) (heq i)] with ω hω t
  simp only [multiLocalItoIntegral_apply]
  exact Finset.sum_congr rfl fun i _ ↦ hω i t

/-- Pathwise locality of `multiLocalItoIntegral`: on the event where every `H i · ω` vanishes on
`Ioc 0 t`, `multiLocalItoIntegral hB H t ω = 0` `P`-almost surely. -/
theorem multiLocalItoIntegral_eq_zero_on_event_ae (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {H : ι → ℝ≥0 → Ω → ℝ} (hH : ∀ i, LocallyBrownianIntegrable ℱ P (H i)) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, (∀ i, ∀ s ∈ Ioc 0 t, H i s ω = 0) → multiLocalItoIntegral hB H t ω = 0 := by
  filter_upwards [ae_all_iff.mpr fun i ↦
    (hB.coord_isFilteredPreBrownianReal i).localItoIntegral_eq_zero_on_event_ae
      (hc i) (hH i) t] with ω hω h0
  rw [multiLocalItoIntegral_apply]
  exact Finset.sum_eq_zero fun i _ ↦ hω i (h0 i)

/-- **Convergence in `P`-probability of covariation sums for `multiLocalItoIntegral`**:
for any two locally Brownian-integrable families `σ₁, σ₂ : ι → ℝ≥0 → Ω → ℝ` and any vanishing-mesh
sequence of `IsGridPartition u` grids `π n`, the discrete covariation sums of
`multiLocalItoIntegral hB σ₁` and `multiLocalItoIntegral hB σ₂` converge in `P`-measure to
`∫ s in Iic u, (∑ i : ι, σ₁ i s ω * σ₂ i s ω) ∂nnvolume`. -/
theorem tendstoInMeasure_covariationSum_multiLocalItoIntegral
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {σ₁ σ₂ : ι → ℝ≥0 → Ω → ℝ}
    (hσ₁ : ∀ i, LocallyBrownianIntegrable ℱ P (σ₁ i))
    (hσ₂ : ∀ i, LocallyBrownianIntegrable ℱ P (σ₂ i))
    {u : ℝ≥0} {N : ℕ → ℕ} {π : ∀ n, Fin (N n + 1) → ℝ≥0}
    (hπ : ∀ n, IsGridPartition u (π n))
    (hmesh : Tendsto (fun n ↦ (partitionMesh (π n) : ℝ)) atTop (𝓝 0)) :
    TendstoInMeasure P
      (fun n ω ↦ covariationSum (fun s ↦ multiLocalItoIntegral hB σ₁ s ω)
        (fun s ↦ multiLocalItoIntegral hB σ₂ s ω) (π n))
      atTop (fun ω ↦ ∫ s in Iic u, (∑ i : ι, σ₁ i s ω * σ₂ i s ω) ∂nnvolume) := by
  classical
  have := hB.isProbabilityMeasure
  let H : Bool × ι → ℝ≥0 → Ω → ℝ := fun ⟨b, i⟩ ↦ if b then σ₁ i else σ₂ i
  obtain ⟨ν, hν_st, hν_mono, hν_ev, hH_bi⟩ := exists_joint_localizing_finite (H := H) fun ⟨b, i⟩ ↦
    by cases b <;> [exact hσ₂ i; exact hσ₁ i]
  let σ₁_R (R : ℕ) (i : ι) (s : ℝ≥0) (ω : Ω) : ℝ :=
    if (s : WithTop ℝ≥0) ≤ ν R ω then σ₁ i s ω else 0
  let σ₂_R (R : ℕ) (i : ι) (s : ℝ≥0) (ω : Ω) : ℝ :=
    if (s : WithTop ℝ≥0) ≤ ν R ω then σ₂ i s ω else 0
  have hσ₁_bi (R : ℕ) (i : ι) : BrownianIntegrable ℱ P (σ₁_R R i) := hH_bi R ⟨true, i⟩
  have hσ₂_bi (R : ℕ) (i : ι) : BrownianIntegrable ℱ P (σ₂_R R i) := hH_bi R ⟨false, i⟩
  let L (ω : Ω) : ℝ := ∫ s in Iic u, (∑ i : ι, σ₁ i s ω * σ₂ i s ω) ∂nnvolume
  let LR (R : ℕ) (ω : Ω) : ℝ := ∫ s in Iic u, (∑ i : ι, σ₁_R R i s ω * σ₂_R R i s ω) ∂nnvolume
  let GR (R n : ℕ) (ω : Ω) : ℝ :=
    covariationSum (fun s ↦ indepMultiIto hB (σ₁_R R) s ω)
      (fun s ↦ indepMultiIto hB (σ₂_R R) s ω) (π n) + (L ω - LR R ω)
  have hGR (R : ℕ) : TendstoInMeasure P (GR R) atTop L := by
    have hprob := tendstoInMeasure_covariationSum_indepMultiIto_pair hB hc
      (hσ₁_bi R) (hσ₂_bi R) hπ hmesh
    rw [tendstoInMeasure_iff_norm] at hprob ⊢; intro ε hε
    refine (hprob ε hε).congr fun n ↦ congrArg P <| Set.ext fun ω ↦ ?_
    dsimp only [Set.mem_ofPred_eq, GR, LR]
    rw [show covariationSum (fun s ↦ indepMultiIto hB (σ₁_R R) s ω)
        (fun s ↦ indepMultiIto hB (σ₂_R R) s ω) (π n) +
        (L ω - ∫ s in Iic u, (∑ i : ι, σ₁_R R i s ω * σ₂_R R i s ω) ∂nnvolume) - L ω =
      covariationSum (fun s ↦ indepMultiIto hB (σ₁_R R) s ω)
        (fun s ↦ indepMultiIto hB (σ₂_R R) s ω) (π n) -
        ∫ s in Iic u, (∑ i : ι, σ₁_R R i s ω * σ₂_R R i s ω) ∂nnvolume by ring]
  refine tendstoInMeasure_of_increasing_events hGR
    (fun R ↦ ℱ.le u _ ((hν_st R).measurableSet_gt u)) (hν_ev u)
    (fun _ _ hle ω (hω : (u : WithTop ℝ≥0) < _) ↦ lt_of_lt_of_le hω (hν_mono hle ω)) fun R n ↦ ?_
  filter_upwards [ae_all_iff.mpr fun i ↦
      (hB.coord_isFilteredPreBrownianReal i).stoppedProcess_localItoIntegral_eq_itoIntegral_indist
        (hc i) (hσ₁ i) (hν_st R) (hσ₁_bi R i),
    ae_all_iff.mpr fun i ↦
      (hB.coord_isFilteredPreBrownianReal i).stoppedProcess_localItoIntegral_eq_itoIntegral_indist
        (hc i) (hσ₂ i) (hν_st R) (hσ₂_bi R i)]
    with ω hstop₁ hstop₂ (hu_lt : (u : WithTop ℝ≥0) < ν R ω)
  have hM₁_on (s : ℝ≥0) (hs : s ≤ u) :
      multiLocalItoIntegral hB σ₁ s ω = indepMultiIto hB (σ₁_R R) s ω := by
    simp only [multiLocalItoIntegral_apply, indepMultiIto_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by
      have h := hstop₁ i s
      rwa [stoppedProcess_eq_of_le ((WithTop.coe_le_coe.mpr hs).trans hu_lt.le)] at h
  have hM₂_on (s : ℝ≥0) (hs : s ≤ u) :
      multiLocalItoIntegral hB σ₂ s ω = indepMultiIto hB (σ₂_R R) s ω := by
    simp only [multiLocalItoIntegral_apply, indepMultiIto_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by
      have h := hstop₂ i s
      rwa [stoppedProcess_eq_of_le ((WithTop.coe_le_coe.mpr hs).trans hu_lt.le)] at h
  have hL_eq : LR R ω = L ω := by
    dsimp only [LR, L]
    rw [integral_Iic_eq_Ioc, integral_Iic_eq_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hs_le : (s : WithTop ℝ≥0) ≤ ν R ω := (WithTop.coe_le_coe.mpr hs.2).trans hu_lt.le
    dsimp only [σ₁_R, σ₂_R]; rw [ite_eq_left hs_le, ite_eq_left hs_le]
  dsimp only [GR]; rw [hL_eq, sub_self, add_zero]; simp only [covariationSum_def]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [hM₁_on _ ((hπ n).mem_Icc k.succ).2, hM₁_on _ ((hπ n).mem_Icc k.castSucc).2,
      hM₂_on _ ((hπ n).mem_Icc k.succ).2, hM₂_on _ ((hπ n).mem_Icc k.castSucc).2]

/-- **Simultaneous subsequence pathwise quadratic and cross-variation for finite semimartingale
families**: given any finite family `(X a)_{a : κ}` of continuous Brownian semimartingales on
`[0, T]` and any vanishing-mesh sequence of `IsGridPartition T` grids `grid m`, there exists a
strictly increasing subsequence `φ : ℕ → ℕ` along which, `P`-almost surely, every coordinate `X a`
admits pathwise quadratic variation on `[0, T]` with total variation
`∫ s in Iic T, (∑ i : ι, (σ a i s ω) ^ 2) ∂nnvolume` and every pair `(X a, X c)` satisfies weighted
cross-variation convergence against all continuous weights `h : ℝ → ℝ` on `[0, T]`. -/
theorem exists_strictMono_ae_quadVar_and_cross_semimartingale
    {κ : Type*} [Finite κ]
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {T : ℝ≥0} {X b : κ → ℝ≥0 → Ω → ℝ} {σ : κ → ι → ℝ≥0 → Ω → ℝ}
    (hσ : ∀ a i, LocallyBrownianIntegrable ℱ P (σ a i))
    (hb : ∀ a, ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b a s ω) (Iic T) nnvolume)
    (hX : ∀ a, ∀ᵐ ω ∂P, ∀ t ≤ T,
      X a t ω = X a 0 ω + multiLocalItoIntegral hB (σ a) t ω + ∫ s in Iic t, b a s ω ∂nnvolume)
    {N : ℕ → ℕ} {grid : ∀ m : ℕ, Fin (N m + 1) → ℝ≥0}
    (hgrid : ∀ m, IsGridPartition T (grid m))
    (hmesh : Tendsto (fun m ↦ (partitionMesh (grid m) : ℝ)) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ω ∂P,
      (∀ a : κ, ∃ Va : StieltjesFunction ℝ,
        HasPathwiseQuadVarAlong (fun r ↦ X a r.toNNReal ω) Va 0 (T : ℝ) atTop
          (fun m l ↦ (grid (φ m) l : ℝ)) ∧
        Va (T : ℝ) - Va 0 = ∫ s in Iic T, (∑ i : ι, (σ a i s ω) ^ 2) ∂nnvolume) ∧
      ∀ a c : κ, ∀ h : ℝ → ℝ, ContinuousOn h (Icc 0 (T : ℝ)) →
        Tendsto (fun m ↦ ∑ l : Fin (N (φ m)), h (grid (φ m) l.castSucc : ℝ) *
          ((X a (grid (φ m) l.succ) ω - X a (grid (φ m) l.castSucc) ω) *
            (X c (grid (φ m) l.succ) ω - X c (grid (φ m) l.castSucc) ω)))
          atTop (𝓝 (∫ s in Iic T, h (s : ℝ) * (∑ i : ι, σ a i s ω * σ c i s ω) ∂nnvolume)) := by
  classical
  have := hB.isProbabilityMeasure
  have : Countable κ := Finite.to_countable
  obtain ⟨ν, hν_st, -, hν_ev, hH_bi⟩ := exists_joint_localizing_finite
    (H := fun p : κ × ι ↦ σ p.1 p.2) fun p ↦ hσ p.1 p.2
  let σ_R (R : ℕ) (a : κ) (i : ι) (s : ℝ≥0) (ω : Ω) : ℝ :=
    if (s : WithTop ℝ≥0) ≤ ν R ω then σ a i s ω else 0
  have hσR_bi (R : ℕ) (a : κ) (i : ι) : BrownianIntegrable ℱ P (σ_R R a i) := hH_bi R ⟨a, i⟩
  obtain ⟨φ, hφ, hqv_seq⟩ := exists_strictMono_ae_quadVar_pi_seq hB hc hσR_bi hgrid hmesh
  refine ⟨φ, hφ, ?_⟩
  filter_upwards [hν_ev T, ae_all_iff.mpr hb, ae_all_iff.mpr hX, hqv_seq,
    ae_all_iff.mpr fun R : ℕ ↦ ae_all_iff.mpr fun a : κ ↦ ae_all_iff.mpr fun i : ι ↦
      (hB.coord_isFilteredPreBrownianReal i).stoppedProcess_localItoIntegral_eq_itoIntegral_indist
        (hc i) (hσ a i) (hν_st R) (hσR_bi R a i)]
    with ω ⟨R, hTR⟩ hbω hXω hqvω hstop
  have hX_stop (a : κ) (s : ℝ≥0) (hs : s ≤ T) :
      X a s ω = X a 0 ω + indepMultiIto hB (σ_R R a) s ω + ∫ u in Iic s, b a u ω ∂nnvolume := by
    have hM : multiLocalItoIntegral hB (σ a) s ω = indepMultiIto hB (σ_R R a) s ω := by
      simp only [multiLocalItoIntegral_apply, indepMultiIto_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by
        have h := hstop R a i s
        rwa [stoppedProcess_eq_of_le ((WithTop.coe_le_coe.mpr hs).trans hTR.le)] at h
    rw [hXω a s hs, hM]
  have hσR_on (a : κ) (i : ι) (s : ℝ≥0) (hs : s ∈ Ioc 0 T) : σ_R R a i s ω = σ a i s ω :=
    ite_eq_left ((WithTop.coe_le_coe.mpr hs.2).trans hTR.le)
  refine ⟨fun a ↦ ?_, fun a c h hh ↦ ?_⟩
  · obtain ⟨hgX, hgP, hgM, hqvX, hqvP, hqvM⟩ := hqvω R a a
    obtain ⟨hqvXa, -⟩ := hasPathwiseQuadVarAlong_and_cross_semimartingale (hbω a) (hbω a)
      (hX_stop a) (hX_stop a) hgX hgP hgM hqvX hqvP hqvM
    refine ⟨densityStieltjes (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hgX, hqvXa, ?_⟩
    rw [densityStieltjes_apply, densityStieltjes_apply, Real.toNNReal_coe, Real.toNNReal_zero,
      Set.Ioc_self, setIntegral_empty, sub_zero, integral_Iic_eq_Ioc]
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦
      Finset.sum_congr rfl fun i _ ↦ by rw [hσR_on a i s hs]
  · obtain ⟨hgX, hgP, hgM, hqvX, hqvP, hqvM⟩ := hqvω R a c
    have hcross := (hasPathwiseQuadVarAlong_and_cross_semimartingale (hbω a) (hbω c)
      (hX_stop a) (hX_stop c) hgX hgP hgM hqvX hqvP hqvM).2 h hh
    have hint_eq : ∫ s in Ioc 0 T, h (s : ℝ) * (∑ i : ι, σ_R R a i s ω * σ_R R c i s ω) ∂nnvolume =
        ∫ s in Iic T, h (s : ℝ) * (∑ i : ι, σ a i s ω * σ c i s ω) ∂nnvolume := by
      rw [integral_Iic_eq_Ioc]
      exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [hσR_on a i s hs, hσR_on c i s hs]
    rw [hint_eq] at hcross
    refine hcross.congr fun m ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [Real.toNNReal_coe]

end

end ProbabilityTheory.IsFilteredIndepPreBrownian

end JointCovariationAndCrossVariation

/-! ### Section 2: Chain-rule local Brownian integrability on `κ → ℝ` and finite-dimensional `E` -/

section ChainRuleLocalIntegrability

private lemma clm_pi_apply_eq_sum {κ : Type*} [Fintype κ] [DecidableEq κ]
    (L : (κ → ℝ) →L[ℝ] ℝ) (v : κ → ℝ) :
    L v = ∑ a : κ, L (Pi.single a 1) * v a := by
  have hv : v = ∑ a : κ, v a • Pi.single a (1 : ℝ) := by
    ext b; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [L.map_smul, smul_eq_mul, mul_comm]

private lemma measurable_indicator_of_isOpen_continuousOn {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {V : Set E} (hV : IsOpen V)
    {g : E → ℝ} (hg : ContinuousOn g V) : Measurable (V.indicator g) := by
  classical
  refine measurable_of_isOpen fun U hU ↦ ?_
  have hpre : V.indicator g ⁻¹' U = (V ∩ g ⁻¹' U) ∪ (if (0 : ℝ) ∈ U then Vᶜ else ∅) := by
    ext x; by_cases hx : x ∈ V <;> by_cases h0 : (0 : ℝ) ∈ U <;> simp [hx, h0]
  rw [hpre]
  refine (hg.isOpen_inter_preimage hV hU).measurableSet.union ?_
  split_ifs
  · exact hV.isClosed_compl.measurableSet
  · exact MeasurableSet.empty

private lemma measurableSet_predictable_Iic_prod {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (T : ℝ≥0) :
    MeasurableSet[ℱ.predictable] ((Iic T : Set ℝ≥0) ×ˢ (Set.univ : Set Ω)) := by
  have heq : (Iic T : Set ℝ≥0) ×ˢ (Set.univ : Set Ω) =
      ({0} ×ˢ (Set.univ : Set Ω)) ∪ (Ioc 0 T ×ˢ (Set.univ : Set Ω)) := by
    ext ⟨s, ω⟩
    simp only [Set.mem_prod, Set.mem_Iic, Set.mem_univ, and_true, Set.mem_union,
      Set.mem_singleton_iff, Set.mem_Ioc]
    exact ⟨fun h ↦ (eq_or_lt_of_le (zero_le : 0 ≤ s)).imp Eq.symm fun h0 ↦ ⟨h0, h⟩,
      fun h ↦ h.elim (fun h0 ↦ h0 ▸ zero_le) fun h1 ↦ h1.2⟩
  rw [heq]
  exact (measurableSet_predictable_singleton_bot_prod MeasurableSet.univ).union
    (measurableSet_predictable_Ioc_prod 0 T MeasurableSet.univ)

private lemma locallyBrownianIntegrable_finset_sum {α Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} (s : Finset α) {G : α → ℝ≥0 → Ω → ℝ}
    (hG : ∀ a ∈ s, LocallyBrownianIntegrable ℱ P (G a)) :
    LocallyBrownianIntegrable ℱ P (fun t ω ↦ ∑ a ∈ s, G a t ω) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using
      (locallyBrownianIntegrable_const_iff (P := P) (ξ := fun _ ↦ 0)).mpr stronglyMeasurable_const
  | insert a s ha ih =>
    rw [show (fun t ω ↦ ∑ b ∈ insert a s, G b t ω) =
        G a + fun t ω ↦ ∑ b ∈ s, G b t ω by ext t ω; simp [Finset.sum_insert ha]]
    exact (hG a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hG b (Finset.mem_insert_of_mem hb))

private lemma locallyBrownianIntegrable_continuous_mul_gen
    {E Ω : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {X Y : ℝ≥0 → Ω → E} {σ : ℝ≥0 → Ω → ℝ} {g : E → ℝ}
    (hg : Continuous g) (hY_meas : Measurable[ℱ.predictable] (Function.uncurry Y))
    (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) (hYX : ∀ᵐ ω ∂P, ∀ s, Y s ω = X s ω)
    (hσ : LocallyBrownianIntegrable ℱ P σ) :
    LocallyBrownianIntegrable ℱ P (fun s ω ↦ g (Y s ω) * σ s ω) := by
  have hg_pred : IsStronglyPredictable ℱ (fun s ω ↦ g (Y s ω)) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact hg.stronglyMeasurable.comp_measurable hY_meas
  exact hσ.mul_continuous_predictable hg_pred <| by
    filter_upwards [hX_cont, hYX] with ω hcX heq
    exact (hg.comp hcX).congr fun s ↦ by dsimp only [Function.comp_apply]; rw [heq s]

private lemma locallyBrownianIntegrable_continuousOn_mul_gen
    {E Ω : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {X Y : ℝ≥0 → Ω → E} {σ : ℝ≥0 → Ω → ℝ} {V : Set E} (hV : IsOpen V)
    {g : E → ℝ} (hg : ContinuousOn g V) {T : ℝ≥0}
    (hY_meas : Measurable[ℱ.predictable] (Function.uncurry Y))
    (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) (hYX : ∀ᵐ ω ∂P, ∀ s, Y s ω = X s ω)
    (hX_mem : ∀ᵐ ω ∂P, ∀ t ≤ T, X t ω ∈ V) (hσ : LocallyBrownianIntegrable ℱ P σ) :
    LocallyBrownianIntegrable ℱ P
      (fun s ω ↦ (Iic T).indicator (fun _ ↦ V.indicator g (Y s ω) * σ s ω) s) := by
  classical
  let H (s : ℝ≥0) (ω : Ω) : ℝ := (Iic T).indicator (fun _ ↦ V.indicator g (Y s ω)) s
  have hH_pred : IsStronglyPredictable ℱ H := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    have hsm : StronglyMeasurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦ V.indicator g (Y p.1 p.2)) :=
      ((measurable_indicator_of_isOpen_continuousOn hV hg).comp hY_meas).stronglyMeasurable
    have hH_eq : Function.uncurry H = (Iic T ×ˢ (Set.univ : Set Ω)).indicator
        (fun p : ℝ≥0 × Ω ↦ V.indicator g (Y p.1 p.2)) := by
      ext ⟨s, ω⟩; by_cases hs : s ≤ T <;> simp [Function.uncurry, H, hs]
    change StronglyMeasurable[ℱ.predictable] (Function.uncurry H)
    rw [hH_eq]; exact hsm.indicator (measurableSet_predictable_Iic_prod ℱ T)
  have hprod : (fun s ω ↦ (Iic T).indicator (fun _ ↦ V.indicator g (Y s ω) * σ s ω) s) =
      fun s ω ↦ H s ω * σ s ω := by
    ext s ω; by_cases hs : s ≤ T <;> simp [H, hs]
  rw [hprod]; refine ⟨hH_pred.mul hσ.isStronglyPredictable, ?_⟩
  filter_upwards [hX_cont, hYX, hX_mem, hσ.ae_memLp] with ω hcX heq hmemω hσlp S
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
    (hg.comp hcX.continuousOn fun s hs ↦ hmemω s hs.2)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, zero_le⟩)
  rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← nnvolume_def]
  have hmem' : MemLp (fun s ↦ σ s ω) 2 (nnvolume.restrict (Ioc 0 S)) := by
    simpa only [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← nnvolume_def] using
      hσlp S
  refine (hmem'.const_mul C).mono
    (((hH_pred.mul hσ.isStronglyPredictable).mono ℱ.predictable_le_prod).measurable.comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioc).mono fun s _ ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hC0]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  dsimp only [H]; by_cases hs : s ≤ T
  · rw [indicator_of_mem (show s ∈ Iic T from hs), heq s, indicator_of_mem (hmemω s hs)]
    simpa [Real.norm_eq_abs] using hC s ⟨zero_le, hs⟩
  · rw [indicator_of_notMem (show s ∉ Iic T from hs), abs_zero]; exact hC0

private lemma continuousOn_fderiv_apply_of_contDiffOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {V : Set E} (hV : IsOpen V) {F : E → ℝ} {n : ℕ}
    (hF : ContDiffOn ℝ (n + 1) F V) (v : E) :
    ContinuousOn (fun x : E ↦ fderiv ℝ F x v) V := by
  have hcd : ContDiffOn ℝ n (fun x : E ↦ fderivWithin ℝ F V x v) V :=
    (hF.fderivWithin hV.uniqueDiffOn (m := n) (by norm_cast)).clm_apply (contDiffOn_const (c := v))
  exact hcd.continuousOn.congr fun x hx ↦ by dsimp only; rw [fderivWithin_of_isOpen hV hx]

private lemma locallyBrownianIntegrable_fderiv_pi_comp_aux
    {κ Ω : Type*} [Fintype κ] {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {F : (κ → ℝ) → ℝ} (hF : ContDiff ℝ 2 F) {X Y : ℝ≥0 → Ω → κ → ℝ} {σ : κ → ℝ≥0 → Ω → ℝ}
    (hY_meas : Measurable[ℱ.predictable] (Function.uncurry Y))
    (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) (hYX : ∀ᵐ ω ∂P, ∀ s, Y s ω = X s ω)
    (hσ : ∀ a, LocallyBrownianIntegrable ℱ P (σ a)) :
    LocallyBrownianIntegrable ℱ P (fun s ω ↦ fderiv ℝ F (Y s ω) (fun a ↦ σ a s ω)) := by
  classical
  have heq : (fun s ω ↦ fderiv ℝ F (Y s ω) (fun a ↦ σ a s ω)) =
      fun s ω ↦ ∑ a : κ, fderiv ℝ F (Y s ω) (Pi.single a 1) * σ a s ω := by
    ext s ω; exact clm_pi_apply_eq_sum _ _
  rw [heq]; refine locallyBrownianIntegrable_finset_sum Finset.univ fun a _ ↦ ?_
  exact locallyBrownianIntegrable_continuous_mul_gen
    (((hF.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).continuous)
    hY_meas hX_cont hYX (hσ a)

private lemma locallyBrownianIntegrable_fderiv_pi_comp_on_aux
    {κ Ω : Type*} [Fintype κ] {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {V : Set (κ → ℝ)} (hV : IsOpen V) {F : (κ → ℝ) → ℝ} (hF : ContDiffOn ℝ 2 F V) {T : ℝ≥0}
    {X Y : ℝ≥0 → Ω → κ → ℝ} {σ : κ → ℝ≥0 → Ω → ℝ}
    (hY_meas : Measurable[ℱ.predictable] (Function.uncurry Y))
    (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) (hYX : ∀ᵐ ω ∂P, ∀ s, Y s ω = X s ω)
    (hX_mem : ∀ᵐ ω ∂P, ∀ t ≤ T, X t ω ∈ V) (hσ : ∀ a, LocallyBrownianIntegrable ℱ P (σ a)) :
    LocallyBrownianIntegrable ℱ P (fun s ω ↦ (Iic T).indicator
      (fun _ ↦ V.indicator (fderiv ℝ F) (Y s ω) (fun a ↦ σ a s ω)) s) := by
  classical
  have heq : (fun s ω ↦ (Iic T).indicator (fun _ ↦
      V.indicator (fderiv ℝ F) (Y s ω) (fun a ↦ σ a s ω)) s) =
      fun s ω ↦ ∑ a : κ, (Iic T).indicator
        (fun _ ↦ V.indicator (fun x ↦ fderiv ℝ F x (Pi.single a 1)) (Y s ω) * σ a s ω) s := by
    ext s ω; by_cases hs : s ≤ T
    · rw [indicator_of_mem (Set.mem_Iic.mpr hs), Finset.sum_congr rfl fun a _ ↦
        indicator_of_mem (Set.mem_Iic.mpr hs) _]
      by_cases hx : Y s ω ∈ V
      · rw [indicator_of_mem hx, clm_pi_apply_eq_sum]
        exact Finset.sum_congr rfl fun a _ ↦ by rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx, zero_apply, Finset.sum_eq_zero]
        intro a _; rw [indicator_of_notMem hx, zero_mul]
    · rw [indicator_of_notMem (show s ∉ Iic T from hs), Finset.sum_eq_zero]
      intro a _; exact indicator_of_notMem (show s ∉ Iic T from hs) _
  rw [heq]; refine locallyBrownianIntegrable_finset_sum Finset.univ fun a _ ↦ ?_
  exact locallyBrownianIntegrable_continuousOn_mul_gen hV
    (continuousOn_fderiv_apply_of_contDiffOn (n := 1) hV hF (Pi.single a 1))
    hY_meas hX_cont hYX hX_mem (hσ a)

private lemma locallyBrownianIntegrable_fderiv_finiteDim_comp_aux
    {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {F : E → ℝ} (hF : ContDiff ℝ 2 F) {X Y σ : ℝ≥0 → Ω → E}
    (hY_meas : Measurable[ℱ.predictable] (Function.uncurry Y))
    (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) (hYX : ∀ᵐ ω ∂P, ∀ s, Y s ω = X s ω)
    (hσ : ∀ ℓ : E →L[ℝ] ℝ, LocallyBrownianIntegrable ℱ P (fun s ω ↦ ℓ (σ s ω))) :
    LocallyBrownianIntegrable ℱ P (fun s ω ↦ fderiv ℝ F (Y s ω) (σ s ω)) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let e : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) :=
    (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
  let ℓ (k : Fin (Module.finrank ℝ E)) : E →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj k).comp e.toContinuousLinearMap
  have heq : (fun s ω ↦ fderiv ℝ F (Y s ω) (σ s ω)) =
      fun s ω ↦ ∑ k : Fin (Module.finrank ℝ E),
        fderiv ℝ F (Y s ω) (e.symm (Pi.single k 1)) * ℓ k (σ s ω) := by
    ext s ω
    conv_lhs => rw [← e.symm_apply_apply (σ s ω)]
    exact clm_pi_apply_eq_sum
      ((fderiv ℝ F (Y s ω)).comp e.symm.toContinuousLinearMap) (e (σ s ω))
  rw [heq]; refine locallyBrownianIntegrable_finset_sum Finset.univ fun k _ ↦ ?_
  exact locallyBrownianIntegrable_continuous_mul_gen
    (((hF.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).continuous)
    hY_meas hX_cont hYX (hσ (ℓ k))

private lemma locallyBrownianIntegrable_fderiv_finiteDim_comp_on_aux
    {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {V : Set E} (hV : IsOpen V) {F : E → ℝ} (hF : ContDiffOn ℝ 2 F V)
    {T : ℝ≥0} {X Y σ : ℝ≥0 → Ω → E}
    (hY_meas : Measurable[ℱ.predictable] (Function.uncurry Y))
    (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) (hYX : ∀ᵐ ω ∂P, ∀ s, Y s ω = X s ω)
    (hX_mem : ∀ᵐ ω ∂P, ∀ t ≤ T, X t ω ∈ V)
    (hσ : ∀ ℓ : E →L[ℝ] ℝ, LocallyBrownianIntegrable ℱ P (fun s ω ↦ ℓ (σ s ω))) :
    LocallyBrownianIntegrable ℱ P
      (fun s ω ↦ (Iic T).indicator (fun _ ↦ V.indicator (fderiv ℝ F) (Y s ω) (σ s ω)) s) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let e : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) :=
    (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
  let ℓ (k : Fin (Module.finrank ℝ E)) : E →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj k).comp e.toContinuousLinearMap
  have heq : (fun s ω ↦ (Iic T).indicator (fun _ ↦ V.indicator (fderiv ℝ F) (Y s ω) (σ s ω)) s) =
      fun s ω ↦ ∑ k : Fin (Module.finrank ℝ E), (Iic T).indicator
        (fun _ ↦ V.indicator (fun x ↦ fderiv ℝ F x (e.symm (Pi.single k 1)))
          (Y s ω) * ℓ k (σ s ω)) s := by
    ext s ω; by_cases hs : s ≤ T
    · rw [indicator_of_mem (Set.mem_Iic.mpr hs), Finset.sum_congr rfl fun k _ ↦
        indicator_of_mem (Set.mem_Iic.mpr hs) _]
      by_cases hx : Y s ω ∈ V
      · rw [indicator_of_mem hx]
        conv_lhs => rw [← e.symm_apply_apply (σ s ω)]
        rw [show fderiv ℝ F (Y s ω) (e.symm (e (σ s ω))) =
          ((fderiv ℝ F (Y s ω)).comp e.symm.toContinuousLinearMap) (e (σ s ω))
          from rfl, clm_pi_apply_eq_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [indicator_of_mem hx]; rfl
      · rw [indicator_of_notMem hx, zero_apply, Finset.sum_eq_zero]
        intro k _; rw [indicator_of_notMem hx, zero_mul]
    · rw [indicator_of_notMem (show s ∉ Iic T from hs), Finset.sum_eq_zero]
      intro k _; exact indicator_of_notMem (show s ∉ Iic T from hs) _
  rw [heq]; refine locallyBrownianIntegrable_finset_sum Finset.univ fun k _ ↦ ?_
  exact locallyBrownianIntegrable_continuousOn_mul_gen hV
    (continuousOn_fderiv_apply_of_contDiffOn (n := 1) hV hF (e.symm (Pi.single k 1)))
    hY_meas hX_cont hYX hX_mem (hσ (ℓ k))

namespace ProbabilityTheory

/-- **Chain-rule local Brownian integrability on `κ → ℝ` (`[Fintype κ]`)**:
for any `F : (κ → ℝ) → ℝ` of class `C²`, adapted a.s.-continuous coordinates `X a`, and locally
Brownian-integrable `σ a`, `(s, ω) ↦ fderiv ℝ F (a ↦ predictableLeftSample (X a) s ω) (a ↦ σ a s ω)`
belongs to `LocallyBrownianIntegrable ℱ P`. -/
theorem locallyBrownianIntegrable_fderiv_pi_comp
    {κ Ω : Type*} [Fintype κ] {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {F : (κ → ℝ) → ℝ} (hF : ContDiff ℝ 2 F) {X σ : κ → ℝ≥0 → Ω → ℝ}
    (hX_ad : ∀ a, Adapted ℱ (X a)) (hX_cont : ∀ a, ∀ᵐ ω ∂P, Continuous (fun t ↦ X a t ω))
    (hσ : ∀ a, LocallyBrownianIntegrable ℱ P (σ a)) :
    LocallyBrownianIntegrable ℱ P
      (fun s ω ↦ fderiv ℝ F (fun a ↦ predictableLeftSample (X a) s ω) (fun a ↦ σ a s ω)) := by
  refine locallyBrownianIntegrable_fderiv_pi_comp_aux hF (X := fun s ω d ↦ X d s ω)
    (by
      let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      exact Measurable.of_eval fun a ↦
        (isStronglyPredictable_predictableLeftSample
          fun t ↦ (hX_ad a t).stronglyMeasurable).measurable)
    ((ae_all_iff.mpr hX_cont).mono fun _ hc ↦ continuous_pi hc)
    ((ae_all_iff.mpr hX_cont).mono fun _ hc s ↦
      funext fun d ↦ predictableLeftSample_eq_of_continuous (hc d) s) hσ

/-- Strongly predictable specialization of `locallyBrownianIntegrable_fderiv_pi_comp`: when each
`X a` is `IsStronglyPredictable ℱ`, `(s, ω) ↦ fderiv ℝ F (a ↦ X a s ω) (a ↦ σ a s ω)` belongs
directly to `LocallyBrownianIntegrable ℱ P`. -/
theorem locallyBrownianIntegrable_fderiv_pi_comp_predictable
    {κ Ω : Type*} [Fintype κ] {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {F : (κ → ℝ) → ℝ} (hF : ContDiff ℝ 2 F) {X σ : κ → ℝ≥0 → Ω → ℝ}
    (hX_pred : ∀ a, IsStronglyPredictable ℱ (X a))
    (hX_cont : ∀ a, ∀ᵐ ω ∂P, Continuous (fun t ↦ X a t ω))
    (hσ : ∀ a, LocallyBrownianIntegrable ℱ P (σ a)) :
    LocallyBrownianIntegrable ℱ P
      (fun s ω ↦ fderiv ℝ F (fun a ↦ X a s ω) (fun a ↦ σ a s ω)) := by
  refine locallyBrownianIntegrable_fderiv_pi_comp_aux hF (X := fun s ω d ↦ X d s ω)
    (by
      let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      exact Measurable.of_eval fun a ↦ (hX_pred a).measurable)
    ((ae_all_iff.mpr hX_cont).mono fun _ hc ↦ continuous_pi hc) (.of_forall fun _ _ ↦ rfl) hσ

/-- **Open-domain chain-rule local Brownian integrability on `κ → ℝ` (`[Fintype κ]`)**:
for an open set `V ⊆ (κ → ℝ)` and `ContDiffOn ℝ 2 F V`, the truncated Fréchet derivative integrand
`(Iic T).indicator (fun _ ↦ V.indicator (fderiv ℝ F) (a ↦ predictableLeftSample (X a) s ω)
(a ↦ σ a s ω)) s` belongs to `LocallyBrownianIntegrable ℱ P`. -/
theorem locallyBrownianIntegrable_fderiv_pi_comp_on
    {κ Ω : Type*} [Fintype κ] {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {V : Set (κ → ℝ)} (hV : IsOpen V) {F : (κ → ℝ) → ℝ} (hF : ContDiffOn ℝ 2 F V) {T : ℝ≥0}
    {X σ : κ → ℝ≥0 → Ω → ℝ}
    (hX_ad : ∀ a, Adapted ℱ (X a)) (hX_cont : ∀ a, ∀ᵐ ω ∂P, Continuous (fun t ↦ X a t ω))
    (hX_mem : ∀ᵐ ω ∂P, ∀ t ≤ T, (fun a ↦ X a t ω) ∈ V)
    (hσ : ∀ a, LocallyBrownianIntegrable ℱ P (σ a)) :
    LocallyBrownianIntegrable ℱ P (fun s ω ↦ (Iic T).indicator
      (fun _ ↦ V.indicator (fderiv ℝ F) (fun a ↦ predictableLeftSample (X a) s ω)
        (fun a ↦ σ a s ω)) s) := by
  refine locallyBrownianIntegrable_fderiv_pi_comp_on_aux hV hF (X := fun s ω d ↦ X d s ω)
    (by
      let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      exact Measurable.of_eval fun a ↦
        (isStronglyPredictable_predictableLeftSample
          fun t ↦ (hX_ad a t).stronglyMeasurable).measurable)
    ((ae_all_iff.mpr hX_cont).mono fun _ hc ↦ continuous_pi hc)
    ((ae_all_iff.mpr hX_cont).mono fun _ hc s ↦
      funext fun d ↦ predictableLeftSample_eq_of_continuous (hc d) s) hX_mem hσ

/-- Strongly predictable specialization of `locallyBrownianIntegrable_fderiv_pi_comp_on`. -/
theorem locallyBrownianIntegrable_fderiv_pi_comp_on_predictable
    {κ Ω : Type*} [Fintype κ] {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {V : Set (κ → ℝ)} (hV : IsOpen V) {F : (κ → ℝ) → ℝ} (hF : ContDiffOn ℝ 2 F V) {T : ℝ≥0}
    {X σ : κ → ℝ≥0 → Ω → ℝ}
    (hX_pred : ∀ a, IsStronglyPredictable ℱ (X a))
    (hX_cont : ∀ a, ∀ᵐ ω ∂P, Continuous (fun t ↦ X a t ω))
    (hX_mem : ∀ᵐ ω ∂P, ∀ t ≤ T, (fun a ↦ X a t ω) ∈ V)
    (hσ : ∀ a, LocallyBrownianIntegrable ℱ P (σ a)) :
    LocallyBrownianIntegrable ℱ P (fun s ω ↦ (Iic T).indicator
      (fun _ ↦ V.indicator (fderiv ℝ F) (fun a ↦ X a s ω) (fun a ↦ σ a s ω)) s) := by
  refine locallyBrownianIntegrable_fderiv_pi_comp_on_aux hV hF (X := fun s ω d ↦ X d s ω)
    (by
      let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      exact Measurable.of_eval fun a ↦ (hX_pred a).measurable)
    ((ae_all_iff.mpr hX_cont).mono fun _ hc ↦ continuous_pi hc)
    (.of_forall fun _ _ ↦ rfl) hX_mem hσ

/-- **Coordinate-free chain-rule local Brownian integrability on finite-dimensional `E`**:
for any `F : E → ℝ` of class `C²`, adapted a.s.-continuous `X : ℝ≥0 → Ω → E`, and `σ : ℝ≥0 → Ω → E`
with `∀ ℓ : E →L[ℝ] ℝ, LocallyBrownianIntegrable ℱ P (fun s ω ↦ ℓ (σ s ω))`, the process
`(s, ω) ↦ fderiv ℝ F (predictableLeftSample X s ω) (σ s ω)` belongs to
`LocallyBrownianIntegrable ℱ P`. -/
theorem locallyBrownianIntegrable_fderiv_finiteDim_comp
    {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {F : E → ℝ} (hF : ContDiff ℝ 2 F) {X σ : ℝ≥0 → Ω → E}
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hσ : ∀ ℓ : E →L[ℝ] ℝ, LocallyBrownianIntegrable ℱ P (fun s ω ↦ ℓ (σ s ω))) :
    LocallyBrownianIntegrable ℱ P
      (fun s ω ↦ fderiv ℝ F (predictableLeftSample X s ω) (σ s ω)) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  exact locallyBrownianIntegrable_fderiv_finiteDim_comp_aux hF
    (isStronglyPredictable_predictableLeftSample fun t ↦ (hX_ad t).stronglyMeasurable).measurable
    hX_cont (hX_cont.mono fun _ hcX s ↦ predictableLeftSample_eq_of_continuous hcX s) hσ

/-- Strongly predictable specialization of `locallyBrownianIntegrable_fderiv_finiteDim_comp`. -/
theorem locallyBrownianIntegrable_fderiv_finiteDim_comp_predictable
    {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {F : E → ℝ} (hF : ContDiff ℝ 2 F) {X σ : ℝ≥0 → Ω → E}
    (hX_pred : IsStronglyPredictable ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hσ : ∀ ℓ : E →L[ℝ] ℝ, LocallyBrownianIntegrable ℱ P (fun s ω ↦ ℓ (σ s ω))) :
    LocallyBrownianIntegrable ℱ P (fun s ω ↦ fderiv ℝ F (X s ω) (σ s ω)) :=
  locallyBrownianIntegrable_fderiv_finiteDim_comp_aux hF hX_pred.measurable hX_cont
    (.of_forall fun _ _ ↦ rfl) hσ

/-- **Open-domain coordinate-free chain-rule local Brownian integrability on finite-dimensional
`E`**: for an open set `V ⊆ E` and `ContDiffOn ℝ 2 F V`, the truncated Fréchet derivative integrand
`(Iic T).indicator (fun _ ↦ V.indicator (fderiv ℝ F) (predictableLeftSample X s ω) (σ s ω)) s`
belongs to `LocallyBrownianIntegrable ℱ P`. -/
theorem locallyBrownianIntegrable_fderiv_finiteDim_comp_on
    {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {V : Set E} (hV : IsOpen V) {F : E → ℝ} (hF : ContDiffOn ℝ 2 F V)
    {T : ℝ≥0} {X σ : ℝ≥0 → Ω → E}
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hX_mem : ∀ᵐ ω ∂P, ∀ t ≤ T, X t ω ∈ V)
    (hσ : ∀ ℓ : E →L[ℝ] ℝ, LocallyBrownianIntegrable ℱ P (fun s ω ↦ ℓ (σ s ω))) :
    LocallyBrownianIntegrable ℱ P (fun s ω ↦ (Iic T).indicator
      (fun _ ↦ V.indicator (fderiv ℝ F) (predictableLeftSample X s ω) (σ s ω)) s) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  exact locallyBrownianIntegrable_fderiv_finiteDim_comp_on_aux hV hF
    (isStronglyPredictable_predictableLeftSample fun t ↦ (hX_ad t).stronglyMeasurable).measurable
    hX_cont (hX_cont.mono fun _ hcX s ↦ predictableLeftSample_eq_of_continuous hcX s) hX_mem hσ

/-- Strongly predictable specialization of `locallyBrownianIntegrable_fderiv_finiteDim_comp_on`. -/
theorem locallyBrownianIntegrable_fderiv_finiteDim_comp_on_predictable
    {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {V : Set E} (hV : IsOpen V) {F : E → ℝ} (hF : ContDiffOn ℝ 2 F V)
    {T : ℝ≥0} {X σ : ℝ≥0 → Ω → E}
    (hX_pred : IsStronglyPredictable ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hX_mem : ∀ᵐ ω ∂P, ∀ t ≤ T, X t ω ∈ V)
    (hσ : ∀ ℓ : E →L[ℝ] ℝ, LocallyBrownianIntegrable ℱ P (fun s ω ↦ ℓ (σ s ω))) :
    LocallyBrownianIntegrable ℱ P (fun s ω ↦ (Iic T).indicator
      (fun _ ↦ V.indicator (fderiv ℝ F) (X s ω) (σ s ω)) s) :=
  locallyBrownianIntegrable_fderiv_finiteDim_comp_on_aux hV hF hX_pred.measurable hX_cont
    (.of_forall fun _ _ ↦ rfl) hX_mem hσ

/-! ### Section 3: Non-vacuity witness on two-dimensional Wiener space -/

/-- **Domain-authentic witness on `piGluedWienerProcess (Fin 2)`**: on the canonical
two-dimensional Wiener space `Fin 2 → ℕ → C(unitInterval, ℝ)` equipped with its natural filtration,
for the distinct deterministic volatility families `σ₁ = ![1, 2]` and `σ₂ = ![3, 1]` on `[0, 1]`,
the dyadic covariation sums of `multiLocalItoIntegral hB σ₁` and `multiLocalItoIntegral hB σ₂`
converge in `piGluedWienerMeasure (Fin 2)`-probability to `5`. -/
theorem exists_covariationSum_multiLocalItoIntegral_witness :
    let Ω := Fin 2 → ℕ → C(unitInterval, ℝ)
    let P := piGluedWienerMeasure (Fin 2)
    Nontrivial Ω ∧ ∃ (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
      (hB : IsFilteredIndepPreBrownian ℱ (piGluedWienerProcess (Fin 2)) P),
      let σ₁ : Fin 2 → ℝ≥0 → Ω → ℝ := fun i _ _ ↦ if i = 0 then 1 else 2
      let σ₂ : Fin 2 → ℝ≥0 → Ω → ℝ := fun i _ _ ↦ if i = 0 then 3 else 1
      (∀ i, LocallyBrownianIntegrable ℱ P (σ₁ i)) ∧
      (∀ i, LocallyBrownianIntegrable ℱ P (σ₂ i)) ∧
      TendstoInMeasure P
        (fun n ω ↦ covariationSum (fun s ↦ multiLocalItoIntegral hB σ₁ s ω)
          (fun s ↦ multiLocalItoIntegral hB σ₂ s ω) (uniformNNRealGrid 1 n))
        atTop (fun _ ↦ 5) := by
  obtain ⟨ℱ, hB⟩ : ∃ ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace
      (Fin 2 → ℕ → C(unitInterval, ℝ))),
      IsFilteredIndepPreBrownian ℱ (piGluedWienerProcess (Fin 2)) (piGluedWienerMeasure (Fin 2)) :=
    ⟨_, isFilteredIndepPreBrownian_piGluedWienerProcess (Fin 2)⟩
  refine ⟨inferInstance, ℱ, hB, ?_⟩
  have hσ₁ (i : Fin 2) : LocallyBrownianIntegrable ℱ (piGluedWienerMeasure (Fin 2))
      (fun _ _ ↦ if i = 0 then (1 : ℝ) else 2) :=
    (locallyBrownianIntegrable_const_iff (ℱ := ℱ) (P := piGluedWienerMeasure (Fin 2))
      (ξ := fun _ ↦ if i = 0 then (1 : ℝ) else 2)).mpr stronglyMeasurable_const
  have hσ₂ (i : Fin 2) : LocallyBrownianIntegrable ℱ (piGluedWienerMeasure (Fin 2))
      (fun _ _ ↦ if i = 0 then (3 : ℝ) else 1) :=
    (locallyBrownianIntegrable_const_iff (ℱ := ℱ) (P := piGluedWienerMeasure (Fin 2))
      (ξ := fun _ ↦ if i = 0 then (3 : ℝ) else 1)).mpr stronglyMeasurable_const
  have hc (i : Fin 2) := (isBrownianVector_piGluedWienerProcess (Fin 2)).ae_continuous i
  have hmesh : Tendsto (fun n ↦ (partitionMesh (uniformNNRealGrid 1 n) : ℝ)) atTop (𝓝 0) := by
    simpa only [NNReal.coe_zero] using
      NNReal.tendsto_coe.mpr (tendsto_partitionMesh_uniformNNRealGrid 1)
  refine ⟨hσ₁, hσ₂, (hB.tendstoInMeasure_covariationSum_multiLocalItoIntegral hc hσ₁ hσ₂
    (fun n ↦ isGridPartition_uniformNNRealGrid 1 n) hmesh).congr_right (.of_forall fun _ ↦ ?_)⟩
  dsimp only
  have hsum : ∀ s : ℝ≥0, (∑ i : Fin 2,
      (if i = 0 then (1 : ℝ) else 2) * (if i = 0 then (3 : ℝ) else 1)) = (5 : ℝ) := fun _ ↦ by
    rw [Fin.sum_univ_two]; norm_num
  rw [setIntegral_congr_fun measurableSet_Iic fun s _ ↦ hsum s,
    setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Iic]
  simp

end ProbabilityTheory

end ChainRuleLocalIntegrability

end
end
