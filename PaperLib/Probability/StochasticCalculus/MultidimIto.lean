module

public import PaperLib.Probability.Control.ExitTimeVerification
public import PaperLib.Probability.StochasticCalculus.ItoFormula.MultiItoProcess.Basic
public import TauCeti.Analysis.Calculus.Gradient

import PaperLib.Probability.StochasticCalculus.ItoFormula.MultiItoProcess.LocalizedFormula
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import PaperLib.Probability.StochasticCalculus.MultidimItoApprox
import PaperLib.Probability.StochasticCalculus.MultidimItoPoly
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Probability.BrownianMotion.Integral.Continuous

/-!
# General $d$-Dimensional Euclidean `C²` Itô Formulas for Multi-Brownian Itô Processes

This module establishes global, open-domain, stopped, and matrix-generator $d$-dimensional
Euclidean `C²` Itô formulas for localized multi-Brownian Itô processes
(`ProbabilityTheory.IsMultiLocalItoProcess`) on `EuclideanSpace ℝ (Fin d)`, together with
domain-authentic `[Nontrivial]` witnesses on `MultiWienerSpace (Fin 2)`.

## Main declarations

* `ProbabilityTheory.IsMultiLocalItoProcess.comp_contDiffOn_euclidean`,
  `ProbabilityTheory.IsMultiLocalItoProcess.comp_contDiff_euclidean`,
  `ProbabilityTheory.IsMultiLocalItoProcess.stoppedProcess_comp_contDiffOn_euclidean`,
  `ProbabilityTheory.IsMultiLocalItoProcess.comp_contDiff_euclidean_matrix`,
  `ProbabilityTheory.IsMultiLocalItoProcess.comp_contDiffOn_euclidean_matrix`,
  `ProbabilityTheory.IsMultiLocalItoProcess.stoppedProcess_comp_contDiffOn_euclidean_matrix`,
  `ProbabilityTheory.exists_euclidean_ito_norm_sq_witness`,
  `ProbabilityTheory.exists_not_euclidean_ito_wrong_drift`.

## References

* Jingdong Zhang, Luan Yang, Qunxi Zhu, Wei Lin, *FESSNC: Fast Exponentially Stable and Safe
  Neural Controller*, arXiv:2405.11406 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter InnerProductSpace Set Finset TauCeti
  TauCeti.Probability
open scoped NNReal ENNReal Topology Gradient Matrix

namespace ProbabilityTheory

/-! ### 1. Private stochastic-calculus localization helpers -/

section PrivateHelpers

private lemma isStronglyPredictable_sum_euc {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} (s : Finset ι) (f : ι → ℝ≥0 → Ω → ℝ)
    (hf : ∀ i ∈ s, IsStronglyPredictable ℱ (f i)) :
    IsStronglyPredictable ℱ (fun t ω ↦ ∑ i ∈ s, f i t ω) := by
  change StronglyMeasurable[ℱ.predictable] _
  rw [show Function.uncurry (fun t ω ↦ ∑ i ∈ s, f i t ω) =
      ∑ i ∈ s, Function.uncurry (f i) by ext ⟨t, ω⟩; simp]
  exact Finset.stronglyMeasurable_sum s hf

private lemma ae_integrableOn_of_locallyBounded_euc {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {g μ : ℝ≥0 → Ω → ℝ}
    (hg_pred : IsStronglyPredictable ℱ g) (hμ_pred : IsStronglyPredictable ℱ μ)
    (hg_bdd : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, ∃ C : ℝ, ∀ s ∈ Ioc 0 T, |g s ω| ≤ C)
    (hμ_int : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, IntegrableOn (fun s ↦ μ s ω) (Ioc 0 T) nnvolume) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, IntegrableOn (fun s ↦ g s ω * μ s ω) (Ioc 0 T) nnvolume := by
  filter_upwards [hg_bdd, hμ_int] with ω hgb hμi T
  obtain ⟨C, hC⟩ := hgb T
  refine ((hμi T).norm.const_mul (max C 0)).mono'
    ((((hg_pred.mul hμ_pred).mono ℱ.predictable_le_prod).measurable.comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
    ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right ((hC s hs).trans (le_max_left _ _)) (abs_nonneg _))

private lemma locallyBrownianIntegrable_sum_euc {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} (s : Finset ι) (f : ι → ℝ≥0 → Ω → ℝ)
    (hf : ∀ i ∈ s, LocallyBrownianIntegrable ℱ P (f i)) :
    LocallyBrownianIntegrable ℱ P (fun t ω ↦ ∑ i ∈ s, f i t ω) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const
  | insert a s ha ih =>
    have heq : (fun t ω ↦ ∑ i ∈ insert a s, f i t ω) =
        (f a) + (fun t ω ↦ ∑ i ∈ s, f i t ω) := by ext t ω; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma brownianIntegrable_sum_euc {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P] (s : Finset ι)
    (f : ι → ℝ≥0 → Ω → ℝ) (hf : ∀ i ∈ s, BrownianIntegrable ℱ P (f i)) :
    BrownianIntegrable ℱ P (fun t ω ↦ ∑ i ∈ s, f i t ω) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (brownianIntegrable_const_iff (P := P)).mpr
      ⟨stronglyMeasurable_const, memLp_const 0⟩
  | insert a s ha ih =>
    have heq : (fun t ω ↦ ∑ i ∈ insert a s, f i t ω) =
        (f a) + (fun t ω ↦ ∑ i ∈ s, f i t ω) := by ext t ω; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma exists_joint_localizing_bi_euc {ι : Type*} [Finite ι] {κ : Type*} [Fintype κ]
    {b : ι → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hb : ∀ j : ι,
      LocallyBrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) (b j)) :
    ∃ σ : ℕ → MultiWienerSpace κ → WithTop ℝ≥0,
      IsLocalizingSequence (multiWienerFiltration κ) σ (multiWienerMeasure κ) ∧
      ∀ m : ℕ, ∀ j : ι, BrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ)
        (fun s ω ↦ if (s : WithTop ℝ≥0) ≤ σ m ω then b j s ω else 0) := by
  classical
  have ite_le_inf_euc (H : ℝ≥0 → MultiWienerSpace κ → ℝ)
      (σ τ : MultiWienerSpace κ → WithTop ℝ≥0) :
      (fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ (σ ⊓ τ) ω then H t ω else 0) =
        fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then
          (if (t : WithTop ℝ≥0) ≤ σ ω then H t ω else 0) else 0 := by
    ext t ω
    by_cases hτ : (t : WithTop ℝ≥0) ≤ τ ω
    · simp only [hτ, ↓reduceIte]
      by_cases hσ : (t : WithTop ℝ≥0) ≤ σ ω
      · have hinf : (t : WithTop ℝ≥0) ≤ (σ ⊓ τ) ω := le_inf hσ hτ
        simp only [hinf, hσ, ↓reduceIte]
      · have hinf : ¬(t : WithTop ℝ≥0) ≤ (σ ⊓ τ) ω := fun h ↦ hσ (h.trans inf_le_left)
        simp only [hinf, hσ, ↓reduceIte]
    · have hinf : ¬(t : WithTop ℝ≥0) ≤ (σ ⊓ τ) ω := fun h ↦ hτ (h.trans inf_le_right)
      simp only [hinf, hτ, ↓reduceIte]
  cases nonempty_fintype ι
  let ℱ := multiWienerFiltration κ; let P := multiWienerMeasure κ
  have hex : ∀ s : Finset ι, ∃ σ : ℕ → MultiWienerSpace κ → WithTop ℝ≥0,
      IsLocalizingSequence ℱ σ P ∧ ∀ m : ℕ, ∀ j ∈ s, BrownianIntegrable ℱ P
        (fun u ω ↦ if (u : WithTop ℝ≥0) ≤ σ m ω then b j u ω else 0) := by
    intro s; induction s using Finset.induction_on with
    | empty =>
      exact ⟨fun _ _ ↦ ⊤, isLocalizingSequence_const_top ℱ P, fun _ _ hj ↦ absurd hj (by simp)⟩
    | insert j₀ s' _ ih =>
      obtain ⟨σ', hσ'_loc, hσ'_bi⟩ := ih
      obtain ⟨τ, hτ_loc, -, -, hτ_bi⟩ := (hb j₀).exists_isLocalizingSequence_brownianIntegrable
      refine ⟨min τ σ', hτ_loc.min hσ'_loc, fun m j hj ↦ ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hjs
      · change BrownianIntegrable ℱ P
          (fun u ω ↦ if (u : WithTop ℝ≥0) ≤ (τ m ⊓ σ' m) ω then b j u ω else 0)
        rw [ite_le_inf_euc (b j) (τ m) (σ' m)]; exact (hτ_bi m).ite_le (hσ'_loc.isStoppingTime m)
      · change BrownianIntegrable ℱ P
          (fun u ω ↦ if (u : WithTop ℝ≥0) ≤ (τ m ⊓ σ' m) ω then b j u ω else 0)
        rw [inf_comm, ite_le_inf_euc (b j) (σ' m) (τ m)]
        exact (hσ'_bi m j hjs).ite_le (hτ_loc.isStoppingTime m)
  obtain ⟨σ, hσ_loc, hσ_bi⟩ := hex Finset.univ
  exact ⟨σ, hσ_loc, fun m j ↦ hσ_bi m j (Finset.mem_univ j)⟩

end PrivateHelpers

/-! ### 2. Global, open-domain, and stopped Euclidean `C²` Itô formulas -/

section EuclideanItoFormula

variable {κ : Type*} [Fintype κ]

private lemma ae_eq_ito_of_contDiff_bdd_deriv_euc {d : ℕ}
    {X : ℝ≥0 → MultiWienerSpace κ → EuclideanSpace ℝ (Fin d)}
    {X₀ : MultiWienerSpace κ → EuclideanSpace ℝ (Fin d)}
    {a : Fin d → ℝ≥0 → MultiWienerSpace κ → ℝ}
    {b : Fin d → κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hX : ∀ i : Fin d, IsMultiLocalItoProcess (fun t ω ↦ X t ω i) (fun ω ↦ X₀ ω i) (a i) (b i))
    {G : EuclideanSpace ℝ (Fin d) → ℝ} (hG : ContDiff ℝ 2 G)
    {MG : ℝ} (hMG : ∀ y i, |fderiv ℝ G y (EuclideanSpace.single i 1)| ≤ MG)
    (hbG_loc : ∀ k : κ, LocallyBrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ)
      (fun s ω ↦ ∑ i : Fin d, fderiv ℝ G (X s ω) (EuclideanSpace.single i 1) * b i k s ω))
    (t : ℝ≥0) :
    (fun ω ↦ G (X t ω)) =ᵐ[multiWienerMeasure κ] fun ω ↦
      G (X₀ ω) +
      (∫ s in Ioc 0 t,
        ((∑ i : Fin d, fderiv ℝ G (X s ω) (EuclideanSpace.single i 1) * a i s ω) +
        (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
          fderiv ℝ (fderiv ℝ G) (X s ω)
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) *
            ∑ k : κ, b i k s ω * b j k s ω) ∂nnvolume) +
      multiWienerLocalItoIntegral
        (fun k s ω' ↦
          ∑ i : Fin d, fderiv ℝ G (X s ω') (EuclideanSpace.single i 1) * b i k s ω') t ω := by
  classical
  let P := multiWienerMeasure κ; let ℱ := multiWienerFiltration κ
  let hW (k : κ) := isFilteredPreBrownianReal_multiWienerCoord (κ := κ) k
  have hcW (k : κ) : ∀ᵐ ω ∂P, Continuous fun u ↦ multiWienerCoord k u ω :=
    .of_forall (continuous_multiWienerCoord k)
  let eL : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d) := (EuclideanSpace.equiv (Fin d) ℝ).symm
  have heL_apply (x : EuclideanSpace ℝ (Fin d)) : eL (fun i ↦ x i) = x := by ext i; rfl
  have hX_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ X s ω) := by
    filter_upwards [ae_all_iff.mpr fun i ↦ (hX i).ae_continuous_X] with ω hω
    exact (eL.continuous.comp (continuous_pi fun i ↦ hω i)).congr fun s ↦ heL_apply (X s ω)
  choose ψ L hL_pos hψ_cd hψ_bdd hψ_id using fun M : ℕ ↦ exists_contDiff_clamp (M : ℝ)
  let YM (M : ℕ) (i : Fin d) (s : ℝ≥0) (ω : MultiWienerSpace κ) : ℝ := ψ M (X s ω i)
  have hYM (M : ℕ) (i : Fin d) := (hX i).comp_contDiff (hψ_cd M)
  choose σM hσM_loc hσM_bi using fun M : ℕ ↦ exists_joint_localizing_bi_euc
    (fun p : Fin d × κ ↦ (hYM M p.1).locallyBrownianIntegrable_diff p.2)
  let ZMm (M m : ℕ) (i : Fin d) := stoppedProcess (YM M i) (σM M m)
  have hZMm (M m : ℕ) (i : Fin d) := (hYM M i).stoppedProcess ((hσM_loc M).isStoppingTime m)
  have hZMm_bdd (M m : ℕ) (i : Fin d) (s : ℝ≥0) (ω : MultiWienerSpace κ) :
      |ZMm M m i s ω| ≤ L M := by
    by_cases hle : (s : WithTop ℝ≥0) ≤ σM M m ω
    · dsimp only [ZMm]; rw [stoppedProcess_eq_of_le hle]; exact hψ_bdd M _
    · dsimp only [ZMm]; rw [stoppedProcess_eq_of_ge (lt_of_not_ge hle).le]; exact hψ_bdd M _
  have hc1 (i : Fin d) : Continuous fun x : Fin d → ℝ ↦
      fderiv ℝ G (eL x) (EuclideanSpace.single i 1) :=
    ((hG.fderiv_right (m := 1) le_rfl).continuous.clm_apply continuous_const).comp eL.continuous
  have hc2 (i j : Fin d) : Continuous fun x : Fin d → ℝ ↦
      fderiv ℝ (fderiv ℝ G) (eL x) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) :=
    ((((hG.fderiv_right (m := 1) le_rfl).fderiv_right (m := 0) le_rfl).continuous.clm_apply
      continuous_const).clm_apply continuous_const).comp eL.continuous
  let HlimMm (M m : ℕ) (k : κ) (s : ℝ≥0) (ω : MultiWienerSpace κ) : ℝ :=
    ∑ i : Fin d, fderiv ℝ G (eL fun l ↦ ZMm M m l s ω) (EuclideanSpace.single i 1) *
      (if (s : WithTop ℝ≥0) ≤ σM M m ω then deriv (ψ M) (X s ω i) * b i k s ω else 0)
  have hHlimMm_bi (M m : ℕ) (k : κ) : BrownianIntegrable ℱ P (HlimMm M m k) := by
    have hbi := brownianIntegrable_sum_euc Finset.univ
      (fun i s ω ↦ (if (s : WithTop ℝ≥0) ≤ σM M m ω then deriv (ψ M) (X s ω i) * b i k s ω else 0) *
        fderiv ℝ G (eL fun l ↦ ZMm M m l s ω) (EuclideanSpace.single i 1))
      fun i _ ↦ (hσM_bi M m (i, k)).mul_of_bound
        ((hc1 i).comp_stronglyMeasurable
          (@Measurable.of_eval _ _ _ ℱ.predictable _ _ fun l ↦
            (hZMm M m l).isStronglyPredictable_X.measurable).stronglyMeasurable)
        MG (fun _ _ ↦ hMG _ i)
    convert hbi using 3 with s ω
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  choose Pn herr0 herr1 herr2 using
    fun M : ℕ ↦ exists_mvPolynomial_approx_contDiff_two_euclidean hG (hL_pos M)
  filter_upwards [hX_cont, ae_all_iff.mpr fun i ↦ (hX i).zero_ae_eq,
    ae_all_iff.mpr fun M ↦ (hσM_loc M).tendsto_top,
    ae_all_iff.mpr fun M ↦ ae_all_iff.mpr fun m ↦
      IsMultiLocalItoProcess.ae_eq_of_mvPolynomial_approx (hZMm M m)
        (fun i k ↦ hσM_bi M m (i, k)) (hZMm_bdd M m) (fun _ _ ↦ hψ_bdd M _)
        (hG.continuous.comp eL.continuous) hc1 hc2 (herr0 M) (herr1 M) (herr2 M) t,
    ae_all_iff.mpr fun M ↦ ae_all_iff.mpr fun m ↦ ae_all_iff.mpr fun k ↦
      (hW k).localItoIntegral_eq_itoIntegral_on_event_ae (hcW k) (hbG_loc k)
        (hHlimMm_bi M m k) t] with ω hXc hX0 hσ_top hstep hloc
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_bound_of_continuousOn
    (continuous_finsetSum Finset.univ fun j _ ↦ continuous_abs.comp
      ((continuous_apply j).comp (eL.symm.continuous.comp hXc))).continuousOn
  obtain ⟨M, hM_gt⟩ := exists_nat_gt B
  have hX_le_M (s : ℝ≥0) (hs : s ∈ Icc 0 t) (i : Fin d) : |X s ω i| ≤ (M : ℝ) := by
    have hb := hB s hs; rw [Real.norm_eq_abs] at hb
    change abs (∑ j : Fin d, |X s ω j|) ≤ B at hb
    rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)] at hb
    exact ((Finset.single_le_sum (fun j _ ↦ abs_nonneg (X s ω j))
      (Finset.mem_univ i)).trans hb).trans hM_gt.le
  obtain ⟨m, hm_gt⟩ := ((hσ_top M).eventually (Ioi_mem_nhds (WithTop.coe_lt_top t))).exists
  have hZ_eq (s : ℝ≥0) (hs : s ∈ Icc 0 t) :
      (eL fun i ↦ stoppedProcess (YM M i) (σM M m) s ω) = X s ω := by
    have hsle : (s : WithTop ℝ≥0) ≤ σM M m ω := (WithTop.coe_le_coe.mpr hs.2).trans hm_gt.le
    rw [show (fun i ↦ stoppedProcess (YM M i) (σM M m) s ω) = fun i ↦ X s ω i by
      ext i; rw [stoppedProcess_eq_of_le hsle]
      exact (hψ_id M _ (hX_le_M s hs i)).1, heL_apply]
  have hZ0_eq : (eL fun i ↦ ψ M (X₀ ω i)) = X₀ ω := by
    rw [show (fun i ↦ ψ M (X₀ ω i)) = fun i ↦ X₀ ω i by
      ext i; rw [← hX0 i]; exact (hψ_id M _ (hX_le_M 0 ⟨le_rfl, zero_le⟩ i)).1, heL_apply]
  have hIto_eq : multiWienerLocalItoIntegral
      (fun k s ω' ↦ ∑ i : Fin d, fderiv ℝ G (X s ω') (EuclideanSpace.single i 1) * b i k s ω')
      t ω = ∑ k : κ, (hW k).itoIntegral (HlimMm M m k) t ω := by
    simp only [multiWienerLocalItoIntegral_apply]
    refine Finset.sum_congr rfl fun k _ ↦ hloc M m k fun s hs ↦ ?_
    have hsle : (s : WithTop ℝ≥0) ≤ σM M m ω := (WithTop.coe_le_coe.mpr hs.2).trans hm_gt.le
    dsimp only [HlimMm, ZMm]; rw [hZ_eq s ⟨zero_le, hs.2⟩]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    obtain ⟨-, hdi, -⟩ := hψ_id M _ (hX_le_M s ⟨zero_le, hs.2⟩ i)
    simp only [hsle, ↓reduceIte, hdi, one_mul]
  change G (X t ω) = _; rw [← hZ_eq t ⟨zero_le, le_rfl⟩]
  refine (hstep M m).trans ?_
  dsimp only [Function.comp_apply]; rw [hZ0_eq, ← hIto_eq]; congr 1; congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
  have hsle : (s : WithTop ℝ≥0) ≤ σM M m ω := (WithTop.coe_le_coe.mpr hs.2).trans hm_gt.le
  rw [hZ_eq s ⟨zero_le, hs.2⟩]; congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    obtain ⟨-, hd1, hd2⟩ := hψ_id M _ (hX_le_M s ⟨zero_le, hs.2⟩ i)
    simp only [hsle, ↓reduceIte, hd1, hd2]; ring
  · congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    obtain ⟨-, hdi, -⟩ := hψ_id M _ (hX_le_M s ⟨zero_le, hs.2⟩ i)
    obtain ⟨-, hdj, -⟩ := hψ_id M _ (hX_le_M s ⟨zero_le, hs.2⟩ j)
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [hsle, ↓reduceIte, hdi, hdj, one_mul]

/-- **Open-domain `d`-dimensional Euclidean `C²` Itô formula** for localized multi-Brownian Itô
processes taking values in an open set `U ⊆ EuclideanSpace ℝ (Fin d)` almost surely. -/
theorem IsMultiLocalItoProcess.comp_contDiffOn_euclidean {d : ℕ}
    {X : ℝ≥0 → MultiWienerSpace κ → EuclideanSpace ℝ (Fin d)}
    {X₀ : MultiWienerSpace κ → EuclideanSpace ℝ (Fin d)}
    {a : Fin d → ℝ≥0 → MultiWienerSpace κ → ℝ}
    {b : Fin d → κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hX : ∀ i : Fin d, IsMultiLocalItoProcess (fun t ω ↦ X t ω i) (fun ω ↦ X₀ ω i) (a i) (b i))
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiffOn ℝ 2 F U) (hF_meas : Measurable F)
    (hXU : ∀ᵐ ω ∂(multiWienerMeasure κ), ∀ t : ℝ≥0, X t ω ∈ U) :
    IsMultiLocalItoProcess (fun t ω ↦ F (X t ω)) (fun ω ↦ F (X₀ ω))
      (fun t ω ↦
        (∑ i : Fin d, fderiv ℝ F (X t ω) (EuclideanSpace.single i 1) * a i t ω) +
        (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
          fderiv ℝ (fderiv ℝ F) (X t ω)
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) *
            ∑ k : κ, b i k t ω * b j k t ω)
      (fun k t ω ↦
        ∑ i : Fin d, fderiv ℝ F (X t ω) (EuclideanSpace.single i 1) * b i k t ω) := by
  classical
  let P := multiWienerMeasure κ; let ℱ := multiWienerFiltration κ
  let hW (k : κ) := isFilteredPreBrownianReal_multiWienerCoord (κ := κ) k
  have hcW (k : κ) : ∀ᵐ ω ∂P, Continuous fun u ↦ multiWienerCoord k u ω :=
    .of_forall (continuous_multiWienerCoord k)
  let eL : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d) := (EuclideanSpace.equiv (Fin d) ℝ).symm
  have heL_apply (x : EuclideanSpace ℝ (Fin d)) : eL (fun i ↦ x i) = x := by ext i; rfl
  obtain ⟨O, Fn, Mn, hO_open, hO_mono, hO_cover, hFn⟩ :=
    exists_exhaustion_contDiff_bdd_eqOn_euclidean hU hF
  have hX_pred : IsStronglyPredictable ℱ X := by
    change StronglyMeasurable[ℱ.predictable] (Function.uncurry X)
    rw [show Function.uncurry X = fun p ↦ eL (fun i ↦ X p.1 p.2 i) by
      funext ⟨s, ω⟩; exact (heL_apply _).symm]
    exact eL.continuous.comp_stronglyMeasurable
      (@Measurable.of_eval _ _ _ ℱ.predictable _ _ fun i ↦
        (hX i).isStronglyPredictable_X.measurable).stronglyMeasurable
  have hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω) := by
    filter_upwards [ae_all_iff.mpr fun i ↦ (hX i).ae_continuous_X] with ω hω
    exact (eL.continuous.comp (continuous_pi fun i ↦ hω i)).congr fun s ↦ heL_apply (X s ω)
  have hp1_pred (i : Fin d) : IsStronglyPredictable ℱ
      (fun s ω ↦ fderiv ℝ F (X s ω) (EuclideanSpace.single i 1)) :=
    (@Measurable.comp _ _ _ ℱ.predictable _ _ _ _
      (measurable_fderiv_apply_const (𝕜 := ℝ) (f := F) (EuclideanSpace.single i 1))
      hX_pred.measurable).stronglyMeasurable
  have hp2_pred (i j : Fin d) : IsStronglyPredictable ℱ
      (fun s ω ↦ fderiv ℝ (fderiv ℝ F) (X s ω)
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) :=
    (@Measurable.comp _ _ _ ℱ.predictable _ _ _ _
      (((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).continuous.measurable).comp
        (measurable_fderiv_apply_const (𝕜 := ℝ) (f := fderiv ℝ F) (EuclideanSpace.single i 1)))
      hX_pred.measurable).stronglyMeasurable
  have hbdd : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, ∃ C : ℝ, ∀ s ≤ T,
      (∀ i, |fderiv ℝ F (X s ω) (EuclideanSpace.single i 1)| ≤ C) ∧
      (∀ i j, |fderiv ℝ (fderiv ℝ F) (X s ω)
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤ C) := by
    filter_upwards [hX_cont, hXU] with ω hcX hUω T
    obtain ⟨n, hn⟩ := (isCompact_Icc.image hcX).elim_directed_cover O hO_open
      (by rintro _ ⟨s, -, rfl⟩; exact mem_iUnion.mpr (hO_cover _ (hUω s))) hO_mono.directed_le
    refine ⟨Mn n, fun s hs ↦ ?_⟩
    have h1 := (hFn n).2.2.2 _ (hn ⟨s, ⟨zero_le, hs⟩, rfl⟩)
    rw [← h1.2.1, ← h1.2.2]; exact ⟨((hFn n).2.2.1 _).2.1, ((hFn n).2.2.1 _).2.2⟩
  let aF : ℝ≥0 → MultiWienerSpace κ → ℝ := fun t ω ↦
    (∑ i : Fin d, fderiv ℝ F (X t ω) (EuclideanSpace.single i 1) * a i t ω) +
    (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
      fderiv ℝ (fderiv ℝ F) (X t ω) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) *
        ∑ k : κ, b i k t ω * b j k t ω
  let bF : κ → ℝ≥0 → MultiWienerSpace κ → ℝ := fun k t ω ↦
    ∑ i : Fin d, fderiv ℝ F (X t ω) (EuclideanSpace.single i 1) * b i k t ω
  have haF_pred : IsStronglyPredictable ℱ aF :=
    (isStronglyPredictable_sum_euc Finset.univ _ fun i _ ↦
      (hp1_pred i).mul (hX i).isStronglyPredictable_drift).add
      ((isStronglyPredictable_sum_euc Finset.univ _ fun i _ ↦
        isStronglyPredictable_sum_euc Finset.univ _ fun j _ ↦
          (hp2_pred i j).mul
            (isStronglyPredictable_sum_euc Finset.univ _ fun k _ ↦
              ((hX i).locallyBrownianIntegrable_diff k).isStronglyPredictable.mul
                ((hX j).locallyBrownianIntegrable_diff k).isStronglyPredictable)).const_mul
        (1 / 2))
  have haF_int : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, IntegrableOn (fun s ↦ aF s ω) (Ioc 0 T) nnvolume := by
    have h1 (i : Fin d) := ae_integrableOn_of_locallyBounded_euc (hp1_pred i)
      (hX i).isStronglyPredictable_drift
      (hbdd.mono fun _ h T ↦ let ⟨C, hC⟩ := h T; ⟨C, fun s hs ↦ (hC s hs.2).1 i⟩)
      (hX i).ae_integrableOn_drift
    have h2 (i j : Fin d) (k : κ) := ae_integrableOn_of_locallyBounded_euc (hp2_pred i j)
      (((hX i).locallyBrownianIntegrable_diff k).isStronglyPredictable.mul
        ((hX j).locallyBrownianIntegrable_diff k).isStronglyPredictable)
      (hbdd.mono fun _ h T ↦ let ⟨C, hC⟩ := h T; ⟨C, fun s hs ↦ (hC s hs.2).2 i j⟩)
      (((hX i).locallyBrownianIntegrable_diff k).ae_integrableOn_mul
        ((hX j).locallyBrownianIntegrable_diff k))
    filter_upwards [ae_all_iff.mpr h1,
      ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ ae_all_iff.mpr (h2 i j)] with ω hω1 hω2 T
    refine (integrable_finsetSum Finset.univ fun i _ ↦ hω1 i T).add
      ((integrable_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ ?_).const_mul (1 / 2))
    simp_rw [Finset.mul_sum]; exact integrable_finsetSum Finset.univ fun k _ ↦ hω2 i j k T
  have hbF_loc (k : κ) : LocallyBrownianIntegrable ℱ P (bF k) := by
    have hloc := locallyBrownianIntegrable_sum_euc Finset.univ
      (fun i t ω ↦ b i k t ω * fderiv ℝ F (X t ω) (EuclideanSpace.single i 1)) fun i _ ↦
      ((hX i).locallyBrownianIntegrable_diff k).mul_of_locally_bounded (hp1_pred i)
        (hbdd.mono fun _ h T ↦ let ⟨C, hC⟩ := h T; ⟨C, fun s hs ↦ (hC s hs).1 i⟩)
    convert hloc using 3 with t ω
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hFX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ F (X t ω)) := by
    filter_upwards [hX_cont, hXU] with _ hcX hUω; exact hF.continuousOn.comp_continuous hcX hUω
  refine ⟨(@Measurable.comp _ _ _ ℱ.predictable _ _ _ _ hF_meas
    hX_pred.measurable).stronglyMeasurable, hFX_cont, haF_pred, haF_int, hbF_loc, ?_⟩
  rw [indist_iff_forall_ae_eq hFX_cont (by
    filter_upwards [haF_int, ae_continuous_multiWienerLocalItoIntegral hbF_loc] with _ hi hcI
    exact (continuous_const.add (continuous_integral_Ioc_of_forall_integrable hi)).add hcI)]
  intro t
  let bFn (n : ℕ) (k : κ) (s : ℝ≥0) (ω : MultiWienerSpace κ) : ℝ :=
    ∑ i : Fin d, fderiv ℝ (Fn n) (X s ω) (EuclideanSpace.single i 1) * b i k s ω
  have hbFn_loc (n : ℕ) (k : κ) : LocallyBrownianIntegrable ℱ P (bFn n k) := by
    have hloc := locallyBrownianIntegrable_sum_euc Finset.univ
      (fun i s ω ↦ b i k s ω * fderiv ℝ (Fn n) (X s ω) (EuclideanSpace.single i 1)) fun i _ ↦
      ((hX i).locallyBrownianIntegrable_diff k).mul_of_locally_bounded
        (((((hFn n).2.1.fderiv_right (m := 1) le_rfl).continuous.clm_apply
          continuous_const)).comp_stronglyMeasurable hX_pred)
        (.of_forall fun _ _ ↦ ⟨Mn n, fun _ _ ↦ ((hFn n).2.2.1 _).2.1 i⟩)
    convert hloc using 3 with s ω
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  filter_upwards [hX_cont, hXU, ae_all_iff.mpr fun i ↦ (hX i).zero_ae_eq,
    ae_all_iff.mpr fun n ↦ ae_eq_ito_of_contDiff_bdd_deriv_euc hX (hFn n).2.1
      (fun y ↦ ((hFn n).2.2.1 y).2.1) (hbFn_loc n) t,
    ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun k ↦
      ((hW k).localItoIntegral_sub_indist (hcW k) (hbFn_loc n k) (hbF_loc k)).ae_eq_eval t,
    ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun k ↦
      (hW k).localItoIntegral_eq_zero_on_event_ae (hcW k)
        ((hbFn_loc n k).sub (hbF_loc k)) t] with ω hcX hUω hX0 hito_n hsub_n hzero_n
  obtain ⟨n, hn⟩ := (isCompact_Icc.image hcX).elim_directed_cover O hO_open
    (by rintro _ ⟨s, -, rfl⟩; exact mem_iUnion.mpr (hO_cover _ (hUω s))) hO_mono.directed_le
  have hmem (s : ℝ≥0) (hs : s ∈ Icc 0 t) : X s ω ∈ O n := hn ⟨s, hs, rfl⟩
  have hX0_mem : X₀ ω ∈ O n :=
    (show X₀ ω = X 0 ω by ext i; exact (hX0 i).symm) ▸ hmem 0 ⟨le_rfl, zero_le⟩
  have hIto_eq : multiWienerLocalItoIntegral (bFn n) t ω = multiWienerLocalItoIntegral bF t ω := by
    simp only [multiWienerLocalItoIntegral_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h0 := hzero_n n k fun s hs ↦ by
      simp [Pi.sub_apply, bFn, bF, ((hFn n).2.2.2 _ (hmem s ⟨zero_le, hs.2⟩)).2.1]
    have hsub := hsub_n n k; simp only [Pi.sub_apply] at hsub; linarith
  rw [← ((hFn n).2.2.2 _ (hmem t ⟨zero_le, le_rfl⟩)).1]
  refine (hito_n n).trans ?_
  rw [((hFn n).2.2.2 _ hX0_mem).1, hIto_eq]; congr 1; congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
  have h1 := (hFn n).2.2.2 _ (hmem s ⟨zero_le, hs.2⟩); rw [h1.2.1, h1.2.2]

/-- **Global `d`-dimensional Euclidean `C²` Itô formula** for localized multi-Brownian Itô
processes on `MultiWienerSpace κ`. -/
theorem IsMultiLocalItoProcess.comp_contDiff_euclidean {d : ℕ}
    {X : ℝ≥0 → MultiWienerSpace κ → EuclideanSpace ℝ (Fin d)}
    {X₀ : MultiWienerSpace κ → EuclideanSpace ℝ (Fin d)}
    {a : Fin d → ℝ≥0 → MultiWienerSpace κ → ℝ}
    {b : Fin d → κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hX : ∀ i : Fin d, IsMultiLocalItoProcess (fun t ω ↦ X t ω i) (fun ω ↦ X₀ ω i) (a i) (b i))
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiff ℝ 2 F) :
    IsMultiLocalItoProcess (fun t ω ↦ F (X t ω)) (fun ω ↦ F (X₀ ω))
      (fun t ω ↦
        (∑ i : Fin d, fderiv ℝ F (X t ω) (EuclideanSpace.single i 1) * a i t ω) +
        (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
          fderiv ℝ (fderiv ℝ F) (X t ω)
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) *
            ∑ k : κ, b i k t ω * b j k t ω)
      (fun k t ω ↦
        ∑ i : Fin d, fderiv ℝ F (X t ω) (EuclideanSpace.single i 1) * b i k t ω) :=
  IsMultiLocalItoProcess.comp_contDiffOn_euclidean hX isOpen_univ hF.contDiffOn
    hF.continuous.measurable (.of_forall fun _ _ ↦ trivial)

/-- **Stopped `d`-dimensional Euclidean `C²` Itô formula on an open set `U ⊆ ℝ^d`**. -/
theorem IsMultiLocalItoProcess.stoppedProcess_comp_contDiffOn_euclidean {d : ℕ}
    {X : ℝ≥0 → MultiWienerSpace κ → EuclideanSpace ℝ (Fin d)}
    {X₀ : MultiWienerSpace κ → EuclideanSpace ℝ (Fin d)}
    {a : Fin d → ℝ≥0 → MultiWienerSpace κ → ℝ}
    {b : Fin d → κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hX : ∀ i : Fin d, IsMultiLocalItoProcess (fun t ω ↦ X t ω i) (fun ω ↦ X₀ ω i) (a i) (b i))
    {τ : MultiWienerSpace κ → WithTop ℝ≥0}
    (hτ : IsStoppingTime (multiWienerFiltration κ) τ)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiffOn ℝ 2 F U) (hF_meas : Measurable F)
    (hXU : ∀ᵐ ω ∂(multiWienerMeasure κ), ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω → X t ω ∈ U) :
    IsMultiLocalItoProcess (MeasureTheory.stoppedProcess (fun t ω ↦ F (X t ω)) τ)
      (fun ω ↦ F (X₀ ω))
      (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then
        (∑ i : Fin d, fderiv ℝ F (X t ω) (EuclideanSpace.single i 1) * a i t ω) +
        (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
          fderiv ℝ (fderiv ℝ F) (X t ω)
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) *
            ∑ k : κ, b i k t ω * b j k t ω else 0)
      (fun k t ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then
        ∑ i : Fin d, fderiv ℝ F (X t ω) (EuclideanSpace.single i 1) * b i k t ω else 0) := by
  let Xτ := MeasureTheory.stoppedProcess X τ
  have hcomp_stop (g : EuclideanSpace ℝ (Fin d) → ℝ) :
      (fun (t : ℝ≥0) ω ↦ g (Xτ t ω)) = MeasureTheory.stoppedProcess (fun t ω ↦ g (X t ω)) τ := by
    ext t ω; dsimp only [Xτ]
    by_cases hle : (t : WithTop ℝ≥0) ≤ τ ω
    · rw [stoppedProcess_eq_of_le hle, stoppedProcess_eq_of_le hle]
    · rw [stoppedProcess_eq_of_ge (lt_of_not_ge hle).le,
        stoppedProcess_eq_of_ge (lt_of_not_ge hle).le]
  have hstop_mem : ∀ᵐ ω ∂(multiWienerMeasure κ), ∀ t : ℝ≥0, Xτ t ω ∈ U := by
    filter_upwards [hXU] with ω hω t; dsimp only [Xτ]
    by_cases hle : (t : WithTop ℝ≥0) ≤ τ ω
    · rw [stoppedProcess_eq_of_le hle]; exact hω t hle
    · cases hτw : τ ω with
      | top => exact absurd (hτw ▸ le_top) hle
      | coe u =>
        rw [stoppedProcess_eq_of_ge (lt_of_not_ge hle).le,
          show (τ ω).untopA = u by rw [hτw]; rfl]
        exact hω u (hτw ▸ le_rfl)
  have hbase := IsMultiLocalItoProcess.comp_contDiffOn_euclidean
    (X := Xτ) (X₀ := X₀) (fun i ↦ by
      have hi : (fun (t : ℝ≥0) ω ↦ Xτ t ω i) =
          MeasureTheory.stoppedProcess (fun t ω ↦ X t ω i) τ := hcomp_stop (fun y ↦ y i)
      rw [hi]; exact (hX i).stoppedProcess hτ)
    hU hF hF_meas hstop_mem
  have ha_eq : (fun (t : ℝ≥0) ω ↦
        (∑ i : Fin d, fderiv ℝ F (Xτ t ω) (EuclideanSpace.single i 1) *
          (if (t : WithTop ℝ≥0) ≤ τ ω then a i t ω else 0)) +
        (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
          fderiv ℝ (fderiv ℝ F) (Xτ t ω)
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) *
            ∑ k : κ, (if (t : WithTop ℝ≥0) ≤ τ ω then b i k t ω else 0) *
              (if (t : WithTop ℝ≥0) ≤ τ ω then b j k t ω else 0)) =
      fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then
        (∑ i : Fin d, fderiv ℝ F (X t ω) (EuclideanSpace.single i 1) * a i t ω) +
        (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
          fderiv ℝ (fderiv ℝ F) (X t ω)
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) *
            ∑ k : κ, b i k t ω * b j k t ω else 0 := by
    ext t ω; dsimp only [Xτ]; by_cases hle : (t : WithTop ℝ≥0) ≤ τ ω
    · simp only [hle, ↓reduceIte, stoppedProcess_eq_of_le hle]
    · simp only [hle, ↓reduceIte, mul_zero, Finset.sum_const_zero, add_zero]
  have hb_eq : (fun (k : κ) (t : ℝ≥0) ω ↦
        ∑ i : Fin d, fderiv ℝ F (Xτ t ω) (EuclideanSpace.single i 1) *
          (if (t : WithTop ℝ≥0) ≤ τ ω then b i k t ω else 0)) =
      fun (k : κ) (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then
        ∑ i : Fin d, fderiv ℝ F (X t ω) (EuclideanSpace.single i 1) * b i k t ω else 0 := by
    ext k t ω; dsimp only [Xτ]; by_cases hle : (t : WithTop ℝ≥0) ≤ τ ω
    · simp only [hle, ↓reduceIte, stoppedProcess_eq_of_le hle]
    · simp only [hle, ↓reduceIte, mul_zero, Finset.sum_const_zero]
  rwa [hcomp_stop F, ha_eq, hb_eq] at hbase

/-! ### 3. Gradient and Hessian matrix-trace generator forms -/

private lemma inner_gradient_eq_sum_euc {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x v : EuclideanSpace ℝ (Fin d)) :
    ⟪gradient F x, v⟫_ℝ = ∑ i : Fin d, fderiv ℝ F x (EuclideanSpace.single i 1) * v i := by
  have hv : v = ∑ i : Fin d, v i • EuclideanSpace.single i (1 : ℝ) := by
    apply (EuclideanSpace.equiv (Fin d) ℝ).injective
    ext j; simp [Pi.single_apply]
  rw [inner_gradient_left]; conv_lhs => rw [hv]
  rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]

private lemma trace_transpose_mul_hessianMatrix_mul_eq {d : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d))
    (σ : Matrix (Fin d) κ ℝ) :
    Matrix.trace (σᵀ * hessianMatrix F x * σ) =
      ∑ i : Fin d, ∑ j : Fin d,
        fderiv ℝ (fderiv ℝ F) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) *
          ∑ k : κ, σ i k * σ j k := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, hessianMatrix_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm).trans ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ by ring

/-- **Global `d`-dimensional Euclidean `C²` Itô formula in matrix-generator form**. -/
theorem IsMultiLocalItoProcess.comp_contDiff_euclidean_matrix {d : ℕ}
    {X : ℝ≥0 → MultiWienerSpace κ → EuclideanSpace ℝ (Fin d)}
    {X₀ : MultiWienerSpace κ → EuclideanSpace ℝ (Fin d)}
    {aVec : ℝ≥0 → MultiWienerSpace κ → EuclideanSpace ℝ (Fin d)}
    {σMat : ℝ≥0 → MultiWienerSpace κ → Matrix (Fin d) κ ℝ}
    (hX : ∀ i : Fin d, IsMultiLocalItoProcess (fun t ω ↦ X t ω i) (fun ω ↦ X₀ ω i)
      (fun t ω ↦ aVec t ω i) (fun k t ω ↦ σMat t ω i k))
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiff ℝ 2 F) :
    IsMultiLocalItoProcess (fun t ω ↦ F (X t ω)) (fun ω ↦ F (X₀ ω))
      (fun t ω ↦ ⟪gradient F (X t ω), aVec t ω⟫_ℝ +
        (1 / 2 : ℝ) * Matrix.trace ((σMat t ω)ᵀ * hessianMatrix F (X t ω) * σMat t ω))
      (fun k t ω ↦ ∑ i : Fin d, gradient F (X t ω) i * σMat t ω i k) := by
  simp only [inner_gradient_eq_sum_euc, trace_transpose_mul_hessianMatrix_mul_eq,
    gradient_apply_eq_fderiv_apply_single]
  exact IsMultiLocalItoProcess.comp_contDiff_euclidean hX hF

/-- **Open-domain `d`-dimensional Euclidean `C²` Itô formula in matrix-generator form**. -/
theorem IsMultiLocalItoProcess.comp_contDiffOn_euclidean_matrix {d : ℕ}
    {X : ℝ≥0 → MultiWienerSpace κ → EuclideanSpace ℝ (Fin d)}
    {X₀ : MultiWienerSpace κ → EuclideanSpace ℝ (Fin d)}
    {aVec : ℝ≥0 → MultiWienerSpace κ → EuclideanSpace ℝ (Fin d)}
    {σMat : ℝ≥0 → MultiWienerSpace κ → Matrix (Fin d) κ ℝ}
    (hX : ∀ i : Fin d, IsMultiLocalItoProcess (fun t ω ↦ X t ω i) (fun ω ↦ X₀ ω i)
      (fun t ω ↦ aVec t ω i) (fun k t ω ↦ σMat t ω i k))
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiffOn ℝ 2 F U) (hF_meas : Measurable F)
    (hXU : ∀ᵐ ω ∂(multiWienerMeasure κ), ∀ t : ℝ≥0, X t ω ∈ U) :
    IsMultiLocalItoProcess (fun t ω ↦ F (X t ω)) (fun ω ↦ F (X₀ ω))
      (fun t ω ↦ ⟪gradient F (X t ω), aVec t ω⟫_ℝ +
        (1 / 2 : ℝ) * Matrix.trace ((σMat t ω)ᵀ * hessianMatrix F (X t ω) * σMat t ω))
      (fun k t ω ↦ ∑ i : Fin d, gradient F (X t ω) i * σMat t ω i k) := by
  simp only [inner_gradient_eq_sum_euc, trace_transpose_mul_hessianMatrix_mul_eq,
    gradient_apply_eq_fderiv_apply_single]
  exact IsMultiLocalItoProcess.comp_contDiffOn_euclidean hX hU hF hF_meas hXU

/-- **Stopped open-domain `d`-dimensional Euclidean `C²` Itô formula in matrix-generator form**. -/
theorem IsMultiLocalItoProcess.stoppedProcess_comp_contDiffOn_euclidean_matrix {d : ℕ}
    {X : ℝ≥0 → MultiWienerSpace κ → EuclideanSpace ℝ (Fin d)}
    {X₀ : MultiWienerSpace κ → EuclideanSpace ℝ (Fin d)}
    {aVec : ℝ≥0 → MultiWienerSpace κ → EuclideanSpace ℝ (Fin d)}
    {σMat : ℝ≥0 → MultiWienerSpace κ → Matrix (Fin d) κ ℝ}
    (hX : ∀ i : Fin d, IsMultiLocalItoProcess (fun t ω ↦ X t ω i) (fun ω ↦ X₀ ω i)
      (fun t ω ↦ aVec t ω i) (fun k t ω ↦ σMat t ω i k))
    {τ : MultiWienerSpace κ → WithTop ℝ≥0}
    (hτ : IsStoppingTime (multiWienerFiltration κ) τ)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiffOn ℝ 2 F U) (hF_meas : Measurable F)
    (hXU : ∀ᵐ ω ∂(multiWienerMeasure κ), ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω → X t ω ∈ U) :
    IsMultiLocalItoProcess (MeasureTheory.stoppedProcess (fun t ω ↦ F (X t ω)) τ)
      (fun ω ↦ F (X₀ ω))
      (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then
        ⟪gradient F (X t ω), aVec t ω⟫_ℝ +
          (1 / 2 : ℝ) * Matrix.trace ((σMat t ω)ᵀ * hessianMatrix F (X t ω) * σMat t ω)
      else 0)
      (fun k t ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then
        ∑ i : Fin d, gradient F (X t ω) i * σMat t ω i k else 0) := by
  simp only [inner_gradient_eq_sum_euc, trace_transpose_mul_hessianMatrix_mul_eq,
    gradient_apply_eq_fderiv_apply_single]
  exact IsMultiLocalItoProcess.stoppedProcess_comp_contDiffOn_euclidean
    hX hτ hU hF hF_meas hXU

end EuclideanItoFormula

/-! ### 4. Domain-authentic Euclidean witnesses on `MultiWienerSpace (Fin 2)` -/

section Witnesses

private lemma planar_norm_sq_isMultiLocalItoProcess :
    IsMultiLocalItoProcess
      (fun t (ω : MultiWienerSpace (Fin 2)) ↦
        ‖(WithLp.equiv 2 (Fin 2 → ℝ)).symm (fun k ↦ multiWienerCoord k t ω)‖ ^ 2)
      (fun _ ↦ 0) (fun _ _ ↦ 2) (fun k t ω ↦ 2 * multiWienerCoord k t ω) := by
  let B : ℝ≥0 → MultiWienerSpace (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun t ω ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm (fun k ↦ multiWienerCoord k t ω)
  have hB (i : Fin 2) : IsMultiLocalItoProcess (fun t ω ↦ B t ω i)
      (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 2)) i) (fun _ _ ↦ (0 : EuclideanSpace ℝ (Fin 2)) i)
      (fun k _ _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) i k) :=
    (IsMultiLocalItoProcess.of_multiWienerCoord (κ := Fin 2) i).congr_ae
      ((adapted_multiWienerCoord i).stronglyAdapted.isStronglyPredictable_of_continuous
        (continuous_multiWienerCoord i))
      stronglyMeasurable_const (fun _ ↦ stronglyMeasurable_const)
      (.of_forall fun _ _ ↦ rfl) (.of_forall fun _ ↦ rfl)
      (fun _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ rfl)
      (fun k _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by
        simp only [Matrix.one_apply]
        by_cases hki : k = i
        · subst hki; simp
        · simp [hki, Ne.symm hki])
  have hito := IsMultiLocalItoProcess.comp_contDiff_euclidean_matrix hB
    (contDiff_norm_sq ℝ : ContDiff ℝ 2 fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2)
  have hgrad (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
      gradient (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) x i = 2 * x i := by
    rw [gradient_apply_eq_fderiv_apply_single, fderiv_norm_sq_apply]
    simp [PiLp.inner_apply, PiLp.single_apply]
  have hhess (x : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
      hessianMatrix (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) x i j =
        if i = j then (2 : ℝ) else 0 := by
    have hfn : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) =
        ⇑((2 : ℝ) • innerSL ℝ (E := EuclideanSpace ℝ (Fin 2))) := by
      ext y z; simp [fderiv_norm_sq_apply]
    rw [hessianMatrix_apply, hfn, ContinuousLinearMap.fderiv]
    simp only [smul_apply, smul_eq_mul]
    rw [innerSL_apply_apply ℝ, PiLp.inner_apply]
    revert i j
    simp [PiLp.single_apply]
  refine hito.congr_ae hito.isStronglyPredictable_X stronglyMeasurable_const
    (fun k ↦ ((adapted_multiWienerCoord k).stronglyAdapted.isStronglyPredictable_of_continuous
      (continuous_multiWienerCoord k)).const_mul 2)
    (.of_forall fun _ _ ↦ rfl) (.of_forall fun _ ↦ by simp)
    (fun _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by
      simp only [inner_zero_right, zero_add, Matrix.transpose_one, one_mul, mul_one,
        Matrix.trace, Matrix.diag_apply, hhess, ↓reduceIte, Fin.sum_univ_two]; norm_num)
    (fun k _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by
      simp only [hgrad, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]; rfl)

/-- **Positive Euclidean witness on `MultiWienerSpace (Fin 2)`**: the squared Euclidean norm
`t ↦ ‖B_t‖^2` of planar Brownian motion `B_t ∈ EuclideanSpace ℝ (Fin 2)` is an
`IsMultiLocalItoProcess` with initial value `0`, constant Itô drift `2`, and coordinate diffusions
`k ↦ 2 * B^{(k)}_t`. -/
theorem exists_euclidean_ito_norm_sq_witness :
    Nontrivial (MultiWienerSpace (Fin 2)) ∧
    IsMultiLocalItoProcess
      (fun t (ω : MultiWienerSpace (Fin 2)) ↦
        ‖(WithLp.equiv 2 (Fin 2 → ℝ)).symm (fun k ↦ multiWienerCoord k t ω)‖ ^ 2)
      (fun _ ↦ 0) (fun _ _ ↦ 2) (fun k t ω ↦ 2 * multiWienerCoord k t ω) ∧
    ((fun t (ω : MultiWienerSpace (Fin 2)) ↦
        ‖(WithLp.equiv 2 (Fin 2 → ℝ)).symm (fun k ↦ multiWienerCoord k t ω)‖ ^ 2)
      ≡ᵐ[multiWienerMeasure (Fin 2)]
      fun t ω ↦ 2 * (t : ℝ) +
        multiWienerLocalItoIntegral (fun k s ω' ↦ 2 * multiWienerCoord k s ω') t ω) := by
  have hito := planar_norm_sq_isMultiLocalItoProcess
  refine ⟨⟨fun _ _ ↦ 0, fun _ _ ↦ ContinuousMap.const unitInterval 1,
    fun h ↦ zero_ne_one (congrArg (fun f : MultiWienerSpace (Fin 2) ↦ f 0 0 0) h)⟩, hito, ?_⟩
  filter_upwards [hito.eq_indist] with ω hω t; have ht := hω t
  rwa [zero_add, setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc, tsub_zero,
    ENNReal.coe_toReal, mul_comm (t : ℝ) 2] at ht

/-- **Negative Euclidean witness on `MultiWienerSpace (Fin 2)`**: omitting the two-dimensional Itô
drift `2` breaks `IsMultiLocalItoProcess` for `t ↦ ‖B_t‖^2` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_not_euclidean_ito_wrong_drift :
    Nontrivial (MultiWienerSpace (Fin 2)) ∧
    ¬ IsMultiLocalItoProcess
      (fun t (ω : MultiWienerSpace (Fin 2)) ↦
        ‖(WithLp.equiv 2 (Fin 2 → ℝ)).symm (fun k ↦ multiWienerCoord k t ω)‖ ^ 2)
      (fun _ ↦ 0) (fun _ _ ↦ 0) (fun k t ω ↦ 2 * multiWienerCoord k t ω) := by
  refine ⟨⟨fun _ _ ↦ 0, fun _ _ ↦ ContinuousMap.const unitInterval 1,
    fun h ↦ zero_ne_one (congrArg (fun f : MultiWienerSpace (Fin 2) ↦ f 0 0 0) h)⟩, fun hbad ↦ ?_⟩
  have hae : ∀ᵐ _ ∂(multiWienerMeasure (Fin 2)), (2 : ℝ) = 0 := by
    filter_upwards [planar_norm_sq_isMultiLocalItoProcess.eq_indist, hbad.eq_indist] with ω hg hb
    have h1 := hg 1; have h2 := hb 1
    simp only [zero_add, setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc, tsub_zero,
      ENNReal.coe_toReal, NNReal.coe_one, one_mul, integral_zero] at h1 h2; linarith
  exact let ⟨_, h20⟩ := hae.exists; two_ne_zero h20

end Witnesses

end ProbabilityTheory

end
end
