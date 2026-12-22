/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.MixedPoincareTrace
public import TauCeti.Analysis.Sobolev.W1p.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.Analysis.Distribution.TestFunction.Prod
import TauCeti.Analysis.Distribution.TestFunction.TensorDensity
import TauCeti.Analysis.Sobolev.W1p.ChainRule
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.MeasureTheory.Function.Lp.Iterated

/-!
# Space-Time Bochner--Sobolev Theory $L^2((0, T); H^1(\Omega))$ and $L^2((0, T); V)$

Space-time Bochner--Sobolev theory under standard Lean axioms on space-time cylinders
$Q_T = (0, T) \times \Omega \subseteq \mathbb{R} \times \mathbb{R}^d$, built directly on
`TauCeti.W1p`, `TauCeti.HasWeakFDerivOn`, `IsBoundedLipschitzDomain`, and
`scalarMixedDirichletSubmodule`.

## Main declarations

* `PaperLib.PDE.spaceTimeCylOpens`, `PaperLib.PDE.spaceTimeCylOpens_def`,
  `PaperLib.PDE.mem_spaceTimeCylOpens`: open space-time cylinder `(0, T) × Ω`.
* `PaperLib.PDE.HasSpaceTimeWeakGrad`, `PaperLib.PDE.hasSpaceTimeWeakGrad_def`,
  `PaperLib.PDE.HasSpaceTimeWeakGrad.ae_eq`, `PaperLib.PDE.HasSpaceTimeWeakGrad.congr_ae`,
  `PaperLib.PDE.hasSpaceTimeWeakGrad_zero`, `PaperLib.PDE.hasSpaceTimeWeakGrad_const`,
  `PaperLib.PDE.HasSpaceTimeWeakGrad.add`, `.smul`, `.neg`, `.sub`: space-time spatial weak
  gradient in $L^2(Q_T)$, a.e. uniqueness, and algebraic closure.
* `PaperLib.PDE.MemBochnerL2H1`, `PaperLib.PDE.memBochnerL2H1_iff`,
  `PaperLib.PDE.spaceTimeWeakGrad`, `PaperLib.PDE.hasSpaceTimeWeakGrad_spaceTimeWeakGrad`,
  `PaperLib.PDE.spaceTimeWeakGrad_ae_eq`: membership in $L^2((0, T); H^1(\Omega))$ and canonical
  weak spatial gradient selector.
* `PaperLib.PDE.hasSpaceTimeWeakGrad_iff_sep`: characterization via separable test functions
  $\eta(t)\psi(x)$.
* `PaperLib.PDE.hasSpaceTimeWeakGrad_iff_ae_w1p`: time-slice bridge identifying
  `HasSpaceTimeWeakGrad T Ω u g` with `MemLp` plus almost every slice $u(t, \cdot)$ lying in
  `W1p volume Ω 2` with weak gradient $g(t, \cdot)$.
* `PaperLib.PDE.MemBochnerL2V`, `PaperLib.PDE.memBochnerL2V_def`, `PaperLib.PDE.memBochnerL2V_iff`,
  `PaperLib.PDE.MemBochnerL2V.memBochnerL2H1`, `PaperLib.PDE.MemBochnerL2V.ae_mem`,
  `PaperLib.PDE.memBochnerL2V_zero`, `PaperLib.PDE.MemBochnerL2V.congr_ae`, `.add`, `.smul`,
  `.neg`, `.sub`: mixed homogeneous Dirichlet space $L^2((0, T); V)$.
* `PaperLib.PDE.HasSpaceTimeWeakGrad.comp_contDiff_of_map_zero`,
  `PaperLib.PDE.HasSpaceTimeWeakGrad.comp_contDiff_of_deriv_le`,
  `PaperLib.PDE.MemBochnerL2H1.comp_contDiff_of_map_zero`,
  `PaperLib.PDE.MemBochnerL2H1.comp_contDiff_of_deriv_le`: space-time $C^1$-Lipschitz weak chain
  rule.

## References

* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
  Springer New York, 2010, doi:10.1007/978-0-387-70914-7.
* L. C. Evans, *Partial Differential Equations*, 2nd ed., American Mathematical Society, 2010,
  doi:10.1090/gsm/019.
* G. M. Lieberman, *Second Order Parabolic Differential Equations*, World Scientific, 1996,
  doi:10.1142/3302.
* T. Roubíček, *Nonlinear Partial Differential Equations with Applications*, 2nd ed.,
  Springer Basel, 2012, doi:10.1007/978-3-0348-0513-1.
* R. E. Showalter, *Monotone Operators in Banach Space and Nonlinear Partial Differential
  Equations*, American Mathematical Society, 2013, doi:10.1090/surv/049.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal

namespace PaperLib.PDE

open TauCeti TauCeti.PDE

/-! ### Private Measure, Support, and Approximation Helpers -/

section Helpers

variable {d : ℕ}

private lemma cyl_volume_eq_prod (T : ℝ) (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    (volume.restrict (Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))))) =
      (volume.restrict (Ioo 0 T)).prod
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]

private lemma lineDeriv_cont_and_cpt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (v : E) :
    Continuous (fun x ↦ lineDeriv ℝ φ x v) ∧
      HasCompactSupport (fun x ↦ lineDeriv ℝ φ x v) := by
  have heq : (fun x ↦ lineDeriv ℝ φ x v) = fun x ↦ fderiv ℝ φ x v :=
    funext fun x ↦ (hφ.differentiable (by simp) x).lineDeriv_eq_fderiv
  rw [heq]
  exact ⟨(hφ.continuous_fderiv (by simp)).clm_apply continuous_const,
    hφc.fderiv_apply (𝕜 := ℝ) v⟩

private lemma memLp_lineDeriv_restrict {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] [BorelSpace E] [IsFiniteMeasureOnCompacts (volume : Measure E)]
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (v : E) (S : Set E) :
    MemLp (fun x ↦ lineDeriv ℝ φ x v) 2 (volume.restrict S) :=
  let ⟨hc, hcp⟩ := lineDeriv_cont_and_cpt hφ hφc v
  (hc.memLp_of_hasCompactSupport (p := 2) hcp).restrict S

private lemma integrable_spaceTime_lineDeriv_mul {T : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : MemLp u 2 (volume.restrict (Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (v : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun p ↦ lineDeriv ℝ φ p (0, v) * u p)
      (volume.restrict (Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))))) :=
  (memLp_lineDeriv_restrict hφ hφc (0, v) _).integrable_mul hu

private lemma integrable_spaceTime_mul_inner {T : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {g : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hg : MemLp g 2 (volume.restrict (Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (v : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun p ↦ φ p * ⟪g p, v⟫_ℝ)
      (volume.restrict (Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))))) :=
  ((hφ.continuous.memLp_of_hasCompactSupport (p := 2) hφc).restrict _).integrable_mul
    (hg.inner_const v)

private lemma lineDeriv_prod_sep {η : ℝ → ℝ} {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hη : ContDiff ℝ ∞ η) (hψ : ContDiff ℝ ∞ ψ) (p : ℝ × EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) :
    lineDeriv ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ η q.1 * ψ q.2) p (0, v) =
      η p.1 * lineDeriv ℝ ψ p.2 v := by
  have h1 : HasFDerivAt (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ η q.1 * ψ q.2)
      (η p.1 • (fderiv ℝ ψ p.2).comp (ContinuousLinearMap.snd ℝ ℝ _) +
        ψ p.2 • (fderiv ℝ η p.1).comp (ContinuousLinearMap.fst ℝ ℝ _)) p :=
    ((hη.differentiable (by simp) p.1).hasFDerivAt.comp p (hasFDerivAt_fst (𝕜 := ℝ))).mul
      ((hψ.differentiable (by simp) p.2).hasFDerivAt.comp p (hasFDerivAt_snd (𝕜 := ℝ)))
  rw [h1.differentiableAt.lineDeriv_eq_fderiv, h1.fderiv,
    (hψ.differentiable (by simp) p.2).lineDeriv_eq_fderiv]
  simp

private lemma hasCompactSupport_prod_sep {η : ℝ → ℝ}
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hηc : HasCompactSupport η)
    (hψc : HasCompactSupport ψ) :
    HasCompactSupport (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ η q.1 * ψ q.2) := by
  refine HasCompactSupport.of_support_subset_isCompact (hηc.isCompact.prod hψc.isCompact) ?_
  intro p hp; rw [Function.mem_support] at hp
  exact ⟨subset_tsupport _ (left_ne_zero_of_mul hp),
    subset_tsupport _ (right_ne_zero_of_mul hp)⟩

private lemma tsupport_prod_sep_subset {η : ℝ → ℝ}
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} :
    tsupport (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ η q.1 * ψ q.2) ⊆
      tsupport η ×ˢ tsupport ψ := by
  refine closure_minimal (fun p hp ↦ ?_) ((isClosed_tsupport η).prod (isClosed_tsupport ψ))
  rw [Function.mem_support] at hp
  exact ⟨subset_tsupport _ (left_ne_zero_of_mul hp),
    subset_tsupport _ (right_ne_zero_of_mul hp)⟩

private lemma ae_slice_ibp_of_sep {T : ℝ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {g : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : MemLp u 2 (volume.restrict (Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    (hg : MemLp g 2 (volume.restrict (Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (v : EuclideanSpace ℝ (Fin d))
    (hsep : ∀ η : ℝ → ℝ,
      ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Ioo 0 T →
      ∫ p in Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (η p.1 * lineDeriv ℝ ψ p.2 v * u p + η p.1 * ψ p.2 * ⟪g p, v⟫_ℝ) = 0) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (lineDeriv ℝ ψ x v * u (t, x) + ψ x * ⟪g (t, x), v⟫_ℝ) = 0 := by
  have hprod := cyl_volume_eq_prod T Ω
  obtain ⟨hψd_cont, hψd_cpt⟩ := lineDeriv_cont_and_cpt hψ hψc v
  let F : ℝ × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun p ↦ lineDeriv ℝ ψ p.2 v * u p + ψ p.2 * ⟪g p, v⟫_ℝ
  have hF_loc : LocallyIntegrableOn
      (fun t ↦ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), F (t, x)) (Ioo 0 T) volume := by
    intro t ht
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_Ioo t ht
    refine ⟨closedBall t (r / 2),
      mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds t (half_pos hr_pos)), ?_⟩
    have hcb : closedBall t (r / 2) ⊆ Ioo 0 T :=
      (closedBall_subset_ball (half_lt_self hr_pos)).trans hr_sub
    have : IsFiniteMeasure (volume.restrict (closedBall t (r / 2))) :=
      isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
    have hu_cb : MemLp u 2 ((volume.restrict (closedBall t (r / 2))).prod
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :=
      (hprod ▸ hu).mono_measure (Measure.prod_mono (Measure.restrict_mono hcb le_rfl) le_rfl)
    have hg_cb : MemLp g 2 ((volume.restrict (closedBall t (r / 2))).prod
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :=
      (hprod ▸ hg).mono_measure (Measure.prod_mono (Measure.restrict_mono hcb le_rfl) le_rfl)
    have h1 := ((hψd_cont.memLp_of_hasCompactSupport (p := 2) hψd_cpt).restrict _).comp_snd
      (μ := volume.restrict (closedBall t (r / 2))) |>.integrable_mul hu_cb
    have h2 := ((hψ.continuous.memLp_of_hasCompactSupport (p := 2) hψc).restrict _).comp_snd
      (μ := volume.restrict (closedBall t (r / 2))) |>.integrable_mul (hg_cb.inner_const v)
    exact (h1.add h2).integral_prod_left
  have hzero := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hF_loc
    fun η hη hηc hηs ↦ by
      have hηF_int : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ η p.1 * F p)
          ((volume.restrict (Ioo 0 T)).prod
            (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) := by
        have h1 : Integrable (fun p ↦ η p.1 * lineDeriv ℝ ψ p.2 v * u p)
            ((volume.restrict (Ioo 0 T)).prod
              (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) := by
          rw [← hprod]
          exact (((hη.continuous.comp continuous_fst).mul
            (hψd_cont.comp continuous_snd)).memLp_of_hasCompactSupport (p := 2)
              (hasCompactSupport_prod_sep hηc hψd_cpt) |>.restrict _).integrable_mul hu
        have h2 : Integrable (fun p ↦ η p.1 * ψ p.2 * ⟪g p, v⟫_ℝ)
            ((volume.restrict (Ioo 0 T)).prod
              (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) := by
          rw [← hprod]
          exact (((hη.continuous.comp continuous_fst).mul
            (hψ.continuous.comp continuous_snd)).memLp_of_hasCompactSupport (p := 2)
              (hasCompactSupport_prod_sep hηc hψc) |>.restrict _).integrable_mul
                (hg.inner_const v)
        have heq : (fun p ↦ η p.1 * F p) =
            fun p ↦ η p.1 * lineDeriv ℝ ψ p.2 v * u p +
              η p.1 * ψ p.2 * ⟪g p, v⟫_ℝ := by
          funext p; dsimp only [F]; ring
        rw [heq]; exact h1.add h2
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
        rw [image_eq_zero_of_notMem_tsupport fun hmem ↦ ht (hηs hmem), zero_smul]]
      have hpull : ∀ t, η t • ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), F (t, x) =
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), η t * F (t, x) := fun t ↦ by
        rw [smul_eq_mul, ← integral_const_mul]
      simp_rw [hpull]
      rw [← integral_prod _ hηF_int, ← hprod]
      refine Eq.trans ?_ (hsep η hη hηc hηs)
      congr 1; funext p; dsimp only [F]; ring
  exact (ae_restrict_iff' isOpen_Ioo.measurableSet).mpr hzero

private lemma exists_countable_c1_dense_testFunctions (U : Opens (EuclideanSpace ℝ (Fin d))) :
    ∃ (seq : ℕ → 𝓓(U, ℝ)),
      ∀ (φ : 𝓓(U, ℝ)), ∃ K : Set (EuclideanSpace ℝ (Fin d)),
        IsCompact K ∧ K ⊆ U ∧ tsupport (φ : EuclideanSpace ℝ (Fin d) → ℝ) ⊆ K ∧
        ∀ ε > 0, ∃ n : ℕ, tsupport (seq n : EuclideanSpace ℝ (Fin d) → ℝ) ⊆ K ∧
          ∀ x, |seq n x - φ x| ≤ ε ∧
            ‖fderiv ℝ (seq n : EuclideanSpace ℝ (Fin d) → ℝ) x -
              fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ≤ ε := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  have : LocallyCompactSpace (U : Set E) := U.isOpen.locallyCompactSpace
  let ex : CompactExhaustion (U : Set E) := CompactExhaustion.choice (U : Set E)
  let Km (m : ℕ) : Set E := Subtype.val '' ex m
  have hKm_cpt (m : ℕ) : IsCompact (Km m) := (ex.isCompact m).image continuous_subtypeVal
  have hKm_sub (m : ℕ) : Km m ⊆ U := by rintro _ ⟨x, -, rfl⟩; exact x.property
  let Y (m : ℕ) := C(Km m, ℝ) × C(Km m, E →L[ℝ] ℝ)
  have (m : ℕ) : CompactSpace (Km m) := isCompact_iff_compactSpace.mp (hKm_cpt m)
  have (m : ℕ) : SecondCountableTopology (Y m) := inferInstance
  let Dm (m : ℕ) := {f : 𝓓(U, ℝ) // tsupport (f : E → ℝ) ⊆ Km m}
  let ι (m : ℕ) (f : Dm m) : Y m :=
    (⟨fun x ↦ f.val x.val, f.val.continuous.comp continuous_subtypeVal⟩,
     ⟨fun x ↦ fderiv ℝ (f.val : E → ℝ) x.val,
       (f.val.contDiff.continuous_fderiv (by simp)).comp continuous_subtypeVal⟩)
  have hsep_m (m : ℕ) : ∃ s : Set (Dm m), s.Countable ∧
      ∀ f : Dm m, ∀ ε > 0, ∃ g ∈ s,
        ∀ x : Km m, |g.val x.val - f.val x.val| ≤ ε ∧
          ‖fderiv ℝ (g.val : E → ℝ) x.val - fderiv ℝ (f.val : E → ℝ) x.val‖ ≤ ε := by
    have : SecondCountableTopology (Set.range (ι m)) := inferInstance
    obtain ⟨t, ht_cnt, ht_dense⟩ := TopologicalSpace.exists_countable_dense (Set.range (ι m))
    have : Countable t := ht_cnt.to_subtype
    choose pick hpick using fun y (_ : y ∈ t) ↦ y.property
    refine ⟨Set.range fun y : t ↦ pick y.val y.property, Set.countable_range _, fun f ε hε ↦ ?_⟩
    obtain ⟨y, hy_ball, hy_t⟩ := ht_dense.inter_open_nonempty _ Metric.isOpen_ball
      ⟨⟨ι m f, ⟨f, rfl⟩⟩, Metric.mem_ball_self hε⟩
    refine ⟨pick y hy_t, ⟨⟨y, hy_t⟩, rfl⟩, fun x ↦ ?_⟩
    have hdist : dist (ι m (pick y hy_t)) (ι m f) < ε := by
      rw [hpick y hy_t]; exact Metric.mem_ball.mp hy_ball
    rw [Prod.dist_eq, max_lt_iff] at hdist
    exact ⟨by simpa [ι, Real.dist_eq] using
        ((ContinuousMap.dist_apply_le_dist x).trans hdist.1.le),
      by simpa [ι, dist_eq_norm] using
        ((ContinuousMap.dist_apply_le_dist x).trans hdist.2.le)⟩
  choose sm hsm_cnt hsm_dense using hsep_m
  let S : Set 𝓓(U, ℝ) := ⋃ m : ℕ, (fun g : Dm m ↦ g.val) '' sm m
  have hS_cnt : S.Countable := Set.countable_iUnion fun m ↦ (hsm_cnt m).image _
  have hS_ne : S.Nonempty := by
    obtain ⟨g, hg, -⟩ := hsm_dense 0 ⟨0, by simp⟩ 1 zero_lt_one
    exact ⟨g.val, Set.mem_iUnion.mpr ⟨0, g, hg, rfl⟩⟩
  obtain ⟨seq, hseq⟩ := hS_cnt.exists_eq_range hS_ne
  refine ⟨seq, fun φ ↦ ?_⟩
  have hK_cpt : IsCompact (Subtype.val ⁻¹' tsupport (φ : E → ℝ) : Set (U : Set E)) :=
    U.isOpen.isOpenEmbedding_subtypeVal.isInducing.isCompact_preimage'
      φ.hasCompactSupport (by simpa using φ.tsupport_subset)
  obtain ⟨s_fin, hs_fin⟩ := hK_cpt.elim_finite_subcover (fun m ↦ interior (ex m))
    (fun _ ↦ isOpen_interior) fun x _ ↦ by
      obtain ⟨m, hm⟩ := ex.exists_mem_nhds x
      exact Set.mem_iUnion.mpr ⟨m, mem_interior_iff_mem_nhds.mpr hm⟩
  let M : ℕ := s_fin.sup id
  have hts_sub : tsupport (φ : E → ℝ) ⊆ Km M := fun x hx ↦ by
    have hxU : x ∈ U := φ.tsupport_subset hx
    have hxmem := hs_fin (show (⟨x, hxU⟩ : (U : Set E)) ∈ _ from hx)
    obtain ⟨m, hm_fin, hxm⟩ := Set.mem_iUnion₂.mp hxmem
    exact ⟨⟨x, hxU⟩, ex.subset (Finset.le_sup (f := id) hm_fin) (interior_subset hxm), rfl⟩
  refine ⟨Km M, hKm_cpt M, hKm_sub M, hts_sub, fun ε hε ↦ ?_⟩
  obtain ⟨g, hg_mem, hg_approx⟩ := hsm_dense M ⟨φ, hts_sub⟩ ε hε
  have hg_in : g.val ∈ S := Set.mem_iUnion.mpr ⟨M, g, hg_mem, rfl⟩
  rw [hseq] at hg_in
  obtain ⟨n, hn⟩ := hg_in
  refine ⟨n, hn ▸ g.property, fun x ↦ ?_⟩
  rw [hn]
  by_cases hx : x ∈ Km M
  · exact hg_approx ⟨x, hx⟩
  · simp [image_eq_zero_of_notMem_tsupport fun h ↦ hx (g.property h),
      image_eq_zero_of_notMem_tsupport fun h ↦ hx (hts_sub h),
      fderiv_of_notMem_tsupport ℝ fun h ↦ hx (g.property h),
      fderiv_of_notMem_tsupport ℝ fun h ↦ hx (hts_sub h), hε.le]

private lemma setIntegral_ibp_zero_of_c1_approx {U : Opens (EuclideanSpace ℝ (Fin d))}
    {S : Set (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure (volume.restrict S)]
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : MemLp u 2 (volume.restrict S)) (hg : MemLp g 2 (volume.restrict S))
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) (φ : 𝓓(U, ℝ))
    (happrox : ∀ δ > 0, ∃ ψ : 𝓓(U, ℝ),
      (∫ x in S, (lineDeriv ℝ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x v * u x +
        ψ x * ⟪g x, v⟫_ℝ)) = 0 ∧
      ∀ x, |ψ x - φ x| ≤ δ ∧
        ‖fderiv ℝ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x -
          fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ≤ δ) :
    ∫ x in S, (lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x v * u x +
      φ x * ⟪g x, v⟫_ℝ) = 0 := by
  have hu_S : IntegrableOn u S volume := hu.integrable one_le_two
  have hg_S : IntegrableOn (fun x ↦ ⟪g x, v⟫_ℝ) S volume :=
    (hg.inner_const v).integrable one_le_two
  refine abs_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (abs_nonneg _))
  rw [zero_add]
  set C := (∫ x in S, |u x|) + (∫ x in S, |⟪g x, v⟫_ℝ|) + 1
  have hC_pos : 0 < C := by
    have h1 : 0 ≤ ∫ x in S, |u x| := integral_nonneg fun _ ↦ abs_nonneg _
    have h2 : 0 ≤ ∫ x in S, |⟪g x, v⟫_ℝ| := integral_nonneg fun _ ↦ abs_nonneg _
    linarith
  obtain ⟨ψ, hψ0, hψ_est⟩ := happrox (ε / C) (div_pos hε hC_pos)
  have hint_φ : IntegrableOn (fun x ↦
      lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x v * u x +
        φ x * ⟪g x, v⟫_ℝ) S volume :=
    ((memLp_lineDeriv_restrict φ.contDiff φ.hasCompactSupport v S).integrable_mul hu).add
      (((φ.continuous.memLp_of_hasCompactSupport (p := 2) φ.hasCompactSupport).restrict
        S).integrable_mul (hg.inner_const v))
  have hint_ψ : IntegrableOn (fun x ↦
      lineDeriv ℝ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x v * u x +
        ψ x * ⟪g x, v⟫_ℝ) S volume :=
    ((memLp_lineDeriv_restrict ψ.contDiff ψ.hasCompactSupport v S).integrable_mul hu).add
      (((ψ.continuous.memLp_of_hasCompactSupport (p := 2) ψ.hasCompactSupport).restrict
        S).integrable_mul (hg.inner_const v))
  have hdiff : ∫ x in S, (lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x v * u x +
        φ x * ⟪g x, v⟫_ℝ) =
      ∫ x in S, ((lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x v -
          lineDeriv ℝ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x v) * u x +
        (φ x - ψ x) * ⟪g x, v⟫_ℝ) := by
    rw [← sub_zero (∫ x in S, _), ← hψ0, ← integral_sub hint_φ hint_ψ]
    congr 1; funext x; ring
  rw [hdiff]
  have hdom : ∀ x,
      |(lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x v -
          lineDeriv ℝ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x v) * u x +
        (φ x - ψ x) * ⟪g x, v⟫_ℝ| ≤
      (ε / C) * (|u x| + |⟪g x, v⟫_ℝ|) := fun x ↦ by
    have h1 : |lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x v -
        lineDeriv ℝ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x v| ≤ ε / C := by
      rw [(φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv,
        (ψ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv, abs_sub_comm]
      have hle := ContinuousLinearMap.le_opNorm
        (fderiv ℝ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x -
          fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x) v
      rw [FunLike.coe_sub, Pi.sub_apply, hv, mul_one] at hle
      exact le_trans (by simpa [Real.norm_eq_abs] using hle) (hψ_est x).2
    have h2 : |φ x - ψ x| ≤ ε / C := by rw [abs_sub_comm]; exact (hψ_est x).1
    calc |(lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x v -
            lineDeriv ℝ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x v) * u x +
          (φ x - ψ x) * ⟪g x, v⟫_ℝ|
        ≤ |(lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x v -
            lineDeriv ℝ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x v) * u x| +
          |(φ x - ψ x) * ⟪g x, v⟫_ℝ| := abs_add_le _ _
      _ = |lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x v -
            lineDeriv ℝ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x v| * |u x| +
          |φ x - ψ x| * |⟪g x, v⟫_ℝ| := by rw [abs_mul, abs_mul]
      _ ≤ (ε / C) * |u x| + (ε / C) * |⟪g x, v⟫_ℝ| := by gcongr
      _ = (ε / C) * (|u x| + |⟪g x, v⟫_ℝ|) := by ring
  have hu_abs : IntegrableOn (fun x ↦ |u x|) S volume := hu_S.norm
  have hg_abs : IntegrableOn (fun x ↦ |⟪g x, v⟫_ℝ|) S volume := hg_S.norm
  have hint_dom : IntegrableOn (fun x ↦ (ε / C) * (|u x| + |⟪g x, v⟫_ℝ|)) S volume :=
    (hu_abs.add hg_abs).const_mul (ε / C)
  calc |∫ x in S, ((lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x v -
          lineDeriv ℝ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x v) * u x +
        (φ x - ψ x) * ⟪g x, v⟫_ℝ)|
      ≤ ∫ x in S, |(lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x v -
          lineDeriv ℝ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x v) * u x +
        (φ x - ψ x) * ⟪g x, v⟫_ℝ| := abs_integral_le_integral_abs
    _ ≤ ∫ x in S, (ε / C) * (|u x| + |⟪g x, v⟫_ℝ|) :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _) hint_dom
          (Eventually.of_forall hdom)
    _ = (ε / C) * ((∫ x in S, |u x|) + ∫ x in S, |⟪g x, v⟫_ℝ|) := by
        rw [integral_const_mul, integral_add hu_abs hg_abs]
    _ ≤ (ε / C) * C :=
        mul_le_mul_of_nonneg_left (by dsimp only [C]; linarith) (div_pos hε hC_pos).le
    _ = ε := div_mul_cancel₀ ε hC_pos.ne'

end Helpers

/-! ### Section 1: Space-Time Cylinder and Spatial Weak Gradient -/

section SpaceTimeWeakGrad

variable {d : ℕ}

/-- The open space-time cylinder `(0, T) × Ω` as an open subset of `ℝ × ℝ^d`. -/
def spaceTimeCylOpens (T : ℝ) (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    Opens (ℝ × EuclideanSpace ℝ (Fin d)) :=
  ⟨Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))), isOpen_Ioo.prod Ω.isOpen⟩

/-- Definitional unfolding of `spaceTimeCylOpens`. -/
theorem spaceTimeCylOpens_def (T : ℝ) (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    (spaceTimeCylOpens T Ω : Set (ℝ × EuclideanSpace ℝ (Fin d))) =
      Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))) := by rfl

/-- Membership characterization for `spaceTimeCylOpens`. -/
@[simp, grind =]
theorem mem_spaceTimeCylOpens (T : ℝ) (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    p ∈ spaceTimeCylOpens T Ω ↔ p.1 ∈ Ioo 0 T ∧ p.2 ∈ Ω := by rfl

/-- `HasSpaceTimeWeakGrad T Ω u g` asserts that `u ∈ L²(Q_T)`, `g ∈ L²(Q_T; ℝ^d)` on
`Q_T = (0, T) × Ω`, and `g` is the distributional spatial gradient of `u` against every smooth
compactly supported test function `φ` with `tsupport φ ⊆ (0, T) × Ω` and every direction
`v ∈ ℝ^d`. -/
def HasSpaceTimeWeakGrad (T : ℝ) (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (g : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  MemLp u 2 (volume.restrict (Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))))) ∧
  MemLp g 2 (volume.restrict (Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))))) ∧
  ∀ (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ),
    ContDiff ℝ ∞ φ → HasCompactSupport φ →
    tsupport φ ⊆ Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))) →
    ∀ v : EuclideanSpace ℝ (Fin d),
      ∫ p in Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (lineDeriv ℝ φ p (0, v) * u p + φ p * ⟪g p, v⟫_ℝ) = 0

/-- Definitional characterization of `HasSpaceTimeWeakGrad`. -/
theorem hasSpaceTimeWeakGrad_def {T : ℝ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {g : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    HasSpaceTimeWeakGrad T Ω u g ↔
      MemLp u 2 (volume.restrict (Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))))) ∧
      MemLp g 2 (volume.restrict (Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))))) ∧
      ∀ (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ),
        ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))) →
        ∀ v : EuclideanSpace ℝ (Fin d),
          ∫ p in Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))),
            (lineDeriv ℝ φ p (0, v) * u p + φ p * ⟪g p, v⟫_ℝ) = 0 := Iff.rfl

/-- Extract `L²(Q_T)` membership of `u` from `HasSpaceTimeWeakGrad`. -/
theorem HasSpaceTimeWeakGrad.memLp_u {T : ℝ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {g : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : HasSpaceTimeWeakGrad T Ω u g) :
    MemLp u 2 (volume.restrict (Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))))) := h.1

/-- Extract `L²(Q_T; ℝ^d)` membership of `g` from `HasSpaceTimeWeakGrad`. -/
theorem HasSpaceTimeWeakGrad.memLp_g {T : ℝ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {g : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : HasSpaceTimeWeakGrad T Ω u g) :
    MemLp g 2 (volume.restrict (Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))))) := h.2.1

/-- Extract the distributional spatial integration-by-parts identity from `HasSpaceTimeWeakGrad`. -/
theorem HasSpaceTimeWeakGrad.integral_eq_zero {T : ℝ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {g : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : HasSpaceTimeWeakGrad T Ω u g) {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (v : EuclideanSpace ℝ (Fin d)) :
    ∫ p in Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))),
      (lineDeriv ℝ φ p (0, v) * u p + φ p * ⟪g p, v⟫_ℝ) = 0 :=
  h.2.2 φ hφ hφc hφs v

/-- Uniqueness a.e. of the space-time weak spatial gradient on `Q_T = (0, T) × Ω`. -/
theorem HasSpaceTimeWeakGrad.ae_eq {T : ℝ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {g₁ g₂ : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h₁ : HasSpaceTimeWeakGrad T Ω u g₁) (h₂ : HasSpaceTimeWeakGrad T Ω u g₂) :
    g₁ =ᵐ[volume.restrict (Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))))] g₂ := by
  have hQ : IsOpen (Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    isOpen_Ioo.prod Ω.isOpen
  have hcoord : ∀ i : Fin d,
      ∀ᵐ p ∂volume.restrict (Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d)))),
        ⟪g₁ p - g₂ p, EuclideanSpace.single i (1 : ℝ)⟫_ℝ = 0 := fun i ↦ by
    let eᵢ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i (1 : ℝ)
    have hloc : LocallyIntegrableOn (fun p ↦ ⟪g₁ p - g₂ p, eᵢ⟫_ℝ)
        (Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d)))) volume :=
      locallyIntegrableOn_of_locallyIntegrable_restrict
        (((h₁.memLp_g.sub h₂.memLp_g).inner_const eᵢ).locallyIntegrable one_le_two)
    have hzero := hQ.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun φ hφ hφc hφs ↦ by
      have hi1 := h₁.integral_eq_zero hφ hφc hφs eᵢ
      have hi2 := h₂.integral_eq_zero hφ hφc hφs eᵢ
      have ha1 := integrable_spaceTime_lineDeriv_mul h₁.memLp_u hφ hφc eᵢ
      have hb1 := integrable_spaceTime_mul_inner h₁.memLp_g hφ hφc eᵢ
      have hb2 := integrable_spaceTime_mul_inner h₂.memLp_g hφ hφc eᵢ
      rw [integral_add ha1 hb1] at hi1; rw [integral_add ha1 hb2] at hi2
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp ↦ by
        rw [image_eq_zero_of_notMem_tsupport fun hmem ↦ hp (hφs hmem), zero_smul]]
      have hsub : (fun p ↦ φ p • ⟪g₁ p - g₂ p, eᵢ⟫_ℝ) =
          fun p ↦ φ p * ⟪g₁ p, eᵢ⟫_ℝ - φ p * ⟪g₂ p, eᵢ⟫_ℝ := by
        funext p; rw [smul_eq_mul, inner_sub_left, mul_sub]
      rw [hsub, integral_sub hb1 hb2]; linarith
    exact (ae_restrict_iff' hQ.measurableSet).mpr hzero
  filter_upwards [ae_all_iff.mpr hcoord] with p hp
  apply sub_eq_zero.mp; ext i
  simpa [EuclideanSpace.inner_single_right] using hp i

/-- Almost-everywhere congruence of `HasSpaceTimeWeakGrad`. -/
theorem HasSpaceTimeWeakGrad.congr_ae {T : ℝ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {u₁ u₂ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {g₁ g₂ : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : HasSpaceTimeWeakGrad T Ω u₁ g₁)
    (hu : u₁ =ᵐ[volume.restrict (Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))))] u₂)
    (hg : g₁ =ᵐ[volume.restrict (Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))))] g₂) :
    HasSpaceTimeWeakGrad T Ω u₂ g₂ := by
  refine ⟨h.memLp_u.ae_eq hu, h.memLp_g.ae_eq hg, fun φ hφ hφc hφs v ↦ ?_⟩
  rw [integral_congr_ae (by filter_upwards [hu, hg] with p hup hgp; rw [← hup, ← hgp])]
  exact h.integral_eq_zero hφ hφc hφs v

/-- Zero has space-time weak gradient zero. -/
theorem hasSpaceTimeWeakGrad_zero (T : ℝ) (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    HasSpaceTimeWeakGrad T Ω 0 0 :=
  ⟨MemLp.zero, MemLp.zero, fun _ _ _ _ _ ↦ by simp⟩

/-- Closure of `HasSpaceTimeWeakGrad` under addition. -/
theorem HasSpaceTimeWeakGrad.add {T : ℝ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {u₁ u₂ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {g₁ g₂ : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h₁ : HasSpaceTimeWeakGrad T Ω u₁ g₁) (h₂ : HasSpaceTimeWeakGrad T Ω u₂ g₂) :
    HasSpaceTimeWeakGrad T Ω (u₁ + u₂) (g₁ + g₂) := by
  refine ⟨h₁.memLp_u.add h₂.memLp_u, h₁.memLp_g.add h₂.memLp_g,
    fun φ hφ hφc hφs v ↦ ?_⟩
  have h1 : Integrable (fun p ↦ lineDeriv ℝ φ p (0, v) * u₁ p + φ p * ⟪g₁ p, v⟫_ℝ)
      (volume.restrict (Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))))) :=
    (integrable_spaceTime_lineDeriv_mul h₁.memLp_u hφ hφc v).add
      (integrable_spaceTime_mul_inner h₁.memLp_g hφ hφc v)
  have h2 : Integrable (fun p ↦ lineDeriv ℝ φ p (0, v) * u₂ p + φ p * ⟪g₂ p, v⟫_ℝ)
      (volume.restrict (Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))))) :=
    (integrable_spaceTime_lineDeriv_mul h₂.memLp_u hφ hφc v).add
      (integrable_spaceTime_mul_inner h₂.memLp_g hφ hφc v)
  have hfun : (fun p ↦ lineDeriv ℝ φ p (0, v) * (u₁ + u₂) p +
        φ p * ⟪(g₁ + g₂) p, v⟫_ℝ) =
      fun p ↦ (lineDeriv ℝ φ p (0, v) * u₁ p + φ p * ⟪g₁ p, v⟫_ℝ) +
        (lineDeriv ℝ φ p (0, v) * u₂ p + φ p * ⟪g₂ p, v⟫_ℝ) := by
    funext p; simp only [Pi.add_apply, inner_add_left]; ring
  rw [hfun, integral_add h1 h2, h₁.integral_eq_zero hφ hφc hφs v,
    h₂.integral_eq_zero hφ hφc hφs v, add_zero]

/-- Closure of `HasSpaceTimeWeakGrad` under scalar multiplication. -/
theorem HasSpaceTimeWeakGrad.smul {T : ℝ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} (c : ℝ)
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {g : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : HasSpaceTimeWeakGrad T Ω u g) :
    HasSpaceTimeWeakGrad T Ω (c • u) (c • g) := by
  refine ⟨h.memLp_u.const_smul c, h.memLp_g.const_smul c, fun φ hφ hφc hφs v ↦ ?_⟩
  have hfun :
      (fun p ↦ lineDeriv ℝ φ p (0, v) * (c • u) p + φ p * ⟪(c • g) p, v⟫_ℝ) =
      fun p ↦ c * (lineDeriv ℝ φ p (0, v) * u p + φ p * ⟪g p, v⟫_ℝ) := by
    funext p; simp only [Pi.smul_apply, smul_eq_mul, real_inner_smul_left]; ring
  rw [hfun, integral_const_mul, h.integral_eq_zero hφ hφc hφs v, mul_zero]

/-- Closure of `HasSpaceTimeWeakGrad` under negation. -/
theorem HasSpaceTimeWeakGrad.neg {T : ℝ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {g : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : HasSpaceTimeWeakGrad T Ω u g) :
    HasSpaceTimeWeakGrad T Ω (-u) (-g) := by
  simpa using h.smul (-1)

/-- Closure of `HasSpaceTimeWeakGrad` under subtraction. -/
theorem HasSpaceTimeWeakGrad.sub {T : ℝ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {u₁ u₂ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {g₁ g₂ : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h₁ : HasSpaceTimeWeakGrad T Ω u₁ g₁) (h₂ : HasSpaceTimeWeakGrad T Ω u₂ g₂) :
    HasSpaceTimeWeakGrad T Ω (u₁ - u₂) (g₁ - g₂) := by
  simpa [sub_eq_add_neg] using h₁.add h₂.neg

/-- On a cylinder of finite measure, every constant function has space-time weak gradient `0`. -/
theorem hasSpaceTimeWeakGrad_const {T : ℝ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hfin : volume (Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d)))) < ⊤) (c : ℝ) :
    HasSpaceTimeWeakGrad T Ω (fun _ ↦ c) 0 := by
  have : IsFiniteMeasure (volume.restrict (Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))))) :=
    isFiniteMeasure_restrict.mpr hfin.ne
  refine ⟨memLp_const c, MemLp.zero, fun φ hφ hφc hφs v ↦ ?_⟩
  have h0 : ∫ p in Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))),
      lineDeriv ℝ φ p (0, v) = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp ↦
      lineDeriv_of_notMem_tsupport (fun hmem ↦ hp (hφs hmem)) (0, v)]
    obtain ⟨hc, hcp⟩ := lineDeriv_cont_and_cpt hφ hφc (0, v)
    have hint : Integrable (fun p ↦ lineDeriv ℝ φ p (0, v))
        (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))) :=
      hc.integrable_of_hasCompactSupport hcp
    rw [Measure.volume_eq_prod, integral_prod _ (by rwa [← Measure.volume_eq_prod])]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun t ↦ ?_)
    let φ' : 𝓓(spaceTimeCylOpens T Ω, ℝ) := ⟨φ, hφ, hφc, hφs⟩
    have hmap : MapsTo Prod.snd
        (spaceTimeCylOpens T Ω : Set (ℝ × EuclideanSpace ℝ (Fin d))) Ω := fun _ hp ↦ hp.2
    let φt : 𝓓(Ω, ℝ) := TestFunction.sliceRight hmap φ' t
    have hslice : ∀ x, lineDeriv ℝ φ (t, x) (0, v) =
        lineDeriv ℝ (φt : EuclideanSpace ℝ (Fin d) → ℝ) x v := fun x ↦ by
      have hφt : HasFDerivAt (fun y ↦ φ (t, y))
          ((fderiv ℝ φ (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ _)) x :=
        (hφ.differentiable (by simp) (t, x)).hasFDerivAt.comp x
          (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x)
      have hfun : (φt : EuclideanSpace ℝ (Fin d) → ℝ) = fun y ↦ φ (t, y) :=
        funext fun y ↦ TestFunction.sliceRight_apply (hO := hmap) φ' t y
      rw [(hφ.differentiable (by simp) (t, x)).lineDeriv_eq_fderiv,
        (φt.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv, hfun, hφt.fderiv]; rfl
    simp_rw [hslice]
    simpa using (hasWeakLineDerivOn_const (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (Ω := Ω) (v := v) (1 : ℝ)).integral_lineDeriv_smul_eq_neg_integral_smul φt
  simp only [Pi.zero_apply, inner_zero_left, mul_zero, add_zero, integral_mul_const, h0, zero_mul]

/-- Membership in the space-time Bochner--Sobolev space `L²((0, T); H¹(Ω))`. -/
def MemBochnerL2H1 (T : ℝ) (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∃ g : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
    HasSpaceTimeWeakGrad T Ω u g

/-- Definitional unfolding of `MemBochnerL2H1`. -/
theorem memBochnerL2H1_iff {T : ℝ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} :
    MemBochnerL2H1 T Ω u ↔ ∃ g, HasSpaceTimeWeakGrad T Ω u g := Iff.rfl

/-- Canonical chosen space-time weak spatial gradient of `u` (defaulting to `0` if
`¬ MemBochnerL2H1 T Ω u`). -/
def spaceTimeWeakGrad (T : ℝ) (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) :
    ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
  let _ := Classical.dec (MemBochnerL2H1 T Ω u)
  if h : MemBochnerL2H1 T Ω u then h.choose else 0

/-- Specification of `spaceTimeWeakGrad` for `u ∈ L²((0, T); H¹(Ω))`. -/
theorem hasSpaceTimeWeakGrad_spaceTimeWeakGrad {T : ℝ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hu : MemBochnerL2H1 T Ω u) :
    HasSpaceTimeWeakGrad T Ω u (spaceTimeWeakGrad T Ω u) := by
  unfold spaceTimeWeakGrad
  rw [dite_eq_left_of_eq_true (eq_true hu)]
  exact hu.choose_spec

/-- Any weak spatial gradient of `u` agrees a.e. on `Q_T` with `spaceTimeWeakGrad T Ω u`. -/
theorem spaceTimeWeakGrad_ae_eq {T : ℝ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {g : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : HasSpaceTimeWeakGrad T Ω u g) :
    spaceTimeWeakGrad T Ω u =ᵐ[volume.restrict
      (Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))))] g :=
  (hasSpaceTimeWeakGrad_spaceTimeWeakGrad ⟨g, h⟩).ae_eq h

end SpaceTimeWeakGrad

/-! ### Section 2: Separable Test Functions and `W^{1,2}(Ω)` Time-Slice Bridge -/

section SliceBridge

variable {d : ℕ}

/-- Characterization of `HasSpaceTimeWeakGrad` via separable product test functions
`η(t) * ψ(x)` with `tsupport η ⊆ (0, T)` and `tsupport ψ ⊆ Ω`. -/
theorem hasSpaceTimeWeakGrad_iff_sep {T : ℝ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {g : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    HasSpaceTimeWeakGrad T Ω u g ↔
      MemLp u 2 (volume.restrict (Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))))) ∧
      MemLp g 2 (volume.restrict (Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))))) ∧
      ∀ (η : ℝ → ℝ) (ψ : EuclideanSpace ℝ (Fin d) → ℝ),
        ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Ioo 0 T →
        ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
        ∀ v : EuclideanSpace ℝ (Fin d),
          ∫ p in Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))),
            (η p.1 * lineDeriv ℝ ψ p.2 v * u p + η p.1 * ψ p.2 * ⟪g p, v⟫_ℝ) = 0 := by
  constructor
  · intro h
    refine ⟨h.memLp_u, h.memLp_g, fun η ψ hη hηc hηs hψ hψc hψs v ↦ ?_⟩
    have hsep := h.integral_eq_zero (φ := fun q ↦ η q.1 * ψ q.2)
      ((hη.comp contDiff_fst).mul (hψ.comp contDiff_snd))
      (hasCompactSupport_prod_sep hηc hψc)
      (tsupport_prod_sep_subset.trans (prod_mono hηs hψs)) v
    refine Eq.trans ?_ hsep
    congr 1; funext p; rw [lineDeriv_prod_sep hη hψ p v]
  · rintro ⟨hu, hg, hsep⟩
    refine ⟨hu, hg, fun φ hφ hφc hφs v ↦ ?_⟩
    let Q : Opens (ℝ × EuclideanSpace ℝ (Fin d)) := spaceTimeCylOpens T Ω
    let I : Opens ℝ := ⟨Ioo 0 T, isOpen_Ioo⟩
    have hQeq : (Q : Set (ℝ × EuclideanSpace ℝ (Fin d))) =
        (I : Set ℝ) ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))) := rfl
    have hloc_u : LocallyIntegrableOn u Q volume :=
      locallyIntegrableOn_of_locallyIntegrable_restrict (hu.locallyIntegrable one_le_two)
    have hloc_gv : LocallyIntegrableOn (fun p ↦ ⟪g p, v⟫_ℝ) Q volume :=
      locallyIntegrableOn_of_locallyIntegrable_restrict
        ((hg.inner_const v).locallyIntegrable one_le_two)
    let Tu : 𝓓(Q, ℝ) →L[ℝ] ℝ :=
      (TestFunction.integralAgainstBilinCLM (n := ⊤) (ContinuousLinearMap.mul ℝ ℝ)
        (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))) u).comp
        (TestFunction.lineDerivCLM (k := ⊤) ℝ (0, v))
    let Tg : 𝓓(Q, ℝ) →L[ℝ] ℝ :=
      TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.mul ℝ ℝ)
        (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))) (fun p ↦ ⟪g p, v⟫_ℝ)
    have hTu_apply (f : 𝓓(Q, ℝ)) :
        Tu f = ∫ p in Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))),
          lineDeriv ℝ (f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) p (0, v) * u p := by
      simp only [Tu, ContinuousLinearMap.comp_apply,
        TestFunction.integralAgainstBilinCLM_eq_integral hloc_u,
        ContinuousLinearMap.mul_apply', TestFunction.lineDerivCLM_apply_of_le le_top]
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp ↦ by
        rw [lineDeriv_of_notMem_tsupport (fun hmem ↦ hp (f.tsupport_subset hmem)) (0, v),
          zero_mul]).symm
    have hTg_apply (f : 𝓓(Q, ℝ)) :
        Tg f = ∫ p in Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))),
          f p * ⟪g p, v⟫_ℝ := by
      simp only [Tg, TestFunction.integralAgainstBilinCLM_eq_integral hloc_gv,
        ContinuousLinearMap.mul_apply']
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp ↦ by
        rw [image_eq_zero_of_notMem_tsupport fun hmem ↦ hp (f.tsupport_subset hmem),
          zero_mul]).symm
    have hsum_eq : Tu + Tg = 0 := by
      refine TestFunction.ext_prodSMulCLM hQeq fun ψ η ↦ ?_
      change Tu _ + Tg _ = 0
      rw [hTu_apply, hTg_apply, ← integral_add
        (integrable_spaceTime_lineDeriv_mul hu
          (TestFunction.prodSMulCLM ψ hQeq.symm.subset η).contDiff
          (TestFunction.prodSMulCLM ψ hQeq.symm.subset η).hasCompactSupport v)
        (integrable_spaceTime_mul_inner hg
          (TestFunction.prodSMulCLM ψ hQeq.symm.subset η).contDiff
          (TestFunction.prodSMulCLM ψ hQeq.symm.subset η).hasCompactSupport v)]
      have hcoe : (⇑(TestFunction.prodSMulCLM ψ hQeq.symm.subset η) :
            ℝ × EuclideanSpace ℝ (Fin d) → ℝ) = fun p ↦ η p.1 * ψ p.2 := by
        funext p; simp [TestFunction.prodSMulCLM_apply, smul_eq_mul, mul_comm]
      refine Eq.trans ?_ (hsep η ψ η.contDiff η.hasCompactSupport η.tsupport_subset
        ψ.contDiff ψ.hasCompactSupport ψ.tsupport_subset v)
      congr 1; funext p; rw [hcoe, lineDeriv_prod_sep η.contDiff ψ.contDiff p v]
    let φ' : 𝓓(Q, ℝ) := ⟨φ, hφ, hφc, hφs⟩
    have hval := congrArg (fun L : 𝓓(Q, ℝ) →L[ℝ] ℝ ↦ L φ') hsum_eq
    change Tu φ' + Tg φ' = 0 at hval
    rw [hTu_apply, hTg_apply] at hval
    rw [integral_add (integrable_spaceTime_lineDeriv_mul hu hφ hφc v)
      (integrable_spaceTime_mul_inner hg hφ hφc v)]
    exact hval

/-- **Time-slice characterization of `HasSpaceTimeWeakGrad`**:
`HasSpaceTimeWeakGrad T Ω u g` holds iff `u ∈ L²(Q_T)`, `g ∈ L²(Q_T; ℝ^d)`, and for a.e.
`t ∈ (0, T)`, the spatial slice `x ↦ u (t, x)` is represented by `w : W1p volume Ω 2` whose
weak gradient agrees a.e. on `Ω` with `x ↦ g (t, x)`. -/
theorem hasSpaceTimeWeakGrad_iff_ae_w1p {T : ℝ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {g : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    HasSpaceTimeWeakGrad T Ω u g ↔
      MemLp u 2 (volume.restrict (Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))))) ∧
      MemLp g 2 (volume.restrict (Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))))) ∧
      ∀ᵐ t ∂volume.restrict (Ioo 0 T),
        ∃ w : W1p volume Ω 2,
          W1p.value w =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
            (fun x ↦ u (t, x)) ∧
          W1p.gradient w =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
            (fun x ↦ g (t, x)) := by
  have hprod := cyl_volume_eq_prod T Ω
  rw [hasSpaceTimeWeakGrad_iff_sep]
  constructor
  · rintro ⟨hu, hg, hsep⟩
    refine ⟨hu, hg, ?_⟩
    have hu_slice := (hprod ▸ hu).ae_memLp_prod_right
    have hg_slice := (hprod ▸ hg).ae_memLp_prod_right
    obtain ⟨seq, hseq⟩ := exists_countable_c1_dense_testFunctions Ω
    have hall : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ (n : ℕ) (i : Fin d),
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          (lineDeriv ℝ (seq n : EuclideanSpace ℝ (Fin d) → ℝ) x
              (EuclideanSpace.single i (1 : ℝ)) * u (t, x) +
            seq n x * ⟪g (t, x), EuclideanSpace.single i (1 : ℝ)⟫_ℝ) = 0 :=
      ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun i ↦
        ae_slice_ibp_of_sep hu hg (seq n).contDiff (seq n).hasCompactSupport _
          fun η hη hηc hηs ↦ hsep η (seq n) hη hηc hηs (seq n).contDiff
            (seq n).hasCompactSupport (seq n).tsupport_subset _
    filter_upwards [hu_slice, hg_slice, hall] with t hut hgt htall
    have hweak : HasWeakFDerivOn volume Ω (fun x ↦ u (t, x))
        (fun x ↦ innerSL ℝ (g (t, x))) := by
      have hloc_u : LocallyIntegrableOn (fun x ↦ u (t, x)) Ω volume :=
        locallyIntegrableOn_of_locallyIntegrable_restrict (hut.locallyIntegrable one_le_two)
      refine (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.hasWeakFDerivOn_of_forall hloc_u
        fun i ↦ ?_
      have heᵢ : (EuclideanSpace.basisFun (Fin d) ℝ).toBasis i =
          EuclideanSpace.single i (1 : ℝ) := by simp [EuclideanSpace.basisFun_apply]
      rw [heᵢ, hasWeakLineDerivOn_iff_testFunction]
      let eᵢ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i (1 : ℝ)
      refine ⟨inferInstance, hloc_u, locallyIntegrableOn_of_locallyIntegrable_restrict
        ((hgt.inner_const eᵢ).locallyIntegrable one_le_two |>.congr
          (Eventually.of_forall fun x ↦ by
            dsimp only [eᵢ]; rw [innerSL_apply_apply, real_inner_comm])), fun φ ↦ ?_⟩
      obtain ⟨K, hK_cpt, hK_sub, hφ_sub, happrox⟩ := hseq φ
      have : IsFiniteMeasure (volume.restrict K) :=
        isFiniteMeasure_restrict.mpr hK_cpt.measure_lt_top.ne
      have huK := hut.mono_measure (Measure.restrict_mono hK_sub le_rfl)
      have hgK := hgt.mono_measure (Measure.restrict_mono hK_sub le_rfl)
      have hsum0 : ∫ x in K,
          (lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x eᵢ * u (t, x) +
            (φ : EuclideanSpace ℝ (Fin d) → ℝ) x * ⟪g (t, x), eᵢ⟫_ℝ) = 0 := by
        refine setIntegral_ibp_zero_of_c1_approx huK hgK (by simp [eᵢ]) φ fun δ hδ ↦ ?_
        obtain ⟨n, hn_sub, hn_est⟩ := happrox δ hδ
        refine ⟨seq n, ?_, hn_est⟩
        have hK_eq_Ω : ∫ x in K,
            (lineDeriv ℝ (seq n : EuclideanSpace ℝ (Fin d) → ℝ) x eᵢ * u (t, x) +
              seq n x * ⟪g (t, x), eᵢ⟫_ℝ) =
            ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
              (lineDeriv ℝ (seq n : EuclideanSpace ℝ (Fin d) → ℝ) x eᵢ * u (t, x) +
                seq n x * ⟪g (t, x), eᵢ⟫_ℝ) := by
          rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxK ↦ by
              rw [lineDeriv_of_notMem_tsupport (fun h ↦ hxK (hn_sub h)) eᵢ,
                image_eq_zero_of_notMem_tsupport (fun h ↦ hxK (hn_sub h))]; simp,
            setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxΩ ↦ by
              rw [lineDeriv_of_notMem_tsupport (fun h ↦ hxΩ (hK_sub (hn_sub h))) eᵢ,
                image_eq_zero_of_notMem_tsupport (fun h ↦ hxΩ (hK_sub (hn_sub h)))]; simp]
        rw [hK_eq_Ω]; exact htall n i
      have h1 : ∫ x, lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x eᵢ • u (t, x) =
          ∫ x in K, lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x eᵢ * u (t, x) :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          rw [lineDeriv_of_notMem_tsupport (fun h ↦ hx (hφ_sub h)) eᵢ, smul_eq_mul,
            zero_mul]).symm
      have h2 : ∫ x, (φ : EuclideanSpace ℝ (Fin d) → ℝ) x • innerSL ℝ (g (t, x)) eᵢ =
          ∫ x in K, (φ : EuclideanSpace ℝ (Fin d) → ℝ) x * ⟪g (t, x), eᵢ⟫_ℝ := by
        have heq : (fun x ↦ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x •
              innerSL ℝ (g (t, x)) eᵢ) =
            fun x ↦ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x * ⟪g (t, x), eᵢ⟫_ℝ := by
          funext x; rw [smul_eq_mul, innerSL_apply_apply, real_inner_comm]
        rw [heq]
        exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hφ_sub h)), zero_mul]).symm
      have hint1 : Integrable
          (fun x ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x eᵢ * u (t, x))
          (volume.restrict K) :=
        (memLp_lineDeriv_restrict φ.contDiff φ.hasCompactSupport eᵢ K).integrable_mul huK
      have hint2 : Integrable
          (fun x ↦ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x * ⟪g (t, x), eᵢ⟫_ℝ)
          (volume.restrict K) :=
        ((φ.continuous.memLp_of_hasCompactSupport (p := 2)
          φ.hasCompactSupport).restrict K).integrable_mul (hgK.inner_const eᵢ)
      rw [integral_add hint1 hint2] at hsum0
      rw [h1, h2]; linarith
    refine ⟨W1p.mk (hut.toLp _) (hgt.toLp _)
      ((hweak.congr_ae hut.coeFn_toLp.symm).congr_ae_deriv
        (hgt.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])),
      by rw [W1p.value_mk]; exact hut.coeFn_toLp,
      by rw [W1p.gradient_mk]; exact hgt.coeFn_toLp⟩
  · rintro ⟨hu, hg, hslice⟩
    refine ⟨hu, hg, fun η ψ hη hηc _ hψ hψc hψs v ↦ ?_⟩
    let ψ' : 𝓓(Ω, ℝ) := ⟨ψ, hψ, hψc, hψs⟩
    obtain ⟨hψd_cont, hψd_cpt⟩ := lineDeriv_cont_and_cpt hψ hψc v
    have hint1 : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        η p.1 * lineDeriv ℝ ψ p.2 v * u p)
        (volume.restrict (Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))))) :=
      (((hη.continuous.comp continuous_fst).mul
        (hψd_cont.comp continuous_snd)).memLp_of_hasCompactSupport (p := 2)
        (hasCompactSupport_prod_sep hηc hψd_cpt) |>.restrict _).integrable_mul hu
    have hint2 : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        η p.1 * ψ p.2 * ⟪g p, v⟫_ℝ)
        (volume.restrict (Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))))) :=
      (((hη.continuous.comp continuous_fst).mul
        (hψ.continuous.comp continuous_snd)).memLp_of_hasCompactSupport (p := 2)
        (hasCompactSupport_prod_sep hηc hψc) |>.restrict _).integrable_mul (hg.inner_const v)
    rw [hprod, integral_prod _ (hprod ▸ hint1.add hint2)]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hslice] with t ht
    rcases ht with ⟨w, hwv, hwg⟩
    have hpull : (fun x ↦ η t * lineDeriv ℝ ψ x v * u (t, x) +
          η t * ψ x * ⟪g (t, x), v⟫_ℝ) =
        fun x ↦ η t * (lineDeriv ℝ ψ x v * u (t, x) + ψ x * ⟪g (t, x), v⟫_ℝ) := by
      funext x; ring
    rw [hpull, integral_const_mul]
    have hcongr : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (lineDeriv ℝ ψ x v * u (t, x) + ψ x * ⟪g (t, x), v⟫_ℝ) =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          (lineDeriv ℝ (ψ' : EuclideanSpace ℝ (Fin d) → ℝ) x v *
              Sobolev1JetLp.value (w : Sobolev1JetLp volume Ω 2) x +
            ψ' x * Sobolev1JetLp.candidateWeakFDeriv (w : Sobolev1JetLp volume Ω 2) x v) := by
      refine integral_congr_ae ?_
      filter_upwards [hwv, hwg] with x hxv hxg
      rw [Sobolev1JetLp.candidateWeakFDeriv_apply, ← W1p.value_coe, ← W1p.gradient_coe,
        hxv, hxg, real_inner_comm]; rfl
    rw [hcongr, (mem_w1pSubmodule_iff (w : Sobolev1JetLp volume Ω 2)).mp w.property ψ' v, mul_zero,
      Pi.zero_apply]

end SliceBridge

/-! ### Section 3: Mixed Homogeneous Dirichlet Bochner--Sobolev Space `L²((0, T); V)` -/

section MixedDirichlet

variable {d : ℕ}

/-- Membership in the mixed homogeneous Dirichlet Bochner--Sobolev space `L²((0, T); V)` where
`V = scalarMixedDirichletSubmodule hd hΩ ΓD = H¹(Ω, Γ_D) ⊆ H¹(Ω)`. -/
def MemBochnerL2V (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ΓD : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  MemBochnerL2H1 T Ω u ∧
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ∀ w : W1p volume Ω 2,
        W1p.value w =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
          (fun x ↦ u (t, x)) →
        w ∈ scalarMixedDirichletSubmodule hd hΩ ΓD

/-- Definitional unfolding of `MemBochnerL2V`. -/
theorem memBochnerL2V_def {hd : 0 < d} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {ΓD : Set (EuclideanSpace ℝ (Fin d))} {T : ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} :
    MemBochnerL2V hd hΩ ΓD T u ↔
      MemBochnerL2H1 T Ω u ∧
        ∀ᵐ t ∂volume.restrict (Ioo 0 T),
          ∀ w : W1p volume Ω 2,
            W1p.value w =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
              (fun x ↦ u (t, x)) →
            w ∈ scalarMixedDirichletSubmodule hd hΩ ΓD := Iff.rfl

/-- Characterization of `MemBochnerL2V` in terms of `HasSpaceTimeWeakGrad` and time-slice
membership in `scalarMixedDirichletSubmodule hd hΩ ΓD`. -/
theorem memBochnerL2V_iff {hd : 0 < d} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {ΓD : Set (EuclideanSpace ℝ (Fin d))} {T : ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} :
    MemBochnerL2V hd hΩ ΓD T u ↔
      ∃ g : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
        HasSpaceTimeWeakGrad T Ω u g ∧
        ∀ᵐ t ∂volume.restrict (Ioo 0 T),
          ∃ w ∈ scalarMixedDirichletSubmodule hd hΩ ΓD,
            W1p.value w =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
              (fun x ↦ u (t, x)) ∧
            W1p.gradient w =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
              (fun x ↦ g (t, x)) := by
  constructor
  · rintro ⟨⟨g, hg⟩, htr⟩
    refine ⟨g, hg, ?_⟩
    obtain ⟨-, -, hslice⟩ := hasSpaceTimeWeakGrad_iff_ae_w1p.mp hg
    filter_upwards [hslice, htr] with t htw ht
    rcases htw with ⟨w, hwv, hwg⟩
    exact ⟨w, ht w hwv, hwv, hwg⟩
  · rintro ⟨g, hg, hslice⟩
    refine ⟨⟨g, hg⟩, ?_⟩
    filter_upwards [hslice] with t ht w hwv
    rcases ht with ⟨w₀, hw₀V, hw₀v, -⟩
    have heq : w = w₀ := W1p.ext_value (Lp.ext (hwv.trans hw₀v.symm))
    rwa [heq]

/-- Every member of `L²((0, T); V)` lies in `L²((0, T); H¹(Ω))`. -/
theorem MemBochnerL2V.memBochnerL2H1 {hd : 0 < d} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {ΓD : Set (EuclideanSpace ℝ (Fin d))} {T : ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (h : MemBochnerL2V hd hΩ ΓD T u) :
    MemBochnerL2H1 T Ω u := h.1

/-- For almost every time slice, every `W^{1,2}(Ω)` representative of `u(t, ·)` lies in
`scalarMixedDirichletSubmodule hd hΩ ΓD`. -/
theorem MemBochnerL2V.ae_mem {hd : 0 < d} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {ΓD : Set (EuclideanSpace ℝ (Fin d))} {T : ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (h : MemBochnerL2V hd hΩ ΓD T u) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ∀ w : W1p volume Ω 2,
        W1p.value w =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
          (fun x ↦ u (t, x)) →
        w ∈ scalarMixedDirichletSubmodule hd hΩ ΓD := h.2

/-- Zero belongs to `L²((0, T); V)`. -/
theorem memBochnerL2V_zero (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ΓD : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ) :
    MemBochnerL2V hd hΩ ΓD T 0 := by
  refine ⟨⟨0, hasSpaceTimeWeakGrad_zero T Ω⟩, Eventually.of_forall fun _ w hw ↦ ?_⟩
  have hval0 : W1p.value (0 : W1p volume Ω 2) = 0 := map_zero _
  have hw0 : w = 0 := W1p.ext_value (Lp.ext (by
    rw [hval0]; exact hw.trans (Lp.coeFn_zero ℝ 2 _).symm))
  rw [hw0]; exact Submodule.zero_mem _

/-- Almost-everywhere congruence of `MemBochnerL2V`. -/
theorem MemBochnerL2V.congr_ae {hd : 0 < d} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {ΓD : Set (EuclideanSpace ℝ (Fin d))} {T : ℝ}
    {u₁ u₂ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (h : MemBochnerL2V hd hΩ ΓD T u₁)
    (hu : u₁ =ᵐ[volume.restrict (Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))))] u₂) :
    MemBochnerL2V hd hΩ ΓD T u₂ := by
  obtain ⟨g, hg, htr⟩ := memBochnerL2V_iff.mp h
  have hu_ae := Measure.ae_ae_of_ae_prod (cyl_volume_eq_prod T Ω ▸ hu)
  refine memBochnerL2V_iff.mpr ⟨g, hg.congr_ae hu EventuallyEq.rfl, ?_⟩
  filter_upwards [htr, hu_ae] with t ht htu
  rcases ht with ⟨w, hwV, hwv, hwg⟩
  exact ⟨w, hwV, hwv.trans htu, hwg⟩

/-- Closure of `MemBochnerL2V` under addition. -/
theorem MemBochnerL2V.add {hd : 0 < d} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {ΓD : Set (EuclideanSpace ℝ (Fin d))} {T : ℝ}
    {u₁ u₂ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (h₁ : MemBochnerL2V hd hΩ ΓD T u₁) (h₂ : MemBochnerL2V hd hΩ ΓD T u₂) :
    MemBochnerL2V hd hΩ ΓD T (u₁ + u₂) := by
  obtain ⟨g₁, hg₁, ht₁⟩ := memBochnerL2V_iff.mp h₁
  obtain ⟨g₂, hg₂, ht₂⟩ := memBochnerL2V_iff.mp h₂
  refine memBochnerL2V_iff.mpr ⟨g₁ + g₂, hg₁.add hg₂, ?_⟩
  filter_upwards [ht₁, ht₂] with t h1t h2t
  rcases h1t with ⟨w₁, hw₁V, hw₁v, hw₁g⟩
  rcases h2t with ⟨w₂, hw₂V, hw₂v, hw₂g⟩
  refine ⟨w₁ + w₂, Submodule.add_mem _ hw₁V hw₂V, ?_, ?_⟩
  · filter_upwards [W1p.value_add_ae w₁ w₂, hw₁v, hw₂v] with x hx h1 h2
    rw [hx, Pi.add_apply, h1, h2]; rfl
  · have hgadd : ⇑(W1p.gradient (w₁ + w₂)) =ᵐ[volume.restrict (Ω : Set _)]
        ⇑(W1p.gradient w₁) + ⇑(W1p.gradient w₂) := by
      rw [map_add]; exact Lp.coeFn_add (W1p.gradient w₁) (W1p.gradient w₂)
    filter_upwards [hgadd, hw₁g, hw₂g] with x hx h1 h2
    rw [hx, Pi.add_apply, h1, h2]; rfl

/-- Closure of `MemBochnerL2V` under scalar multiplication. -/
theorem MemBochnerL2V.smul {hd : 0 < d} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {ΓD : Set (EuclideanSpace ℝ (Fin d))} {T : ℝ} (c : ℝ)
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (h : MemBochnerL2V hd hΩ ΓD T u) :
    MemBochnerL2V hd hΩ ΓD T (c • u) := by
  obtain ⟨g, hg, ht⟩ := memBochnerL2V_iff.mp h
  refine memBochnerL2V_iff.mpr ⟨c • g, hg.smul c, ?_⟩
  filter_upwards [ht] with t ht'
  rcases ht' with ⟨w, hwV, hwv, hwg⟩
  refine ⟨c • w, Submodule.smul_mem _ c hwV, ?_, ?_⟩
  · filter_upwards [W1p.value_smul_ae c w, hwv] with x hx h1
    rw [hx, Pi.smul_apply, h1]; rfl
  · have hgsmul : ⇑(W1p.gradient (c • w)) =ᵐ[volume.restrict (Ω : Set _)]
        c • ⇑(W1p.gradient w) := by
      rw [map_smul]
      exact Lp.coeFn_smul c (W1p.gradient w)
    filter_upwards [hgsmul, hwg] with x hx h1
    rw [hx, Pi.smul_apply, h1]; rfl

/-- Closure of `MemBochnerL2V` under negation. -/
theorem MemBochnerL2V.neg {hd : 0 < d} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {ΓD : Set (EuclideanSpace ℝ (Fin d))} {T : ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (h : MemBochnerL2V hd hΩ ΓD T u) :
    MemBochnerL2V hd hΩ ΓD T (-u) := by
  simpa using h.smul (-1)

/-- Closure of `MemBochnerL2V` under subtraction. -/
theorem MemBochnerL2V.sub {hd : 0 < d} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {ΓD : Set (EuclideanSpace ℝ (Fin d))} {T : ℝ}
    {u₁ u₂ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (h₁ : MemBochnerL2V hd hΩ ΓD T u₁) (h₂ : MemBochnerL2V hd hΩ ΓD T u₂) :
    MemBochnerL2V hd hΩ ΓD T (u₁ - u₂) := by
  simpa [sub_eq_add_neg] using h₁.add h₂.neg

end MixedDirichlet

/-! ### Section 4: Space-Time `C¹`-Lipschitz Weak Chain Rule -/

section ChainRule

variable {d : ℕ}

/-- **Space-time `C¹`-Lipschitz weak chain rule (vanishing at `0`)**: if
`HasSpaceTimeWeakGrad T Ω u g`, `f ∈ C¹(ℝ)` has derivative bounded by `M : ℝ≥0`, and
`f 0 = 0`, then `f ∘ u` has space-time weak gradient `(deriv f ∘ u) • g` on `(0, T) × Ω`. -/
theorem HasSpaceTimeWeakGrad.comp_contDiff_of_map_zero {T : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {g : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : HasSpaceTimeWeakGrad T Ω u g) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {M : ℝ≥0}
    (hM : ∀ r, ‖deriv f r‖₊ ≤ M) (hf0 : f 0 = 0) :
    HasSpaceTimeWeakGrad T Ω (f ∘ u) (fun p ↦ deriv f (u p) • g p) := by
  obtain ⟨hu, hg, hslice⟩ := hasSpaceTimeWeakGrad_iff_ae_w1p.mp h
  have hlip : LipschitzWith M f :=
    lipschitzWith_of_nnNorm_deriv_le (hf.differentiable one_ne_zero) hM
  have hcont_df : Continuous (deriv f) := (contDiff_one_iff_deriv.mp hf).2
  have hfu : MemLp (f ∘ u) 2
      (volume.restrict (Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))))) :=
    hlip.comp_memLp hf0 hu
  have hfg : MemLp (fun p ↦ deriv f (u p) • g p) 2
      (volume.restrict (Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d))))) := by
    refine MemLp.of_le (hg.const_smul (M : ℝ))
      ((hcont_df.comp_aestronglyMeasurable hu.aestronglyMeasurable).smul hg.aestronglyMeasurable)
      (Eventually.of_forall fun p ↦ ?_)
    have hb : ‖deriv f (u p)‖ ≤ (M : ℝ) := by simpa [← NNReal.coe_le_coe] using hM (u p)
    rw [norm_smul, Pi.smul_apply, norm_smul, Real.norm_of_nonneg M.coe_nonneg]
    exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)
  refine hasSpaceTimeWeakGrad_iff_ae_w1p.mpr ⟨hfu, hfg, ?_⟩
  filter_upwards [hslice] with t ht
  rcases ht with ⟨w, hwv, hwg⟩
  refine ⟨W1p.contDiffComp ENNReal.ofNat_ne_top hf hM hf0 w, ?_, ?_⟩
  · filter_upwards [W1p.value_contDiffComp_ae ENNReal.ofNat_ne_top hf hM hf0 w, hwv] with x hx hv
    rw [hx, hv]; rfl
  · filter_upwards [W1p.gradient_contDiffComp_ae ENNReal.ofNat_ne_top hf hM hf0 w, hwv, hwg]
      with x hx hv hg'
    rw [hx, hv, hg']

/-- **Space-time `C¹`-Lipschitz weak chain rule (finite-measure cylinder)**: on a finite-measure
cylinder, if `HasSpaceTimeWeakGrad T Ω u g`, `f ∈ C¹(ℝ)`, and `∀ r, |deriv f r| ≤ M`, then
`f ∘ u` has space-time weak gradient `(deriv f ∘ u) • g` (without requiring `f 0 = 0`). -/
theorem HasSpaceTimeWeakGrad.comp_contDiff_of_deriv_le {T : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {g : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : HasSpaceTimeWeakGrad T Ω u g)
    (hfin : volume (Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d)))) < ⊤)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {M : ℝ} (hM : ∀ r, |deriv f r| ≤ M) :
    HasSpaceTimeWeakGrad T Ω (f ∘ u) (fun p ↦ deriv f (u p) • g p) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  let f₀ : ℝ → ℝ := fun r ↦ f r - f 0
  have hf₀ : ContDiff ℝ 1 f₀ := hf.sub contDiff_const
  have hderiv : ∀ r, deriv f₀ r = deriv f r := fun r ↦ by simp [f₀]
  have hM' : ∀ r, ‖deriv f₀ r‖₊ ≤ M.toNNReal := fun r ↦ by
    rw [hderiv r, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, Real.coe_toNNReal M hM0]
    exact hM r
  have hadd := (h.comp_contDiff_of_map_zero hf₀ hM' (sub_self (f 0))).add
    (hasSpaceTimeWeakGrad_const hfin (f 0))
  have hfu : (f₀ ∘ u + fun _ ↦ f 0) = f ∘ u := by funext p; simp [f₀]
  have hfg : ((fun p ↦ deriv f₀ (u p) • g p) + 0) = fun p ↦ deriv f (u p) • g p := by
    funext p; simp [hderiv]
  rwa [hfu, hfg] at hadd

/-- `MemBochnerL2H1` is stable under composition with `C¹`-Lipschitz functions vanishing at `0`. -/
theorem MemBochnerL2H1.comp_contDiff_of_map_zero {T : ℝ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (h : MemBochnerL2H1 T Ω u)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {M : ℝ≥0} (hM : ∀ r, ‖deriv f r‖₊ ≤ M)
    (hf0 : f 0 = 0) : MemBochnerL2H1 T Ω (f ∘ u) :=
  let ⟨_, hg⟩ := h; ⟨_, hg.comp_contDiff_of_map_zero hf hM hf0⟩

/-- `MemBochnerL2H1` on a finite-measure cylinder is stable under composition with `C¹`-Lipschitz
functions. -/
theorem MemBochnerL2H1.comp_contDiff_of_deriv_le {T : ℝ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (h : MemBochnerL2H1 T Ω u)
    (hfin : volume (Ioo 0 T ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin d)))) < ⊤)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {M : ℝ} (hM : ∀ r, |deriv f r| ≤ M) :
    MemBochnerL2H1 T Ω (f ∘ u) :=
  let ⟨_, hg⟩ := h; ⟨_, hg.comp_contDiff_of_deriv_le hfin hf hM⟩

end ChainRule

end PaperLib.PDE
