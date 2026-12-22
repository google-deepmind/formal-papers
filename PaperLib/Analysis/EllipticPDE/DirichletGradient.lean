module

public import PaperLib.Analysis.EllipticPDE.DirichletOperator

import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.Trace.OddReflection
import TauCeti.Analysis.Sobolev.Wkp.Extension
import TauCeti.Analysis.Sobolev.Wkp.Interpolation
import TauCeti.Analysis.Sobolev.Wkp.Leibniz
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Global Gradient Interpolation on `ZeroTraceW2p` for Bounded `C^{1,1}` Domains

This module proves:

* `TauCeti.PDE.DirichletW2p.lpNorm_le_sum_restrict_of_subset_biUnion`: subadditivity of `lpNorm`
  over a finite measurable cover (via pointwise indicator domination and Minkowski's inequality).
* `TauCeti.PDE.DirichletW2p.exists_grad_interp_zeroTrace`: global `ε`-interpolation inequality
  `‖∇u‖_p ≤ ε ‖D²u‖_p + C(ε) ‖u‖_p` for all `u ∈ W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` on a bounded
  `C^{1,1}` domain `Ω ⊆ ℝⁿ`.
-/

public section

noncomputable section

open MeasureTheory Metric Set TopologicalSpace Filter InnerProductSpace
open scoped ENNReal NNReal ContDiff Gradient RealInnerProductSpace

namespace TauCeti.PDE.DirichletW2p

/-! ### Finite-cover `Lᵖ` norm subadditivity -/

section CoverSubadditivity

private lemma eLpNorm_finset_sum_le' {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {ι : Type*} (t : Finset ι) (g : ι → E → ℝ) :
    eLpNorm (fun x ↦ ∑ i ∈ t, g i x) p μ ≤ ∑ i ∈ t, eLpNorm (g i) p μ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (eLpNorm_add_le (Fact.out : 1 ≤ p)).trans (add_le_add le_rfl ih)

/-- Subadditivity of `lpNorm` over a finite measurable cover of `Ω`:
if `Ω ⊆ ⋃ i ∈ s, S i` with `S i` measurable and `f ∈ Lᵖ(Ω)`, then
`lpNorm f p (μ.restrict Ω) ≤ ∑ i ∈ s, lpNorm f p (μ.restrict (Ω ∩ S i))`. -/
theorem lpNorm_le_sum_restrict_of_subset_biUnion {E F : Type*} [MeasurableSpace E]
    [NormedAddCommGroup F] {μ : Measure E} {p : ℝ≥0∞} [Fact (1 ≤ p)] {ι : Type*}
    (s : Finset ι) {Ω : Set E} {S : ι → Set E} (hΩ : MeasurableSet Ω)
    (hS : ∀ i ∈ s, MeasurableSet (S i)) (hcov : Ω ⊆ ⋃ i ∈ s, S i)
    {f : E → F} (hf : MemLp f p (μ.restrict Ω)) :
    lpNorm f p (μ.restrict Ω) ≤ ∑ i ∈ s, lpNorm f p (μ.restrict (Ω ∩ S i)) := by
  have hpt : ∀ᵐ x ∂μ.restrict Ω,
      ‖f x‖ ≤ ∑ i ∈ s, (S i).indicator (fun y ↦ ‖f y‖) x := by
    filter_upwards [ae_restrict_mem hΩ] with x hx
    obtain ⟨i₀, hi₀s, hi₀⟩ := mem_iUnion₂.1 (hcov hx)
    have hsingle : (S i₀).indicator (fun y ↦ ‖f y‖) x = ‖f x‖ := indicator_of_mem hi₀ _
    rw [← hsingle]
    exact Finset.single_le_sum (fun i _ ↦ indicator_nonneg (fun _ _ ↦ norm_nonneg _) x) hi₀s
  have hsum_eLp : eLpNorm f p (μ.restrict Ω) ≤
      ∑ i ∈ s, eLpNorm f p (μ.restrict (Ω ∩ S i)) := by
    calc eLpNorm f p (μ.restrict Ω)
        ≤ eLpNorm (fun x ↦ ∑ i ∈ s, (S i).indicator (fun y ↦ ‖f y‖) x) p (μ.restrict Ω) :=
          eLpNorm_mono_ae_real hf.aestronglyMeasurable hpt
      _ ≤ ∑ i ∈ s, eLpNorm ((S i).indicator (fun y ↦ ‖f y‖)) p (μ.restrict Ω) :=
          eLpNorm_finset_sum_le' s _
      _ = ∑ i ∈ s, eLpNorm f p (μ.restrict (Ω ∩ S i)) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [eLpNorm_indicator_eq_eLpNorm_restrict (hS i hi).nullMeasurableSet,
            Measure.restrict_restrict (hS i hi), inter_comm,
            eLpNorm_norm _ (hf.aestronglyMeasurable.mono_measure
              (Measure.restrict_mono inter_subset_left le_rfl))]
  have hfin : ∀ i ∈ s, eLpNorm f p (μ.restrict (Ω ∩ S i)) ≠ ⊤ := fun i _ ↦
    (hf.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)).eLpNorm_ne_top
  rw [← toReal_eLpNorm]
  calc (eLpNorm f p (μ.restrict Ω)).toReal
      ≤ (∑ i ∈ s, eLpNorm f p (μ.restrict (Ω ∩ S i))).toReal :=
        ENNReal.toReal_mono (ENNReal.sum_ne_top.2 hfin) hsum_eLp
    _ = ∑ i ∈ s, lpNorm f p (μ.restrict (Ω ∩ S i)) := by
        rw [ENNReal.toReal_sum hfin]
        simp only [toReal_eLpNorm]

end CoverSubadditivity

/-! ### Global gradient interpolation on `ZeroTraceW2p` -/

section GradientInterpolation

/-- Polymorphic half-space gradient interpolation via odd reflection across `{x.fst = 0}`. -/
private lemma norm_gradient_le_of_halfSpace_zeroTrace {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    (w : Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) p 2)
    (hw0 : Wkp.firstOrder 1 w ∈ w1p0Submodule volume (normalHalfSpace (E := E) 0) p)
    {δ : ℝ} (hδ : 0 < δ) :
    ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 w)‖ ≤
      2 * δ * ‖Wkp.iteratedGradient 1 w‖ +
        2 * (Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) ^ 2 / δ * ‖Wkp.value 2 w‖ := by
  let H : Opens (WithLp 2 (ℝ × E)) := normalHalfSpace (E := E) 0
  have hH_m : MeasurableSet (H : Set (WithLp 2 (ℝ × E))) := H.isOpen.measurableSet
  have htop : (volume : Measure (WithLp 2 (ℝ × E))).restrict
      ((⊤ : Opens (WithLp 2 (ℝ × E))) : Set (WithLp 2 (ℝ × E))) = volume := by
    rw [Opens.coe_top, Measure.restrict_univ]
  obtain ⟨w_odd, hval_odd, hhess_odd⟩ := Wkp.exists_value_ae_eq_sub_comp_normalReflection w hw0
  have hmp_ref : MeasurePreserving (normalReflection E 0) volume volume :=
    measurePreserving_normalReflection 0
  have hres_val : (Wkp.value 2 (Wkp.restrictL (le_top : H ≤ ⊤) 2 w_odd) : _ → ℝ)
      =ᵐ[volume.restrict (H : Set _)] Wkp.value 2 w := by
    filter_upwards [Wkp.value_restrictL_ae (le_top : H ≤ ⊤) 2 w_odd,
      ae_restrict_of_ae hval_odd, ae_restrict_mem hH_m] with z h1 h2 hz
    have hnot : normalReflection E 0 z ∉ (H : Set _) := by
      rw [SetLike.mem_coe, normalReflection_mem_normalHalfSpace_iff]
      exact ((mem_normalHalfSpace 0 z).1 hz).not_gt
    rw [h1, h2, indicator_of_mem hz, indicator_of_notMem hnot, sub_zero]
  have hres_eq : Wkp.restrictL (le_top : H ≤ ⊤) 2 w_odd = w :=
    Wkp.ext 2 (Lp.ext hres_val)
  have hgrad_le : ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 w)‖ ≤
      ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 w_odd)‖ := by
    have hlo : Wkp.lowerOrder 1 (Wkp.restrictL (le_top : H ≤ ⊤) 2 w_odd) =
        Wkp.restrictL (le_top : H ≤ ⊤) 1 (Wkp.lowerOrder 1 w_odd) :=
      Wkp.lowerOrder_restrictL (le_top : H ≤ ⊤) 1 w_odd
    have hgrad_ae : (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 w) : _ → _)
        =ᵐ[volume.restrict (H : Set _)] Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 w_odd) := by
      rw [← hres_eq, hlo]
      exact Wkp.iteratedGradient_restrictL_ae (le_top : H ≤ ⊤) 0 (Wkp.lowerOrder 1 w_odd)
    rw [Lp.norm_eq_lpNorm_of_ae_eq hgrad_ae]
    exact lpNorm_le_norm_of_ae_eq_of_le (by rw [htop]; exact Measure.restrict_le_self)
      Filter.EventuallyEq.rfl
  have hval_le : ‖Wkp.value 2 w_odd‖ ≤ 2 * ‖Wkp.value 2 w‖ := by
    have hind_m : MemLp ((H : Set _).indicator (Wkp.value 2 w)) p volume :=
      (memLp_indicator_iff_restrict hH_m.nullMeasurableSet).2 (Lp.memLp _)
    have href_m : MemLp (((H : Set _).indicator (Wkp.value 2 w)) ∘ normalReflection E 0)
        p volume := hind_m.comp_measurePreserving hmp_ref
    have hind_norm : (eLpNorm ((H : Set _).indicator (Wkp.value 2 w)) p volume).toReal =
        ‖Wkp.value 2 w‖ := by
      rw [eLpNorm_indicator_eq_eLpNorm_restrict hH_m.nullMeasurableSet, Lp.norm_def]
    have href_norm : (eLpNorm (((H : Set _).indicator (Wkp.value 2 w)) ∘ normalReflection E 0)
          p volume).toReal = ‖Wkp.value 2 w‖ := by
      rw [eLpNorm_comp_measurePreserving hind_m.aestronglyMeasurable hmp_ref, hind_norm]
    have hsub_le : eLpNorm (Wkp.value 2 w_odd) p volume ≤
        eLpNorm ((H : Set _).indicator (Wkp.value 2 w)) p volume +
          eLpNorm (((H : Set _).indicator (Wkp.value 2 w)) ∘ normalReflection E 0) p volume := by
      rw [eLpNorm_congr_ae hval_odd]
      exact eLpNorm_sub_le (Fact.out : 1 ≤ p)
    have htop_val : eLpNorm (Wkp.value 2 w_odd : WithLp 2 (ℝ × E) → ℝ) p
        ((volume : Measure (WithLp 2 (ℝ × E))).restrict
          ((⊤ : Opens (WithLp 2 (ℝ × E))) : Set (WithLp 2 (ℝ × E)))) =
        eLpNorm (Wkp.value 2 w_odd : WithLp 2 (ℝ × E) → ℝ) p volume :=
      congrArg (fun ν ↦ eLpNorm (Wkp.value 2 w_odd : WithLp 2 (ℝ × E) → ℝ) p ν) htop
    rw [Lp.norm_def, htop_val]
    calc (eLpNorm (Wkp.value 2 w_odd) p volume).toReal
        ≤ (eLpNorm ((H : Set _).indicator (Wkp.value 2 w)) p volume +
            eLpNorm (((H : Set _).indicator (Wkp.value 2 w)) ∘ normalReflection E 0)
              p volume).toReal :=
          ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hind_m.eLpNorm_ne_top, href_m.eLpNorm_ne_top⟩)
            hsub_le
      _ = 2 * ‖Wkp.value 2 w‖ := by
          rw [ENNReal.toReal_add hind_m.eLpNorm_ne_top href_m.eLpNorm_ne_top,
            hind_norm, href_norm]
          ring
  have hhess_le : ‖Wkp.iteratedGradient 1 w_odd‖ ≤ 2 * ‖Wkp.iteratedGradient 1 w‖ := by
    let R := normalLinearReflection E
    let g_ind := (H : Set _).indicator (Wkp.iteratedGradient 1 w)
    let g_ref := g_ind ∘ normalReflection E 0
    have hind_m : MemLp g_ind p volume :=
      (memLp_indicator_iff_restrict hH_m.nullMeasurableSet).2 (Lp.memLp _)
    have href_m : MemLp g_ref p volume := hind_m.comp_measurePreserving hmp_ref
    have hpt : ∀ᵐ x ∂volume, ‖Wkp.iteratedGradient 1 w_odd x‖ ≤ ‖g_ind x‖ + ‖g_ref x‖ := by
      filter_upwards [hhess_odd] with x hx
      rw [hx]
      refine (norm_sub_le _ _).trans (add_le_add_right ?_ _)
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun ξ ↦ ?_
      change ‖R (g_ref x (R ξ))‖ ≤ _
      rw [R.norm_map]
      exact (ContinuousLinearMap.le_opNorm _ (R ξ)).trans_eq (by rw [R.norm_map])
    have hind_norm : (eLpNorm (fun x ↦ ‖g_ind x‖) p volume).toReal =
        ‖Wkp.iteratedGradient 1 w‖ := by
      rw [eLpNorm_norm _ hind_m.aestronglyMeasurable,
        eLpNorm_indicator_eq_eLpNorm_restrict hH_m.nullMeasurableSet, Lp.norm_def]
    have href_norm : (eLpNorm (fun x ↦ ‖g_ref x‖) p volume).toReal =
        ‖Wkp.iteratedGradient 1 w‖ := by
      rw [eLpNorm_norm _ href_m.aestronglyMeasurable,
        eLpNorm_comp_measurePreserving hind_m.aestronglyMeasurable hmp_ref,
        eLpNorm_indicator_eq_eLpNorm_restrict hH_m.nullMeasurableSet, Lp.norm_def]
    have haesm_odd : AEStronglyMeasurable (Wkp.iteratedGradient 1 w_odd) volume :=
      (Lp.aestronglyMeasurable (Wkp.iteratedGradient 1 w_odd)).mono_measure (le_of_eq htop.symm)
    have hsum_le : eLpNorm (Wkp.iteratedGradient 1 w_odd) p volume ≤
        eLpNorm (fun x ↦ ‖g_ind x‖) p volume + eLpNorm (fun x ↦ ‖g_ref x‖) p volume :=
      (eLpNorm_mono_ae_real haesm_odd hpt).trans (eLpNorm_add_le (Fact.out : 1 ≤ p))
    have htop_hess : eLpNorm (Wkp.iteratedGradient 1 w_odd :
          WithLp 2 (ℝ × E) → IteratedGradient (WithLp 2 (ℝ × E)) 1) p
        ((volume : Measure (WithLp 2 (ℝ × E))).restrict
          ((⊤ : Opens (WithLp 2 (ℝ × E))) : Set (WithLp 2 (ℝ × E)))) =
        eLpNorm (Wkp.iteratedGradient 1 w_odd :
          WithLp 2 (ℝ × E) → IteratedGradient (WithLp 2 (ℝ × E)) 1) p volume :=
      congrArg (fun ν ↦ eLpNorm (Wkp.iteratedGradient 1 w_odd :
        WithLp 2 (ℝ × E) → IteratedGradient (WithLp 2 (ℝ × E)) 1) p ν) htop
    rw [Lp.norm_def, htop_hess]
    calc (eLpNorm (Wkp.iteratedGradient 1 w_odd) p volume).toReal
        ≤ (eLpNorm (fun x ↦ ‖g_ind x‖) p volume +
            eLpNorm (fun x ↦ ‖g_ref x‖) p volume).toReal :=
          ENNReal.toReal_mono
            (ENNReal.add_ne_top.2 ⟨hind_m.norm.eLpNorm_ne_top, href_m.norm.eLpNorm_ne_top⟩) hsum_le
      _ = 2 * ‖Wkp.iteratedGradient 1 w‖ := by
          rw [ENNReal.toReal_add hind_m.norm.eLpNorm_ne_top href_m.norm.eLpNorm_ne_top,
            hind_norm, href_norm]
          ring
  have hint := Wkp.norm_iteratedGradient_lowerOrder_le hp_top w_odd hδ
  have hcoef : 0 ≤ (Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) ^ 2 / δ := by positivity
  calc ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 w)‖
      ≤ ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 w_odd)‖ := hgrad_le
    _ ≤ δ * ‖Wkp.iteratedGradient 1 w_odd‖ +
          (Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) ^ 2 / δ * ‖Wkp.value 2 w_odd‖ := hint
    _ ≤ δ * (2 * ‖Wkp.iteratedGradient 1 w‖) +
          (Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) ^ 2 / δ * (2 * ‖Wkp.value 2 w‖) := by gcongr
    _ = _ := by ring

private lemma exists_local_grad_interp_interior {n : ℕ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ (Omega : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ (S : Set (EuclideanSpace ℝ (Fin n))) (K : ℝ),
      IsOpen S ∧ x₀ ∈ S ∧ 0 ≤ K ∧
      ∀ (δ : ℝ), 0 < δ →
        ∀ u : ZeroTraceW2p (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega p,
          lpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u.val)) p
              (volume.restrict ((Omega : Set _) ∩ S)) ≤
            K * δ * (‖Wkp.iteratedGradient 1 u.val‖ +
              ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u.val)‖ + ‖Wkp.value 2 u.val‖) +
            (K / δ) * ‖Wkp.value 2 u.val‖ := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 Omega.isOpen x₀ hx₀
  have hr2 : 0 < r / 2 := half_pos hr
  obtain ⟨ζ, hζ_cd, hζ_range, hζ_one, hζ_cpt, hζ_supp⟩ :=
    (isCompact_closedBall x₀ (r / 2)).exists_contDiff_cutoff isOpen_ball
      (closedBall_subset_ball (half_lt_self hr))
  obtain ⟨M₁, M₂, hM₁0, hM₂0, hζ_abs, hζ_g, hζ_h⟩ :=
    exists_cutoff_second_deriv_bounds hζ_cd hζ_range hζ_cpt
  let K : ℝ := max (max 1 (max (2 * M₁) M₂)) ((n : ℝ) ^ 2)
  refine ⟨ball x₀ (r / 2), K, isOpen_ball, mem_ball_self hr2, by positivity,
    fun δ hδ u ↦ ?_⟩
  have hcut := Wkp.lpNorm_gradient_le_of_cutoff hp_top (u := u.val)
    (S := ball x₀ (r / 2)) isOpen_ball hζ_cd hζ_cpt (hζ_supp.trans hball)
    hζ_abs (fun x hx ↦ interior_subset (hζ_one (ball_subset_closedBall hx)))
    hζ_g hζ_h hδ
  rw [finrank_euclideanSpace_fin] at hcut
  have hmono : lpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u.val)) p
      (volume.restrict ((Omega : Set _) ∩ ball x₀ (r / 2))) ≤
      lpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u.val)) p
        (volume.restrict (ball x₀ (r / 2))) := by
    rw [← toReal_eLpNorm, ← toReal_eLpNorm]
    exact ENNReal.toReal_mono
      (((Lp.memLp (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u.val))).mono_measure
        (Measure.restrict_mono ((ball_subset_closedBall.trans
          (closedBall_subset_ball (half_lt_self hr))).trans hball) le_rfl)).eLpNorm_ne_top)
      (eLpNorm_mono_measure _ (Measure.restrict_mono inter_subset_right le_rfl))
  have hK1 : (1 : ℝ) ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hKM1 : 2 * M₁ ≤ K := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hKM2 : M₂ ≤ K := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hKn : (n : ℝ) ^ 2 ≤ K := le_max_right _ _
  have h1 : ‖Wkp.iteratedGradient 1 u.val‖ +
      (2 * M₁ * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u.val)‖ + M₂ * ‖Wkp.value 2 u.val‖) ≤
      K * (‖Wkp.iteratedGradient 1 u.val‖ +
        ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u.val)‖ + ‖Wkp.value 2 u.val‖) := by
    nlinarith [norm_nonneg (Wkp.iteratedGradient 1 u.val),
      norm_nonneg (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u.val)),
      norm_nonneg (Wkp.value 2 u.val)]
  have h2 : (n : ℝ) ^ 2 / δ * ‖Wkp.value 2 u.val‖ ≤ (K / δ) * ‖Wkp.value 2 u.val‖ := by gcongr
  have h3 : δ * (‖Wkp.iteratedGradient 1 u.val‖ +
      (2 * M₁ * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u.val)‖ + M₂ * ‖Wkp.value 2 u.val‖)) ≤
      K * δ * (‖Wkp.iteratedGradient 1 u.val‖ +
        ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u.val)‖ + ‖Wkp.value 2 u.val‖) := by
    calc _ ≤ δ * (K * (‖Wkp.iteratedGradient 1 u.val‖ +
          ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u.val)‖ + ‖Wkp.value 2 u.val‖)) :=
          mul_le_mul_of_nonneg_left h1 hδ.le
      _ = _ := by ring
  linarith

private lemma exists_local_grad_interp_boundary {n : ℕ} (hn : 0 < n)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤)
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC11Domain hn (Omega : Set (EuclideanSpace ℝ (Fin n))))
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀_fr : x₀ ∈ frontier (Omega : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ (S : Set (EuclideanSpace ℝ (Fin n))) (K : ℝ),
      IsOpen S ∧ x₀ ∈ S ∧ 0 ≤ K ∧
      ∀ (δ : ℝ), 0 < δ →
        ∀ u : ZeroTraceW2p (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega p,
          lpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u.val)) p
              (volume.restrict ((Omega : Set _) ∩ S)) ≤
            K * δ * (‖Wkp.iteratedGradient 1 u.val‖ +
              ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u.val)‖ + ‖Wkp.value 2 u.val‖) +
            (K / δ) * ‖Wkp.value 2 u.val‖ := by
  obtain ⟨ch⟩ := exists_c11Chart hn hΩ hx₀_fr
  let y₀ := ch.Φ x₀
  have hy₀V : y₀ ∈ (ch.V : Set (EuclideanSpace ℝ (Fin n))) := ch.mapsTo_Φ ch.mem_U
  obtain ⟨r, hr, hballV⟩ := Metric.isOpen_iff.1 ch.V.isOpen y₀ hy₀V
  have hr2 : 0 < r / 2 := half_pos hr
  obtain ⟨ζ, hζ_cd, hζ_range, hζ_one, hζ_cpt, hζ_supp⟩ :=
    (isCompact_closedBall y₀ (r / 2)).exists_contDiff_cutoff isOpen_ball
      (closedBall_subset_ball (half_lt_self hr))
  obtain ⟨M₁, M₂, hM₁0, hM₂0, hζ_abs, hζ_g, hζ_h⟩ :=
    exists_cutoff_second_deriv_bounds hζ_cd hζ_range hζ_cpt
  let B : Opens (EuclideanSpace ℝ (Fin n)) := ⟨ball y₀ (r / 2), isOpen_ball⟩
  have hBV : (B : Set (EuclideanSpace ℝ (Fin n))) ⊆ (ch.V : Set _) :=
    (ball_subset_closedBall.trans (closedBall_subset_ball (half_lt_self hr))).trans hballV
  let S : Set (EuclideanSpace ℝ (Fin n)) := ch.U ∩ ch.Φ ⁻¹' B
  have hS_open : IsOpen S :=
    ch.contDiffOn_Φ.continuousOn.isOpen_inter_preimage ch.U.isOpen B.isOpen
  have hx₀S : x₀ ∈ S := ⟨ch.mem_U, show ch.Φ x₀ ∈ ball y₀ (r / 2) from mem_ball_self hr2⟩
  let fac : ℝ := ch.c⁻¹ ^ (1 / p).toReal
  have hfac0 : 0 ≤ fac := Real.rpow_nonneg (inv_nonneg.2 ch.c_pos.le) _
  have hK0 : 0 ≤ (ch.K : ℝ) := ch.K.coe_nonneg
  let A_H : ℝ := (n : ℝ) ^ 2 * fac * ch.L ^ 2
  let A_G : ℝ := (n : ℝ) ^ 2 * fac * (ch.K : ℝ) + 2 * M₁ * (ch.L * fac)
  let A_V : ℝ := M₂ * fac
  let C_rev : ℝ := ch.L * fac
  have hC_rev0 : 0 ≤ C_rev := mul_nonneg ch.L_pos.le hfac0
  let K : ℝ := max (2 * C_rev * max A_H (max A_G A_V)) (2 * C_rev * (n : ℝ) ^ 2 * fac)
  have hK_nn : 0 ≤ K := le_trans (by positivity) (le_max_right _ _)
  have hsubF : (ch.flatSlice : Set (EuclideanSpace ℝ (Fin n))) ⊆ upperHalfSpace hn :=
    fun _ hy ↦ hy.1
  have hF_m : MeasurableSet (ch.flatSlice : Set (EuclideanSpace ℝ (Fin n))) :=
    ch.flatSlice.isOpen.measurableSet
  refine ⟨S, K, hS_open, hx₀S, hK_nn, fun δ hδ u ↦ ?_⟩
  obtain ⟨v, hv_u, hv_val_n, hv_grad_n, hv_hess_n, hrev⟩ :=
    c11Chart_pullback_wkp2_bounds ch hp hp_top u.val
  have hrev_grad := (hrev B hBV).1
  obtain ⟨w, hw0, hw_val⟩ := exists_flat_wkp2_cutoff_zeroTrace ch hp_top u.val
    (mem_zeroTraceW2pSubmodule.1 u.property) v hv_u hζ_cd hζ_cpt (hζ_supp.trans hballV)
  obtain ⟨v_loc, hv_loc⟩ := Wkp.exists_value_ae_eq_mul_of_hasCompactSupport 2 hζ_cd hζ_cpt v
  have hKV : (upperHalfSpace hn : Set (EuclideanSpace ℝ (Fin n))) ∩ tsupport ζ ⊆
      (ch.flatSlice : Set (EuclideanSpace ℝ (Fin n))) :=
    fun y hy ↦ ⟨hy.1, hballV (hζ_supp hy.2)⟩
  have hv_loc_zero : ∀ᵐ y ∂volume.restrict ch.flatSlice,
      y ∉ tsupport ζ → Wkp.value 2 v_loc y = 0 := by
    filter_upwards [hv_loc] with y hy hyK
    rw [hy, image_eq_zero_of_notMem_tsupport hyK, zero_mul]
  have hw_ind : (Wkp.value 2 w : _ → ℝ) =ᵐ[volume.restrict (upperHalfSpace hn)]
      (ch.flatSlice : Set (EuclideanSpace ℝ (Fin n))).indicator (Wkp.value 2 v_loc) := by
    filter_upwards [hw_val,
      ae_restrict_of_ae ((ae_restrict_iff' hF_m).1 hv_loc)] with y h1 h2
    rw [h1]
    by_cases hy : y ∈ (ch.flatSlice : Set (EuclideanSpace ℝ (Fin n)))
    · simp only [indicator_of_mem hy, h2 hy]
    · simp only [indicator_of_notMem hy]
  have hgrad_HB : lpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 v)) p
      (volume.restrict ((upperHalfSpace hn : Set _) ∩ B)) ≤
      ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 w)‖ := by
    have hvloc_grad := Wkp.iteratedGradient_zero_ae_eq_of_value_ae_eq_mul
      (u := Wkp.lowerOrder 1 v) (w := Wkp.lowerOrder 1 v_loc) hζ_cd
      (by simpa only [Wkp.value_succ] using hv_loc)
    have hw_grad := Wkp.iteratedGradient_ae_eq_indicator_of_isClosed (V := upperHalfSpace hn)
      (isClosed_tsupport ζ) hKV 0 (u := Wkp.lowerOrder 1 v_loc) (w := Wkp.lowerOrder 1 w)
      (by simpa only [Wkp.value_succ] using hv_loc_zero)
      (by simpa only [Wkp.value_succ] using hw_ind)
    have hHB_sub_F : (upperHalfSpace hn : Set (EuclideanSpace ℝ (Fin n))) ∩
        (B : Set (EuclideanSpace ℝ (Fin n))) ⊆
        (ch.flatSlice : Set (EuclideanSpace ℝ (Fin n))) :=
      fun y hy ↦ ⟨hy.1, hBV hy.2⟩
    have hHB_open : IsOpen ((upperHalfSpace hn : Set (EuclideanSpace ℝ (Fin n))) ∩
        (B : Set (EuclideanSpace ℝ (Fin n)))) :=
      (upperHalfSpace hn).isOpen.inter B.isOpen
    have hae_eq : (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 v) : _ → _)
        =ᵐ[volume.restrict ((upperHalfSpace hn : Set _) ∩ B)]
        Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 w) := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hHB_sub_F hvloc_grad,
        ae_restrict_of_ae_restrict_of_subset inter_subset_left hw_grad,
        ae_restrict_mem hHB_open.measurableSet] with y h1 h2 hy
      have hev : ζ =ᶠ[nhds y] fun _ ↦ 1 :=
        Filter.eventually_of_mem (B.isOpen.mem_nhds hy.2)
          fun z hz ↦ interior_subset (hζ_one (ball_subset_closedBall hz))
      have hζ1 : ζ y = 1 := interior_subset (hζ_one (ball_subset_closedBall hy.2))
      rw [h2, indicator_of_mem (hHB_sub_F hy), h1, hζ1, hev.gradient_eq, gradient_fun_const]
      simp
    exact lpNorm_le_norm_of_ae_eq_of_le (Measure.restrict_mono inter_subset_left le_rfl) hae_eq
  have hw_val_le : ‖Wkp.value 2 w‖ ≤ ‖Wkp.value 2 v‖ := by
    have hpt : ∀ᵐ y ∂volume.restrict (upperHalfSpace hn),
        ‖Wkp.value 2 w y‖ ≤
          ‖(ch.flatSlice : Set (EuclideanSpace ℝ (Fin n))).indicator (Wkp.value 2 v) y‖ := by
      filter_upwards [hw_val] with y hy
      rw [hy]
      by_cases hyF : y ∈ (ch.flatSlice : Set (EuclideanSpace ℝ (Fin n)))
      · rw [indicator_of_mem hyF, indicator_of_mem hyF, norm_mul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (hζ_abs y)
      · simp [indicator_of_notMem hyF]
    have hind_m : MemLp
        ((ch.flatSlice : Set (EuclideanSpace ℝ (Fin n))).indicator (Wkp.value 2 v)) p
        (volume.restrict (upperHalfSpace hn)) := by
      rw [memLp_indicator_iff_restrict hF_m.nullMeasurableSet, Measure.restrict_restrict hF_m,
        inter_eq_left.2 hsubF]
      exact Lp.memLp (Wkp.value 2 v)
    have hind_eLp : eLpNorm
        ((ch.flatSlice : Set (EuclideanSpace ℝ (Fin n))).indicator (Wkp.value 2 v)) p
        (volume.restrict (upperHalfSpace hn)) =
        eLpNorm (Wkp.value 2 v) p (volume.restrict ch.flatSlice) := by
      rw [eLpNorm_indicator_eq_eLpNorm_restrict hF_m.nullMeasurableSet,
        Measure.restrict_restrict hF_m, inter_eq_left.2 hsubF]
    rw [Lp.norm_def, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
      ((eLpNorm_mono_ae_real (Lp.aestronglyMeasurable _) hpt).trans_eq
        (by rw [eLpNorm_norm _ hind_m.aestronglyMeasurable, hind_eLp]))
  have hw_hess_le : ‖Wkp.iteratedGradient 1 w‖ ≤
      ‖Wkp.iteratedGradient 1 v‖ +
        (2 * M₁ * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 v)‖ + M₂ * ‖Wkp.value 2 v‖) := by
    have hw_hess := Wkp.iteratedGradient_ae_eq_indicator_of_isClosed (V := upperHalfSpace hn)
      (isClosed_tsupport ζ) hKV 1 hv_loc_zero hw_ind
    have hnorm_w_eq : ‖Wkp.iteratedGradient 1 w‖ = ‖Wkp.iteratedGradient 1 v_loc‖ := by
      rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hw_hess,
        eLpNorm_indicator_eq_eLpNorm_restrict hF_m.nullMeasurableSet,
        Measure.restrict_restrict hF_m, inter_eq_left.2 hsubF]
    rw [hnorm_w_eq]
    exact Wkp.norm_iteratedGradient_one_le_of_value_ae_eq_mul hζ_cd hζ_abs hζ_g hζ_h hv_loc
  let e := splitFirstEquiv hn
  let H_sp := WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))
  let H : Opens H_sp := normalHalfSpace 0
  have hHV : (H : Set H_sp) = e.symm ⁻¹' (upperHalfSpace hn : Set _) := by
    ext z
    rw [mem_preimage, preimage_normalHalfSpace_splitFirstEquiv hn, mem_preimage,
      e.apply_symm_apply]
  let wH := wkp2CompLinearIsometry e.symm hHV w
  have hwH0 : Wkp.firstOrder 1 wH ∈ w1p0Submodule volume H p :=
    (wkp2CompLinearIsometry_firstOrder_mem_w1p0_iff e.symm hHV w).2 hw0
  have hfin : Module.finrank ℝ H_sp = n := by
    rw [← e.toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]
  have hw_interp := norm_gradient_le_of_halfSpace_zeroTrace hp_top wH hwH0 hδ
  rw [hfin, wkp2CompLinearIsometry_norm_gradient, wkp2CompLinearIsometry_norm_hessian,
    wkp2CompLinearIsometry_norm_value] at hw_interp
  have hD2w_u : ‖Wkp.iteratedGradient 1 w‖ ≤
      A_H * ‖Wkp.iteratedGradient 1 u.val‖ +
      A_G * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u.val)‖ +
      A_V * ‖Wkp.value 2 u.val‖ := by
    have h1 : 2 * M₁ * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 v)‖ ≤
        2 * M₁ * (ch.L * fac * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u.val)‖) := by gcongr
    have h2 : M₂ * ‖Wkp.value 2 v‖ ≤ M₂ * (fac * ‖Wkp.value 2 u.val‖) := by gcongr
    dsimp only [A_H, A_G, A_V, fac] at *
    linarith
  have hval_u : ‖Wkp.value 2 w‖ ≤ fac * ‖Wkp.value 2 u.val‖ := hw_val_le.trans hv_val_n
  have hstep : ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 w)‖ ≤
      2 * δ * (A_H * ‖Wkp.iteratedGradient 1 u.val‖ +
        A_G * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u.val)‖ +
        A_V * ‖Wkp.value 2 u.val‖) +
      2 * (n : ℝ) ^ 2 / δ * (fac * ‖Wkp.value 2 u.val‖) := by
    have hcoef : 0 ≤ 2 * (n : ℝ) ^ 2 / δ := by positivity
    calc ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 w)‖
        ≤ 2 * δ * ‖Wkp.iteratedGradient 1 w‖ +
            2 * (n : ℝ) ^ 2 / δ * ‖Wkp.value 2 w‖ := hw_interp
      _ ≤ _ := by gcongr
  have hcomb : lpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u.val)) p
      (volume.restrict ((Omega : Set _) ∩ S)) ≤
      C_rev * (2 * δ * (A_H * ‖Wkp.iteratedGradient 1 u.val‖ +
        A_G * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u.val)‖ +
        A_V * ‖Wkp.value 2 u.val‖) +
      2 * (n : ℝ) ^ 2 / δ * (fac * ‖Wkp.value 2 u.val‖)) :=
    hrev_grad.trans (mul_le_mul_of_nonneg_left (hgrad_HB.trans hstep) hC_rev0)
  have hM_ge_H : 2 * C_rev * A_H ≤ K :=
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)).trans (le_max_left _ _)
  have hM_ge_G : 2 * C_rev * A_G ≤ K :=
    (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (le_max_right _ _))
      (by positivity)).trans (le_max_left _ _)
  have hM_ge_V : 2 * C_rev * A_V ≤ K :=
    (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (le_max_right _ _))
      (by positivity)).trans (le_max_left _ _)
  have hM_ge_n : 2 * C_rev * (n : ℝ) ^ 2 * fac ≤ K := le_max_right _ _
  have hterm1 : C_rev * (2 * δ * (A_H * ‖Wkp.iteratedGradient 1 u.val‖ +
        A_G * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u.val)‖ +
        A_V * ‖Wkp.value 2 u.val‖)) ≤
      K * δ * (‖Wkp.iteratedGradient 1 u.val‖ +
        ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u.val)‖ + ‖Wkp.value 2 u.val‖) := by
    have hnn1 := norm_nonneg (Wkp.iteratedGradient 1 u.val)
    have hnn2 := norm_nonneg (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u.val))
    have hnn3 := norm_nonneg (Wkp.value 2 u.val)
    have h1 := mul_le_mul_of_nonneg_right hM_ge_H hnn1
    have h2 := mul_le_mul_of_nonneg_right hM_ge_G hnn2
    have h3 := mul_le_mul_of_nonneg_right hM_ge_V hnn3
    have hsum : 2 * C_rev * (A_H * ‖Wkp.iteratedGradient 1 u.val‖ +
          A_G * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u.val)‖ +
          A_V * ‖Wkp.value 2 u.val‖) ≤
        K * (‖Wkp.iteratedGradient 1 u.val‖ +
          ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u.val)‖ + ‖Wkp.value 2 u.val‖) := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hsum hδ.le
    linarith
  have hterm2 : C_rev * (2 * (n : ℝ) ^ 2 / δ * (fac * ‖Wkp.value 2 u.val‖)) ≤
      (K / δ) * ‖Wkp.value 2 u.val‖ := by
    have heq : C_rev * (2 * (n : ℝ) ^ 2 / δ * (fac * ‖Wkp.value 2 u.val‖)) =
        (2 * C_rev * (n : ℝ) ^ 2 * fac / δ) * ‖Wkp.value 2 u.val‖ := by ring
    rw [heq]
    gcongr
  linarith

/-- **Global gradient interpolation inequality on `ZeroTraceW2p`** for a bounded `C^{1,1}` domain:
for every `ε > 0`, there is `C > 0` such that `‖∇u‖_p ≤ ε ‖D²u‖_p + C ‖u‖_p` for all
`u ∈ W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)`. -/
theorem exists_grad_interp_zeroTrace {n : ℕ} (hn : 0 < n)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤)
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC11Domain hn (Omega : Set (EuclideanSpace ℝ (Fin n)))) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ u : ZeroTraceW2p (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega p,
        ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u.val)‖ ≤
          ε * ‖Wkp.iteratedGradient 1 u.val‖ + C * ‖Wkp.value 2 u.val‖ := by
  have hloc : ∀ x₀ ∈ closure (Omega : Set (EuclideanSpace ℝ (Fin n))),
      ∃ (S : Set (EuclideanSpace ℝ (Fin n))) (K : ℝ),
        IsOpen S ∧ x₀ ∈ S ∧ 0 ≤ K ∧
        ∀ (δ : ℝ), 0 < δ →
          ∀ u : ZeroTraceW2p (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega p,
            lpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u.val)) p
                (volume.restrict ((Omega : Set _) ∩ S)) ≤
              K * δ * (‖Wkp.iteratedGradient 1 u.val‖ +
                ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u.val)‖ + ‖Wkp.value 2 u.val‖) +
              (K / δ) * ‖Wkp.value 2 u.val‖ := by
    intro x₀ hx₀_cl
    by_cases hx₀ : x₀ ∈ (Omega : Set (EuclideanSpace ℝ (Fin n)))
    · exact exists_local_grad_interp_interior hp_top hx₀
    · have hx₀_fr : x₀ ∈ frontier (Omega : Set (EuclideanSpace ℝ (Fin n))) := by
        rw [frontier, Omega.isOpen.interior_eq]
        exact ⟨hx₀_cl, hx₀⟩
      exact exists_local_grad_interp_boundary hn hp hp_top hΩ hx₀_fr
  choose S K hS_open hx₀S hK_nn hK_est using hloc
  have hcomp : IsCompact (closure (Omega : Set (EuclideanSpace ℝ (Fin n)))) :=
    hΩ.isBounded.isCompact_closure
  obtain ⟨d, hd_cov⟩ := hcomp.elim_finite_subcover
    (fun x : closure (Omega : Set (EuclideanSpace ℝ (Fin n))) ↦ S x.val x.property)
    (fun x ↦ hS_open x.val x.property)
    (fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx⟩, hx₀S x hx⟩)
  let K_tot : ℝ := 1 + ∑ x ∈ d, K x.val x.property
  have hK_tot_pos : 0 < K_tot := by
    have hsum_nn : 0 ≤ ∑ x ∈ d, K x.val x.property :=
        Finset.sum_nonneg fun x _ ↦ hK_nn x.val x.property
    linarith
  intro ε hε
  let δ : ℝ := min (1 / (2 * K_tot)) (ε / (2 * K_tot))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hKδ_half : K_tot * δ ≤ 1 / 2 := by
    calc K_tot * δ ≤ K_tot * (1 / (2 * K_tot)) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) hK_tot_pos.le
      _ = 1 / 2 := by field_simp [hK_tot_pos.ne']
  have hKδ_eps : K_tot * δ ≤ ε / 2 := by
    calc K_tot * δ ≤ K_tot * (ε / (2 * K_tot)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hK_tot_pos.le
      _ = ε / 2 := by field_simp [hK_tot_pos.ne']
  let C : ℝ := 2 * (K_tot * δ + K_tot / δ)
  have hC : 0 < C := by positivity
  refine ⟨C, hC, fun u ↦ ?_⟩
  have hcov : (Omega : Set (EuclideanSpace ℝ (Fin n))) ⊆ ⋃ x ∈ d, S x.val x.property :=
    subset_closure.trans hd_cov
  have hsum_lp : ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u.val)‖ ≤
      ∑ x ∈ d, lpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u.val)) p
        (volume.restrict ((Omega : Set _) ∩ S x.val x.property)) := by
    rw [Lp.norm_def, toReal_eLpNorm]
    exact lpNorm_le_sum_restrict_of_subset_biUnion d Omega.isOpen.measurableSet
      (fun x _ ↦ (hS_open x.val x.property).measurableSet) hcov
      (Lp.memLp (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u.val)))
  have hsum_K : ∑ x ∈ d, K x.val x.property ≤ K_tot := by
    dsimp only [K_tot]
    linarith
  have hgrad_all : ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u.val)‖ ≤
      K_tot * δ * (‖Wkp.iteratedGradient 1 u.val‖ +
        ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u.val)‖ + ‖Wkp.value 2 u.val‖) +
      (K_tot / δ) * ‖Wkp.value 2 u.val‖ := by
    calc ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u.val)‖
        ≤ ∑ x ∈ d, (K x.val x.property * δ *
            (‖Wkp.iteratedGradient 1 u.val‖ +
              ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u.val)‖ + ‖Wkp.value 2 u.val‖) +
            (K x.val x.property / δ) * ‖Wkp.value 2 u.val‖) :=
          hsum_lp.trans (Finset.sum_le_sum fun x _ ↦ hK_est x.val x.property δ hδ u)
      _ = (∑ x ∈ d, K x.val x.property) * δ *
            (‖Wkp.iteratedGradient 1 u.val‖ +
              ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u.val)‖ + ‖Wkp.value 2 u.val‖) +
          ((∑ x ∈ d, K x.val x.property) / δ) * ‖Wkp.value 2 u.val‖ := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul,
            ← Finset.sum_div]
      _ ≤ _ := by
          have hnn1 := norm_nonneg (Wkp.iteratedGradient 1 u.val)
          have hnn2 := norm_nonneg (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u.val))
          have hnn3 := norm_nonneg (Wkp.value 2 u.val)
          gcongr
  have h1 : K_tot * δ * ‖Wkp.iteratedGradient 1 u.val‖ ≤
      (ε / 2) * ‖Wkp.iteratedGradient 1 u.val‖ :=
    mul_le_mul_of_nonneg_right hKδ_eps (norm_nonneg _)
  have h2 : K_tot * δ * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u.val)‖ ≤
      (1 / 2) * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u.val)‖ :=
    mul_le_mul_of_nonneg_right hKδ_half (norm_nonneg _)
  dsimp only [C]
  linarith

end GradientInterpolation

end TauCeti.PDE.DirichletW2p
