module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.PseudoconvexDomain
public import PaperLib.Analysis.SeveralComplexVariablesDbar.WeylRegularity

import PaperLib.Analysis.SeveralComplexVariablesDbar.CutoffFriedrichs
import PaperLib.Analysis.SeveralComplexVariablesDbar.DomainMollifier
import PaperLib.Analysis.SeveralComplexVariablesDbar.Hypoellipticity
import Mathlib.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Complex.LeviForm.Basic
import TauCeti.Analysis.Complex.LeviForm.Laplacian
import TauCeti.Analysis.Complex.LeviForm.MaximumPrinciple
import TauCeti.Analysis.Complex.LeviForm.MeanValue
import TauCeti.Analysis.Complex.LeviForm.RealTrace

/-! # Smooth `∂̄`-Solvability on Domains with Smooth Strictly PSH Exhaustions
Proves `Complex.exists_contDiffOn_conjWirtingerDeriv_eq_of_exhaustion` under standard Lean axioms
via Hörmander's three-weight exhaustion method (`φ₁ = φ - 2ρ`, `φ₂ = φ - ρ`, `φ`), localized
Friedrichs commutator estimates (`Complex.cutoff_friedrichs_weighted_l2_on_open`), Riesz
representation, and interior `C^∞` hypoellipticity
(`Complex.exists_contDiffOn_ae_eq_of_hasWeakDelBarOn`).
## Main declarations
* `Complex.exists_contDiffOn_conjWirtingerDeriv_eq_of_exhaustion`: every smooth `∂̄`-closed
  `(0, 1)`-form on an open set `Ω ⊆ ι → ℂ` admitting a smooth strictly plurisubharmonic exhaustion
  has a smooth `∂̄`-primitive on `Ω`. -/

public section

open ComplexConjugate ContinuousLinearMap Filter Finset InnerProductSpace MeasureTheory Metric Set
  TauCeti TopologicalSpace
open scoped ContDiff ENNReal NNReal Topology

namespace Complex

section MeasureAndSmoothHelpers

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma contDiff_indicator_mul_of_contDiffOn [NormedSpace ℝ E] {Ω : Set E} (hΩ : IsOpen Ω)
    {n : WithTop ℕ∞} {a b : E → ℂ} (ha : ContDiffOn ℝ n a Ω) (hb : ContDiff ℝ n b)
    (hbc : HasCompactSupport b) (hbΩ : tsupport b ⊆ Ω) :
    ContDiff ℝ n (Ω.indicator fun z ↦ a z * b z) ∧
      HasCompactSupport (Ω.indicator fun z ↦ a z * b z) ∧
      tsupport (Ω.indicator fun z ↦ a z * b z) ⊆ tsupport b := by
  let F : E → ℂ := Ω.indicator fun z ↦ a z * b z
  have hF_supp : Function.support F ⊆ Function.support b := fun z hz ↦ by
    by_contra hb0
    exact hz (by by_cases h : z ∈ Ω <;> simp [F, h, Function.notMem_support.mp hb0])
  have hF_ts : tsupport F ⊆ tsupport b := closure_mono hF_supp
  refine ⟨contDiff_iff_contDiffAt.mpr fun z ↦ ?_, hbc.mono hF_supp, hF_ts⟩
  by_cases hz : z ∈ Ω
  · have hev : F =ᶠ[𝓝 z] fun y ↦ a y * b y :=
      Filter.mem_of_superset (hΩ.mem_nhds hz) fun y (hy : y ∈ Ω) ↦ indicator_of_mem hy _
    exact ((ha.contDiffAt (hΩ.mem_nhds hz)).mul hb.contDiffAt).congr_of_eventuallyEq hev
  · have hz' : z ∉ tsupport b := fun hm ↦ hz (hbΩ hm)
    have hev : F =ᶠ[𝓝 z] 0 :=
      (notMem_tsupport_iff_eventuallyEq.mp hz').mono fun y hy ↦ by
        by_cases h : y ∈ Ω <;> simp [F, h, hy]
    exact contDiffAt_const.congr_of_eventuallyEq hev

end MeasureAndSmoothHelpers

section LocalizedHormander

variable {ι : Type*} [Fintype ι]

private lemma norm_sq_sum_le_card_mul_sum_sq (f : ι → ℝ) :
    (∑ j : ι, f j) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ j : ι, f j ^ 2 := by
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ : ι ↦ (1 : ℝ)) (fun j ↦ |f j|)
  have h1 : |∑ j : ι, f j| ≤ ∑ j : ι, 1 * |f j| := by
    simpa only [one_mul] using Finset.abs_sum_le_sum_abs f Finset.univ
  have hsq : |∑ j : ι, f j| ^ 2 ≤
      (√(∑ _ : ι, (1 : ℝ) ^ 2) * √(∑ j : ι, |f j| ^ 2)) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) (h1.trans hcs) 2
  simpa only [sq_abs, mul_pow, one_pow, sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)] using hsq

private lemma conj_conjWirtingerDeriv_ofReal {g : (ι → ℂ) → ℝ} {z : ι → ℂ}
    (hg : DifferentiableAt ℝ g z) (v : ι → ℂ) :
    conj (conjWirtingerDeriv (fun y ↦ (g y : ℂ)) z v) =
      wirtingerDeriv (fun y ↦ (g y : ℂ)) z v := by
  have hfd : HasFDerivAt (fun y ↦ (g y : ℂ)) (ofRealCLM.comp (fderiv ℝ g z)) z :=
    ofRealCLM.hasFDerivAt.comp z hg.hasFDerivAt
  apply Complex.ext <;> simp [conjWirtingerDeriv_apply, wirtingerDeriv_apply, hfd.fderiv]

variable [DecidableEq ι]

private lemma contDiffOn_wirtingerDeriv_ofReal {Ω : Set (ι → ℂ)} (hΩ : IsOpen Ω)
    {g : (ι → ℂ) → ℝ} (hg : ContDiffOn ℝ 2 g Ω) (j : ι) :
    ContinuousOn (fun z ↦ wirtingerDeriv (fun y ↦ (g y : ℂ)) z (Pi.single j 1)) Ω := by
  have hgC : ContDiffOn ℝ 2 (fun y ↦ (g y : ℂ)) Ω := ofRealCLM.contDiff.comp_contDiffOn hg
  have hdf := (hgC.fderiv_of_isOpen hΩ (m := 1) (by norm_num)).continuousOn
  simp only [wirtingerDeriv_apply]
  exact ((hdf.clm_apply continuousOn_const).sub
    ((hdf.clm_apply continuousOn_const).const_smul I)).const_smul (2 : ℂ)⁻¹

private lemma continuous_dbar_single {g : (ι → ℂ) → ℂ} (hg : ContDiff ℝ 1 g) (j : ι) :
    Continuous fun z ↦ conjWirtingerDeriv g z (Pi.single j 1) := by
  have hdf := hg.continuous_fderiv one_ne_zero
  simp only [conjWirtingerDeriv_apply]
  exact ((hdf.clm_apply continuous_const).add
    ((hdf.clm_apply continuous_const).const_smul I)).const_smul (2 : ℂ)⁻¹

private lemma continuous_wderiv_single {g : (ι → ℂ) → ℂ} (hg : ContDiff ℝ 1 g) (j : ι) :
    Continuous fun z ↦ wirtingerDeriv g z (Pi.single j 1) := by
  have hdf := hg.continuous_fderiv one_ne_zero
  simp only [wirtingerDeriv_apply]
  exact ((hdf.clm_apply continuous_const).sub
    ((hdf.clm_apply continuous_const).const_smul I)).const_smul (2 : ℂ)⁻¹

private lemma tsupport_dbar_single_subset (g : (ι → ℂ) → ℂ) (j : ι) :
    tsupport (fun z ↦ conjWirtingerDeriv g z (Pi.single j 1)) ⊆ tsupport g :=
  closure_minimal (fun z hz ↦ by_contra fun hz0 ↦ hz <| by
    change conjWirtingerDeriv g z (Pi.single j 1) = 0
    rw [(notMem_tsupport_iff_eventuallyEq.mp hz0).conjWirtingerDeriv_eq, conjWirtingerDeriv_apply]
    simp) (isClosed_tsupport g)

private lemma tsupport_wderiv_single_subset (g : (ι → ℂ) → ℂ) (j : ι) :
    tsupport (fun z ↦ wirtingerDeriv g z (Pi.single j 1)) ⊆ tsupport g :=
  closure_minimal (fun z hz ↦ by_contra fun hz0 ↦ hz <| by
    change wirtingerDeriv g z (Pi.single j 1) = 0
    rw [(notMem_tsupport_iff_eventuallyEq.mp hz0).wirtingerDeriv_eq, wirtingerDeriv_apply]
    simp) (isClosed_tsupport g)

private lemma weightedDelBarAdjOne_single_exp_mul_conj_on {Ω : Set (ι → ℂ)} (hΩ : IsOpen Ω)
    {φ : (ι → ℂ) → ℝ} (hφ : ContDiffOn ℝ 2 φ Ω) {η : (ι → ℂ) → ℂ} (hη : ContDiff ℝ ∞ η)
    (j₀ : ι) {z : ι → ℂ} (hz : z ∈ Ω) :
    conj (weightedDelBarAdjOne φ
      (fun j y ↦ if j = j₀ then Ω.indicator (fun w ↦ (Real.exp (φ w) : ℂ) * conj (η w)) y else 0)
      z) * Real.exp (-φ z) = -conjWirtingerDeriv η z (Pi.single j₀ 1) := by
  have hφd : DifferentiableAt ℝ φ z := (hφ.differentiableOn (by norm_num) z hz).differentiableAt
    (hΩ.mem_nhds hz)
  have hηd : DifferentiableAt ℝ (fun y ↦ conj (η y)) z :=
    (conjCLE.contDiff.comp hη).differentiable (by simp) z
  rw [weightedDelBarAdjOne_def, map_neg, neg_mul, neg_inj]
  have hsum : ∑ j : ι, twistedWirtingerDeriv φ j
      (fun y ↦ if j = j₀ then Ω.indicator (fun w ↦ (Real.exp (φ w) : ℂ) * conj (η w)) y else 0)
      z =
      twistedWirtingerDeriv φ j₀ (fun y ↦ (Real.exp (φ y) : ℂ) * conj (η y)) z := by
    rw [sum_eq_single j₀ (fun j _ hj ↦ ?_) (fun h ↦ absurd (Finset.mem_univ j₀) h)]
    · simp only [↓reduceIte]
      refine twistedWirtingerDeriv_congr_of_eventuallyEq .rfl ?_ j₀
      exact Filter.mem_of_superset (hΩ.mem_nhds hz) fun y (hy : y ∈ Ω) ↦ indicator_of_mem hy _
    · simp only [hj, ↓reduceIte]; exact twistedWirtingerDeriv_zero_right φ j z
  rw [hsum]
  have htw := exp_mul_wirtingerDeriv_exp_neg_mul (φ := -φ) (w := fun y ↦ conj (η y))
    hφd.neg hηd j₀
  simp only [Pi.neg_apply, neg_neg] at htw
  have hd_negφ : wirtingerDeriv (fun t ↦ ((-φ t : ℝ) : ℂ)) z (Pi.single j₀ 1) =
      -wirtingerDeriv (fun t ↦ (φ t : ℂ)) z (Pi.single j₀ 1) := by
    rw [show (fun t ↦ ((-φ t : ℝ) : ℂ)) = -(fun t ↦ (φ t : ℂ)) by ext; simp,
      wirtingerDeriv_apply, fderiv_neg, wirtingerDeriv_apply]
    simp only [neg_apply, smul_eq_mul]; ring
  have hexp : (Real.exp (φ z) : ℂ) * (Real.exp (-φ z) : ℂ) = 1 := by
    rw [← ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ofReal_one]
  have hmul : (Real.exp (φ z) : ℂ) * ((Real.exp (-φ z) : ℂ) *
        wirtingerDeriv (fun y ↦ (Real.exp (φ y) : ℂ) * conj (η y)) z (Pi.single j₀ 1)) =
      (Real.exp (φ z) : ℂ) * twistedWirtingerDeriv (-φ) j₀ (fun y ↦ conj (η y)) z :=
    congrArg ((Real.exp (φ z) : ℂ) * ·) htw
  rw [← mul_assoc, hexp, one_mul, twistedWirtingerDeriv_def] at hmul
  dsimp only [Pi.neg_apply] at hmul
  rw [hd_negφ] at hmul
  have hdiff : twistedWirtingerDeriv φ j₀ (fun y ↦ (Real.exp (φ y) : ℂ) * conj (η y)) z =
      (Real.exp (φ z) : ℂ) * wirtingerDeriv (fun y ↦ conj (η y)) z (Pi.single j₀ 1) := by
    rw [twistedWirtingerDeriv_def, hmul]; ring
  have hw_conj : wirtingerDeriv (fun y ↦ conj (η y)) z (Pi.single j₀ 1) =
      conj (conjWirtingerDeriv η z (Pi.single j₀ 1)) := by
    have hc : HasFDerivAt (fun y ↦ conj (η y)) _ z :=
      conjCLE.toContinuousLinearMap.hasFDerivAt.comp z (hη.differentiable (by simp) z).hasFDerivAt
    apply Complex.ext <;>
      simp [wirtingerDeriv_apply, conjWirtingerDeriv_apply, hc.fderiv] <;> ring
  rw [hdiff, hw_conj, map_mul, conj_ofReal, conj_conj]
  linear_combination conjWirtingerDeriv η z (Pi.single j₀ 1) * hexp

/-! ### Closed `∂̄`-Subspace on Open `Ω` and Orthogonal Projection -/

private def c2CompactOneFormsOn (Ω : Set (ι → ℂ)) :
    Submodule ℂ (ι → (ι → ℂ) → ℂ) where
  carrier := {ψ | ∀ j, ContDiff ℝ 2 (ψ j) ∧ HasCompactSupport (ψ j) ∧ tsupport (ψ j) ⊆ Ω}
  zero_mem' := fun _ ↦ ⟨contDiff_const, HasCompactSupport.zero, by simp⟩
  add_mem' := fun h₁ h₂ j ↦ ⟨(h₁ j).1.add (h₂ j).1, (h₁ j).2.1.add (h₂ j).2.1,
    (tsupport_add _ _).trans (union_subset (h₁ j).2.2 (h₂ j).2.2)⟩
  smul_mem' := fun c ψ h j ↦
    ⟨(h j).1.const_smul c, HasCompactSupport.smul_left (R := ℂ) (M := ℂ) (f' := ψ j) (h j).2.1,
      (tsupport_smul_subset_right (fun _ : ι → ℂ ↦ c) (ψ j)).trans (h j).2.2⟩

private lemma continuousOn_weightedDelBarAdjOne_on {Ω : Set (ι → ℂ)} (hΩ : IsOpen Ω)
    {φ : (ι → ℂ) → ℝ} (hφ : ContDiffOn ℝ 2 φ Ω) (ψ : c2CompactOneFormsOn Ω) :
    ContinuousOn (weightedDelBarAdjOne φ ψ.val) Ω ∧
      (∀ z, z ∉ ⋃ j : ι, tsupport (ψ.val j) → weightedDelBarAdjOne φ ψ.val z = 0) := by
  refine ⟨ContinuousOn.neg (continuousOn_finsetSum Finset.univ fun j _ ↦ ?_), fun z hz ↦ ?_⟩
  · have heq : twistedWirtingerDeriv φ j (ψ.val j) = fun z ↦
        wirtingerDeriv (ψ.val j) z (Pi.single j 1) -
          wirtingerDeriv (fun y ↦ (φ y : ℂ)) z (Pi.single j 1) * ψ.val j z := by
      ext z; rfl
    rw [heq]
    exact (continuous_wderiv_single ((ψ.property j).1.of_le (by norm_num)) j).continuousOn.sub
      ((contDiffOn_wirtingerDeriv_ofReal hΩ hφ j).mul (ψ.property j).1.continuous.continuousOn)
  · rw [weightedDelBarAdjOne_def, neg_eq_zero]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hzj : z ∉ tsupport (ψ.val j) := fun hm ↦ hz (mem_iUnion.mpr ⟨j, hm⟩)
    have h0 : ψ.val j z = 0 := image_eq_zero_of_notMem_tsupport hzj
    have hd0 : wirtingerDeriv (ψ.val j) z (Pi.single j 1) = 0 :=
      image_eq_zero_of_notMem_tsupport (f := fun y ↦ wirtingerDeriv (ψ.val j) y (Pi.single j 1))
        fun hm ↦ hzj (tsupport_wderiv_single_subset (ψ.val j) j hm)
    simp [twistedWirtingerDeriv_def, h0, hd0]

variable [MeasurableSpace (ι → ℂ)] [BorelSpace (ι → ℂ)]

/-! ### Weight Shift for Weak `ϑ`-Divergence -/

private lemma weak_div_shift_of_exp_neg_rho {μ : Measure (ι → ℂ)} [IsFiniteMeasureOnCompacts μ]
    {Ω : Set (ι → ℂ)} (hΩ : IsOpen Ω) {φ ρ : (ι → ℂ) → ℝ} (hφ : ContDiffOn ℝ 2 φ Ω)
    (hρ : ContDiffOn ℝ 2 ρ Ω) {g : ι → (ι → ℂ) → ℂ} {θ : (ι → ℂ) → ℂ}
    (hg_l2 : ∀ K, IsCompact K → K ⊆ Ω → ∀ j, MemLp (g j) 2 (μ.restrict K))
    (hθ_l2 : ∀ K, IsCompact K → K ⊆ Ω → MemLp θ 2 (μ.restrict K))
    (hg_div₂ : ∀ w : (ι → ℂ) → ℂ, ContDiff ℝ 2 w → HasCompactSupport w → tsupport w ⊆ Ω →
      ∑ j : ι, ∫ z, conj (conjWirtingerDeriv w z (Pi.single j 1)) * g j z *
          Real.exp (-(φ z - ρ z)) ∂μ =
        ∫ z, conj (w z) * θ z * Real.exp (-(φ z - ρ z)) ∂μ) :
    ∀ w : (ι → ℂ) → ℂ, ContDiff ℝ 2 w → HasCompactSupport w → tsupport w ⊆ Ω →
      ∑ j : ι, ∫ z, conj (conjWirtingerDeriv w z (Pi.single j 1)) * g j z *
          Real.exp (-φ z) ∂μ =
        ∫ z, conj (w z) *
          (θ z + ∑ j : ι, wirtingerDeriv (fun y ↦ (ρ y : ℂ)) z (Pi.single j 1) * g j z) *
          Real.exp (-φ z) ∂μ := by
  classical
  intro w hw hwc hwΩ
  let eρ : (ι → ℂ) → ℂ := fun z ↦ (Real.exp (-ρ z) : ℂ)
  have heρ_c2 : ContDiffOn ℝ 2 eρ Ω :=
    ofRealCLM.contDiff.comp_contDiffOn (Real.contDiff_exp.comp_contDiffOn hρ.neg)
  let w₁ : (ι → ℂ) → ℂ := Ω.indicator fun z ↦ eρ z * w z
  obtain ⟨hw₁_c2, hw₁_cpt, hw₁_ts⟩ := contDiff_indicator_mul_of_contDiffOn hΩ heρ_c2 hw hwc hwΩ
  have hid := hg_div₂ w₁ hw₁_c2 hw₁_cpt (hw₁_ts.trans hwΩ)
  let K := tsupport w
  have hK_cpt : IsCompact K := hwc.isCompact
  have hint_prod {q a : (ι → ℂ) → ℂ} (hq : MemLp q 2 (μ.restrict K)) (ha : ContinuousOn a Ω)
      (ha0 : ∀ z, z ∉ K → a z = 0) :
      Integrable (fun z ↦ a z * q z * Real.exp (-φ z)) μ := by
    have h1 : Integrable (fun z ↦ (a z * Real.exp (-φ z)) * q z) μ := by
      obtain ⟨Ma, hMa⟩ := hK_cpt.exists_bound_of_continuousOn
        ((ha.mono hwΩ).mul (ofRealCLM.continuous.comp_continuousOn
          (Real.continuous_exp.comp_continuousOn (hφ.continuousOn.mono hwΩ).neg)))
      have hq_intK : IntegrableOn q K μ := by
        have : IsFiniteMeasure (μ.restrict K) :=
          isFiniteMeasure_restrict.mpr hK_cpt.measure_lt_top.ne
        exact hq.integrable one_le_two
      have hdom : Integrable (K.indicator fun z ↦ Ma * ‖q z‖) μ :=
        (integrable_indicator_iff hK_cpt.isClosed.measurableSet).mpr (hq_intK.norm.const_mul Ma)
      have hmeas : AEStronglyMeasurable (fun z ↦ (a z * Real.exp (-φ z)) * q z) μ := by
        have hind : (fun z ↦ (a z * Real.exp (-φ z)) * q z) =
            K.indicator (fun z ↦ (a z * Real.exp (-φ z)) * q z) := by
          ext z; by_cases hz : z ∈ K
          · rw [indicator_of_mem hz]
          · rw [indicator_of_notMem hz, ha0 z hz]; simp
        rw [hind, aestronglyMeasurable_indicator_iff hK_cpt.isClosed.measurableSet]
        exact ((ha.mono hwΩ).mul (ofRealCLM.continuous.comp_continuousOn
          (Real.continuous_exp.comp_continuousOn (hφ.continuousOn.mono hwΩ).neg))
          ).aestronglyMeasurable hK_cpt.isClosed.measurableSet |>.mul hq.aestronglyMeasurable
      refine hdom.mono' hmeas (.of_forall fun z ↦ ?_)
      by_cases hz : z ∈ K
      · rw [indicator_of_mem hz, norm_mul]
        exact mul_le_mul_of_nonneg_right (hMa z hz) (norm_nonneg _)
      · rw [indicator_of_notMem hz, ha0 z hz]; simp
    exact h1.congr (.of_forall fun z ↦ by ring)
  have htermA (j : ι) :
      Integrable (fun z ↦ conj (conjWirtingerDeriv w z (Pi.single j 1)) * g j z *
        Real.exp (-φ z)) μ :=
    hint_prod (hg_l2 K hK_cpt hwΩ j)
      (conjCLE.continuous.comp (continuous_dbar_single (hw.of_le (by norm_num)) j)).continuousOn
      fun z hz ↦ by
        rw [show conjWirtingerDeriv w z (Pi.single j 1) = 0 from
          image_eq_zero_of_notMem_tsupport (f := fun y ↦ conjWirtingerDeriv w y (Pi.single j 1))
            fun hm ↦ hz (tsupport_dbar_single_subset w j hm),
          map_zero]
  have htermB (j : ι) :
      Integrable (fun z ↦ conj (w z) *
        (wirtingerDeriv (fun y ↦ (ρ y : ℂ)) z (Pi.single j 1) * g j z) * Real.exp (-φ z)) μ :=
    (hint_prod (hg_l2 K hK_cpt hwΩ j) ((conjCLE.continuous.comp hw.continuous).continuousOn.mul
      (contDiffOn_wirtingerDeriv_ofReal hΩ hρ j)) fun z hz ↦ by
        simp only [Pi.mul_apply, Function.comp_apply,
          image_eq_zero_of_notMem_tsupport hz, map_zero, zero_mul]).congr
      (.of_forall fun z ↦ by
        simp only [Pi.mul_apply, Function.comp_apply, conjCLE_apply]; ring)
  have hθ_int : Integrable (fun z ↦ conj (w z) * θ z * Real.exp (-φ z)) μ :=
    hint_prod (hθ_l2 K hK_cpt hwΩ) (conjCLE.continuous.comp hw.continuous).continuousOn
      fun z hz ↦ by rw [image_eq_zero_of_notMem_tsupport hz, map_zero]
  have hLHS_split (j : ι) :
      ∫ z, conj (conjWirtingerDeriv w₁ z (Pi.single j 1)) * g j z *
          Real.exp (-(φ z - ρ z)) ∂μ =
        ∫ z, conj (conjWirtingerDeriv w z (Pi.single j 1)) * g j z * Real.exp (-φ z) ∂μ -
          ∫ z, conj (w z) * (wirtingerDeriv (fun y ↦ (ρ y : ℂ)) z (Pi.single j 1) * g j z) *
            Real.exp (-φ z) ∂μ := by
    rw [← integral_sub (htermA j) (htermB j)]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only
    by_cases hz : z ∈ K
    · have hzΩ : z ∈ Ω := hwΩ hz
      have hev : w₁ =ᶠ[𝓝 z] fun y ↦ eρ y * w y :=
        Filter.mem_of_superset (hΩ.mem_nhds hzΩ) fun y (hy : y ∈ Ω) ↦ indicator_of_mem hy _
      have hρd : DifferentiableAt ℝ ρ z :=
        (hρ.differentiableOn (by norm_num) z hzΩ).differentiableAt (hΩ.mem_nhds hzΩ)
      have heρd : DifferentiableAt ℝ eρ z :=
        (heρ_c2.differentiableOn (by norm_num) z hzΩ).differentiableAt (hΩ.mem_nhds hzΩ)
      have hwd : DifferentiableAt ℝ w z := hw.differentiable (by norm_num) z
      have hd_eρ : conjWirtingerDeriv eρ z (Pi.single j 1) =
          -eρ z * conjWirtingerDeriv (fun y ↦ (ρ y : ℂ)) z (Pi.single j 1) := by
        have h1 : HasFDerivAt (fun y ↦ Real.exp (-ρ y))
            ((-Real.exp (-ρ z)) • fderiv ℝ ρ z) z := by
          have h0 := (Real.hasDerivAt_exp (-ρ z)).comp_hasFDerivAt z hρd.hasFDerivAt.neg
          rw [smul_neg, ← neg_smul] at h0; exact h0
        have h2 : HasFDerivAt eρ (ofRealCLM.comp ((-Real.exp (-ρ z)) • fderiv ℝ ρ z)) z :=
          ofRealCLM.hasFDerivAt.comp z h1
        have h3 : HasFDerivAt (fun y ↦ (ρ y : ℂ)) (ofRealCLM.comp (fderiv ℝ ρ z)) z :=
          ofRealCLM.hasFDerivAt.comp z hρd.hasFDerivAt
        simp only [conjWirtingerDeriv_apply, h2.fderiv, h3.fderiv, comp_apply, smul_apply,
          ofRealCLM_apply, smul_eq_mul, ofReal_mul, ofReal_neg, eρ]
        ring
      have hprod := conjWirtingerDeriv_smul_apply heρd hwd (Pi.single j 1)
      simp only [smul_eq_mul] at hprod
      rw [hev.conjWirtingerDeriv_eq, hprod, hd_eρ, map_add, map_mul, map_mul, map_mul, map_neg,
        conj_conjWirtingerDeriv_ofReal hρd]
      have hexp : (Real.exp (-ρ z) : ℂ) * (Real.exp (-(φ z - ρ z)) : ℂ) = Real.exp (-φ z) := by
        rw [← ofReal_mul, ← Real.exp_add]; congr 2; ring
      simp only [eρ, conj_ofReal]
      linear_combination (conj (conjWirtingerDeriv w z (Pi.single j 1)) * g j z -
        conj (w z) * (wirtingerDeriv (fun y ↦ (ρ y : ℂ)) z (Pi.single j 1) * g j z)) * hexp
    · have hz1 : conjWirtingerDeriv w₁ z (Pi.single j 1) = 0 :=
        image_eq_zero_of_notMem_tsupport (f := fun y ↦ conjWirtingerDeriv w₁ y (Pi.single j 1))
          fun hm ↦ hz (hw₁_ts (tsupport_dbar_single_subset w₁ j hm))
      have hz2 : conjWirtingerDeriv w z (Pi.single j 1) = 0 :=
        image_eq_zero_of_notMem_tsupport (f := fun y ↦ conjWirtingerDeriv w y (Pi.single j 1))
          fun hm ↦ hz (tsupport_dbar_single_subset w j hm)
      have hz3 : w z = 0 := image_eq_zero_of_notMem_tsupport hz
      simp [hz1, hz2, hz3]
  have hRHS_eq :
      ∫ z, conj (w₁ z) * θ z * Real.exp (-(φ z - ρ z)) ∂μ =
        ∫ z, conj (w z) * θ z * Real.exp (-φ z) ∂μ := by
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only
    by_cases hz : z ∈ K
    · have hzΩ : z ∈ Ω := hwΩ hz
      have hexp : (Real.exp (-ρ z) : ℂ) * (Real.exp (-(φ z - ρ z)) : ℂ) = Real.exp (-φ z) := by
        rw [← ofReal_mul, ← Real.exp_add]; congr 2; ring
      simp only [w₁, indicator_of_mem hzΩ, eρ, map_mul, conj_ofReal]
      linear_combination conj (w z) * θ z * hexp
    · have hz0 : w z = 0 := image_eq_zero_of_notMem_tsupport hz
      by_cases h : z ∈ Ω <;> simp [w₁, h, hz0]
  simp_rw [hLHS_split] at hid
  rw [Finset.sum_sub_distrib, hRHS_eq] at hid
  have hRHS_split :
      ∫ z, conj (w z) *
          (θ z + ∑ j : ι, wirtingerDeriv (fun y ↦ (ρ y : ℂ)) z (Pi.single j 1) * g j z) *
          Real.exp (-φ z) ∂μ =
        ∫ z, conj (w z) * θ z * Real.exp (-φ z) ∂μ +
          ∑ j : ι, ∫ z, conj (w z) *
            (wirtingerDeriv (fun y ↦ (ρ y : ℂ)) z (Pi.single j 1) * g j z) *
            Real.exp (-φ z) ∂μ := by
    rw [← integral_finsetSum Finset.univ fun j _ ↦ htermB j,
      ← integral_add hθ_int (integrable_finsetSum Finset.univ fun j _ ↦ htermB j)]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only
    simp only [mul_add, add_mul, mul_sum, sum_mul]
  rw [hRHS_split]
  exact eq_add_of_sub_eq hid

/-! ### Three-Weight Cutoff Coercivity and Riesz Representation on Open `Ω` -/

private lemma three_weight_cutoff_coercivity {μ : Measure (ι → ℂ)} [μ.IsAddHaarMeasure]
    {Ω : Set (ι → ℂ)} (hΩ : IsOpen Ω) {φ ρ : (ι → ℂ) → ℝ} (hφ : ContDiffOn ℝ 2 φ Ω)
    (hρ : ContDiffOn ℝ 2 ρ Ω)
    (hlevi : ∀ z ∈ Ω, ∀ v : ι → ℂ,
      (2 * (∑ j : ι, ‖wirtingerDeriv (fun y ↦ (ρ y : ℂ)) z (Pi.single j 1)‖ ^ 2) + 1) *
        ∑ j : ι, ‖v j‖ ^ 2 ≤ (TauCeti.leviForm φ z v v).re)
    {η : ℕ → (ι → ℂ) → ℝ} (hη_sm : ∀ n, ContDiff ℝ ∞ (η n))
    (hη_01 : ∀ n z, 0 ≤ η n z ∧ η n z ≤ 1) (hη_cpt : ∀ n, HasCompactSupport (η n))
    (hη_supp : ∀ n, tsupport (η n) ⊆ Ω) (hη_ev_one : ∀ z ∈ Ω, ∀ᶠ n in atTop, η n z = 1)
    (hdη_err : ∀ n j, ∀ z ∈ Ω,
      ‖conjWirtingerDeriv (fun t ↦ (η n t : ℂ)) z (Pi.single j 1)‖ ^ 2 * Real.exp (-ρ z) ≤
          ((n : ℝ) + 1)⁻¹ ∧
        ‖wirtingerDeriv (fun t ↦ (η n t : ℂ)) z (Pi.single j 1)‖ ^ 2 * Real.exp (-ρ z) ≤
          ((n : ℝ) + 1)⁻¹)
    {g : ι → (ι → ℂ) → ℂ} {θ : (ι → ℂ) → ℂ}
    (hg_mem : ∀ j, MemLp (g j) 2 (expWeightMeasure (μ.restrict Ω) (Ω.indicator (φ - ρ))))
    (hθ_mem : MemLp θ 2 (expWeightMeasure (μ.restrict Ω) (Ω.indicator φ)))
    (hg_closed : IsWeakDelBarClosedOn μ Ω g)
    (hg_div₂ : ∀ w : (ι → ℂ) → ℂ, ContDiff ℝ 2 w → HasCompactSupport w → tsupport w ⊆ Ω →
      ∑ j : ι, ∫ z, conj (conjWirtingerDeriv w z (Pi.single j 1)) * g j z *
          Real.exp (-(φ z - ρ z)) ∂μ =
        ∫ z, conj (w z) * θ z * Real.exp (-(φ z - ρ z)) ∂μ) :
    IntegrableOn (fun z ↦ (∑ j : ι, ‖g j z‖ ^ 2) * Real.exp (-φ z)) Ω μ ∧
      ∫ z in Ω, (∑ j : ι, ‖g j z‖ ^ 2) * Real.exp (-φ z) ∂μ ≤
        4 * ∫ z in Ω, ‖θ z‖ ^ 2 * Real.exp (-φ z) ∂μ := by
  let Gρ : (ι → ℂ) → ℝ := fun z ↦
    ∑ j : ι, ‖wirtingerDeriv (fun y ↦ (ρ y : ℂ)) z (Pi.single j 1)‖ ^ 2
  let cφ : (ι → ℂ) → ℝ := fun z ↦ 2 * Gρ z + 1
  have hGρ_nn (z : ι → ℂ) : 0 ≤ Gρ z := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hGρ_cont : ContinuousOn Gρ Ω := continuousOn_finsetSum Finset.univ fun j _ ↦
    (contDiffOn_wirtingerDeriv_ofReal hΩ hρ j).norm.pow 2
  have hcφ_cont : ContinuousOn cφ Ω := (continuousOn_const.mul hGρ_cont).add continuousOn_const
  have hcφ_pos : ∀ z ∈ Ω, 0 < cφ z := fun z _ ↦ by dsimp only [cφ]; linarith [hGρ_nn z]
  have hφ₂_cont : ContinuousOn (φ - ρ) Ω := hφ.continuousOn.sub hρ.continuousOn
  have hg_pair (j : ι) := (memLp_two_expWeightMeasure_restrict_iff hΩ hφ₂_cont).mp (hg_mem j)
  have hg_l2₂ (j : ι) : IntegrableOn (fun z ↦ ‖g j z‖ ^ 2 * Real.exp (-(φ z - ρ z))) Ω μ :=
    (hg_pair j).2
  have hθ_l2 : IntegrableOn (fun z ↦ ‖θ z‖ ^ 2 * Real.exp (-φ z)) Ω μ :=
    ((memLp_two_expWeightMeasure_restrict_iff hΩ hφ.continuousOn).mp hθ_mem).2
  have hg_cpt (K : Set (ι → ℂ)) (hK : IsCompact K) (hKΩ : K ⊆ Ω) (j : ι) :
      MemLp (g j) 2 (μ.restrict K) :=
    memLp_restrict_of_memLp_expWeightMeasure_restrict hΩ hK hKΩ hφ₂_cont (hg_mem j)
  have hθ_cpt (K : Set (ι → ℂ)) (hK : IsCompact K) (hKΩ : K ⊆ Ω) : MemLp θ 2 (μ.restrict K) :=
    memLp_restrict_of_memLp_expWeightMeasure_restrict hΩ hK hKΩ hφ.continuousOn hθ_mem
  let θ_tilde : (ι → ℂ) → ℂ := fun z ↦
    θ z + ∑ j : ι, wirtingerDeriv (fun y ↦ (ρ y : ℂ)) z (Pi.single j 1) * g j z
  have hθt_cpt (K : Set (ι → ℂ)) (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
      MemLp θ_tilde 2 (μ.restrict K) := by
    refine (hθ_cpt K hK hKΩ).add (memLp_finsetSum Finset.univ fun j _ ↦ ?_)
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
      ((contDiffOn_wirtingerDeriv_ofReal hΩ hρ j).mono hKΩ)
    have hmeas : AEStronglyMeasurable
        (fun z ↦ wirtingerDeriv (fun y ↦ (ρ y : ℂ)) z (Pi.single j 1) * g j z) (μ.restrict K) :=
      ((contDiffOn_wirtingerDeriv_ofReal hΩ hρ j).mono hKΩ).aestronglyMeasurable
        hK.isClosed.measurableSet |>.mul (hg_cpt K hK hKΩ j).aestronglyMeasurable
    refine MemLp.of_le_mul (c := M) (hg_cpt K hK hKΩ j) hmeas ?_
    filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hM z hz) (norm_nonneg _)
  have hg_div : ∀ w : (ι → ℂ) → ℂ, ContDiff ℝ 2 w → HasCompactSupport w → tsupport w ⊆ Ω →
      ∑ j : ι, ∫ z, conj (conjWirtingerDeriv w z (Pi.single j 1)) * g j z *
          Real.exp (-φ z) ∂μ =
        ∫ z, conj (w z) * θ_tilde z * Real.exp (-φ z) ∂μ :=
    weak_div_shift_of_exp_neg_rho hΩ hφ hρ hg_cpt hθ_cpt hg_div₂
  let G₂ : ℝ := ∑ j : ι, ∫ z in Ω, ‖g j z‖ ^ 2 * Real.exp (-(φ z - ρ z)) ∂μ
  let Θ : ℝ := ∫ z in Ω, ‖θ z‖ ^ 2 * Real.exp (-φ z) ∂μ
  let Fn (n : ℕ) (z : ι → ℂ) : ℝ := (∑ j : ι, ‖η n z • g j z‖ ^ 2) * Real.exp (-φ z)
  let Bn (n : ℕ) : ℝ := 4 * Θ + 6 * (Fintype.card ι : ℝ) * ((n : ℝ) + 1)⁻¹ * G₂
  have hFn_est (n : ℕ) : IntegrableOn (Fn n) Ω μ ∧ ∫ z in Ω, Fn n z ∂μ ≤ Bn n := by
    obtain ⟨hint_c, hcut_le⟩ := cutoff_friedrichs_weighted_l2_on_open (μ := μ) hΩ hφ hcφ_cont
      hcφ_pos hlevi hg_cpt hθt_cpt hg_closed hg_div (hη_sm n) (hη_cpt n) (hη_supp n)
    have hexp_meas : AEStronglyMeasurable (fun z ↦ Real.exp (-φ z)) (μ.restrict Ω) :=
      (Real.continuous_exp.comp_continuousOn hφ.continuousOn.neg).aestronglyMeasurable
        hΩ.measurableSet
    have hsum_meas : AEStronglyMeasurable (fun z ↦ ∑ j : ι, ‖η n z • g j z‖ ^ 2) (μ.restrict Ω) :=
      Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
        (((hη_sm n).continuous.aestronglyMeasurable.smul (hg_pair j).1).norm.pow 2)
    have hFn_int : IntegrableOn (Fn n) Ω μ :=
      hint_c.mono' (hsum_meas.mul hexp_meas) <|
        (ae_restrict_iff' hΩ.measurableSet).mpr (.of_forall fun z _ ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _)
            (Real.exp_nonneg _))]
          have : 1 ≤ cφ z := by dsimp only [cφ]; linarith [hGρ_nn z]
          nlinarith [mul_nonneg (Finset.sum_nonneg (s := Finset.univ) fun j _ ↦
            sq_nonneg ‖η n z • g j z‖) (Real.exp_nonneg (-φ z))])
    have hGρ_int : IntegrableOn (fun z ↦ 2 * Gρ z * Fn n z) Ω μ :=
      hint_c.mono' ((continuousOn_const.mul hGρ_cont).aestronglyMeasurable hΩ.measurableSet |>.mul
        (hsum_meas.mul hexp_meas)) <|
        (ae_restrict_iff' hΩ.measurableSet).mpr (.of_forall fun z _ ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg zero_le_two (hGρ_nn z))
            (mul_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _) (Real.exp_nonneg _)))]
          have : 2 * Gρ z ≤ cφ z := by dsimp only [cφ]; linarith
          nlinarith [mul_nonneg (Finset.sum_nonneg (s := Finset.univ) fun j _ ↦
            sq_nonneg ‖η n z • g j z‖) (Real.exp_nonneg (-φ z))])
    have hLHS_split :
        ∫ z in Ω, cφ z * (∑ j : ι, ‖η n z • g j z‖ ^ 2) * Real.exp (-φ z) ∂μ =
          ∫ z in Ω, 2 * Gρ z * Fn n z ∂μ + ∫ z in Ω, Fn n z ∂μ := by
      rw [← integral_add hGρ_int hFn_int]
      refine integral_congr_ae (.of_forall fun z ↦ by dsimp only [cφ, Fn]; ring)
    have hcurl_le (j k : ι) :
        ∫ z in Ω, ‖conjWirtingerDeriv (fun t ↦ (η n t : ℂ)) z (Pi.single j 1) * g k z -
            conjWirtingerDeriv (fun t ↦ (η n t : ℂ)) z (Pi.single k 1) * g j z‖ ^ 2 *
          Real.exp (-φ z) ∂μ ≤
          2 * ((n : ℝ) + 1)⁻¹ * (∫ z in Ω, ‖g k z‖ ^ 2 * Real.exp (-(φ z - ρ z)) ∂μ +
            ∫ z in Ω, ‖g j z‖ ^ 2 * Real.exp (-(φ z - ρ z)) ∂μ) := by
      refine (integral_mono_of_nonneg (.of_forall fun _ ↦ by positivity)
        (((hg_l2₂ k).add (hg_l2₂ j)).const_mul (2 * ((n : ℝ) + 1)⁻¹)) ?_).trans_eq
        (by rw [integral_const_mul]; exact congrArg (_ * ·) (integral_add (hg_l2₂ k) (hg_l2₂ j)))
      filter_upwards [ae_restrict_mem hΩ.measurableSet] with z hz
      have hsq : ‖conjWirtingerDeriv (fun t ↦ (η n t : ℂ)) z (Pi.single j 1) * g k z -
            conjWirtingerDeriv (fun t ↦ (η n t : ℂ)) z (Pi.single k 1) * g j z‖ ^ 2 ≤
          2 * (‖conjWirtingerDeriv (fun t ↦ (η n t : ℂ)) z (Pi.single j 1)‖ ^ 2 * ‖g k z‖ ^ 2 +
            ‖conjWirtingerDeriv (fun t ↦ (η n t : ℂ)) z (Pi.single k 1)‖ ^ 2 * ‖g j z‖ ^ 2) := by
        have htri := norm_sub_le
          (conjWirtingerDeriv (fun t ↦ (η n t : ℂ)) z (Pi.single j 1) * g k z)
          (conjWirtingerDeriv (fun t ↦ (η n t : ℂ)) z (Pi.single k 1) * g j z)
        rw [norm_mul, norm_mul] at htri
        nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2,
          sq_nonneg (‖conjWirtingerDeriv (fun t ↦ (η n t : ℂ)) z (Pi.single j 1)‖ * ‖g k z‖ -
            ‖conjWirtingerDeriv (fun t ↦ (η n t : ℂ)) z (Pi.single k 1)‖ * ‖g j z‖)]
      have hexp : Real.exp (-φ z) = Real.exp (-ρ z) * Real.exp (-(φ z - ρ z)) := by
        rw [← Real.exp_add]; congr 1; ring
      have h1 := (hdη_err n j z hz).1
      have h2 := (hdη_err n k z hz).1
      have hmul := mul_le_mul_of_nonneg_right hsq (Real.exp_nonneg (-φ z))
      rw [hexp] at hmul
      dsimp only [Pi.add_apply]
      nlinarith [mul_le_mul_of_nonneg_right h1
          (mul_nonneg (sq_nonneg ‖g k z‖) (Real.exp_nonneg (-(φ z - ρ z)))),
        mul_le_mul_of_nonneg_right h2
          (mul_nonneg (sq_nonneg ‖g j z‖) (Real.exp_nonneg (-(φ z - ρ z))))]
    have hcurl_tot :
        (2 : ℝ)⁻¹ * ∑ j : ι, ∑ k : ι,
          ∫ z in Ω, ‖conjWirtingerDeriv (fun t ↦ (η n t : ℂ)) z (Pi.single j 1) * g k z -
              conjWirtingerDeriv (fun t ↦ (η n t : ℂ)) z (Pi.single k 1) * g j z‖ ^ 2 *
            Real.exp (-φ z) ∂μ ≤ 2 * (Fintype.card ι : ℝ) * ((n : ℝ) + 1)⁻¹ * G₂ := by
      have hsum := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦
        Finset.sum_le_sum (s := Finset.univ) fun k _ ↦ hcurl_le j k
      have hsimp : ∑ j : ι, ∑ k : ι,
          2 * ((n : ℝ) + 1)⁻¹ * (∫ z in Ω, ‖g k z‖ ^ 2 * Real.exp (-(φ z - ρ z)) ∂μ +
            ∫ z in Ω, ‖g j z‖ ^ 2 * Real.exp (-(φ z - ρ z)) ∂μ) =
          4 * (Fintype.card ι : ℝ) * ((n : ℝ) + 1)⁻¹ * G₂ := by
        simp only [G₂, ← mul_sum, sum_add_distrib, sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
      rw [hsimp] at hsum
      linarith
    have hsum_g₂ : IntegrableOn (fun z ↦ ∑ j : ι, ‖g j z‖ ^ 2 * Real.exp (-(φ z - ρ z))) Ω μ :=
      integrable_finsetSum Finset.univ fun j _ ↦ hg_l2₂ j
    have hdiv_le :
        ∫ z in Ω, ‖(η n z : ℂ) * θ_tilde z -
            ∑ j : ι, wirtingerDeriv (fun t ↦ (η n t : ℂ)) z (Pi.single j 1) * g j z‖ ^ 2 *
          Real.exp (-φ z) ∂μ ≤
          ∫ z in Ω, 2 * Gρ z * Fn n z ∂μ + 4 * Θ +
            4 * (Fintype.card ι : ℝ) * ((n : ℝ) + 1)⁻¹ * G₂ := by
      have hdom := (hGρ_int.add (hθ_l2.const_mul 4)).add
        (hsum_g₂.const_mul (4 * (Fintype.card ι : ℝ) * ((n : ℝ) + 1)⁻¹))
      refine (integral_mono_of_nonneg (.of_forall fun _ ↦ by positivity) hdom ?_).trans_eq ?_
      · filter_upwards [ae_restrict_mem hΩ.measurableSet] with z hz
        let A := ∑ j : ι, wirtingerDeriv (fun y ↦ (ρ y : ℂ)) z (Pi.single j 1) * (η n z • g j z)
        let B := (η n z : ℂ) * θ z
        let C := ∑ j : ι, wirtingerDeriv (fun t ↦ (η n t : ℂ)) z (Pi.single j 1) * g j z
        have hrew : (η n z : ℂ) * θ_tilde z - C = A + (B - C) := by
          dsimp only [θ_tilde, A, B, C]
          rw [mul_add, mul_sum]
          have hA : ∑ j : ι, (η n z : ℂ) *
              (wirtingerDeriv (fun y ↦ (ρ y : ℂ)) z (Pi.single j 1) * g j z) =
              ∑ j : ι, wirtingerDeriv (fun y ↦ (ρ y : ℂ)) z (Pi.single j 1) * (η n z • g j z) :=
            Finset.sum_congr rfl fun j _ ↦ by rw [real_smul]; ring
          rw [hA]; ring
        have htri : ‖A + (B - C)‖ ≤ ‖A‖ + ‖B‖ + ‖C‖ :=
          (norm_add_le A (B - C)).trans (by linarith [norm_sub_le B C])
        have hsq3 : ‖(η n z : ℂ) * θ_tilde z - C‖ ^ 2 ≤
            2 * ‖A‖ ^ 2 + 4 * ‖B‖ ^ 2 + 4 * ‖C‖ ^ 2 := by
          rw [hrew]; nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2,
            sq_nonneg (‖A‖ - ‖B‖ - ‖C‖), sq_nonneg (‖B‖ - ‖C‖)]
        have hA_le : ‖A‖ ^ 2 ≤ Gρ z * ∑ j : ι, ‖η n z • g j z‖ ^ 2 := by
          have h1 : ‖A‖ ≤ ∑ j : ι, ‖wirtingerDeriv (fun y ↦ (ρ y : ℂ)) z (Pi.single j 1)‖ *
              ‖η n z • g j z‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ (norm_mul _ _).le)
          have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
            (fun j : ι ↦ ‖wirtingerDeriv (fun y ↦ (ρ y : ℂ)) z (Pi.single j 1)‖)
            (fun j : ι ↦ ‖η n z • g j z‖)
          have hsqA := pow_le_pow_left₀ (norm_nonneg A) (h1.trans hcs) 2
          simpa only [mul_pow, Real.sq_sqrt (hGρ_nn z),
            Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _), Gρ] using hsqA
        have hB_le : ‖B‖ ^ 2 ≤ ‖θ z‖ ^ 2 := by
          have hη1 : ‖(η n z : ℂ)‖ ≤ 1 := by
            rw [Complex.norm_real, Real.norm_of_nonneg (hη_01 n z).1]; exact (hη_01 n z).2
          exact pow_le_pow_left₀ (norm_nonneg _)
            ((norm_mul _ _).le.trans (mul_le_of_le_one_left (norm_nonneg _) hη1)) 2
        have hC_le : ‖C‖ ^ 2 * Real.exp (-φ z) ≤ (Fintype.card ι : ℝ) * ((n : ℝ) + 1)⁻¹ *
            ∑ j : ι, ‖g j z‖ ^ 2 * Real.exp (-(φ z - ρ z)) := by
          have h1 : ‖C‖ ≤ ∑ j : ι, ‖wirtingerDeriv (fun t ↦ (η n t : ℂ)) z (Pi.single j 1)‖ *
              ‖g j z‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ (norm_mul _ _).le)
          have h2 : ‖C‖ ^ 2 ≤ (Fintype.card ι : ℝ) *
              ∑ j : ι, ‖wirtingerDeriv (fun t ↦ (η n t : ℂ)) z (Pi.single j 1)‖ ^ 2 *
                ‖g j z‖ ^ 2 := by
            refine (pow_le_pow_left₀ (norm_nonneg C) h1 2).trans ?_
            refine (norm_sq_sum_le_card_mul_sum_sq _).trans_eq ?_
            congr 1; exact Finset.sum_congr rfl fun j _ ↦ mul_pow _ _ 2
          have hexp : Real.exp (-φ z) = Real.exp (-ρ z) * Real.exp (-(φ z - ρ z)) := by
            rw [← Real.exp_add]; congr 1; ring
          have h3 : (∑ j : ι, ‖wirtingerDeriv (fun t ↦ (η n t : ℂ)) z (Pi.single j 1)‖ ^ 2 *
                ‖g j z‖ ^ 2) * Real.exp (-φ z) ≤
              ((n : ℝ) + 1)⁻¹ * ∑ j : ι, ‖g j z‖ ^ 2 * Real.exp (-(φ z - ρ z)) := by
            rw [hexp, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hdw := (hdη_err n j z hz).2
            have hnn := mul_nonneg (sq_nonneg ‖g j z‖) (Real.exp_nonneg (-(φ z - ρ z)))
            have := mul_le_mul_of_nonneg_right hdw hnn
            linarith
          have := mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg (-φ z))
          rw [mul_assoc] at this ⊢
          exact this.trans (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _))
        have htot := mul_le_mul_of_nonneg_right hsq3 (Real.exp_nonneg (-φ z))
        dsimp only [Pi.add_apply, Fn]
        nlinarith [mul_le_mul_of_nonneg_right hA_le (Real.exp_nonneg (-φ z)),
          mul_le_mul_of_nonneg_right hB_le (Real.exp_nonneg (-φ z))]
      · have h12 : IntegrableOn
            (fun z ↦ 2 * Gρ z * Fn n z + 4 * (‖θ z‖ ^ 2 * Real.exp (-φ z))) Ω μ :=
          hGρ_int.add (hθ_l2.const_mul 4)
        simp only [Pi.add_apply]
        rw [integral_add h12 (hsum_g₂.const_mul _), integral_add hGρ_int (hθ_l2.const_mul 4),
          integral_const_mul, integral_const_mul,
          integral_finsetSum Finset.univ fun j _ ↦ hg_l2₂ j]
    exact ⟨hFn_int, by dsimp only [Bn]; linarith⟩
  -- Pass n → ∞ by Fatou's lemma on μ.restrict Ω
  let F : (ι → ℂ) → ℝ := fun z ↦ (∑ j : ι, ‖g j z‖ ^ 2) * Real.exp (-φ z)
  have hBn_lim : Tendsto Bn atTop (𝓝 (4 * Θ)) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [mul_zero, zero_mul, add_zero] using
      (tendsto_const_nhds (x := 4 * Θ)).add
        ((hinv.const_mul (6 * (Fintype.card ι : ℝ))).mul_const G₂)
  have hF_nn (z) : 0 ≤ F z := mul_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _) (Real.exp_nonneg _)
  have hFn_nn (n : ℕ) : 0 ≤ᶠ[ae (μ.restrict Ω)] Fn n :=
    .of_forall fun z ↦ mul_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _) (Real.exp_nonneg _)
  have hlint_le : ∫⁻ z in Ω, ENNReal.ofReal (F z) ∂μ ≤ ENNReal.ofReal (4 * Θ) := by
    have hae_eq : (fun z ↦ ENNReal.ofReal (F z)) =ᵐ[μ.restrict Ω]
        fun z ↦ liminf (fun n ↦ ENNReal.ofReal (Fn n z)) atTop := by
      filter_upwards [ae_restrict_mem hΩ.measurableSet] with z hz
      have hev : ∀ᶠ n in atTop, Fn n z = F z :=
        (hη_ev_one z hz).mono fun n hn ↦ by simp [Fn, F, hn]
      exact (tendsto_const_nhds.congr' (hev.mono fun _ hn ↦ congrArg ENNReal.ofReal hn.symm)
        ).liminf_eq.symm
    calc ∫⁻ z in Ω, ENNReal.ofReal (F z) ∂μ
        = ∫⁻ z in Ω, liminf (fun n ↦ ENNReal.ofReal (Fn n z)) atTop ∂μ := lintegral_congr_ae hae_eq
      _ ≤ liminf (fun n ↦ ∫⁻ z in Ω, ENNReal.ofReal (Fn n z) ∂μ) atTop :=
          lintegral_liminf_le' fun n ↦ (hFn_est n).1.aemeasurable.ennreal_ofReal
      _ ≤ liminf (fun n ↦ ENNReal.ofReal (Bn n)) atTop := liminf_le_liminf (.of_forall fun n ↦
          (ofReal_integral_eq_lintegral_ofReal (hFn_est n).1 (hFn_nn n)).symm ▸
            ENNReal.ofReal_le_ofReal (hFn_est n).2)
      _ = ENNReal.ofReal (4 * Θ) := (ENNReal.continuous_ofReal.tendsto _ |>.comp hBn_lim).liminf_eq
  have hF_meas : AEStronglyMeasurable F (μ.restrict Ω) :=
    (Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦ (hg_pair j).1.norm.pow 2).mul
      ((Real.continuous_exp.comp_continuousOn hφ.continuousOn.neg).aestronglyMeasurable
        hΩ.measurableSet)
  have hF_int : IntegrableOn F Ω μ := by
    refine ⟨hF_meas, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    simp_rw [fun z ↦ Real.eNorm_eq_ofReal (hF_nn z)]
    exact hlint_le.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hF_int, (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num)
    (integral_nonneg fun _ ↦ by positivity))).mp ?_⟩
  rwa [ofReal_integral_eq_lintegral_ofReal hF_int (.of_forall hF_nn)]

private lemma exists_hasWeakDelBarOn_of_three_weights {μ : Measure (ι → ℂ)} [μ.IsAddHaarMeasure]
    {Ω : Set (ι → ℂ)} (hΩ : IsOpen Ω) {φ ρ : (ι → ℂ) → ℝ} (hφ : ContDiffOn ℝ 2 φ Ω)
    (hρ : ContDiffOn ℝ 2 ρ Ω) (hρ_nn : ∀ z ∈ Ω, 0 ≤ ρ z)
    (hlevi : ∀ z ∈ Ω, ∀ v : ι → ℂ,
      (2 * (∑ j : ι, ‖wirtingerDeriv (fun y ↦ (ρ y : ℂ)) z (Pi.single j 1)‖ ^ 2) + 1) *
        ∑ j : ι, ‖v j‖ ^ 2 ≤ (TauCeti.leviForm φ z v v).re)
    {η : ℕ → (ι → ℂ) → ℝ} (hη_sm : ∀ n, ContDiff ℝ ∞ (η n))
    (hη_01 : ∀ n z, 0 ≤ η n z ∧ η n z ≤ 1) (hη_cpt : ∀ n, HasCompactSupport (η n))
    (hη_supp : ∀ n, tsupport (η n) ⊆ Ω) (hη_ev_one : ∀ z ∈ Ω, ∀ᶠ n in atTop, η n z = 1)
    (hdη_err : ∀ n j, ∀ z ∈ Ω,
      ‖conjWirtingerDeriv (fun t ↦ (η n t : ℂ)) z (Pi.single j 1)‖ ^ 2 * Real.exp (-ρ z) ≤
          ((n : ℝ) + 1)⁻¹ ∧
        ‖wirtingerDeriv (fun t ↦ (η n t : ℂ)) z (Pi.single j 1)‖ ^ 2 * Real.exp (-ρ z) ≤
          ((n : ℝ) + 1)⁻¹)
    {f : ι → (ι → ℂ) → ℂ} (hf_sm : ∀ j, ContDiffOn ℝ ∞ (f j) Ω)
    (hf_closed : IsWeakDelBarClosedOn μ Ω f)
    (hf_int₁ : IntegrableOn (fun z ↦ (∑ j : ι, ‖f j z‖ ^ 2) * Real.exp (-(φ z - 2 * ρ z))) Ω μ) :
    ∃ u : (ι → ℂ) → ℂ, HasWeakDelBarOn μ Ω u f := by
  let φ₁ : (ι → ℂ) → ℝ := fun z ↦ φ z - 2 * ρ z
  let φ₂ : (ι → ℂ) → ℝ := fun z ↦ φ z - ρ z
  have hφ₁_c2 : ContDiffOn ℝ 2 φ₁ Ω := hφ.sub (contDiffOn_const.mul hρ)
  have hφ₂_c2 : ContDiffOn ℝ 2 φ₂ Ω := hφ.sub hρ
  let ν₀ := expWeightMeasure (μ.restrict Ω) (Ω.indicator φ)
  let ν₁ := expWeightMeasure (μ.restrict Ω) (Ω.indicator φ₁)
  let ν₂ := expWeightMeasure (μ.restrict Ω) (Ω.indicator φ₂)
  have hf_meas (j : ι) : AEStronglyMeasurable (f j) (μ.restrict Ω) :=
    (hf_sm j).continuousOn.aestronglyMeasurable hΩ.measurableSet
  have hf_l2₁ (j : ι) : IntegrableOn (fun z ↦ ‖f j z‖ ^ 2 * Real.exp (-φ₁ z)) Ω μ :=
    hf_int₁.mono' (((hf_meas j).norm.pow 2).mul
      ((Real.continuous_exp.comp_continuousOn hφ₁_c2.continuousOn.neg).aestronglyMeasurable
        hΩ.measurableSet)) (.of_forall fun z ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))]
      exact mul_le_mul_of_nonneg_right
        (single_le_sum (fun i _ ↦ sq_nonneg ‖f i z‖) (Finset.mem_univ j)) (Real.exp_nonneg _))
  have hf_mem₂ (j : ι) : MemLp (f j) 2 ν₂ := by
    rw [memLp_two_expWeightMeasure_restrict_iff hΩ hφ₂_c2.continuousOn]
    refine ⟨hf_meas j, (hf_l2₁ j).mono'
      (((hf_meas j).norm.pow 2).mul
        ((Real.continuous_exp.comp_continuousOn hφ₂_c2.continuousOn.neg).aestronglyMeasurable
          hΩ.measurableSet)) ?_⟩
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with z hz
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by dsimp only [φ₁, φ₂]; linarith [hρ_nn z hz])) (sq_nonneg _)
  have hψ_mem₂ (ψ : c2CompactOneFormsOn Ω) (j : ι) : MemLp (ψ.val j) 2 ν₂ :=
    memLp_expWeightMeasure_restrict_of_continuousOn_tsupport_subset hΩ hφ₂_c2.continuousOn
      (ψ.property j).1.continuous.continuousOn (ψ.property j).2.1 (ψ.property j).2.2
  have hT_mem (ψ : c2CompactOneFormsOn Ω) :
      MemLp (fun z ↦ (Real.exp (-ρ z) : ℂ) * weightedDelBarAdjOne φ₂ ψ.val z) 2 ν₁ := by
    obtain ⟨hcont, hzero⟩ := continuousOn_weightedDelBarAdjOne_on hΩ hφ₂_c2 ψ
    let Kψ : Set (ι → ℂ) := ⋃ j : ι, tsupport (ψ.val j)
    have hKψ_cl : IsClosed Kψ := isClosed_iUnion_of_finite fun j ↦ isClosed_tsupport _
    have hKψ_cpt : IsCompact Kψ := isCompact_iUnion fun j ↦ (ψ.property j).2.1.isCompact
    have hKψ_sub : Kψ ⊆ Ω := iUnion_subset fun j ↦ (ψ.property j).2.2
    exact memLp_expWeightMeasure_restrict_of_continuousOn_tsupport_subset hΩ hφ₁_c2.continuousOn
      ((ofRealCLM.continuous.comp_continuousOn
        (Real.continuous_exp.comp_continuousOn hρ.continuousOn.neg)).mul hcont)
      (HasCompactSupport.intro hKψ_cpt fun z hz ↦ by rw [hzero z hz, mul_zero])
      ((closure_minimal
        (fun z hz ↦ by_contra fun hm ↦ Function.mem_support.mp hz (by rw [hzero z hm, mul_zero]))
        hKψ_cl).trans hKψ_sub)
  have hθ_mem₀ (ψ : c2CompactOneFormsOn Ω) : MemLp (weightedDelBarAdjOne φ₂ ψ.val) 2 ν₀ := by
    obtain ⟨hcont, hzero⟩ := continuousOn_weightedDelBarAdjOne_on hΩ hφ₂_c2 ψ
    let Kψ : Set (ι → ℂ) := ⋃ j : ι, tsupport (ψ.val j)
    have hKψ_cl : IsClosed Kψ := isClosed_iUnion_of_finite fun j ↦ isClosed_tsupport _
    have hKψ_cpt : IsCompact Kψ := isCompact_iUnion fun j ↦ (ψ.property j).2.1.isCompact
    have hKψ_sub : Kψ ⊆ Ω := iUnion_subset fun j ↦ (ψ.property j).2.2
    exact memLp_expWeightMeasure_restrict_of_continuousOn_tsupport_subset hΩ hφ.continuousOn
      hcont (HasCompactSupport.intro hKψ_cpt hzero)
      ((closure_minimal (fun z hz ↦ by_contra fun hm ↦ Function.mem_support.mp hz (hzero z hm))
        hKψ_cl).trans hKψ_sub)
  -- Linear maps T : c2CompactOneFormsOn Ω →ₗ[ℂ] Lp ℂ 2 ν₁ and L : c2CompactOneFormsOn Ω →ₗ[ℂ] ℂ
  let T : c2CompactOneFormsOn Ω →ₗ[ℂ] Lp ℂ 2 ν₁ :=
    { toFun := fun ψ ↦ (hT_mem ψ).toLp _
      map_add' := fun ψ₁ ψ₂ ↦ Lp.ext <| by
        filter_upwards [(hT_mem (ψ₁ + ψ₂)).coeFn_toLp,
          Lp.coeFn_add ((hT_mem ψ₁).toLp _) ((hT_mem ψ₂).toLp _),
          (hT_mem ψ₁).coeFn_toLp, (hT_mem ψ₂).coeFn_toLp] with z hz had h₁ h₂
        rw [hz, had, Pi.add_apply, h₁, h₂, Submodule.coe_add,
          weightedDelBarAdjOne_add (fun j ↦ (ψ₁.property j).1.differentiable (by norm_num) z)
            (fun j ↦ (ψ₂.property j).1.differentiable (by norm_num) z), mul_add]
      map_smul' := fun c ψ ↦ Lp.ext <| by
        filter_upwards [(hT_mem (c • ψ)).coeFn_toLp, Lp.coeFn_smul c ((hT_mem ψ).toLp _),
          (hT_mem ψ).coeFn_toLp] with z hcz hsm hz
        rw [hcz, RingHom.id_apply, hsm, Pi.smul_apply, hz, Submodule.coe_smul,
          weightedDelBarAdjOne_const_smul φ₂ c ψ.val z, smul_eq_mul]; ring }
  let L : c2CompactOneFormsOn Ω →ₗ[ℂ] ℂ :=
    { toFun := fun ψ ↦ ∑ j : ι, ⟪(hf_mem₂ j).toLp (f j), (hψ_mem₂ ψ j).toLp (ψ.val j)⟫_ℂ
      map_add' := fun ψ₁ ψ₂ ↦ by
        rw [← sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← inner_add_right]
        refine congrArg _ (Lp.ext ?_)
        filter_upwards [(hψ_mem₂ (ψ₁ + ψ₂) j).coeFn_toLp,
          Lp.coeFn_add ((hψ_mem₂ ψ₁ j).toLp _) ((hψ_mem₂ ψ₂ j).toLp _),
          (hψ_mem₂ ψ₁ j).coeFn_toLp, (hψ_mem₂ ψ₂ j).coeFn_toLp] with z h12 had h1 h2
        rw [h12, had, Pi.add_apply, h1, h2]; rfl
      map_smul' := fun c ψ ↦ by
        rw [RingHom.id_apply, smul_eq_mul, mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        change ⟪(hf_mem₂ j).toLp (f j), (hψ_mem₂ (c • ψ) j).toLp ((c • ψ).val j)⟫_ℂ =
          c * ⟪(hf_mem₂ j).toLp (f j), (hψ_mem₂ ψ j).toLp (ψ.val j)⟫_ℂ
        rw [← inner_smul_right]
        refine congrArg _ (Lp.ext ?_)
        filter_upwards [(hψ_mem₂ (c • ψ) j).coeFn_toLp,
          Lp.coeFn_smul c ((hψ_mem₂ ψ j).toLp _), (hψ_mem₂ ψ j).coeFn_toLp] with z hcz hsm hz
        rw [hcz, hsm, Pi.smul_apply, hz]; rfl }
  have hL_eq (ψ : c2CompactOneFormsOn Ω) :
      L ψ = ∑ j : ι, ∫ z in Ω, conj (f j z) * ψ.val j z * Real.exp (-φ₂ z) ∂μ :=
    Finset.sum_congr rfl fun j _ ↦
      inner_toLp_expWeightMeasure_restrict hΩ hφ₂_c2.continuousOn _ _
  have hT_norm_sq (ψ : c2CompactOneFormsOn Ω) :
      ‖T ψ‖ ^ 2 = ∫ z in Ω, ‖weightedDelBarAdjOne φ₂ ψ.val z‖ ^ 2 * Real.exp (-φ z) ∂μ := by
    change ‖(hT_mem ψ).toLp _‖ ^ 2 = _
    rw [norm_toLp_expWeightMeasure_restrict_sq hΩ hφ₁_c2.continuousOn (hT_mem ψ)]
    refine setIntegral_congr_fun hΩ.measurableSet fun z _ ↦ ?_
    rw [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, mul_comm (Real.exp (-ρ z) ^ 2), mul_assoc,
      sq (Real.exp (-ρ z)), ← Real.exp_add, ← Real.exp_add]
    congr 2; dsimp only [φ₁]; ring
  let I_f : ℝ := ∫ z in Ω, (∑ j : ι, ‖f j z‖ ^ 2) * Real.exp (-φ₁ z) ∂μ
  have hIf_nn : 0 ≤ I_f := integral_nonneg fun _ ↦
    mul_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _) (Real.exp_nonneg _)
  let V := LinearMap.range T
  let Vbar := V.topologicalClosure
  let e : c2CompactOneFormsOn Ω →ₗ[ℂ] Vbar :=
    T.codRestrict Vbar fun ψ ↦ V.le_topologicalClosure (LinearMap.mem_range_self T ψ)
  have he_dense : DenseRange e := fun y ↦ mem_closure_iff_nhds.mpr fun U hU ↦ by
    rw [nhds_induced] at hU
    obtain ⟨W, hW_nhds, hWU⟩ := hU
    obtain ⟨_, hw_W, ψ, rfl⟩ := mem_closure_iff_nhds.mp y.property W hW_nhds
    exact ⟨e ψ, hWU hw_W, ⟨ψ, rfl⟩⟩
  -- Key boundedness: ‖L ψ‖ ≤ (2 * √I_f) * ‖e ψ‖
  have hL_bound (ψ : c2CompactOneFormsOn Ω) : ‖L ψ‖ ≤ (2 * √I_f) * ‖e ψ‖ := by
    obtain ⟨g, hg_mem, hsum_eq, hg_closed, hg_divΩ⟩ :=
      exists_memLp_isWeakDelBarClosedOn_div_eq_on hΩ hφ₂_c2 hf_mem₂ hf_closed ψ.property
    have hg_div₂ : ∀ w : (ι → ℂ) → ℂ, ContDiff ℝ 2 w → HasCompactSupport w → tsupport w ⊆ Ω →
        ∑ j : ι, ∫ z, conj (conjWirtingerDeriv w z (Pi.single j 1)) * g j z *
            Real.exp (-φ₂ z) ∂μ =
          ∫ z, conj (w z) * weightedDelBarAdjOne φ₂ ψ.val z * Real.exp (-φ₂ z) ∂μ := by
      intro w hw hwc hwΩ
      have h1 : ∑ j : ι, ∫ z, conj (conjWirtingerDeriv w z (Pi.single j 1)) * g j z *
            Real.exp (-φ₂ z) ∂μ =
          ∑ j : ι, ∫ z in Ω, conj (conjWirtingerDeriv w z (Pi.single j 1)) * g j z *
            Real.exp (-φ₂ z) ∂μ :=
        Finset.sum_congr rfl fun j _ ↦
          (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
            have h0 : conjWirtingerDeriv w z (Pi.single j 1) = 0 :=
              image_eq_zero_of_notMem_tsupport
                (f := fun y ↦ conjWirtingerDeriv w y (Pi.single j 1))
                fun hm ↦ hz (hwΩ (tsupport_dbar_single_subset w j hm))
            simp [h0]).symm
      have h2 : ∫ z, conj (w z) * weightedDelBarAdjOne φ₂ ψ.val z * Real.exp (-φ₂ z) ∂μ =
          ∫ z in Ω, conj (w z) * weightedDelBarAdjOne φ₂ ψ.val z * Real.exp (-φ₂ z) ∂μ :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
          have h0 : w z = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hz (hwΩ hm)
          simp [h0]).symm
      rw [h1, h2]
      exact hg_divΩ w hw hwc hwΩ
    obtain ⟨hg_int₀, hg_le₀⟩ := three_weight_cutoff_coercivity hΩ hφ hρ hlevi hη_sm hη_01
      hη_cpt hη_supp hη_ev_one hdη_err hg_mem (hθ_mem₀ ψ) hg_closed hg_div₂
    -- Cauchy–Schwarz in PiLp 2 (fun _ : ι ↦ Lp ℂ 2 ν₀)
    have hFρ_mem (j : ι) : MemLp (fun z ↦ (Real.exp (ρ z) : ℂ) * f j z) 2 ν₀ := by
      rw [memLp_two_expWeightMeasure_restrict_iff hΩ hφ.continuousOn]
      refine ⟨(ofRealCLM.continuous.comp_continuousOn
        (Real.continuous_exp.comp_continuousOn hρ.continuousOn)).aestronglyMeasurable
          hΩ.measurableSet |>.mul (hf_meas j),
        (hf_l2₁ j).congr (.of_forall fun z ↦ ?_)⟩
      dsimp only
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow,
        mul_comm (Real.exp (ρ z) ^ 2), mul_assoc, sq (Real.exp (ρ z)), ← Real.exp_add,
        ← Real.exp_add]
      congr 2; dsimp only [φ₁]; ring
    have hg_mem₀ (j : ι) : MemLp (g j) 2 ν₀ := by
      rw [memLp_two_expWeightMeasure_restrict_iff hΩ hφ.continuousOn]
      have hgm : AEStronglyMeasurable (g j) (μ.restrict Ω) :=
        ((memLp_two_expWeightMeasure_restrict_iff hΩ hφ₂_c2.continuousOn).mp (hg_mem j)).1
      refine ⟨hgm, hg_int₀.mono'
        ((hgm.norm.pow 2).mul ((Real.continuous_exp.comp_continuousOn
          hφ.continuousOn.neg).aestronglyMeasurable hΩ.measurableSet)) (.of_forall fun z ↦ ?_)⟩
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))]
      exact mul_le_mul_of_nonneg_right
        (single_le_sum (fun i _ ↦ sq_nonneg ‖g i z‖) (Finset.mem_univ j)) (Real.exp_nonneg _)
    let SF : PiLp 2 (fun _ : ι ↦ Lp ℂ 2 ν₀) := WithLp.toLp 2 fun j ↦ (hFρ_mem j).toLp _
    let SG : PiLp 2 (fun _ : ι ↦ Lp ℂ 2 ν₀) := WithLp.toLp 2 fun j ↦ (hg_mem₀ j).toLp _
    have hL_inner : L ψ = ⟪SF, SG⟫_ℂ := by
      rw [hL_eq, hsum_eq, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change _ = ⟪(hFρ_mem j).toLp _, (hg_mem₀ j).toLp _⟫_ℂ
      rw [inner_toLp_expWeightMeasure_restrict hΩ hφ.continuousOn]
      refine setIntegral_congr_fun hΩ.measurableSet fun z _ ↦ ?_
      rw [map_mul, conj_ofReal]
      have hexp : (Real.exp (ρ z) : ℂ) * (Real.exp (-φ z) : ℂ) = Real.exp (-φ₂ z) := by
        rw [← ofReal_mul, ← Real.exp_add]; congr 2; dsimp only [φ₂]; ring
      linear_combination -(conj (f j z) * g j z) * hexp
    have hSF_norm : ‖SF‖ ≤ √I_f := by
      rw [← Real.sqrt_sq (norm_nonneg SF)]
      refine Real.sqrt_le_sqrt ?_
      rw [PiLp.norm_sq_eq_of_L2]
      have hterm (j : ι) : ‖SF j‖ ^ 2 = ∫ z in Ω, ‖f j z‖ ^ 2 * Real.exp (-φ₁ z) ∂μ := by
        change ‖(hFρ_mem j).toLp _‖ ^ 2 = _
        rw [norm_toLp_expWeightMeasure_restrict_sq hΩ hφ.continuousOn (hFρ_mem j)]
        refine setIntegral_congr_fun hΩ.measurableSet fun z _ ↦ ?_
        rw [norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, mul_comm (Real.exp (ρ z) ^ 2),
          mul_assoc, sq (Real.exp (ρ z)), ← Real.exp_add, ← Real.exp_add]
        congr 2; dsimp only [φ₁]; ring
      simp_rw [hterm, ← integral_finsetSum Finset.univ fun j _ ↦ hf_l2₁ j, ← sum_mul]
      exact le_rfl
    have hSG_norm : ‖SG‖ ≤ 2 * ‖e ψ‖ := by
      have hsq : ‖SG‖ ^ 2 ≤ (2 * ‖e ψ‖) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        have hterm (j : ι) : ‖SG j‖ ^ 2 = ∫ z in Ω, ‖g j z‖ ^ 2 * Real.exp (-φ z) ∂μ := by
          change ‖(hg_mem₀ j).toLp _‖ ^ 2 = _
          exact norm_toLp_expWeightMeasure_restrict_sq hΩ hφ.continuousOn (hg_mem₀ j)
        have hg_l2₀ (j : ι) : IntegrableOn (fun z ↦ ‖g j z‖ ^ 2 * Real.exp (-φ z)) Ω μ :=
          ((memLp_two_expWeightMeasure_restrict_iff hΩ hφ.continuousOn).mp (hg_mem₀ j)).2
        simp_rw [hterm, ← integral_finsetSum Finset.univ fun j _ ↦ hg_l2₀ j, ← sum_mul]
        calc ∫ z in Ω, (∑ j : ι, ‖g j z‖ ^ 2) * Real.exp (-φ z) ∂μ
            ≤ 4 * ∫ z in Ω, ‖weightedDelBarAdjOne φ₂ ψ.val z‖ ^ 2 * Real.exp (-φ z) ∂μ := hg_le₀
          _ = 4 * ‖T ψ‖ ^ 2 := by rw [hT_norm_sq ψ]
          _ = (2 * ‖e ψ‖) ^ 2 := by
              change 4 * ‖T ψ‖ ^ 2 = (2 * ‖T ψ‖) ^ 2; ring
      nlinarith [norm_nonneg SG, norm_nonneg (e ψ)]
    rw [hL_inner]
    calc ‖⟪SF, SG⟫_ℂ‖ ≤ ‖SF‖ * ‖SG‖ := norm_inner_le_norm SF SG
      _ ≤ √I_f * (2 * ‖e ψ‖) :=
          mul_le_mul hSF_norm hSG_norm (norm_nonneg SG) (Real.sqrt_nonneg I_f)
      _ = (2 * √I_f) * ‖e ψ‖ := by ring
  -- Riesz representation on Vbar ⊆ Lp ℂ 2 ν₁
  let ℓ : StrongDual ℂ Vbar := L.extendOfNorm e
  let U_sub : Vbar := (InnerProductSpace.toDual ℂ Vbar).symm ℓ
  let U_lp : Lp ℂ 2 ν₁ := U_sub.val
  let u : (ι → ℂ) → ℂ := (U_lp : (ι → ℂ) → ℂ)
  have hu_mem : MemLp u 2 ν₁ := Lp.memLp U_lp
  obtain ⟨hu_meas, hu_int⟩ :=
    (memLp_two_expWeightMeasure_restrict_iff hΩ hφ₁_c2.continuousOn).mp hu_mem
  have hU_eq_toLp : U_lp = hu_mem.toLp u := Lp.ext hu_mem.coeFn_toLp.symm
  have hpair_id (ψ : c2CompactOneFormsOn Ω) :
      ∫ z in Ω, conj (u z) * weightedDelBarAdjOne φ₂ ψ.val z * Real.exp (-φ₂ z) ∂μ =
        ∑ j : ι, ∫ z in Ω, conj (f j z) * ψ.val j z * Real.exp (-φ₂ z) ∂μ := by
    have h1 : ⟪U_sub, e ψ⟫_ℂ = L ψ :=
      InnerProductSpace.toDual_symm_apply.trans
        (LinearMap.extendOfNorm_eq he_dense ⟨2 * √I_f, hL_bound⟩ ψ)
    have hLHS : ⟪U_sub, e ψ⟫_ℂ =
        ∫ z in Ω, conj (u z) * weightedDelBarAdjOne φ₂ ψ.val z * Real.exp (-φ₂ z) ∂μ := by
      change ⟪U_lp, (hT_mem ψ).toLp _⟫_ℂ = _
      rw [hU_eq_toLp, inner_toLp_expWeightMeasure_restrict hΩ hφ₁_c2.continuousOn]
      refine setIntegral_congr_fun hΩ.measurableSet fun z _ ↦ ?_
      have hexp : (Real.exp (-ρ z) : ℂ) * (Real.exp (-φ₁ z) : ℂ) = Real.exp (-φ₂ z) := by
        rw [← ofReal_mul, ← Real.exp_add]; congr 2; dsimp only [φ₁, φ₂]; ring
      linear_combination (conj (u z) * weightedDelBarAdjOne φ₂ ψ.val z) * hexp
    exact hLHS.symm.trans (h1.trans (hL_eq ψ))
  -- Verify HasWeakDelBarOn μ Ω u f
  refine ⟨u, locallyIntegrableOn_of_integrableOn_norm_sq_exp_neg hΩ hφ₁_c2.continuousOn hu_meas
      hu_int,
    hf_closed.locallyIntegrableOn, fun η hη hηc hηΩ j₀ ↦ ?_⟩
  let eφ₂ : (ι → ℂ) → ℂ := fun z ↦ (Real.exp (φ₂ z) : ℂ)
  have heφ₂_c2 : ContDiffOn ℝ 2 eφ₂ Ω :=
    ofRealCLM.contDiff.comp_contDiffOn (Real.contDiff_exp.comp_contDiffOn hφ₂_c2)
  have hcη_c2 : ContDiff ℝ 2 (fun z ↦ conj (η z)) := (conjCLE.contDiff.comp hη).of_le (by simp)
  have hcη_cpt : HasCompactSupport (fun z ↦ conj (η z)) := hηc.comp_left (map_zero _)
  have hcη_ts : tsupport (fun z ↦ conj (η z)) ⊆ Ω :=
    (closure_mono fun z hz ↦ by simpa using hz).trans hηΩ
  obtain ⟨hpsi_c2, hpsi_cpt, hpsi_ts⟩ :=
    contDiff_indicator_mul_of_contDiffOn hΩ heφ₂_c2 hcη_c2 hcη_cpt hcη_ts
  let ψ_fn : ι → (ι → ℂ) → ℂ := fun j z ↦
    if j = j₀ then Ω.indicator (fun w ↦ (Real.exp (φ₂ w) : ℂ) * conj (η w)) z else 0
  have hψ_mem : ψ_fn ∈ c2CompactOneFormsOn Ω := fun j ↦ by
    by_cases hj : j = j₀
    · subst hj; simpa only [ψ_fn, ↓reduceIte] using ⟨hpsi_c2, hpsi_cpt, hpsi_ts.trans hcη_ts⟩
    · simp only [ψ_fn, hj, ↓reduceIte]; exact ⟨contDiff_const, HasCompactSupport.zero, by simp⟩
  have hid := congrArg conj (hpair_id ⟨ψ_fn, hψ_mem⟩)
  have hL_conj :
      conj (∫ z in Ω, conj (u z) * weightedDelBarAdjOne φ₂ ψ_fn z * Real.exp (-φ₂ z) ∂μ) =
        -∫ z, u z * conjWirtingerDeriv η z (Pi.single j₀ 1) ∂μ := by
    rw [← integral_conj, ← integral_neg, ← integral_indicator hΩ.measurableSet]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only
    by_cases hz : z ∈ Ω
    · rw [indicator_of_mem hz]
      have hpt := weightedDelBarAdjOne_single_exp_mul_conj_on hΩ hφ₂_c2 hη j₀ hz
      simp only [ψ_fn, map_mul, conj_conj, conj_ofReal]
      linear_combination u z * hpt
    · rw [indicator_of_notMem hz]
      have hz0 : conjWirtingerDeriv η z (Pi.single j₀ 1) = 0 :=
        image_eq_zero_of_notMem_tsupport (f := fun y ↦ conjWirtingerDeriv η y (Pi.single j₀ 1))
          fun hm ↦ hz (hηΩ (tsupport_dbar_single_subset η j₀ hm))
      simp [hz0]
  have hR_conj :
      conj (∑ j : ι, ∫ z in Ω, conj (f j z) * ψ_fn j z * Real.exp (-φ₂ z) ∂μ) =
        ∫ z, f j₀ z * η z ∂μ := by
    rw [sum_eq_single j₀ (fun j _ hj ↦ by simp [ψ_fn, hj])
      (fun h ↦ absurd (Finset.mem_univ j₀) h), ← integral_conj,
      ← integral_indicator hΩ.measurableSet]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only
    by_cases hz : z ∈ Ω
    · rw [indicator_of_mem hz]
      simp only [ψ_fn, ↓reduceIte, indicator_of_mem hz, map_mul, conj_conj, conj_ofReal]
      have hexp : (Real.exp (φ₂ z) : ℂ) * (Real.exp (-φ₂ z) : ℂ) = 1 := by
        rw [← ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ofReal_one]
      linear_combination f j₀ z * η z * hexp
    · rw [indicator_of_notMem hz]
      have hz0 : η z = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hz (hηΩ hm)
      simp [hz0]
  rw [hL_conj, hR_conj] at hid
  exact neg_eq_iff_eq_neg.mp hid

end LocalizedHormander

section MainTheorem

variable {ι : Type*} [Fintype ι]

private lemma sum_norm_sq_le_card_mul_norm_sq (v : ι → ℂ) :
    ∑ j : ι, ‖v j‖ ^ 2 ≤ ((Fintype.card ι : ℝ) + 1) * ‖v‖ ^ 2 := by
  calc ∑ j : ι, ‖v j‖ ^ 2 ≤ ∑ _ : ι, ‖v‖ ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v j) 2
    _ = (Fintype.card ι : ℝ) * ‖v‖ ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ ((Fintype.card ι : ℝ) + 1) * ‖v‖ ^ 2 := by nlinarith [sq_nonneg ‖v‖]

private lemma exists_pos_levi_lower_bound_on_compact {Ω K : Set (ι → ℂ)} (hΩ : IsOpen Ω)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) {ψ : (ι → ℂ) → ℝ} (hψ_sm : ContDiffOn ℝ ∞ ψ Ω)
    (hψ_st : ∀ z ∈ Ω, TauCeti.IsStrictlyPlurisubharmonicAt ψ z) :
    ∃ c > 0, ∀ z ∈ K, ∀ v : ι → ℂ, c * ∑ j : ι, ‖v j‖ ^ 2 ≤ (TauCeti.leviForm ψ z v v).re := by
  have hB_cont : ContinuousOn (fun z : ι → ℂ ↦ fderiv ℝ (fderiv ℝ ψ) z) K :=
    (((hψ_sm.of_le (by simp : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).fderiv_of_isOpen hΩ (m := 1)
      (by norm_num)).fderiv_of_isOpen hΩ (m := 0) (by norm_num)).continuousOn.mono hKΩ
  obtain ⟨c₀, hc₀, hc₀_le⟩ := hK.exists_pos_mul_sq_norm_le_re_leviForm hB_cont fun x hx v hv ↦ by
    simpa only [TauCeti.leviForm_def] using
      TauCeti.isStrictlyPlurisubharmonicAt_iff.mp (hψ_st x (hKΩ hx)) v hv
  refine ⟨c₀ / ((Fintype.card ι : ℝ) + 1), by positivity, fun z hz v ↦ ?_⟩
  have h1 : c₀ / ((Fintype.card ι : ℝ) + 1) * ∑ j : ι, ‖v j‖ ^ 2 ≤ c₀ * ‖v‖ ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left (sum_norm_sq_le_card_mul_norm_sq v) hc₀.le
    linarith
  exact h1.trans (by simpa only [TauCeti.leviForm_def] using hc₀_le z hz v)

variable [DecidableEq ι]
/-- **Smooth `∂̄`-solvability on domains admitting a smooth strictly PSH exhaustion.**
Every smooth `∂̄`-closed `(0, 1)`-form `f` on an open set `Ω ⊆ ι → ℂ` with
`HasSmoothStrictlyPshExhaustion Ω` admits a `C^∞` primitive `u` on `Ω` satisfying
`∂̄_j u = f_j` everywhere on `Ω`. -/
theorem exists_contDiffOn_conjWirtingerDeriv_eq_of_exhaustion {Ω : Set (ι → ℂ)}
    (hΩ : HasSmoothStrictlyPshExhaustion Ω) {f : ι → (ι → ℂ) → ℂ}
    (hf_sm : ∀ j, ContDiffOn ℝ ∞ (f j) Ω) (hf_cl : IsDelBarClosedOn f Ω) :
    ∃ u : (ι → ℂ) → ℂ, ContDiffOn ℝ ∞ u Ω ∧
      ∀ z ∈ Ω, ∀ j : ι, TauCeti.conjWirtingerDeriv u z (Pi.single j 1) = f j z := by
  classical
  rcases Ω.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · exact ⟨0, contDiffOn_const, fun _ hz ↦ False.elim hz⟩
  obtain ⟨hΩ_open, ψ₀, hψ₀_sm, hψ₀_st, hψ₀_exh⟩ := hΩ
  let μ : Measure (ι → ℂ) := volume
  -- Step 1: Shift ψ₀ so that ψ ≥ 1 everywhere on Ω.
  obtain ⟨z_min, -, hz_min⟩ :=
    (hψ₀_exh (ψ₀ z₀)).exists_isMinOn ⟨z₀, hz₀, le_rfl⟩
      (hψ₀_sm.continuousOn.mono fun _ hz ↦ hz.1)
  let ψ : (ι → ℂ) → ℝ := fun z ↦ ψ₀ z - ψ₀ z_min + 1
  have hψ_ge1 : ∀ z ∈ Ω, (1 : ℝ) ≤ ψ z := fun z hz ↦ by
    by_cases hle : ψ₀ z ≤ ψ₀ z₀
    · have : ψ₀ z_min ≤ ψ₀ z := hz_min ⟨hz, hle⟩; dsimp only [ψ]; linarith
    · have : ψ₀ z_min ≤ ψ₀ z₀ := hz_min ⟨hz₀, le_rfl⟩; dsimp only [ψ]; linarith
  have hψ_sm : ContDiffOn ℝ ∞ ψ Ω := (hψ₀_sm.sub contDiffOn_const).add contDiffOn_const
  have hψ_st : ∀ z ∈ Ω, TauCeti.IsStrictlyPlurisubharmonicAt ψ z := fun z hz ↦ by
    have hfd : fderiv ℝ ψ = fderiv ℝ ψ₀ := by
      have heq : ψ = fun w ↦ ψ₀ w + (1 - ψ₀ z_min) := by ext w; dsimp only [ψ]; ring
      ext w v; rw [heq, fderiv_add_const]
    exact TauCeti.isStrictlyPlurisubharmonicAt_iff.mpr fun v hv ↦ by
      simpa only [leviForm_def, hfd] using
        TauCeti.isStrictlyPlurisubharmonicAt_iff.mp (hψ₀_st z hz) v hv
  let K (r : ℝ) : Set (ι → ℂ) := {z ∈ Ω | ψ z ≤ r}
  let U (r : ℝ) : Set (ι → ℂ) := {z ∈ Ω | ψ z < r}
  have hK_cpt (r : ℝ) : IsCompact (K r) := by
    have heq : K r = {z ∈ Ω | ψ₀ z ≤ r + ψ₀ z_min - 1} := by
      ext z; change z ∈ Ω ∧ ψ z ≤ r ↔ z ∈ Ω ∧ ψ₀ z ≤ r + ψ₀ z_min - 1
      dsimp only [ψ]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
    rw [heq]; exact hψ₀_exh _
  have hU_open (r : ℝ) : IsOpen (U r) :=
    hψ_sm.continuousOn.isOpen_inter_preimage hΩ_open isOpen_Iio
  -- Step 2: Exhaustion cutoffs η n = 1 near K(n+1), supported in U(n+2).
  have hex_cut (n : ℕ) :
      ∃ η : (ι → ℂ) → ℝ, ContDiff ℝ ∞ η ∧ range η ⊆ Icc 0 1 ∧
        (∀ x ∈ K ((n : ℝ) + 1), ∀ᶠ y in 𝓝 x, η y = 1) ∧
        HasCompactSupport η ∧ tsupport η ⊆ U ((n : ℝ) + 2) :=
    (hK_cpt ((n : ℝ) + 1)).exists_contDiff_cutoff_eventuallyEq_one (hU_open ((n : ℝ) + 2))
      fun z hz ↦ ⟨hz.1, by linarith [hz.2]⟩
  choose η hη_sm hη_rng hη_one hη_cpt hη_tsU using hex_cut
  have hη_01 (n : ℕ) (z : ι → ℂ) : 0 ≤ η n z ∧ η n z ≤ 1 := hη_rng n (mem_range_self z)
  have hη_supp (n : ℕ) : tsupport (η n) ⊆ Ω := (hη_tsU n).trans fun _ hz ↦ hz.1
  have hη_ev_one (z : ι → ℂ) (hz : z ∈ Ω) : ∀ᶠ n in atTop, η n z = 1 :=
    (Filter.eventually_ge_atTop (Nat.ceil (ψ z))).mono fun n hn ↦
      (hη_one n z ⟨hz, (Nat.le_ceil (ψ z)).trans (by exact_mod_cast le_trans hn (Nat.le_succ n))⟩
        ).self_of_nhds
  -- Uniform derivative bounds D n for η n
  have hex_D (n : ℕ) : ∃ D : ℝ, 0 ≤ D ∧ ∀ j z,
      ‖conjWirtingerDeriv (fun t ↦ (η n t : ℂ)) z (Pi.single j 1)‖ ≤ D ∧
        ‖wirtingerDeriv (fun t ↦ (η n t : ℂ)) z (Pi.single j 1)‖ ≤ D := by
    have hηC : ContDiff ℝ 1 (fun t ↦ (η n t : ℂ)) :=
      ofRealCLM.contDiff.comp ((hη_sm n).of_le (by simp))
    have hD_j (j : ι) : ∃ Dj : ℝ, 0 ≤ Dj ∧ ∀ z,
        ‖conjWirtingerDeriv (fun t ↦ (η n t : ℂ)) z (Pi.single j 1)‖ ≤ Dj ∧
          ‖wirtingerDeriv (fun t ↦ (η n t : ℂ)) z (Pi.single j 1)‖ ≤ Dj := by
      have hts_c : tsupport (fun t ↦ (η n t : ℂ)) ⊆ tsupport (η n) :=
        closure_mono fun t ht ↦ by simpa using ht
      obtain ⟨M1, hM1⟩ := (hη_cpt n).isCompact.exists_bound_of_continuousOn
        (continuous_dbar_single hηC j).continuousOn
      obtain ⟨M2, hM2⟩ := (hη_cpt n).isCompact.exists_bound_of_continuousOn
        (continuous_wderiv_single hηC j).continuousOn
      refine ⟨max 0 (max M1 M2), le_max_left _ _, fun z ↦ ?_⟩
      by_cases hz : z ∈ tsupport (η n)
      · exact ⟨(hM1 z hz).trans ((le_max_left _ _).trans (le_max_right _ _)),
          (hM2 z hz).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
      · have hd1 : conjWirtingerDeriv (fun t ↦ (η n t : ℂ)) z (Pi.single j 1) = 0 :=
          image_eq_zero_of_notMem_tsupport
            (f := fun y ↦ conjWirtingerDeriv (fun t ↦ (η n t : ℂ)) y (Pi.single j 1))
            fun hm ↦ hz (hts_c (tsupport_dbar_single_subset _ j hm))
        have hd2 : wirtingerDeriv (fun t ↦ (η n t : ℂ)) z (Pi.single j 1) = 0 :=
          image_eq_zero_of_notMem_tsupport
            (f := fun y ↦ wirtingerDeriv (fun t ↦ (η n t : ℂ)) y (Pi.single j 1))
            fun hm ↦ hz (hts_c (tsupport_wderiv_single_subset _ j hm))
        rw [hd1, hd2, norm_zero]; exact ⟨le_max_left _ _, le_max_left _ _⟩
    choose Dj hDj_nn hDj_le using hD_j
    refine ⟨∑ j : ι, Dj j, sum_nonneg fun j _ ↦ hDj_nn j, fun j z ↦ ?_⟩
    have hle : Dj j ≤ ∑ k : ι, Dj k := single_le_sum (fun k _ ↦ hDj_nn k) (Finset.mem_univ j)
    exact ⟨(hDj_le j z).1.trans hle, (hDj_le j z).2.trans hle⟩
  choose D hD_nn hD_le using hex_D
  -- Step 3: Build weight ρ = smoothRampSum b ∘ ψ controlling |∂ η_n|² e^{-ρ} ≤ (n + 1)⁻¹.
  let b : ℕ → ℝ := fun k ↦ match k with
    | 0 => 0
    | n + 1 => max 0 (Real.log (((n : ℝ) + 1) * (D n ^ 2 + 1)))
  have hb_nn (k : ℕ) : 0 ≤ b k := by cases k <;> [exact le_rfl; exact le_max_left _ _]
  let ρ : (ι → ℂ) → ℝ := fun z ↦ smoothRampSum b (ψ z)
  have hρ_c2 : ContDiffOn ℝ 2 ρ Ω :=
    (contDiff_smoothRampSum b).comp_contDiffOn (hψ_sm.of_le (by simp))
  have hρ_nn (z : ι → ℂ) (_ : z ∈ Ω) : 0 ≤ ρ z := smoothRampSum_nonneg hb_nn (ψ z)
  have hdη_err (n : ℕ) (j : ι) (z : ι → ℂ) (hz : z ∈ Ω) :
      ‖conjWirtingerDeriv (fun t ↦ (η n t : ℂ)) z (Pi.single j 1)‖ ^ 2 * Real.exp (-ρ z) ≤
          ((n : ℝ) + 1)⁻¹ ∧
        ‖wirtingerDeriv (fun t ↦ (η n t : ℂ)) z (Pi.single j 1)‖ ^ 2 * Real.exp (-ρ z) ≤
          ((n : ℝ) + 1)⁻¹ := by
    by_cases hzK : z ∈ K ((n : ℝ) + 1)
    · have hev : (fun t ↦ (η n t : ℂ)) =ᶠ[𝓝 z] fun _ ↦ (1 : ℂ) :=
        (hη_one n z hzK).mono fun y hy ↦ by simp [hy]
      have h1 : conjWirtingerDeriv (fun t ↦ (η n t : ℂ)) z (Pi.single j 1) = 0 := by
        rw [hev.conjWirtingerDeriv_eq, (differentiableAt_const (1 : ℂ)).conjWirtingerDeriv_eq_zero,
          zero_apply]
      have h2 : wirtingerDeriv (fun t ↦ (η n t : ℂ)) z (Pi.single j 1) = 0 := by
        rw [hev.wirtingerDeriv_eq, wirtingerDeriv_apply, fderiv_const_apply]; simp
      rw [h1, h2, norm_zero, zero_pow two_ne_zero, zero_mul]
      exact ⟨by positivity, by positivity⟩
    · have hgt : ((n + 1 : ℕ) : ℝ) ≤ ψ z := by
        have hnot : ¬ ψ z ≤ (n : ℝ) + 1 := fun hle ↦ hzK ⟨hz, hle⟩
        push_cast; linarith
      have hb_le : b (n + 1) ≤ ρ z := le_smoothRampSum_of_ge hb_nn hgt
      have hlog_le : Real.log (((n : ℝ) + 1) * (D n ^ 2 + 1)) ≤ ρ z :=
        (le_max_right _ _).trans hb_le
      have hexp_ge : ((n : ℝ) + 1) * (D n ^ 2 + 1) ≤ Real.exp (ρ z) := by
        have hpos : 0 < ((n : ℝ) + 1) * (D n ^ 2 + 1) := by positivity
        simpa only [Real.exp_log hpos] using Real.exp_le_exp.mpr hlog_le
      have hD_exp : D n ^ 2 * Real.exp (-ρ z) ≤ ((n : ℝ) + 1)⁻¹ := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
        have hpos : 0 < (n : ℝ) + 1 := by positivity
        rw [inv_mul_eq_div, le_div_iff₀ hpos]
        nlinarith [Real.exp_pos (ρ z)]
      exact ⟨(mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (hD_le n j z).1 2) (Real.exp_nonneg _)).trans hD_exp,
        (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (hD_le n j z).2 2) (Real.exp_nonneg _)).trans hD_exp⟩
  -- Step 4: Build weight φ = smoothRampSum a ∘ ψ dominating both curvature cφ and L²(f).
  let cφ : (ι → ℂ) → ℝ := fun z ↦
    2 * (∑ j : ι, ‖wirtingerDeriv (fun y ↦ (ρ y : ℂ)) z (Pi.single j 1)‖ ^ 2) + 1
  have hcφ_cont : ContinuousOn cφ Ω :=
    (continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun j _ ↦
      (contDiffOn_wirtingerDeriv_ofReal hΩ_open hρ_c2 j).norm.pow 2)).add continuousOn_const
  have hex_lam (k : ℕ) : ∃ lam > 0, ∀ z ∈ K ((k : ℝ) + 1), ∀ v : ι → ℂ,
      lam * ∑ j : ι, ‖v j‖ ^ 2 ≤ (TauCeti.leviForm ψ z v v).re :=
    exists_pos_levi_lower_bound_on_compact hΩ_open (hK_cpt ((k : ℝ) + 1)) (fun _ hz ↦ hz.1)
      hψ_sm hψ_st
  choose lam hlam_pos hlam_le using hex_lam
  have hex_B (k : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ K ((k : ℝ) + 1), cφ z ≤ B := by
    obtain ⟨B, hB⟩ := (hK_cpt ((k : ℝ) + 1)).exists_bound_of_continuousOn
      (hcφ_cont.mono fun _ hz ↦ hz.1)
    exact ⟨max B 0, le_max_right _ _, fun z hz ↦
      ((le_abs_self _).trans (by simpa using hB z hz)).trans (le_max_left _ _)⟩
  choose Bk hBk_nn hBk_le using hex_B
  let Mk (k : ℕ) : ℝ :=
    ∫ z in K ((k : ℝ) + 1), (∑ j : ι, ‖f j z‖ ^ 2) * Real.exp (2 * ρ z) ∂μ
  have hMk_nn (k : ℕ) : 0 ≤ Mk k := integral_nonneg fun _ ↦
    mul_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _) (Real.exp_nonneg _)
  let a : ℕ → ℝ := fun k ↦ max (Bk k / lam k) (max 0 (Real.log ((2 : ℝ) ^ k * (Mk k + 1))))
  have ha_nn (k : ℕ) : 0 ≤ a k := (le_max_left _ _).trans (le_max_right _ _)
  let φ : (ι → ℂ) → ℝ := fun z ↦ smoothRampSum a (ψ z)
  have hφ_c2 : ContDiffOn ℝ 2 φ Ω :=
    (contDiff_smoothRampSum a).comp_contDiffOn (hψ_sm.of_le (by simp))
  have hlevi (z : ι → ℂ) (hz : z ∈ Ω) (v : ι → ℂ) :
      cφ z * ∑ j : ι, ‖v j‖ ^ 2 ≤ (TauCeti.leviForm φ z v v).re := by
    let k : ℕ := ⌊ψ z⌋₊
    have hψ_nn : 0 ≤ ψ z := by linarith [hψ_ge1 z hz]
    have hk_le : (k : ℝ) ≤ ψ z := Nat.floor_le hψ_nn
    have hzK : z ∈ K ((k : ℝ) + 1) := ⟨hz, (Nat.lt_floor_add_one (ψ z)).le⟩
    have hc_le_a : cφ z ≤ a k * lam k := by
      have h1 : Bk k / lam k ≤ a k := le_max_left _ _
      calc cφ z ≤ Bk k := hBk_le k z hzK
        _ = (Bk k / lam k) * lam k := (div_mul_cancel₀ _ (hlam_pos k).ne').symm
        _ ≤ a k * lam k := mul_le_mul_of_nonneg_right h1 (hlam_pos k).le
    have ha_le_d : a k ≤ deriv (smoothRampSum a) (ψ z) := le_deriv_smoothRampSum_of_ge ha_nn hk_le
    have hcomp := TauCeti.le_re_leviForm_scalar_comp_apply_self
      (contDiff_smoothRampSum a).contDiffAt
      ((hψ_sm.of_le (by simp : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).contDiffAt (hΩ_open.mem_nhds hz))
      (iteratedDeriv_two_smoothRampSum_nonneg ha_nn (ψ z)) v
    have hsum_nn : 0 ≤ ∑ j : ι, ‖v j‖ ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
    have hd_nn : 0 ≤ deriv (smoothRampSum a) (ψ z) := deriv_smoothRampSum_nonneg ha_nn (ψ z)
    calc cφ z * ∑ j : ι, ‖v j‖ ^ 2
        ≤ (a k * lam k) * ∑ j : ι, ‖v j‖ ^ 2 := mul_le_mul_of_nonneg_right hc_le_a hsum_nn
      _ ≤ (deriv (smoothRampSum a) (ψ z) * lam k) * ∑ j : ι, ‖v j‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha_le_d (hlam_pos k).le) hsum_nn
      _ = deriv (smoothRampSum a) (ψ z) * (lam k * ∑ j : ι, ‖v j‖ ^ 2) := by ring
      _ ≤ deriv (smoothRampSum a) (ψ z) * (TauCeti.leviForm ψ z v v).re :=
          mul_le_mul_of_nonneg_left (hlam_le k z hzK v) hd_nn
      _ ≤ (TauCeti.leviForm φ z v v).re := hcomp
  -- Verify IntegrableOn for f against exp(-(φ - 2ρ))
  have hf_int₁ :
      IntegrableOn (fun z ↦ (∑ j : ι, ‖f j z‖ ^ 2) * Real.exp (-(φ z - 2 * ρ z))) Ω μ := by
    let F₁ : (ι → ℂ) → ℝ := fun z ↦ (∑ j : ι, ‖f j z‖ ^ 2) * Real.exp (-(φ z - 2 * ρ z))
    have hF₁_nn (z : ι → ℂ) : 0 ≤ F₁ z :=
      mul_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _) (Real.exp_nonneg _)
    have hF₁_cont : ContinuousOn F₁ Ω :=
      (continuousOn_finsetSum Finset.univ fun j _ ↦ (hf_sm j).continuousOn.norm.pow 2).mul
        (Real.continuous_exp.comp_continuousOn
          (hφ_c2.continuousOn.sub (continuousOn_const.mul hρ_c2.continuousOn)).neg)
    refine ⟨hF₁_cont.aestronglyMeasurable hΩ_open.measurableSet, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    change ∫⁻ z in Ω, ‖F₁ z‖ₑ ∂μ < ⊤
    simp_rw [fun z ↦ Real.eNorm_eq_ofReal (hF₁_nn z)]
    let S (k : ℕ) : Set (ι → ℂ) := U ((k : ℝ) + 1) \ U (k : ℝ)
    have hΩ_sub : Ω ⊆ ⋃ k : ℕ, S k := fun z hz ↦ by
      refine mem_iUnion.mpr ⟨⌊ψ z⌋₊, ⟨hz, Nat.lt_floor_add_one (ψ z)⟩, fun hlt ↦ ?_⟩
      linarith [Nat.floor_le (by linarith [hψ_ge1 z hz] : 0 ≤ ψ z), hlt.2]
    have hshell (k : ℕ) : ∫⁻ z in S k, ENNReal.ofReal (F₁ z) ∂μ ≤
        ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := by
      have hSk_sub : S k ⊆ K ((k : ℝ) + 1) := fun z hz ↦ ⟨hz.1.1, hz.1.2.le⟩
      have hK_sub : K ((k : ℝ) + 1) ⊆ Ω := fun _ hz ↦ hz.1
      have hG_int : IntegrableOn (fun z ↦ (∑ j : ι, ‖f j z‖ ^ 2) * Real.exp (2 * ρ z))
          (K ((k : ℝ) + 1)) μ :=
        (((continuousOn_finsetSum Finset.univ fun j _ ↦ (hf_sm j).continuousOn.norm.pow 2).mul
          (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hρ_c2.continuousOn))
          ).mono hK_sub).integrableOn_compact (hK_cpt ((k : ℝ) + 1))
      have hpt (z : ι → ℂ) (hz : z ∈ S k) :
          F₁ z ≤ ((2 : ℝ) ^ k * (Mk k + 1))⁻¹ *
            ((∑ j : ι, ‖f j z‖ ^ 2) * Real.exp (2 * ρ z)) := by
        have hk_le : (k : ℝ) ≤ ψ z := by
          by_contra hlt; exact hz.2 ⟨hz.1.1, not_le.mp hlt⟩
        have hlog_le : Real.log ((2 : ℝ) ^ k * (Mk k + 1)) ≤ φ z :=
          ((le_max_right _ _).trans (le_max_right _ _)).trans (le_smoothRampSum_of_ge ha_nn hk_le)
        have hpos : 0 < (2 : ℝ) ^ k * (Mk k + 1) := by positivity [hMk_nn k]
        have hexp_le : Real.exp (-φ z) ≤ ((2 : ℝ) ^ k * (Mk k + 1))⁻¹ := by
          rw [Real.exp_neg]
          refine inv_anti₀ hpos ?_
          simpa only [Real.exp_log hpos] using Real.exp_le_exp.mpr hlog_le
        have hrew : F₁ z = Real.exp (-φ z) * ((∑ j : ι, ‖f j z‖ ^ 2) * Real.exp (2 * ρ z)) := by
          dsimp only [F₁]
          rw [show -(φ z - 2 * ρ z) = -φ z + 2 * ρ z by ring, Real.exp_add]; ring
        rw [hrew]
        exact mul_le_mul_of_nonneg_right hexp_le
          (mul_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _) (Real.exp_nonneg _))
      calc ∫⁻ z in S k, ENNReal.ofReal (F₁ z) ∂μ
          ≤ ∫⁻ z in S k, ENNReal.ofReal (((2 : ℝ) ^ k * (Mk k + 1))⁻¹ *
              ((∑ j : ι, ‖f j z‖ ^ 2) * Real.exp (2 * ρ z))) ∂μ :=
            setLIntegral_mono' ((hU_open _).measurableSet.diff (hU_open _).measurableSet)
              fun z hz ↦ ENNReal.ofReal_le_ofReal (hpt z hz)
        _ ≤ ∫⁻ z in K ((k : ℝ) + 1), ENNReal.ofReal (((2 : ℝ) ^ k * (Mk k + 1))⁻¹ *
              ((∑ j : ι, ‖f j z‖ ^ 2) * Real.exp (2 * ρ z))) ∂μ :=
            lintegral_mono_set hSk_sub
        _ = ENNReal.ofReal (((2 : ℝ) ^ k * (Mk k + 1))⁻¹ * Mk k) := by
            rw [← ofReal_integral_eq_lintegral_ofReal (hG_int.const_mul _)
              (.of_forall fun _ ↦ by positivity [hMk_nn k]), integral_const_mul]
        _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [one_div, inv_pow, mul_inv, mul_assoc]
            refine mul_le_of_le_one_right (by positivity) ?_
            rw [inv_mul_le_iff₀ (by linarith [hMk_nn k])]
            linarith
    have hgeom : ∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ k) < ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) summable_geometric_two]
      exact ENNReal.ofReal_lt_top
    calc ∫⁻ z in Ω, ENNReal.ofReal (F₁ z) ∂μ
        ≤ ∫⁻ z in ⋃ k : ℕ, S k, ENNReal.ofReal (F₁ z) ∂μ := lintegral_mono_set hΩ_sub
      _ ≤ ∑' k : ℕ, ∫⁻ z in S k, ENNReal.ofReal (F₁ z) ∂μ := lintegral_iUnion_le _ _
      _ ≤ ∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := tsum_le_tsum hshell
      _ < ⊤ := hgeom
  -- Step 5: Obtain weak ∂̄-primitive via three-weight Riesz representation, then C^∞ upgrade.
  have hf_wcl : IsWeakDelBarClosedOn μ Ω f :=
    hf_cl.isWeakDelBarClosedOn hΩ_open fun j ↦ (hf_sm j).of_le (by simp)
  obtain ⟨u_raw, hu_weak⟩ := exists_hasWeakDelBarOn_of_three_weights (μ := μ) hΩ_open hφ_c2 hρ_c2
    hρ_nn hlevi hη_sm hη_01 hη_cpt hη_supp hη_ev_one hdη_err hf_sm hf_wcl hf_int₁
  obtain ⟨u, hu_sm, hu_dbar, -⟩ :=
    exists_contDiffOn_ae_eq_of_hasWeakDelBarOn hΩ_open hf_sm hf_cl hu_weak
  exact ⟨u, hu_sm, hu_dbar⟩

end MainTheorem

end Complex
