module

public import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.Basic

import PaperLib.Analysis.SeveralComplexVariables.LeviCriterion
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import TauCeti.Analysis.Complex.Poisson.Integral
import TauCeti.Analysis.Complex.QuadraticLeviForm

/-!
# Local Plurisubharmonic Characterization, Interval Convex Profiles, and Richberg Gluing

This module develops local-to-global permanence principles for continuous real-valued
plurisubharmonic functions on complex normed spaces:

1. **Local characterization**: on an open subset `U ⊆ V`, a continuous function `φ : V → ℝ` is
   plurisubharmonic on `U` if and only if every point of `U` admits an open neighborhood `W ⊆ U` on
   which `φ` is plurisubharmonic, proved in arbitrary dimension by comparing unit-disc slices with
   their planar Poisson extensions under strict quadratic perturbations.
2. **Interval convex-monotone post-composition and negative-cone profiles**: post-composing a
   continuous plurisubharmonic function `φ` taking values in a convex set `s ⊆ ℝ` with a continuous,
   convex, monotone profile `χ : ℝ → ℝ` on `s` preserves continuity and plurisubharmonicity; in
   particular, `z ↦ -(-φ z) ^ θ` (`0 < θ ≤ 1`) and `z ↦ -Real.log (-φ z)` are continuous and
   plurisubharmonic whenever `φ < 0`, with sharpness of `θ ≤ 1` witnessed at `θ = 2` on the unit
   disc.
3. **Two-domain gluing, Richberg finite-cover patching, and `C²_c` Levi compensation**:
   collar-dominated two-domain gluing (`Complex.pshGlue`), finite-cover maximum patching
   (`Complex.richbergPatch`), and global plurisubharmonic compensation `η z + M * ‖z‖ ^ 2` for
   compactly supported `C²` perturbations.

## Main declarations

* `Complex.isPlurisubharmonicOn_coe_of_forall_exists_isOpen`,
  `Complex.isPlurisubharmonicOn_coe_iff_forall_exists_isOpen`: local characterization of continuous
  real-valued plurisubharmonic functions on open sets.
* `Complex.IsPlurisubharmonicOn.comp_convexOn_monotoneOn`,
  `Complex.IsPlurisubharmonicOn.neg_rpow_neg`, `Complex.IsPlurisubharmonicOn.neg_log_neg`,
  `Complex.isPlurisubharmonicOn_norm_sq_sub_five_fourths_unitDisc`,
  `Complex.not_isPlurisubharmonicOn_neg_sq_neg_unitDisc`,
  `Complex.isPlurisubharmonicOn_neg_sq_neg_norm_sq_sub_two_unitDisc`: convex-monotone
  post-composition on convex subsets of `ℝ`, negative-cone power and logarithmic profiles, and the
  `θ = 2` sharpness witness on `ball (0 : ℂ) 1`.
* `Complex.pshGlue`, `Complex.pshGlue_def`, `Complex.pshGlue_of_mem`, `Complex.pshGlue_of_notMem`,
  `Complex.isPlurisubharmonicOn_pshGlue`: two-domain plurisubharmonic gluing across an open boundary
  collar.
* `Complex.richbergPatch`, `Complex.richbergPatch_def`, `Complex.richbergPatch_of_not_exists`,
  `Complex.le_richbergPatch`, `Complex.richbergPatch_le`,
  `Complex.IsPlurisubharmonicOn.finset_sup'`, `Complex.isPlurisubharmonicOn_richbergPatch`: Richberg
  finite-cover maximum patching.
* `Complex.exists_add_norm_sq_isPlurisubharmonicOn_of_innerProductSpace`,
  `Complex.exists_add_norm_sq_isPlurisubharmonicOn`: quadratic Levi compensation for compactly
  supported `C²` functions on complex inner product spaces and `EuclideanSpace ℂ (Fin n)`.

## References

* Tianlong Yu, *On the log-hyperconvexity index of pseudoconvex H$\ddot{o}$lder domains in
  $\mathbb{C}^n$*, arXiv:2402.05047 (2025) (source licensed under CC BY 4.0).
-/

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped ENNReal Topology

namespace Complex

/-! ### 1. Local characterization of continuous plurisubharmonic functions -/

section LocalCharacterization

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

private lemma exists_harmonicOnNhd_poissonExtension {g : ℂ → ℝ}
    (hg : ContinuousOn g (sphere 0 1)) :
    ∃ P : ℂ → ℝ, ContinuousOn P (closedBall 0 1) ∧
      HarmonicOnNhd P (ball (0 : ℂ) 1) ∧
      (∀ ζ ∈ sphere (0 : ℂ) 1, P ζ = g ζ) ∧
      P 0 = Real.circleAverage g 0 1 := by
  classical
  have hg_abs : ContinuousOn g (sphere 0 |(1 : ℝ)|) := by simpa using hg
  let P : ℂ → ℝ := (ball (0 : ℂ) 1).piecewise (TauCeti.planarPoissonIntegral g 0 1) g
  have hPb : ∀ ζ ∈ ball (0 : ℂ) 1, P ζ = TauCeti.planarPoissonIntegral g 0 1 ζ :=
    fun ζ hζ ↦ piecewise_eq_of_mem _ _ _ hζ
  have hPs : ∀ ζ ∈ sphere (0 : ℂ) 1, P ζ = g ζ := fun ζ hζ ↦ by
    refine piecewise_eq_of_notMem _ _ _ ?_
    rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hζ]
    exact lt_irrefl 1
  have hhar := TauCeti.harmonicOnNhd_planarPoissonIntegral hg_abs.circleIntegrable'
  have hP_har : HarmonicOnNhd P (ball (0 : ℂ) 1) := fun w hw ↦ by
    have hwc : w ∈ (sphere (0 : ℂ) |(1 : ℝ)|)ᶜ := by
      simp only [mem_compl_iff, mem_sphere_zero_iff_norm, abs_one]
      exact (mem_ball_zero_iff.1 hw).ne
    have heq : P =ᶠ[𝓝 w] TauCeti.planarPoissonIntegral g 0 1 := by
      filter_upwards [isOpen_ball.mem_nhds hw] with y hy using hPb y hy
    exact (harmonicAt_congr_nhds heq).2 (hhar w hwc)
  refine ⟨P, ?_, hP_har, hPs, ?_⟩
  · intro ζ hζ
    by_cases hζb : ζ ∈ ball (0 : ℂ) 1
    · exact (hP_har ζ hζb).1.continuousAt.continuousWithinAt
    · have hζs : ζ ∈ sphere (0 : ℂ) 1 :=
        mem_sphere_zero_iff_norm.2 (le_antisymm (by simpa using hζ) (by simpa using hζb))
      rw [ContinuousWithinAt, hPs ζ hζs, ← ball_union_sphere, nhdsWithin_union]
      have ht := TauCeti.tendsto_planarPoissonIntegral hg_abs (by simpa using hζs)
      simp only [abs_one] at ht
      exact (ht.congr' (eventually_nhdsWithin_iff.2
        (Eventually.of_forall fun w hw ↦ (hPb w hw).symm))).sup
        ((hg ζ hζs).tendsto.congr' (eventually_nhdsWithin_iff.2
          (Eventually.of_forall fun w hw ↦ (hPs w hw).symm)))
  · rw [hPb 0 (mem_ball_self zero_lt_one), TauCeti.planarPoissonIntegral_def]
    refine Real.circleAverage_congr_sphere fun ζ hζ ↦ ?_
    have hζ1 : ‖ζ‖ = 1 := by simpa using hζ
    simp [poissonKernel_def, hζ1]

private lemma circleAverage_norm_sq (c : ℂ) (R : ℝ) :
    Real.circleAverage (fun ζ : ℂ ↦ ‖ζ‖ ^ 2) c R = ‖c‖ ^ 2 + R ^ 2 := by
  let lin : ℂ → ℝ := fun ζ ↦ ((2 : ℂ) * (ζ - c) * star c).re
  have hlin_har : HarmonicOnNhd lin (closedBall c |R|) := fun w _ ↦ by
    have ha : AnalyticAt ℂ (fun ζ : ℂ ↦ (2 : ℂ) * (ζ - c) * star c) w :=
      ((analyticAt_const.mul (analyticAt_id.sub analyticAt_const)).mul analyticAt_const)
    exact ha.harmonicAt_re
  have hlin_avg : Real.circleAverage lin c R = 0 := by
    simpa [lin] using hlin_har.circleAverage_eq
  have hsph : EqOn (fun ζ : ℂ ↦ ‖ζ‖ ^ 2) (fun ζ : ℂ ↦ (‖c‖ ^ 2 + R ^ 2) + lin ζ)
      (sphere c |R|) := fun ζ hζ ↦ by
    have hdist : ‖ζ - c‖ ^ 2 = R ^ 2 := by
      have hn : ‖ζ - c‖ = |R| := by simpa [mem_sphere_iff_norm] using hζ
      rw [hn, sq_abs]
    have hexpand : ‖ζ‖ ^ 2 = ‖c‖ ^ 2 + ‖ζ - c‖ ^ 2 + lin ζ := by
      rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
      simp only [lin, normSq_apply, sub_re, sub_im, mul_re, mul_im, star_def, conj_re, conj_im,
        re_ofNat, im_ofNat]
      ring
    dsimp only
    rw [hexpand, hdist]
  have hlin_ci : CircleIntegrable lin c R :=
    (by fun_prop : Continuous lin).continuousOn.circleIntegrable'
  rw [Real.circleAverage_congr_sphere hsph,
    Real.circleAverage_fun_add continuousOn_const.circleIntegrable' hlin_ci,
    Real.circleAverage_const, hlin_avg, add_zero]

/-- If `φ : V → ℝ` is continuous on `U` and every point `z ∈ U` admits an open neighborhood `W ⊆ U`
on which `φ` is plurisubharmonic, then `φ` is plurisubharmonic on `U`. -/
public theorem isPlurisubharmonicOn_coe_of_forall_exists_isOpen {U : Set V} {φ : V → ℝ}
    (hφ : ContinuousOn φ U)
    (hloc : ∀ z ∈ U, ∃ W : Set V, IsOpen W ∧ z ∈ W ∧ W ⊆ U ∧
      IsPlurisubharmonicOn (fun w ↦ (φ w : EReal)) W) :
    IsPlurisubharmonicOn (fun z ↦ (φ z : EReal)) U := by
  refine (isPlurisubharmonicOn_coe_iff hφ).2 fun z₀ _ v hD ↦ ?_
  let f : ℂ → ℝ := fun ζ ↦ φ (z₀ + ζ • v)
  have hf_cont : ContinuousOn f (closedBall (0 : ℂ) 1) :=
    hφ.comp (by fun_prop) fun ζ hζ ↦ hD (mem_image_of_mem _ hζ)
  obtain ⟨P, hP_cont, hP_har, hP_sph, hP0⟩ :=
    exists_harmonicOnNhd_poissonExtension (hf_cont.mono sphere_subset_closedBall)
  suffices ∀ ε : ℝ, 0 < ε → f 0 - P 0 ≤ ε by
    by_contra! hlt
    have hf0 : f 0 = φ z₀ := by simp [f]
    have hlt' : P 0 < f 0 := by rwa [hP0, hf0]
    linarith [this ((f 0 - P 0) / 2) (half_pos (sub_pos.2 hlt'))]
  intro ε hε
  let q : ℂ → ℝ := fun ζ ↦ ε * (‖ζ‖ ^ 2 - 1)
  let h : ℂ → ℝ := fun ζ ↦ f ζ - P ζ + q ζ
  have hq_cont : Continuous q := by fun_prop
  have hh_cont : ContinuousOn h (closedBall (0 : ℂ) 1) :=
    (hf_cont.sub hP_cont).add hq_cont.continuousOn
  obtain ⟨ζs, hζs_cb, hζs_max⟩ :=
    (isCompact_closedBall (0 : ℂ) 1).exists_isMaxOn (nonempty_closedBall.2 zero_le_one) hh_cont
  have hζs_not_ball : ζs ∉ ball (0 : ℂ) 1 := fun hζs_b ↦ by
    have hz_mem : z₀ + ζs • v ∈ U := hD (mem_image_of_mem _ hζs_cb)
    obtain ⟨W, hW_open, hzW, hWU, hW_psh⟩ := hloc (z₀ + ζs • v) hz_mem
    obtain ⟨δ, hδ_pos, hδ_W⟩ := Metric.isOpen_iff.1
      (hW_open.preimage (by fun_prop : Continuous fun w : ℂ ↦ (z₀ + ζs • v) + w • v)) 0
      (by simpa using hzW)
    have h1_sub : 0 < 1 - ‖ζs‖ := sub_pos.2 (mem_ball_zero_iff.1 hζs_b)
    let ρ : ℝ := min (δ / 2) ((1 - ‖ζs‖) / 2)
    have hρ_pos : 0 < ρ := lt_min (half_pos hδ_pos) (half_pos h1_sub)
    have hρ_δ : ρ < δ := (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
    have hρ_ball : closedBall ζs |ρ| ⊆ ball (0 : ℂ) 1 := fun w hw ↦ by
      rw [mem_closedBall_iff_norm, abs_of_pos hρ_pos] at hw
      rw [mem_ball_zero_iff]
      have hρ_le : ρ ≤ (1 - ‖ζs‖) / 2 := min_le_right _ _
      have htri : ‖w‖ ≤ ‖ζs‖ + ‖w - ζs‖ := norm_le_insert' w ζs
      linarith
    have hD_W : (fun w : ℂ ↦ (z₀ + ζs • v) + w • v) '' closedBall (0 : ℂ) ρ ⊆ W := by
      rintro _ ⟨w, hw, rfl⟩
      exact hδ_W (mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hw).trans_lt hρ_δ))
    have hf_submean : f ζs ≤ Real.circleAverage f ζs ρ := by
      have hsub := hW_psh.le_circleAverage_of_pos (hφ.mono hWU) hzW hρ_pos hD_W
      have hfun : (fun w : ℂ ↦ φ ((z₀ + ζs • v) + w • v)) = fun w ↦ f (w + ζs) := by
        funext w
        dsimp only [f]
        rw [add_assoc, ← add_smul, add_comm ζs w]
      rwa [hfun, Real.circleAverage_map_add_const] at hsub
    have hP_mean : Real.circleAverage P ζs ρ = P ζs := (hP_har.mono hρ_ball).circleAverage_eq
    have hq_mean : Real.circleAverage q ζs ρ = q ζs + ε * ρ ^ 2 := by
      have hnsq_ci : CircleIntegrable (fun ζ : ℂ ↦ ‖ζ‖ ^ 2) ζs ρ :=
        (by fun_prop : Continuous fun ζ : ℂ ↦ ‖ζ‖ ^ 2).continuousOn.circleIntegrable'
      have hsub_ci : CircleIntegrable (fun ζ : ℂ ↦ ‖ζ‖ ^ 2 - 1) ζs ρ :=
        hnsq_ci.sub continuousOn_const.circleIntegrable'
      have hsmul : q = ε • fun ζ : ℂ ↦ ‖ζ‖ ^ 2 - 1 := rfl
      rw [hsmul, Real.circleAverage_smul, smul_eq_mul,
        Real.circleAverage_fun_sub hnsq_ci continuousOn_const.circleIntegrable',
        circleAverage_norm_sq, Real.circleAverage_const]
      change ε * (‖ζs‖ ^ 2 + ρ ^ 2 - 1) = ε * (‖ζs‖ ^ 2 - 1) + ε * ρ ^ 2
      ring
    have hcb_sub : sphere ζs |ρ| ⊆ closedBall (0 : ℂ) 1 :=
      sphere_subset_closedBall.trans (hρ_ball.trans ball_subset_closedBall)
    have hf_ci : CircleIntegrable f ζs ρ := (hf_cont.mono hcb_sub).circleIntegrable'
    have hP_ci : CircleIntegrable P ζs ρ := (hP_cont.mono hcb_sub).circleIntegrable'
    have hq_ci : CircleIntegrable q ζs ρ := hq_cont.continuousOn.circleIntegrable'
    have hh_ci : CircleIntegrable h ζs ρ := (hf_ci.sub hP_ci).add hq_ci
    have hh_avg_eq : Real.circleAverage h ζs ρ =
        Real.circleAverage f ζs ρ - P ζs + q ζs + ε * ρ ^ 2 := by
      change Real.circleAverage ((f - P) + q) ζs ρ = _
      rw [Real.circleAverage_add (hf_ci.sub hP_ci) hq_ci, Real.circleAverage_sub hf_ci hP_ci,
        hP_mean, hq_mean]
      ring
    have hh_avg_le : Real.circleAverage h ζs ρ ≤ h ζs :=
      Real.circleAverage_mono_on_of_le_circle hh_ci fun w hw ↦ isMaxOn_iff.1 hζs_max w (hcb_sub hw)
    have hpos : 0 < ε * ρ ^ 2 := mul_pos hε (sq_pos_of_pos hρ_pos)
    dsimp only [h] at hh_avg_le
    linarith
  have hζs_sph : ζs ∈ sphere (0 : ℂ) 1 :=
    mem_sphere_zero_iff_norm.2 (le_antisymm (by simpa using hζs_cb) (by simpa using hζs_not_ball))
  have hh_max_zero : h ζs = 0 := by
    have hnorm1 : ‖ζs‖ = 1 := by simpa using hζs_sph
    simp [h, q, hP_sph ζs hζs_sph, hnorm1]
  have hh0_le : h 0 ≤ 0 :=
    (isMaxOn_iff.1 hζs_max 0 (mem_closedBall_self zero_le_one)).trans_eq hh_max_zero
  have hh0_eq : h 0 = f 0 - P 0 - ε := by
    simp [h, q]
    ring
  linarith

/-- **Local characterization of continuous plurisubharmonic functions.** On an open subset `U` of a
complex normed space `V`, a continuous function `φ : V → ℝ` is plurisubharmonic on `U` if and only
if every `z ∈ U` admits an open neighborhood `W ⊆ U` on which `φ` is plurisubharmonic. -/
public theorem isPlurisubharmonicOn_coe_iff_forall_exists_isOpen {U : Set V} (hU : IsOpen U)
    {φ : V → ℝ} (hφ : ContinuousOn φ U) :
    IsPlurisubharmonicOn (fun z ↦ (φ z : EReal)) U ↔
      ∀ z ∈ U, ∃ W : Set V, IsOpen W ∧ z ∈ W ∧ W ⊆ U ∧
        IsPlurisubharmonicOn (fun w ↦ (φ w : EReal)) W :=
  ⟨fun h _ hz ↦ ⟨U, hU, hz, Subset.rfl, h⟩, isPlurisubharmonicOn_coe_of_forall_exists_isOpen hφ⟩

end LocalCharacterization

/-! ### 2. Interval convex-monotone post-composition and negative-cone profiles -/

section IntervalConvexProfiles

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

private lemma circleMap_mem_unitDisc_image (z v : V) (θ : ℝ) :
    z + circleMap 0 1 θ • v ∈ (fun ζ : ℂ ↦ z + ζ • v) '' closedBall (0 : ℂ) 1 :=
  mem_image_of_mem _ (sphere_subset_closedBall (circleMap_mem_sphere 0 zero_le_one θ))

private lemma setAverage_Ioc_two_pi_eq_circleAverage (g : ℂ → ℝ) :
    (⨍ θ in Ioc (0 : ℝ) (2 * Real.pi), g (circleMap 0 1 θ)) = Real.circleAverage g 0 1 := by
  rw [Real.circleAverage_eq_intervalAverage, ← uIoc_of_le Real.two_pi_pos.le]

/-- **Interval convex-monotone post-composition.** If `φ : V → ℝ` is continuous and
plurisubharmonic on `U ⊆ V` with `MapsTo φ U s` for a convex set `s ⊆ ℝ`, and `χ : ℝ → ℝ` is
continuous, convex, and monotone on `s`, then `χ ∘ φ` is continuous and plurisubharmonic on `U`. -/
public theorem IsPlurisubharmonicOn.comp_convexOn_monotoneOn {φ : V → ℝ} {U : Set V} {s : Set ℝ}
    (hφ : ContinuousOn φ U) (hu : IsPlurisubharmonicOn (fun z ↦ (φ z : EReal)) U)
    (hs : Convex ℝ s) (hmaps : MapsTo φ U s) {χ : ℝ → ℝ}
    (hχ_cont : ContinuousOn χ s) (hχ_conv : ConvexOn ℝ s χ) (hχ_mono : MonotoneOn χ s) :
    ContinuousOn (fun z ↦ χ (φ z)) U ∧
      IsPlurisubharmonicOn (fun z ↦ (χ (φ z) : EReal)) U := by
  have hcomp_cont : ContinuousOn (fun z ↦ χ (φ z)) U := hχ_cont.comp hφ hmaps
  refine ⟨hcomp_cont, (isPlurisubharmonicOn_coe_iff hcomp_cont).2 fun z hz v hD ↦ ?_⟩
  let γ : ℝ → ℝ := fun θ ↦ φ (z + circleMap 0 1 θ • v)
  have hγ_mem : ∀ θ : ℝ, γ θ ∈ s := fun θ ↦ hmaps (hD (circleMap_mem_unitDisc_image z v θ))
  have hγ_cont : Continuous γ :=
    hφ.comp_continuous (by fun_prop) fun θ ↦ hD (circleMap_mem_unitDisc_image z v θ)
  have hχγ_cont : Continuous (χ ∘ γ) := hχ_cont.comp_continuous hγ_cont hγ_mem
  let K : Set ℝ := Icc 0 (2 * Real.pi)
  have hK_ne : K.Nonempty := nonempty_Icc.2 Real.two_pi_pos.le
  obtain ⟨θa, _, hmin⟩ := isCompact_Icc.exists_isMinOn hK_ne hγ_cont.continuousOn
  obtain ⟨θb, _, hmax⟩ := isCompact_Icc.exists_isMaxOn hK_ne hγ_cont.continuousOn
  let I : Set ℝ := Icc (min (γ θa) (φ z)) (Max.max (γ θb) (φ z))
  have hmin_s : min (γ θa) (φ z) ∈ s := min_rec' (· ∈ s) (hγ_mem θa) (hmaps hz)
  have hmax_s : Max.max (γ θb) (φ z) ∈ s := max_rec' (· ∈ s) (hγ_mem θb) (hmaps hz)
  have hI_sub : I ⊆ s := hs.ordConnected.out hmin_s hmax_s
  have hφz_I : φ z ∈ I := ⟨min_le_right _ _, le_max_right _ _⟩
  have hγ_ae : ∀ᵐ θ ∂volume.restrict (Ioc (0 : ℝ) (2 * Real.pi)), γ θ ∈ I :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun θ hθ ↦
      ⟨(min_le_left _ _).trans (isMinOn_iff.1 hmin θ (Ioc_subset_Icc_self hθ)),
        (isMaxOn_iff.1 hmax θ (Ioc_subset_Icc_self hθ)).trans (le_max_left _ _)⟩
  have hμ0 : volume (Ioc (0 : ℝ) (2 * Real.pi)) ≠ 0 := by
    rw [Real.volume_Ioc, sub_zero]
    exact (ENNReal.ofReal_pos.2 Real.two_pi_pos).ne'
  have hμ_top : volume (Ioc (0 : ℝ) (2 * Real.pi)) ≠ ⊤ := by
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  obtain ⟨havg_I, hjensen⟩ :=
    (hχ_conv.subset hI_sub (convex_Icc _ _)).set_average_mem_epigraph
      (hχ_cont.mono hI_sub) isClosed_Icc hμ0 hμ_top hγ_ae
      (hγ_cont.intervalIntegrable 0 (2 * Real.pi)).1
      (hχγ_cont.intervalIntegrable 0 (2 * Real.pi)).1
  dsimp only [γ, Function.comp_def] at havg_I hjensen
  rw [setAverage_Ioc_two_pi_eq_circleAverage (fun ζ ↦ φ (z + ζ • v))] at havg_I hjensen
  rw [setAverage_Ioc_two_pi_eq_circleAverage (fun ζ ↦ χ (φ (z + ζ • v)))] at hjensen
  exact (hχ_mono (hI_sub hφz_I) (hI_sub havg_I) (hu.le_circleAverage hφ hz hD)).trans hjensen

/-- **Negative fractional-power profile.** If `φ : V → ℝ` is continuous and plurisubharmonic on `U`
with `φ z < 0` for all `z ∈ U`, and `0 < θ ≤ 1`, then `z ↦ -(-φ z) ^ θ` is continuous and
plurisubharmonic on `U`. -/
public theorem IsPlurisubharmonicOn.neg_rpow_neg {φ : V → ℝ} {U : Set V}
    (hφ : ContinuousOn φ U) (hu : IsPlurisubharmonicOn (fun z ↦ (φ z : EReal)) U)
    (hneg : ∀ z ∈ U, φ z < 0) {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1) :
    ContinuousOn (fun z ↦ -(-φ z) ^ θ) U ∧
      IsPlurisubharmonicOn (fun z ↦ ((-(-φ z) ^ θ : ℝ) : EReal)) U := by
  let χ : ℝ → ℝ := fun x ↦ -(-x) ^ θ
  have hcont : ContinuousOn χ (Iio 0) :=
    (continuous_neg.continuousOn.rpow_const fun _ _ ↦ Or.inr hθ₀.le).neg
  have hconv : ConvexOn ℝ (Iio 0) χ :=
    ((Real.concaveOn_rpow hθ₀.le hθ₁).neg.comp_linearMap (-LinearMap.id)).subset
      (fun _ (hx : _ < 0) ↦ neg_nonneg.2 hx.le) (convex_Iio 0)
  have hmono : MonotoneOn χ (Iio 0) :=
    StrictMonoOn.monotoneOn fun x (hx : x < 0) y (hy : y < 0) hxy ↦
      neg_lt_neg (Real.rpow_lt_rpow (neg_nonneg.2 hy.le) (neg_lt_neg hxy) hθ₀)
  exact hu.comp_convexOn_monotoneOn hφ (convex_Iio 0) hneg hcont hconv hmono

/-- **Negative logarithmic profile.** If `φ : V → ℝ` is continuous and plurisubharmonic on `U` with
`φ z < 0` for all `z ∈ U`, then `z ↦ -Real.log (-φ z)` is continuous and plurisubharmonic on `U`. -/
public theorem IsPlurisubharmonicOn.neg_log_neg {φ : V → ℝ} {U : Set V}
    (hφ : ContinuousOn φ U) (hu : IsPlurisubharmonicOn (fun z ↦ (φ z : EReal)) U)
    (hneg : ∀ z ∈ U, φ z < 0) :
    ContinuousOn (fun z ↦ -Real.log (-φ z)) U ∧
      IsPlurisubharmonicOn (fun z ↦ ((-Real.log (-φ z) : ℝ) : EReal)) U := by
  let χ : ℝ → ℝ := fun x ↦ -Real.log (-x)
  have hcont : ContinuousOn χ (Iio 0) :=
    (Real.continuousOn_log.comp continuous_neg.continuousOn
      (show MapsTo (fun x : ℝ ↦ -x) (Iio 0) {0}ᶜ from
        fun _ hx ↦ mem_compl_singleton_iff.2 (neg_pos.2 hx).ne')).neg
  have hconv : ConvexOn ℝ (Iio 0) χ := by
    have hc := strictConcaveOn_log_Ioi.concaveOn.neg.comp_linearMap (-LinearMap.id)
    have hpre : (-LinearMap.id : ℝ →ₗ[ℝ] ℝ) ⁻¹' Ioi (0 : ℝ) = Iio 0 := by ext x; simp
    rwa [hpre] at hc
  have hmono : MonotoneOn χ (Iio 0) := fun x _ y (hy : y < 0) hxy ↦
    neg_le_neg (Real.log_le_log (neg_pos.2 hy) (neg_le_neg hxy))
  exact hu.comp_convexOn_monotoneOn hφ (convex_Iio 0) hneg hcont hconv hmono

private lemma circleAverage_neg_sq_neg_norm_sq_sub (C : ℝ) (c v : ℂ) :
    Real.circleAverage (fun ζ : ℂ ↦ -(-(‖c + ζ • v‖ ^ 2 - C)) ^ 2) 0 1 =
      -(-(‖c‖ ^ 2 - C)) ^ 2 + ‖v‖ ^ 2 * (2 * C - 4 * ‖c‖ ^ 2 - ‖v‖ ^ 2) := by
  let A : ℝ := C - ‖c‖ ^ 2 - ‖v‖ ^ 2
  let H : ℂ → ℝ := fun ζ ↦
    (((4 * A : ℝ) : ℂ) * (ζ * v * star c) - 2 * (ζ * v * star c) ^ 2).re
  have hH_har : HarmonicOnNhd H (closedBall 0 |(1 : ℝ)|) := fun w _ ↦ by
    have ha : AnalyticAt ℂ
        (fun ζ : ℂ ↦ ((4 * A : ℝ) : ℂ) * (ζ * v * star c) - 2 * (ζ * v * star c) ^ 2) w :=
      (analyticAt_const.mul ((analyticAt_id.mul analyticAt_const).mul analyticAt_const)).sub
        (analyticAt_const.mul (((analyticAt_id.mul analyticAt_const).mul analyticAt_const).pow 2))
    exact ha.harmonicAt_re
  have hH_avg : Real.circleAverage H 0 1 = 0 := by
    simpa [H] using hH_har.circleAverage_eq
  have hsph : EqOn (fun ζ : ℂ ↦ -(-(‖c + ζ • v‖ ^ 2 - C)) ^ 2)
      (fun ζ ↦ (-A ^ 2 - 2 * ‖v‖ ^ 2 * ‖c‖ ^ 2) + H ζ) (sphere 0 |(1 : ℝ)|) := fun ζ hζ ↦ by
    have hζ1 : ‖ζ‖ = 1 := by simpa using hζ
    let u : ℂ := ζ * v * star c
    have hu_norm : ‖u‖ ^ 2 = ‖v‖ ^ 2 * ‖c‖ ^ 2 := by
      simp [u, hζ1, mul_pow]
    have hadd_sq : ‖c + ζ • v‖ ^ 2 = ‖c‖ ^ 2 + ‖v‖ ^ 2 + 2 * u.re := by
      have hzv : ‖ζ * v‖ ^ 2 = ‖v‖ ^ 2 := by simp [hζ1]
      have hexp : ‖c + ζ * v‖ ^ 2 = ‖c‖ ^ 2 + ‖ζ * v‖ ^ 2 + 2 * u.re := by
        rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
        simp only [u, normSq_apply, add_re, add_im, mul_re, mul_im, star_def, conj_re, conj_im]
        ring
      simpa only [smul_eq_mul, hzv] using hexp
    have hu_re_sq : 4 * u.re ^ 2 = 2 * ‖u‖ ^ 2 + (2 * u ^ 2).re := by
      rw [← normSq_eq_norm_sq]
      simp only [normSq_apply, sq, mul_re, mul_im, re_ofNat, im_ofNat]
      ring
    have hH_eq : H ζ = 4 * A * u.re - (2 * u ^ 2).re := by
      simp [H, u, sub_re]
    dsimp only
    rw [hadd_sq, hH_eq]
    dsimp only [A]
    linear_combination -hu_re_sq - 2 * hu_norm
  have hH_ci : CircleIntegrable H 0 1 := (by fun_prop : Continuous H).continuousOn.circleIntegrable'
  rw [Real.circleAverage_congr_sphere hsph,
    Real.circleAverage_fun_add continuousOn_const.circleIntegrable' hH_ci,
    Real.circleAverage_const, hH_avg, add_zero]
  dsimp only [A]
  ring

/-- On the open unit disc `ball (0 : ℂ) 1`, the radial function `ζ ↦ ‖ζ‖ ^ 2 - 5 / 4` is
continuous, strictly negative, and plurisubharmonic. -/
public theorem isPlurisubharmonicOn_norm_sq_sub_five_fourths_unitDisc :
    ContinuousOn (fun ζ : ℂ ↦ ‖ζ‖ ^ 2 - 5 / 4) (ball (0 : ℂ) 1) ∧
      (∀ ζ ∈ ball (0 : ℂ) 1, ‖ζ‖ ^ 2 - 5 / 4 < 0) ∧
      IsPlurisubharmonicOn (fun ζ : ℂ ↦ ((‖ζ‖ ^ 2 - 5 / 4 : ℝ) : EReal)) (ball (0 : ℂ) 1) := by
  refine ⟨(by fun_prop : Continuous fun ζ : ℂ ↦ ‖ζ‖ ^ 2 - 5 / 4).continuousOn, fun ζ hζ ↦ ?_, ?_⟩
  · have h1 : ‖ζ‖ < 1 := mem_ball_zero_iff.1 hζ
    nlinarith [norm_nonneg ζ]
  · have hsq : IsPlurisubharmonicOn (fun ζ : ℂ ↦ ((‖ζ‖ ^ 2 : ℝ) : EReal)) (ball (0 : ℂ) 1) := by
      refine (isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg isOpen_ball
        (contDiff_norm_sq ℂ).contDiffOn).2 fun ζ _ v ↦ ?_
      rw [TauCeti.leviForm_norm_sq]
      simp [← ofReal_pow]
    exact (hsq.add (isPlurisubharmonicOn_coe_const (-5 / 4) (ball (0 : ℂ) 1))).congr fun ζ _ ↦ by
      simp [sub_eq_add_neg, EReal.coe_add, neg_div]

/-- **Sharpness of `θ ≤ 1` in `IsPlurisubharmonicOn.neg_rpow_neg`.** For the continuous strictly
negative radial plurisubharmonic function `φ ζ = ‖ζ‖ ^ 2 - 5 / 4` on `ball (0 : ℂ) 1`, the `θ = 2`
profile `ζ ↦ -(-φ ζ) ^ 2` fails to be plurisubharmonic on `ball (0 : ℂ) 1`. -/
public theorem not_isPlurisubharmonicOn_neg_sq_neg_unitDisc :
    ¬ IsPlurisubharmonicOn
        (fun ζ : ℂ ↦ ((-(-(‖ζ‖ ^ 2 - 5 / 4)) ^ 2 : ℝ) : EReal)) (ball (0 : ℂ) 1) := by
  intro hpsh
  let g : ℂ → ℝ := fun ζ ↦ -(-(‖ζ‖ ^ 2 - 5 / 4)) ^ 2
  have hg_cont : ContinuousOn g (ball (0 : ℂ) 1) := (by fun_prop : Continuous g).continuousOn
  have hc_mem : (4 / 5 : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    norm_num
  have hD : (fun ζ : ℂ ↦ (4 / 5 : ℂ) + ζ • (1 / 10 : ℂ)) '' closedBall (0 : ℂ) 1 ⊆
      ball (0 : ℂ) 1 := by
    rintro _ ⟨ζ, hζ, rfl⟩
    dsimp only
    rw [mem_ball_zero_iff]
    have hζ_le : ‖ζ‖ ≤ 1 := mem_closedBall_zero_iff.1 hζ
    have htri : ‖(4 / 5 : ℂ) + ζ • (1 / 10 : ℂ)‖ ≤ ‖(4 / 5 : ℂ)‖ + ‖ζ‖ * ‖(1 / 10 : ℂ)‖ := by
      simpa [smul_eq_mul] using norm_add_le (4 / 5 : ℂ) (ζ * (1 / 10 : ℂ))
    have hc_norm : ‖(4 / 5 : ℂ)‖ = 4 / 5 := by norm_num
    have hv_norm : ‖(1 / 10 : ℂ)‖ = 1 / 10 := by norm_num
    rw [hc_norm, hv_norm] at htri
    linarith
  have hle := hpsh.le_circleAverage hg_cont hc_mem hD
  dsimp only [g] at hle
  rw [circleAverage_neg_sq_neg_norm_sq_sub (5 / 4) (4 / 5) (1 / 10)] at hle
  have hc_norm : ‖(4 / 5 : ℂ)‖ = 4 / 5 := by norm_num
  have hv_norm : ‖(1 / 10 : ℂ)‖ = 1 / 10 := by norm_num
  rw [hc_norm, hv_norm] at hle
  norm_num at hle

/-- On `ball (0 : ℂ) 1`, the larger shift `φ₀ ζ = ‖ζ‖ ^ 2 - 2` has `θ = 2` profile
`ζ ↦ -(-φ₀ ζ) ^ 2` still plurisubharmonic on `ball (0 : ℂ) 1`. -/
public theorem isPlurisubharmonicOn_neg_sq_neg_norm_sq_sub_two_unitDisc :
    IsPlurisubharmonicOn
      (fun ζ : ℂ ↦ ((-(-(‖ζ‖ ^ 2 - 2)) ^ 2 : ℝ) : EReal)) (ball (0 : ℂ) 1) := by
  have hg_cont : ContinuousOn (fun ζ : ℂ ↦ -(-(‖ζ‖ ^ 2 - 2)) ^ 2) (ball (0 : ℂ) 1) :=
    (by fun_prop : Continuous fun ζ : ℂ ↦ -(-(‖ζ‖ ^ 2 - 2)) ^ 2).continuousOn
  refine (isPlurisubharmonicOn_coe_iff hg_cont).2 fun c _ v hD ↦ ?_
  rw [circleAverage_neg_sq_neg_norm_sq_sub 2 c v]
  have hplus : ‖c + v‖ < 1 := mem_ball_zero_iff.1
    (hD ⟨1, by simp, by simp⟩)
  have hminus : ‖c - v‖ < 1 := mem_ball_zero_iff.1
    (hD ⟨-1, by simp, by simp [sub_eq_add_neg]⟩)
  have hpara : ‖c + v‖ ^ 2 + ‖c - v‖ ^ 2 = 2 * ‖c‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
    rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
    simp only [normSq_apply, add_re, add_im, sub_re, sub_im]
    ring
  have hsum_le : ‖c‖ ^ 2 + ‖v‖ ^ 2 ≤ 1 := by
    nlinarith [norm_nonneg (c + v), norm_nonneg (c - v)]
  nlinarith [sq_nonneg ‖v‖]

end IntervalConvexProfiles

/-! ### 3. Two-domain gluing, Richberg finite-cover patching, and quadratic Levi compensation -/

section PatchingDefs

variable {V : Type*}

/-- Two-domain real gluing function equal to `max (u₁ z) (u₂ z)` for `z ∈ U₂` and `u₁ z` for
`z ∉ U₂`. -/
public noncomputable def pshGlue (U₂ : Set V) (u₁ u₂ : V → ℝ) (z : V) : ℝ := by
  classical exact if z ∈ U₂ then max (u₁ z) (u₂ z) else u₁ z

/-- Explicit unfolding of `Complex.pshGlue`. -/
public theorem pshGlue_def (U₂ : Set V) (u₁ u₂ : V → ℝ) (z : V) [Decidable (z ∈ U₂)] :
    pshGlue U₂ u₁ u₂ z = if z ∈ U₂ then max (u₁ z) (u₂ z) else u₁ z := by
  unfold pshGlue
  split_ifs <;> rfl

@[simp, grind =]
public theorem pshGlue_of_mem {U₂ : Set V} (u₁ u₂ : V → ℝ) {z : V} (hz : z ∈ U₂) :
    pshGlue U₂ u₁ u₂ z = max (u₁ z) (u₂ z) := by
  classical
  rw [pshGlue_def]
  simp [hz]

@[simp, grind =]
public theorem pshGlue_of_notMem {U₂ : Set V} (u₁ u₂ : V → ℝ) {z : V} (hz : z ∉ U₂) :
    pshGlue U₂ u₁ u₂ z = u₁ z := by
  classical
  rw [pshGlue_def]
  simp [hz]

/-- Richberg finite-cover patching function taking `max_{i : z ∈ U i} f i z` whenever
`{i | z ∈ U i}` is nonempty and `0` outside `⋃ i, U i`. -/
public noncomputable def richbergPatch {ι : Type*} [Fintype ι] (U : ι → Set V) (f : ι → V → ℝ)
    (z : V) : ℝ := by
  classical exact
    if h : (Finset.univ.filter fun i ↦ z ∈ U i).Nonempty then
      (Finset.univ.filter fun i ↦ z ∈ U i).sup' h (fun i ↦ f i z)
    else 0

/-- Explicit unfolding of `Complex.richbergPatch`. -/
public theorem richbergPatch_def {ι : Type*} [Fintype ι] (U : ι → Set V) (f : ι → V → ℝ) (z : V)
    [DecidablePred fun i ↦ z ∈ U i] :
    richbergPatch U f z =
      if h : (Finset.univ.filter fun i ↦ z ∈ U i).Nonempty then
        (Finset.univ.filter fun i ↦ z ∈ U i).sup' h (fun i ↦ f i z)
      else 0 := by
  unfold richbergPatch
  congr!

@[simp, grind =]
public theorem richbergPatch_of_not_exists {ι : Type*} [Fintype ι] {U : ι → Set V} (f : ι → V → ℝ)
    {z : V} (hz : ¬ ∃ i, z ∈ U i) :
    richbergPatch U f z = 0 := by
  classical
  rw [richbergPatch_def]
  have hnot : ¬ (Finset.univ.filter fun i ↦ z ∈ U i).Nonempty := by
    rintro ⟨i, hi⟩
    exact hz ⟨i, (Finset.mem_filter.1 hi).2⟩
  simp [hnot]

/-- Pointwise lower bound `f i z ≤ richbergPatch U f z` whenever `z ∈ U i`. -/
public theorem le_richbergPatch {ι : Type*} [Fintype ι] {U : ι → Set V} (f : ι → V → ℝ)
    {i : ι} {z : V} (hz : z ∈ U i) :
    f i z ≤ richbergPatch U f z := by
  classical
  rw [richbergPatch_def]
  have hi : i ∈ Finset.univ.filter fun j ↦ z ∈ U j :=
    Finset.mem_filter.2 ⟨Finset.mem_univ i, hz⟩
  have hne : (Finset.univ.filter fun j ↦ z ∈ U j).Nonempty := ⟨i, hi⟩
  simp only [hne, ↓reduceDIte]
  exact Finset.le_sup' (fun j ↦ f j z) hi

/-- Pointwise upper bound `richbergPatch U f z ≤ B` at any covered point `z` where every active
branch satisfies `f i z ≤ B`. -/
public theorem richbergPatch_le {ι : Type*} [Fintype ι] {U : ι → Set V} {f : ι → V → ℝ} {z : V}
    {B : ℝ} (hne : ∃ i, z ∈ U i) (hle : ∀ i, z ∈ U i → f i z ≤ B) :
    richbergPatch U f z ≤ B := by
  classical
  obtain ⟨i₀, hi₀⟩ := hne
  have hS : (Finset.univ.filter fun j ↦ z ∈ U j).Nonempty :=
    ⟨i₀, Finset.mem_filter.2 ⟨Finset.mem_univ i₀, hi₀⟩⟩
  rw [richbergPatch_def]
  simp only [hS, ↓reduceDIte]
  exact Finset.sup'_le hS (fun j ↦ f j z) fun j hj ↦ hle j (Finset.mem_filter.1 hj).2

end PatchingDefs

section PatchingTheorems

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

private lemma coe_max_real (a b : ℝ) :
    ((max a b : ℝ) : EReal) = max (a : EReal) (b : EReal) := by
  rcases le_total a b with h | h <;> simp [h]

/-- **Two-domain plurisubharmonic gluing.** Let `U₁, U₂ ⊆ V` be open sets, let `u₁ : V → ℝ` be
continuous and plurisubharmonic on `U₁`, and let `u₂ : V → ℝ` be continuous and plurisubharmonic on
`U₁ ∩ U₂`. If around every boundary point `z ∈ U₁ ∩ frontier U₂` we eventually have `u₂ w < u₁ w`
for `w ∈ U₁ ∩ U₂`, then `pshGlue U₂ u₁ u₂` is continuous and plurisubharmonic on `U₁`. -/
public theorem isPlurisubharmonicOn_pshGlue {U₁ U₂ : Set V} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    {u₁ u₂ : V → ℝ}
    (hu₁_cont : ContinuousOn u₁ U₁) (hu₁_psh : IsPlurisubharmonicOn (fun z ↦ (u₁ z : EReal)) U₁)
    (hu₂_cont : ContinuousOn u₂ (U₁ ∩ U₂))
    (hu₂_psh : IsPlurisubharmonicOn (fun z ↦ (u₂ z : EReal)) (U₁ ∩ U₂))
    (hdom : ∀ z ∈ U₁ ∩ frontier U₂, ∀ᶠ w in 𝓝 z, w ∈ U₁ ∩ U₂ → u₂ w < u₁ w) :
    ContinuousOn (pshGlue U₂ u₁ u₂) U₁ ∧
      IsPlurisubharmonicOn (fun z ↦ (pshGlue U₂ u₁ u₂ z : EReal)) U₁ := by
  have hloc : ∀ z ∈ U₁, ∃ N : Set V, IsOpen N ∧ z ∈ N ∧ N ⊆ U₁ ∧
      ContinuousOn (pshGlue U₂ u₁ u₂) N ∧
      IsPlurisubharmonicOn (fun w ↦ (pshGlue U₂ u₁ u₂ w : EReal)) N := fun z hz₁ ↦ by
    by_cases hz₂ : z ∈ U₂
    · refine ⟨U₁ ∩ U₂, hU₁.inter hU₂, ⟨hz₁, hz₂⟩, inter_subset_left, ?_, ?_⟩
      · exact ((hu₁_cont.mono inter_subset_left).sup hu₂_cont).congr fun w hw ↦
          pshGlue_of_mem u₁ u₂ hw.2
      · exact ((hu₁_psh.mono inter_subset_left).max hu₂_psh).congr fun w hw ↦ by
          dsimp only
          rw [pshGlue_of_mem u₁ u₂ hw.2, coe_max_real]
    · by_cases hz_cl : z ∈ closure U₂
      · have hz_fr : z ∈ U₁ ∩ frontier U₂ := by
          refine ⟨hz₁, hz_cl, ?_⟩
          rwa [hU₂.interior_eq]
        obtain ⟨V₀, hV₀_sub, hV₀_open, hzV₀⟩ := _root_.mem_nhds_iff.1 (hdom z hz_fr)
        refine ⟨U₁ ∩ V₀, hU₁.inter hV₀_open, ⟨hz₁, hzV₀⟩, inter_subset_left, ?_, ?_⟩
        · refine (hu₁_cont.mono inter_subset_left).congr fun w hw ↦ ?_
          by_cases hw₂ : w ∈ U₂
          · rw [pshGlue_of_mem u₁ u₂ hw₂]
            exact max_eq_left (hV₀_sub hw.2 ⟨hw.1, hw₂⟩).le
          · exact pshGlue_of_notMem u₁ u₂ hw₂
        · refine (hu₁_psh.mono inter_subset_left).congr fun w hw ↦ ?_
          by_cases hw₂ : w ∈ U₂
          · rw [pshGlue_of_mem u₁ u₂ hw₂, max_eq_left (hV₀_sub hw.2 ⟨hw.1, hw₂⟩).le]
          · rw [pshGlue_of_notMem u₁ u₂ hw₂]
      · refine ⟨U₁ \ closure U₂, hU₁.sdiff isClosed_closure, ⟨hz₁, hz_cl⟩, sdiff_subset, ?_, ?_⟩
        · exact (hu₁_cont.mono sdiff_subset).congr fun w hw ↦
            pshGlue_of_notMem u₁ u₂ fun hw₂ ↦ hw.2 (subset_closure hw₂)
        · exact (hu₁_psh.mono sdiff_subset).congr fun w hw ↦ by
            rw [pshGlue_of_notMem u₁ u₂ fun hw₂ ↦ hw.2 (subset_closure hw₂)]
  have hcont : ContinuousOn (pshGlue U₂ u₁ u₂) U₁ := fun z hz ↦ by
    obtain ⟨N, hN_open, hzN, _, hN_cont, _⟩ := hloc z hz
    exact (hN_cont.continuousAt (hN_open.mem_nhds hzN)).continuousWithinAt
  exact ⟨hcont, isPlurisubharmonicOn_coe_of_forall_exists_isOpen hcont fun z hz ↦ by
    obtain ⟨N, hN_open, hzN, hNU, _, hN_psh⟩ := hloc z hz
    exact ⟨N, hN_open, hzN, hNU, hN_psh⟩⟩

/-- Finite nonempty suprema of continuous real-valued plurisubharmonic functions on `U` are
continuous and plurisubharmonic on `U`. -/
public theorem IsPlurisubharmonicOn.finset_sup' {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f : ι → V → ℝ} {U : Set V}
    (hf_cont : ∀ i ∈ s, ContinuousOn (f i) U)
    (hf_psh : ∀ i ∈ s, IsPlurisubharmonicOn (fun z ↦ (f i z : EReal)) U) :
    ContinuousOn (fun z ↦ s.sup' hs (fun i ↦ f i z)) U ∧
      IsPlurisubharmonicOn (fun z ↦ ((s.sup' hs (fun i ↦ f i z) : ℝ) : EReal)) U := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa only [Finset.sup'_singleton] using
      ⟨hf_cont a (Finset.mem_singleton_self a), hf_psh a (Finset.mem_singleton_self a)⟩
  | cons a t hat ht ih =>
    obtain ⟨ht_cont, ht_psh⟩ := ih
      (fun i hi ↦ hf_cont i (Finset.mem_cons_of_mem hi))
      (fun i hi ↦ hf_psh i (Finset.mem_cons_of_mem hi))
    have ha_cont := hf_cont a (Finset.mem_cons_self a t)
    have ha_psh := hf_psh a (Finset.mem_cons_self a t)
    refine ⟨(ha_cont.sup ht_cont).congr fun z _ ↦ Finset.sup'_cons ht (fun i ↦ f i z), ?_⟩
    exact (ha_psh.max ht_psh).congr fun z _ ↦ by
      dsimp only
      rw [Finset.sup'_cons ht (fun i ↦ f i z)]
      exact (coe_max_real (f a z) (t.sup' ht fun i ↦ f i z)).symm

/-- **Richberg finite-cover maximum patching.** Let `{U i}_{i : ι}` be a finite family of open
subsets of `V` covering an open set `W ⊆ ⋃ i, U i`, and let each `f i : V → ℝ` be continuous and
plurisubharmonic on `W ∩ U i`. Assume that for every `z ∈ W` there exists `k` with `z ∈ U k` such
that for every `i` with `z ∉ U i`, `f i w < f k w` holds for all `w ∈ W ∩ U i` sufficiently close to
`z`. Then `richbergPatch U f` is continuous and plurisubharmonic on `W`. -/
public theorem isPlurisubharmonicOn_richbergPatch {ι : Type*} [Fintype ι] {U : ι → Set V}
    (hU : ∀ i, IsOpen (U i)) {W : Set V} (hW : IsOpen W) (hcover : W ⊆ ⋃ i, U i)
    {f : ι → V → ℝ}
    (hf_cont : ∀ i, ContinuousOn (f i) (W ∩ U i))
    (hf_psh : ∀ i, IsPlurisubharmonicOn (fun z ↦ (f i z : EReal)) (W ∩ U i))
    (hdom : ∀ z ∈ W, ∃ k, z ∈ U k ∧ ∀ i, z ∉ U i → ∀ᶠ w in 𝓝 z, w ∈ W ∩ U i → f i w < f k w) :
    ContinuousOn (richbergPatch U f) W ∧
      IsPlurisubharmonicOn (fun z ↦ (richbergPatch U f z : EReal)) W := by
  have hloc : ∀ z₀ ∈ W, ∃ N : Set V, IsOpen N ∧ z₀ ∈ N ∧ N ⊆ W ∧
      ContinuousOn (richbergPatch U f) N ∧
      IsPlurisubharmonicOn (fun w ↦ (richbergPatch U f w : EReal)) N := fun z₀ hz₀ ↦ by
    classical
    obtain ⟨i₀, hi₀⟩ := mem_iUnion.1 (hcover hz₀)
    let I₀ : Finset ι := Finset.univ.filter fun i ↦ z₀ ∈ U i
    have hI₀ : I₀.Nonempty := ⟨i₀, Finset.mem_filter.2 ⟨Finset.mem_univ i₀, hi₀⟩⟩
    obtain ⟨k, hk_U, hk_dom⟩ := hdom z₀ hz₀
    have hk_I₀ : k ∈ I₀ := Finset.mem_filter.2 ⟨Finset.mem_univ k, hk_U⟩
    let J₀ : Finset ι := Finset.univ.filter fun i ↦ z₀ ∉ U i
    have hmem_nhds :
        (W ∩ (⋂ i ∈ I₀, U i) ∩ ⋂ j ∈ J₀, {w : V | w ∈ W ∩ U j → f j w < f k w}) ∈ 𝓝 z₀ :=
      Filter.inter_mem
        (Filter.inter_mem (hW.mem_nhds hz₀)
          ((Filter.biInter_finset_mem I₀).2 fun i hi ↦ (hU i).mem_nhds (Finset.mem_filter.1 hi).2))
        ((Filter.biInter_finset_mem J₀).2 fun j hj ↦ hk_dom j (Finset.mem_filter.1 hj).2)
    obtain ⟨N, hN_sub, hN_open, hz₀N⟩ := _root_.mem_nhds_iff.1 hmem_nhds
    have hNW : N ⊆ W := fun w hw ↦ (hN_sub hw).1.1
    have hN_I₀ : ∀ i ∈ I₀, N ⊆ W ∩ U i := fun i hi w hw ↦
      ⟨(hN_sub hw).1.1, mem_iInter₂.1 (hN_sub hw).1.2 i hi⟩
    have heq_N : EqOn (richbergPatch U f) (fun w ↦ I₀.sup' hI₀ (fun i ↦ f i w)) N := fun w hw ↦ by
      refine le_antisymm ?_ ?_
      · refine richbergPatch_le ⟨k, (hN_I₀ k hk_I₀ hw).2⟩ fun j hjw ↦ ?_
        by_cases hjz₀ : z₀ ∈ U j
        · exact Finset.le_sup' (fun i ↦ f i w) (Finset.mem_filter.2 ⟨Finset.mem_univ j, hjz₀⟩)
        · have hj_J₀ : j ∈ J₀ := Finset.mem_filter.2 ⟨Finset.mem_univ j, hjz₀⟩
          have hlt : f j w < f k w :=
            mem_iInter₂.1 (hN_sub hw).2 j hj_J₀ ⟨hNW hw, hjw⟩
          exact hlt.le.trans (Finset.le_sup' (fun i ↦ f i w) hk_I₀)
      · exact Finset.sup'_le hI₀ (fun i ↦ f i w) fun i hi ↦
          le_richbergPatch f (hN_I₀ i hi hw).2
    obtain ⟨hsup_cont, hsup_psh⟩ := IsPlurisubharmonicOn.finset_sup' hI₀
      (fun i hi ↦ (hf_cont i).mono (hN_I₀ i hi))
      (fun i hi ↦ (hf_psh i).mono (hN_I₀ i hi))
    exact ⟨N, hN_open, hz₀N, hNW, hsup_cont.congr heq_N,
      hsup_psh.congr fun w hw ↦ by rw [heq_N hw]⟩
  have hcont : ContinuousOn (richbergPatch U f) W := fun z hz ↦ by
    obtain ⟨N, hN_open, hzN, _, hN_cont, _⟩ := hloc z hz
    exact (hN_cont.continuousAt (hN_open.mem_nhds hzN)).continuousWithinAt
  exact ⟨hcont, isPlurisubharmonicOn_coe_of_forall_exists_isOpen hcont fun z hz ↦ by
    obtain ⟨N, hN_open, hzN, hNW, _, hN_psh⟩ := hloc z hz
    exact ⟨N, hN_open, hzN, hNW, hN_psh⟩⟩

end PatchingTheorems

section LeviCompensation

/-- **Quadratic Levi compensation on complex inner product spaces.** For every compactly supported
`C²` function `η : E → ℝ` on a complex inner product space `E`, there exists `M > 0` such that
`z ↦ η z + M * ‖z‖ ^ 2` is of class `C²` and plurisubharmonic on `univ`. -/
public theorem exists_add_norm_sq_isPlurisubharmonicOn_of_innerProductSpace
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {η : E → ℝ} (hη : ContDiff ℝ 2 η) (hsupp : HasCompactSupport η) :
    ∃ M : ℝ, 0 < M ∧ ContDiff ℝ 2 (fun z ↦ η z + M * ‖z‖ ^ 2) ∧
      IsPlurisubharmonicOn (fun z ↦ ((η z + M * ‖z‖ ^ 2 : ℝ) : EReal)) Set.univ := by
  have hd2_cont : Continuous fun z : E ↦ ‖iteratedFDeriv ℝ 2 η z‖ :=
    (hη.continuous_iteratedFDeriv (by norm_num)).norm
  obtain ⟨B, hB⟩ := hsupp.exists_bound_of_continuousOn hd2_cont.continuousOn
  let B' : ℝ := max B 0
  have hB'_nonneg : 0 ≤ B' := le_max_right B 0
  have hd2_le : ∀ z : E, ‖iteratedFDeriv ℝ 2 η z‖ ≤ B' := fun z ↦ by
    by_cases hz : z ∈ tsupport η
    · have hBz : |‖iteratedFDeriv ℝ 2 η z‖| ≤ B := by simpa using hB z hz
      exact (le_abs_self _).trans (hBz.trans (le_max_left B 0))
    · have heq : η =ᶠ[𝓝 z] (0 : E → ℝ) := notMem_tsupport_iff_eventuallyEq.1 hz
      have hz_zero : iteratedFDeriv ℝ 2 η z = 0 := by
        rw [(heq.iteratedFDeriv ℝ 2).eq_of_nhds]
        simp
      simpa [hz_zero] using hB'_nonneg
  have hquad_abs : ∀ z u : E, |fderiv ℝ (fderiv ℝ η) z u u| ≤ B' * ‖u‖ ^ 2 := fun z u ↦ by
    have h2 : iteratedFDeriv ℝ 2 η z ![u, u] = fderiv ℝ (fderiv ℝ η) z u u :=
      iteratedFDeriv_two_apply η z ![u, u]
    rw [← h2]
    have hop := (iteratedFDeriv ℝ 2 η z).le_opNorm ![u, u]
    simp only [Real.norm_eq_abs, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      ← sq] at hop
    exact hop.trans (mul_le_mul_of_nonneg_right (hd2_le z) (sq_nonneg ‖u‖))
  let M : ℝ := B' + 1
  have hM_pos : 0 < M := by linarith
  have hc2 : ContDiff ℝ 2 (fun z : E ↦ η z + M * ‖z‖ ^ 2) :=
    hη.add ((contDiff_norm_sq ℂ).const_smul M)
  refine ⟨M, hM_pos, hc2, (isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg isOpen_univ
    hc2.contDiffOn).2 fun z _ v ↦ ?_⟩
  have hsq_c2 : ContDiffAt ℝ 2 (M • fun w : E ↦ ‖w‖ ^ 2) z :=
    ((contDiff_norm_sq ℂ).const_smul M).contDiffAt
  have hlevi_add : TauCeti.leviForm (fun w : E ↦ η w + M * ‖w‖ ^ 2) z =
      TauCeti.leviForm η z + (M : ℂ) • innerₛₗ ℂ := by
    change TauCeti.leviForm (η + M • fun w : E ↦ ‖w‖ ^ 2) z = _
    rw [TauCeti.leviForm_add hη.contDiffAt hsq_c2, TauCeti.leviForm_smul,
      TauCeti.leviForm_norm_sq]
  have hre_eq : (TauCeti.leviForm (fun w : E ↦ η w + M * ‖w‖ ^ 2) z v v).re =
      (TauCeti.leviForm η z v v).re + M * ‖v‖ ^ 2 := by
    rw [hlevi_add]
    simp [← ofReal_pow]
  have hη_lower : -(B' * ‖v‖ ^ 2 / 2) ≤ (TauCeti.leviForm η z v v).re := by
    have hv1 := (abs_le.1 (hquad_abs z v)).1
    have hv2 := (abs_le.1 (hquad_abs z (I • v))).1
    have hIv : ‖I • v‖ = ‖v‖ := by rw [norm_smul, norm_I, one_mul]
    rw [hIv] at hv2
    rw [TauCeti.re_leviForm_apply]
    linarith
  rw [hre_eq]
  have hv_nonneg : 0 ≤ ‖v‖ ^ 2 := sq_nonneg ‖v‖
  dsimp only [M]
  nlinarith

/-- **Quadratic Levi compensation on `ℂⁿ`.** For every compactly supported `C²` function
`η : EuclideanSpace ℂ (Fin n) → ℝ`, there exists `M > 0` such that `z ↦ η z + M * ‖z‖ ^ 2` is of
class `C²` and plurisubharmonic on `univ`. -/
public theorem exists_add_norm_sq_isPlurisubharmonicOn {n : ℕ}
    {η : EuclideanSpace ℂ (Fin n) → ℝ} (hη : ContDiff ℝ 2 η) (hsupp : HasCompactSupport η) :
    ∃ M : ℝ, 0 < M ∧ ContDiff ℝ 2 (fun z ↦ η z + M * ‖z‖ ^ 2) ∧
      IsPlurisubharmonicOn (fun z ↦ ((η z + M * ‖z‖ ^ 2 : ℝ) : EReal)) Set.univ :=
  exists_add_norm_sq_isPlurisubharmonicOn_of_innerProductSpace hη hsupp

end LeviCompensation

end Complex
