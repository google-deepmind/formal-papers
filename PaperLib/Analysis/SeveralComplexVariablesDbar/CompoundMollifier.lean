module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.CompoundBridge
public import Mathlib.Analysis.Convolution
public import TauCeti.Analysis.Calculus.BumpFunction.Convolution

import PaperLib.Analysis.SeveralComplexVariablesDbar.FriedrichsApproximation.WeightedSpace
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Bilinear
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# General-Degree Friedrichs Mollification and Cutoff Compound Hörmander Estimate

Shrinking Friedrichs mollification on open sets `U ⊆ ι → ℂ`, commutator identities for `∂̄` and
`ϑ_φ` applied to compactly supported cutoffs `χ • g`, and the general-degree cutoff Hörmander
inequality (`Complex.cutoff_compound_hormander_estimate`) retaining the exact compound Levi
curvature integral for any `C²` weight `φ` on `U`.

## Main declarations

* `Complex.mollifyForm`: shrinking Friedrichs mollifier on `ι → ℂ` with respect to Haar measure `μ`.
* `Complex.delBarCoeff_mollifyForm_cutoff_eq`, `Complex.weightedDelBarAdj_mollifyForm_cutoff_eq`:
  exact commutator formulas for `∂̄` and `ϑ_φ` on mollified cutoffs `χ • g`.
* `Complex.cutoff_compound_hormander_estimate`: general-degree cutoff Hörmander–Friedrichs
  inequality retaining the exact compound Levi curvature integral for any `C²` weight `φ` on `U`.
-/

@[expose] public section

open ComplexConjugate ContinuousLinearMap Filter Finset MeasureTheory Metric Set TauCeti
  TopologicalSpace
open scoped ContDiff Convolution ENNReal InnerProductSpace Matrix NNReal Pointwise Topology

namespace Complex

section MollifierSupport

variable {ι : Type*} [Fintype ι]

/-- Shorthand for `∂̄_j u` on `ι → ℂ`. -/
noncomputable def dbarC [DecidableEq ι] (u : (ι → ℂ) → ℂ) (j : ι) (z : ι → ℂ) : ℂ :=
  conjWirtingerDeriv u z (Pi.single j 1)

theorem dbarC_def [DecidableEq ι] (u : (ι → ℂ) → ℂ) (j : ι) (z : ι → ℂ) :
    dbarC u j z = conjWirtingerDeriv u z (Pi.single j 1) := rfl

@[simp]
theorem dbarC_zero [DecidableEq ι] (j : ι) (z : ι → ℂ) : dbarC (0 : (ι → ℂ) → ℂ) j z = 0 := by
  simp [dbarC]

/-- Shorthand for `∂_j u` on `ι → ℂ`. -/
noncomputable def wderivC [DecidableEq ι] (u : (ι → ℂ) → ℂ) (j : ι) (z : ι → ℂ) : ℂ :=
  wirtingerDeriv u z (Pi.single j 1)

theorem wderivC_def [DecidableEq ι] (u : (ι → ℂ) → ℂ) (j : ι) (z : ι → ℂ) :
    wderivC u j z = wirtingerDeriv u z (Pi.single j 1) := rfl

@[simp]
theorem wderivC_zero [DecidableEq ι] (j : ι) (z : ι → ℂ) : wderivC (0 : (ι → ℂ) → ℂ) j z = 0 := by
  simp [wderivC]

theorem continuous_conjWirtingerDeriv_c1 {g : (ι → ℂ) → ℂ} (hg : ContDiff ℝ 1 g)
    (v : ι → ℂ) : Continuous fun z ↦ conjWirtingerDeriv g z v :=
  hg.continuous_conjWirtingerDeriv_apply v

theorem continuous_wirtingerDeriv_c1 {g : (ι → ℂ) → ℂ} (hg : ContDiff ℝ 1 g)
    (v : ι → ℂ) : Continuous fun z ↦ wirtingerDeriv g z v :=
  hg.continuous_wirtingerDeriv_apply v

theorem tsupport_conjWirtingerDeriv_subset' (g : (ι → ℂ) → ℂ) (v : ι → ℂ) :
    tsupport (fun z ↦ conjWirtingerDeriv g z v) ⊆ tsupport g :=
  closure_minimal (fun _ hz ↦ by_contra fun hz0 ↦ hz <| by
    change conjWirtingerDeriv g _ v = 0
    rw [(notMem_tsupport_iff_eventuallyEq.1 hz0).conjWirtingerDeriv_eq, conjWirtingerDeriv_apply]
    simp) (isClosed_tsupport g)

theorem tsupport_wirtingerDeriv_subset' (g : (ι → ℂ) → ℂ) (v : ι → ℂ) :
    tsupport (fun z ↦ wirtingerDeriv g z v) ⊆ tsupport g :=
  closure_minimal (fun _ hz ↦ by_contra fun hz0 ↦ hz <| by
    change wirtingerDeriv g _ v = 0
    rw [(notMem_tsupport_iff_eventuallyEq.1 hz0).wirtingerDeriv_eq, wirtingerDeriv_apply]
    simp) (isClosed_tsupport g)

theorem hasCompactSupport_conjWirtingerDeriv' {g : (ι → ℂ) → ℂ} (hgc : HasCompactSupport g)
    (v : ι → ℂ) : HasCompactSupport fun z ↦ conjWirtingerDeriv g z v :=
  hgc.of_isClosed_subset (isClosed_tsupport _) (tsupport_conjWirtingerDeriv_subset' g v)

theorem hasCompactSupport_wirtingerDeriv' {g : (ι → ℂ) → ℂ} (hgc : HasCompactSupport g)
    (v : ι → ℂ) : HasCompactSupport fun z ↦ wirtingerDeriv g z v :=
  hgc.of_isClosed_subset (isClosed_tsupport _) (tsupport_wirtingerDeriv_subset' g v)

private lemma fderiv_ofReal_sub_apply' {κ : (ι → ℂ) → ℝ} (hκ : ContDiff ℝ ∞ κ)
    (x y w : ι → ℂ) :
    fderiv ℝ (fun t ↦ (κ (x - t) : ℂ)) y w = -(fderiv ℝ κ (x - y) w : ℂ) := by
  have hd : HasFDerivAt (fun t ↦ κ (x - t)) (-fderiv ℝ κ (x - y)) y :=
    ((hκ.differentiable (by simp) (x - y)).hasFDerivAt.comp y
      ((hasFDerivAt_id y).const_sub x)).congr_fderiv (by ext; simp)
  exact (DFunLike.congr_fun (ofRealCLM.hasFDerivAt.comp y hd).fderiv w).trans (by simp)

theorem exists_compact_pad_subset {U K : Set (ι → ℂ)} (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U) :
    ∃ δ : ℝ, 0 < δ ∧ (K + closedBall (0 : ι → ℂ) δ) ⊆ U ∧
      IsCompact (K + closedBall (0 : ι → ℂ) δ) := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, one_pos, by simp, by simp⟩
  · have hopen_r : ∀ z : ι → ℂ, ∃ r : ℝ, 0 < r ∧ (z ∈ K → closedBall z (2 * r) ⊆ U) := fun z ↦ by
      by_cases hz : z ∈ K
      · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU z (hKU hz)
        exact ⟨ε / 3, by positivity, fun _ ↦ (closedBall_subset_ball (by linarith)).trans hball⟩
      · exact ⟨1, one_pos, fun h ↦ absurd h hz⟩
    choose r hr_pos hr_sub using hopen_r
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun z : K ↦ ball z.val (r z.val))
      (fun _ ↦ isOpen_ball) (fun z hz ↦ mem_iUnion.mpr ⟨⟨z, hz⟩, mem_ball_self (hr_pos z)⟩)
    rcases t.eq_empty_or_nonempty with rfl | htne
    · obtain ⟨z₀, hz₀⟩ := hKne; exfalso; simpa using ht hz₀
    · let δ : ℝ := t.inf' htne fun c ↦ r c.val
      have hδ_pos : 0 < δ := (Finset.lt_inf'_iff htne).2 fun c _ ↦ hr_pos c.val
      refine ⟨δ, hδ_pos, ?_, hK.add (isCompact_closedBall 0 δ)⟩
      rintro w ⟨x, hxK, y, hy, rfl⟩
      obtain ⟨c, hct, hxc⟩ := mem_iUnion₂.mp (ht hxK)
      have hδ_le : δ ≤ r c.val := Finset.inf'_le (fun a : K ↦ r a.val) hct
      have hdist : dist (x + y) c.val ≤ 2 * r c.val := by
        calc dist (x + y) c.val ≤ dist (x + y) x + dist x c.val := dist_triangle _ _ _
          _ = ‖y‖ + dist x c.val := by rw [dist_eq_norm, add_sub_cancel_left]
          _ ≤ δ + r c.val := add_le_add (mem_closedBall_zero_iff.1 hy) (mem_ball.1 hxc).le
          _ ≤ 2 * r c.val := by linarith
      exact hr_sub c.val c.property (mem_closedBall.2 hdist)

end MollifierSupport

section MollifierCore

variable {ι : Type*} [Fintype ι] [MeasurableSpace (ι → ℂ)] [BorelSpace (ι → ℂ)]
variable {μ : Measure (ι → ℂ)} [μ.IsAddHaarMeasure]

/-- Standard shrinking Friedrichs mollifier on `ι → ℂ` with respect to Haar measure `μ`. -/
noncomputable def mollifyForm (μ : Measure (ι → ℂ)) (m : ℕ) (F : (ι → ℂ) → ℂ) : (ι → ℂ) → ℂ :=
  (ContDiffBump.shrinking (c := (0 : ι → ℂ)) one_pos m).normed μ ⋆[lsmul ℝ ℝ, μ] F

/-- Mollification kernel `y ↦ ρ_m(x - y)` as a complex-valued test function. -/
noncomputable def mollKer (μ : Measure (ι → ℂ)) (m : ℕ) (x y : ι → ℂ) : ℂ :=
  ((ContDiffBump.shrinking (c := (0 : ι → ℂ)) one_pos m).normed μ (x - y) : ℂ)

theorem contDiff_mollifyForm {F : (ι → ℂ) → ℂ} (hF : LocallyIntegrable F μ) (m : ℕ) :
    ContDiff ℝ ∞ (mollifyForm μ m F) :=
  let ρ := ContDiffBump.shrinking (c := (0 : ι → ℂ)) one_pos m
  ρ.hasCompactSupport_normed.contDiff_convolution_left _ (ρ.contDiff_normed (n := (⊤ : ℕ∞))) hF

omit [BorelSpace (ι → ℂ)] [μ.IsAddHaarMeasure] in
theorem tsupport_mollifyForm_subset {K : Set (ι → ℂ)} {δ : ℝ} {q : (ι → ℂ) → ℂ}
    (hq : tsupport q ⊆ K) {m : ℕ}
    (hm : (ContDiffBump.shrinking (c := (0 : ι → ℂ)) one_pos m).rOut ≤ δ) :
    tsupport (mollifyForm μ m q) ⊆ K + closedBall (0 : ι → ℂ) δ := fun _ hz ↦ by
  obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_add.1
    ((ContDiffBump.shrinking (c := (0 : ι → ℂ)) one_pos m).tsupport_normed_convolution_subset
      (μ := μ) (g := q) hz)
  exact add_comm a b ▸ Set.add_mem_add (hq hb) (closedBall_subset_closedBall hm ha)

theorem tendsto_eLpNorm_mollifyForm_sub {q : (ι → ℂ) → ℂ} (hq : MemLp q 2 μ) :
    Tendsto (fun m ↦ eLpNorm (mollifyForm μ m q - q) 2 μ) atTop (𝓝 0) :=
  tendsto_eLpNorm_normed_convolution_sub (mu := μ) (p := 2) (by norm_num)
    (ContDiffBump.tendsto_rOut_shrinking (c := (0 : ι → ℂ)) one_pos) hq

theorem contDiff_hasCompactSupport_mollKer (m : ℕ) (x : ι → ℂ) :
    ContDiff ℝ ∞ (mollKer μ m x) ∧ HasCompactSupport (mollKer μ m x) :=
  let ρ := ContDiffBump.shrinking (c := (0 : ι → ℂ)) one_pos m
  ⟨ofRealCLM.contDiff.comp
      ((ρ.contDiff_normed (n := (⊤ : ℕ∞))).comp (contDiff_const.sub contDiff_id)),
    (ρ.hasCompactSupport_normed.comp_homeomorph (Homeomorph.subLeft x)).comp_left ofReal_zero⟩

theorem mollifyForm_eq_integral (m : ℕ) (F : (ι → ℂ) → ℂ) (x : ι → ℂ) :
    mollifyForm μ m F x = ∫ y, F y * mollKer μ m x y ∂μ := by
  rw [mollifyForm, ← convolution_flip, convolution_def]
  exact integral_congr_ae (.of_forall fun y ↦ by
    simp only [mollKer, flip_apply, lsmul_apply, real_smul]; ring)

omit [μ.IsAddHaarMeasure] in
private lemma integrable_fderiv_sub_smul' {κ : (ι → ℂ) → ℝ} (hκ : ContDiff ℝ ∞ κ)
    (hκc : HasCompactSupport κ) {F : (ι → ℂ) → ℂ} (hF : LocallyIntegrable F μ) (x w : ι → ℂ) :
    Integrable (fun y ↦ fderiv ℝ κ (x - y) w • F y) μ :=
  hF.integrable_smul_left_of_hasCompactSupport
    (((hκ.continuous_fderiv (by simp)).clm_apply continuous_const).comp
      (continuous_const.sub continuous_id))
    (HasCompactSupport.of_support_subset_isCompact
      ((hκc.fderiv ℝ).comp_homeomorph (Homeomorph.subLeft x)) fun _ hy ↦ by_contra fun hy0 ↦
        hy (by simp [show fderiv ℝ κ (x - _) = 0 from
          (notMem_tsupport_iff_eventuallyEq.1 hy0).self_of_nhds]))

private lemma fderiv_combo_mollifyForm {F : (ι → ℂ) → ℂ} (hF : LocallyIntegrable F μ) (s : ℂ)
    (m : ℕ) (x v : ι → ℂ) :
    (2 : ℂ)⁻¹ • (fderiv ℝ (mollifyForm μ m F) x v +
        s • fderiv ℝ (mollifyForm μ m F) x (Complex.I • v)) =
      -∫ y, F y * ((2 : ℂ)⁻¹ • (fderiv ℝ (mollKer μ m x) y v +
        s • fderiv ℝ (mollKer μ m x) y (Complex.I • v))) ∂μ := by
  let ρ := ContDiffBump.shrinking (c := (0 : ι → ℂ)) one_pos m
  let κ := ρ.normed μ
  have hκc : HasCompactSupport κ := ρ.hasCompactSupport_normed
  have hκ : ContDiff ℝ ∞ κ := ρ.contDiff_normed (n := (⊤ : ℕ∞))
  have hfd (w : ι → ℂ) :
      fderiv ℝ (mollifyForm μ m F) x w = ∫ y, fderiv ℝ κ (x - y) w • F y ∂μ := by
    rw [mollifyForm, ← convolution_flip,
      (hκc.hasFDerivAt_convolution_right (lsmul ℝ ℝ).flip hF (hκ.of_le (by simp)) x).fderiv,
      convolution_precompR_apply (lsmul ℝ ℝ).flip hF (hκc.fderiv ℝ)
        (hκ.continuous_fderiv (by simp)) x w]
    rfl
  have hi := integrable_fderiv_sub_smul' hκ hκc hF x
  rw [hfd v, hfd (Complex.I • v), ← integral_smul s,
    ← integral_add (hi v) (show Integrable (fun y ↦ s • (fderiv ℝ κ (x - y) (Complex.I • v) • F y))
      μ from (hi (Complex.I • v)).smul s), ← integral_smul (2 : ℂ)⁻¹, ← integral_neg]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  rw [show mollKer μ m x = fun t ↦ (κ (x - t) : ℂ) from rfl]
  simp only [fderiv_ofReal_sub_apply' hκ x y, real_smul, smul_eq_mul]; ring

theorem dbarC_mollifyForm_eq [DecidableEq ι] {F : (ι → ℂ) → ℂ} (hF : LocallyIntegrable F μ)
    (m : ℕ) (j : ι) (x : ι → ℂ) :
    dbarC (mollifyForm μ m F) j x = -∫ y, F y * dbarC (mollKer μ m x) j y ∂μ := by
  simpa only [dbarC, conjWirtingerDeriv_apply] using
    fderiv_combo_mollifyForm hF Complex.I m x (Pi.single j 1)

theorem wderivC_mollifyForm_eq [DecidableEq ι] {F : (ι → ℂ) → ℂ} (hF : LocallyIntegrable F μ)
    (m : ℕ) (j : ι) (x : ι → ℂ) :
    wderivC (mollifyForm μ m F) j x = -∫ y, F y * wderivC (mollKer μ m x) j y ∂μ := by
  simpa only [wderivC, wirtingerDeriv_apply, sub_eq_add_neg, neg_smul] using
    fderiv_combo_mollifyForm hF (-Complex.I) m x (Pi.single j 1)

omit [Fintype ι] [μ.IsAddHaarMeasure] in
theorem tendsto_integral_norm_sq_mul_weight_eventually {w : (ι → ℂ) → ℝ} (hw : Continuous w)
    (hw0 : ∀ z, 0 ≤ w z) {B : Set (ι → ℂ)} (hB : IsCompact B) {qm : ℕ → (ι → ℂ) → ℂ}
    {q₀ : (ι → ℂ) → ℂ} (hq₀ : MemLp q₀ 2 μ) (hqm : ∀ᶠ m in atTop, MemLp (qm m) 2 μ)
    (hsupp₀ : ∀ z, z ∉ B → q₀ z = 0) (hsuppm : ∀ᶠ m in atTop, ∀ z, z ∉ B → qm m z = 0)
    (hlim : Tendsto (fun m ↦ eLpNorm (qm m - q₀) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun m ↦ ∫ z, ‖qm m z‖ ^ 2 * w z ∂μ) atTop (𝓝 (∫ z, ‖q₀ z‖ ^ 2 * w z ∂μ)) := by
  classical
  obtain ⟨M, hM⟩ := hB.exists_bound_of_continuousOn (Real.continuous_sqrt.comp hw).continuousOn
  let sw : (ι → ℂ) → ℝ := fun z ↦ √(w z)
  have hmul {g : (ι → ℂ) → ℂ} (hg : MemLp g 2 μ) (hg0 : ∀ z, z ∉ B → g z = 0) :
      MemLp (fun z ↦ sw z • g z) 2 μ :=
    MemLp.of_le_mul (c := M) hg
      ((Real.continuous_sqrt.comp hw).aestronglyMeasurable.smul hg.aestronglyMeasurable)
      (.of_forall fun z ↦ by
        by_cases hz : z ∈ B
        · rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hM z hz) (norm_nonneg _)
        · simp [hg0 z hz])
  let qm' : ℕ → (ι → ℂ) → ℂ := fun m z ↦ if z ∈ B then qm m z else 0
  have hev_eq : ∀ᶠ m in atTop, qm' m = qm m := by
    filter_upwards [hsuppm] with m hm
    ext z; by_cases hz : z ∈ B <;> simp [qm', hz, hm z]
  have hqm'_mem : ∀ᶠ m in atTop, MemLp (qm' m) 2 μ := by
    filter_upwards [hqm, hev_eq] with m hm heq; rwa [heq]
  have hlim' : Tendsto (fun m ↦ eLpNorm (qm' m - q₀) 2 μ) atTop (𝓝 0) :=
    hlim.congr' (hev_eq.mono fun m hm ↦ by simp [hm])
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.1 (hqm'_mem.and hev_eq)
  let tail : ℕ → (ι → ℂ) → ℂ := fun k ↦ qm' (k + m₀)
  have htail_mem (k : ℕ) : MemLp (tail k) 2 μ := (hm₀ (k + m₀) (Nat.le_add_left m₀ k)).1
  have htail_supp (k : ℕ) (z : ι → ℂ) (hz : z ∉ B) : tail k z = 0 := by simp [tail, qm', hz]
  have hM0 : Tendsto (fun k ↦ ‖M‖ₑ * eLpNorm (tail k - q₀) 2 μ) atTop (𝓝 0) := by
    have hshift : Tendsto (fun k ↦ eLpNorm (tail k - q₀) 2 μ) atTop (𝓝 0) :=
      hlim'.comp (tendsto_add_atTop_nat m₀)
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hshift (Or.inr eNorm_ne_top)
  have hlim_m :
      Tendsto (fun k ↦ eLpNorm ((fun z ↦ sw z • tail k z) - fun z ↦ sw z • q₀ z) 2 μ)
        atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hM0 (fun _ ↦ zero_le) fun k ↦ by
      rw [← eLpNorm_const_smul (c := M) (f := tail k - q₀)]
      refine eLpNorm_mono_ae ((hmul (htail_mem k) (htail_supp k)).sub
        (hmul hq₀ hsupp₀)).aestronglyMeasurable (.of_forall fun z ↦ ?_)
      by_cases hz : z ∈ B
      · simp only [Pi.sub_apply, Pi.smul_apply, ← smul_sub, norm_smul]
        exact mul_le_mul_of_nonneg_right ((hM z hz).trans (le_abs_self _)) (norm_nonneg _)
      · simp [htail_supp k z hz, hsupp₀ z hz]
  have hsq (g : (ι → ℂ) → ℂ) (z : ι → ℂ) : ‖sw z • g z‖ ^ 2 = ‖g z‖ ^ 2 * w z := by
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hw0 z),
      mul_comm]
  have hlim_tail : Tendsto (fun k ↦ ∫ z, ‖tail k z‖ ^ 2 * w z ∂μ) atTop
      (𝓝 (∫ z, ‖q₀ z‖ ^ 2 * w z ∂μ)) := by
    simpa only [hsq] using tendsto_integral_norm_sq_of_tendsto_eLpNorm_sub (hmul hq₀ hsupp₀)
      (fun k ↦ hmul (htail_mem k) (htail_supp k)) hlim_m
  have hlim_qm' : Tendsto (fun m ↦ ∫ z, ‖qm' m z‖ ^ 2 * w z ∂μ) atTop
      (𝓝 (∫ z, ‖q₀ z‖ ^ 2 * w z ∂μ)) :=
    (tendsto_add_atTop_iff_nat m₀).1 hlim_tail
  exact hlim_qm'.congr' (hev_eq.mono fun m hm ↦ by simp [hm])

omit [Fintype ι] [μ.IsAddHaarMeasure] in
private lemma tendsto_integral_re_mul_conj_moll {w : (ι → ℂ) → ℂ} (hw : Continuous w)
    {B : Set (ι → ℂ)} (hB : IsCompact B) {a b : (ι → ℂ) → ℂ}
    (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) (ha0 : ∀ z, z ∉ B → a z = 0)
    {am bm : ℕ → (ι → ℂ) → ℂ}
    (ham : ∀ᶠ m in atTop, MemLp (am m) 2 μ) (hbm : ∀ᶠ m in atTop, MemLp (bm m) 2 μ)
    (ham0 : ∀ᶠ m in atTop, ∀ z, z ∉ B → am m z = 0)
    (hbm0 : ∀ᶠ m in atTop, ∀ z, z ∉ B → bm m z = 0)
    (hlima : Tendsto (fun m ↦ eLpNorm (am m - a) 2 μ) atTop (𝓝 0))
    (hlimb : Tendsto (fun m ↦ eLpNorm (bm m - b) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun m ↦ ∫ z, (w z * conj (am m z) * bm m z).re ∂μ) atTop
      (𝓝 (∫ z, (w z * conj (a z) * b z).re ∂μ)) := by
  obtain ⟨M, hM⟩ := hB.exists_bound_of_continuousOn hw.continuousOn
  let M' : ℝ := max M 0
  have hM'_nn : 0 ≤ M' := le_max_right _ _
  have hM'_le : ∀ z ∈ B, ‖w z‖ ≤ M' := fun z hz ↦ (hM z hz).trans (le_max_left _ _)
  have hint_pair {p q : (ι → ℂ) → ℂ} (hp : MemLp p 2 μ) (hq : MemLp q 2 μ)
      (hp0 : ∀ z, z ∉ B → p z = 0) :
      Integrable (fun z ↦ (w z * conj (p z) * q z).re) μ ∧
        |∫ z, (w z * conj (p z) * q z).re ∂μ| ≤
          M' * ‖hp.toLp p‖ * ‖hq.toLp q‖ := by
    have hwp : MemLp (fun z ↦ conj (w z) * p z) 2 μ :=
      MemLp.of_le_mul (c := M') hp
        ((continuous_conj.comp hw).aestronglyMeasurable.mul hp.aestronglyMeasurable)
        (.of_forall fun z ↦ by
          by_cases hz : z ∈ B
          · rw [norm_mul, Complex.norm_conj]
            exact mul_le_mul_of_nonneg_right (hM'_le z hz) (norm_nonneg _)
          · simp [hp0 z hz])
    have hprod' : Integrable (fun z ↦ w z * conj (p z) * q z) μ :=
      (L2.integrable_inner (𝕜 := ℂ) (hwp.toLp _) (hq.toLp q)).congr <| by
        filter_upwards [hwp.coeFn_toLp, hq.coeFn_toLp] with z hz1 hz2
        change ⟪(hwp.toLp _ : (ι → ℂ) → ℂ) z, (hq.toLp q : (ι → ℂ) → ℂ) z⟫_ℂ = _
        rw [hz1, hz2, RCLike.inner_apply]
        simp only [map_mul, conj_conj]; ring
    have hre : Integrable (fun z ↦ (w z * conj (p z) * q z).re) μ :=
      Complex.reCLM.integrable_comp hprod'
    refine ⟨hre, ?_⟩
    have hnorm_le : ‖hwp.toLp _‖ ≤ M' * ‖hp.toLp p‖ := by
      rw [Lp.norm_toLp, Lp.norm_toLp, ← ENNReal.toReal_ofReal hM'_nn,
        ← ENNReal.toReal_mul]
      refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hp.eLpNorm_ne_top) ?_
      rw [← Real.eNorm_eq_ofReal hM'_nn, ← eLpNorm_const_smul (c := M') (f := p)]
      refine eLpNorm_mono_ae hwp.aestronglyMeasurable (.of_forall fun z ↦ ?_)
      by_cases hz : z ∈ B
      · rw [norm_mul, Complex.norm_conj, Pi.smul_apply, norm_smul,
          Real.norm_of_nonneg hM'_nn]
        exact mul_le_mul_of_nonneg_right (hM'_le z hz) (norm_nonneg _)
      · simp [hp0 z hz]
    have hinner : ∫ z, (w z * conj (p z) * q z).re ∂μ = (⟪hwp.toLp _, hq.toLp q⟫_ℂ).re := by
      rw [L2.inner_def, ← Complex.reCLM_apply,
        ← Complex.reCLM.integral_comp_comm (L2.integrable_inner (hwp.toLp _) (hq.toLp q))]
      refine integral_congr_ae ?_
      filter_upwards [hwp.coeFn_toLp, hq.coeFn_toLp] with z hz1 hz2
      change (w z * conj (p z) * q z).re =
        (⟪(hwp.toLp _ : (ι → ℂ) → ℂ) z, (hq.toLp q : (ι → ℂ) → ℂ) z⟫_ℂ).re
      rw [hz1, hz2, RCLike.inner_apply]
      congr 1; simp only [map_mul, conj_conj]; ring
    rw [hinner]
    calc |(⟪hwp.toLp _, hq.toLp q⟫_ℂ).re|
        ≤ ‖⟪hwp.toLp _, hq.toLp q⟫_ℂ‖ := Complex.abs_re_le_norm _
      _ ≤ ‖hwp.toLp _‖ * ‖hq.toLp q‖ := norm_inner_le_norm _ _
      _ ≤ (M' * ‖hp.toLp p‖) * ‖hq.toLp q‖ := mul_le_mul_of_nonneg_right hnorm_le (norm_nonneg _)
  have hnorm_a_lim : Tendsto (fun m ↦ (eLpNorm (am m - a) 2 μ).toReal) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
      hlima
  have hnorm_b_lim : Tendsto (fun m ↦ (eLpNorm (bm m - b) 2 μ).toReal) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
      hlimb
  have hbm_bdd : ∀ᶠ m in atTop, (eLpNorm (bm m) 2 μ).toReal ≤ (eLpNorm b 2 μ).toReal + 1 := by
    filter_upwards [hbm, hnorm_b_lim.eventually (gt_mem_nhds zero_lt_one)] with m hbm_m hlt
    have htri : eLpNorm (bm m) 2 μ ≤ eLpNorm (bm m - b) 2 μ + eLpNorm b 2 μ := by
      have heq : bm m = (bm m - b) + b := by ext z; simp
      conv_lhs => rw [heq]
      exact eLpNorm_add_le (by norm_num)
    have hto := ENNReal.toReal_mono
      (ENNReal.add_ne_top.2 ⟨(hbm_m.sub hb).eLpNorm_ne_top, hb.eLpNorm_ne_top⟩) htri
    rw [ENNReal.toReal_add (hbm_m.sub hb).eLpNorm_ne_top hb.eLpNorm_ne_top] at hto
    linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlim_rhs : Tendsto (fun m ↦
      M' * (eLpNorm (am m - a) 2 μ).toReal * ((eLpNorm b 2 μ).toReal + 1) +
      M' * (eLpNorm a 2 μ).toReal * (eLpNorm (bm m - b) 2 μ).toReal) atTop (𝓝 0) := by
    have h1 := ((hnorm_a_lim.const_mul M').mul_const ((eLpNorm b 2 μ).toReal + 1))
    have h2 := hnorm_b_lim.const_mul (M' * (eLpNorm a 2 μ).toReal)
    simpa using h1.add h2
  have hev := (((ham.and hbm).and (ham0.and hbm0)).and hbm_bdd).and
    (hlim_rhs.eventually (gt_mem_nhds hε))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hev
  refine ⟨N, fun m hm ↦ ?_⟩
  obtain ⟨⟨⟨⟨ham_m, hbm_m⟩, ⟨ham0_m, hbm0_m⟩⟩, hbm_le⟩, hrhs_lt⟩ := hN m hm
  have h1 := hint_pair (ham_m.sub ha) hbm_m (fun z hz ↦ by simp [ham0_m z hz, ha0 z hz])
  have h2 := hint_pair ha (hbm_m.sub hb) ha0
  have hdiff : ∫ z, (w z * conj (am m z) * bm m z).re ∂μ -
        ∫ z, (w z * conj (a z) * b z).re ∂μ =
      ∫ z, (w z * conj ((am m - a) z) * bm m z).re ∂μ +
        ∫ z, (w z * conj (a z) * (bm m - b) z).re ∂μ := by
    rw [← integral_sub (hint_pair ham_m hbm_m ham0_m).1 (hint_pair ha hb ha0).1,
      ← integral_add h1.1 h2.1]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    have hc : w z * conj (am m z) * bm m z - w z * conj (a z) * b z =
        w z * conj (am m z - a z) * bm m z + w z * conj (a z) * (bm m z - b z) := by
      simp only [map_sub]; ring
    simpa only [Pi.sub_apply, Complex.sub_re, Complex.add_re] using congrArg Complex.re hc
  rw [Real.dist_eq, hdiff]
  have habs : |∫ z, (w z * conj ((am m - a) z) * bm m z).re ∂μ +
        ∫ z, (w z * conj (a z) * (bm m - b) z).re ∂μ| ≤
      M' * (eLpNorm (am m - a) 2 μ).toReal * ((eLpNorm b 2 μ).toReal + 1) +
        M' * (eLpNorm a 2 μ).toReal * (eLpNorm (bm m - b) 2 μ).toReal := by
    have hnorm1 : ‖(ham_m.sub ha).toLp (am m - a)‖ = (eLpNorm (am m - a) 2 μ).toReal :=
      Lp.norm_toLp _ _
    have hnorm2 : ‖hbm_m.toLp (bm m)‖ = (eLpNorm (bm m) 2 μ).toReal := Lp.norm_toLp _ _
    have hnorm3 : ‖ha.toLp a‖ = (eLpNorm a 2 μ).toReal := Lp.norm_toLp _ _
    have hnorm4 : ‖(hbm_m.sub hb).toLp (bm m - b)‖ = (eLpNorm (bm m - b) 2 μ).toReal :=
      Lp.norm_toLp _ _
    calc |∫ z, (w z * conj ((am m - a) z) * bm m z).re ∂μ +
            ∫ z, (w z * conj (a z) * (bm m - b) z).re ∂μ|
        ≤ |∫ z, (w z * conj ((am m - a) z) * bm m z).re ∂μ| +
            |∫ z, (w z * conj (a z) * (bm m - b) z).re ∂μ| := abs_add_le _ _
      _ ≤ M' * (eLpNorm (am m - a) 2 μ).toReal * (eLpNorm (bm m) 2 μ).toReal +
            M' * (eLpNorm a 2 μ).toReal * (eLpNorm (bm m - b) 2 μ).toReal := by
          rw [← hnorm1, ← hnorm2, ← hnorm3, ← hnorm4]; exact add_le_add h1.2 h2.2
      _ ≤ M' * (eLpNorm (am m - a) 2 μ).toReal * ((eLpNorm b 2 μ).toReal + 1) +
            M' * (eLpNorm a 2 μ).toReal * (eLpNorm (bm m - b) 2 μ).toReal := by
          gcongr
  exact habs.trans_lt hrhs_lt

omit [Fintype ι] [μ.IsAddHaarMeasure] in
theorem memLp_mul_of_memLp_restrict_of_zero_outside {U K : Set (ι → ℂ)} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) {p a : (ι → ℂ) → ℂ} (hp : MemLp p 2 (μ.restrict U))
    (ha : Continuous a) (ha0 : ∀ z, z ∉ K → a z = 0) :
    MemLp (fun z ↦ a z * p z) 2 μ ∧ tsupport (fun z ↦ a z * p z) ⊆ K := by
  obtain ⟨Ma, hMa⟩ := hK.exists_bound_of_continuousOn ha.continuousOn
  have hp_meas : AEStronglyMeasurable (fun z ↦ a z * p z) μ := by
    have h1 : AEStronglyMeasurable (U.indicator (fun z ↦ a z * p z)) μ :=
      (aestronglyMeasurable_indicator_iff hU.measurableSet).2
        ((ha.aestronglyMeasurable.mono_measure Measure.restrict_le_self).mul
          hp.aestronglyMeasurable)
    refine h1.congr (.of_forall fun z ↦ ?_)
    by_cases hz : z ∈ U
    · simp [Set.indicator_of_mem hz]
    · simp [Set.indicator_of_notMem hz, ha0 z fun hm ↦ hz (hKU hm)]
  have hp_sq : Integrable (fun z ↦ ‖p z‖ ^ 2) (μ.restrict U) :=
    (memLp_two_iff_integrable_sq_norm hp.aestronglyMeasurable).1 hp
  have hp_ind : Integrable (U.indicator fun z ↦ ‖p z‖ ^ 2) μ :=
    (integrable_indicator_iff hU.measurableSet).2 hp_sq
  refine ⟨(memLp_two_iff_integrable_sq_norm hp_meas).2 ?_,
    closure_minimal (fun z hz ↦ by_contra fun hz0 ↦ hz (by simp [ha0 z hz0])) hK.isClosed⟩
  refine (hp_ind.const_mul (Ma ^ 2)).mono' (hp_meas.norm.pow 2) (.of_forall fun z ↦ ?_)
  by_cases hz : z ∈ K
  · rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow, Set.indicator_of_mem (hKU hz)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hMa z hz) 2) (sq_nonneg _)
  · simp only [ha0 z hz, zero_mul, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow]
    exact mul_nonneg (sq_nonneg _) (Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)

end MollifierCore

section GeneralFriedrichs

variable {ι : Type*} [LinearOrder ι] [Fintype ι] [MeasurableSpace (ι → ℂ)] [BorelSpace (ι → ℂ)]
variable {μ : Measure (ι → ℂ)} [μ.IsAddHaarMeasure]

theorem delBarCoeff_mollifyForm_cutoff_eq {U : Set (ι → ℂ)} {q : ℕ}
    {g β : Finset ι → (ι → ℂ) → ℂ} (hweak : HasWeakDelBarFormOn μ U (q + 1) g β)
    {χC : (ι → ℂ) → ℂ} (hχC_sm : ContDiff ℝ ∞ χC) (hχC_cpt : HasCompactSupport χC)
    (hχC_sub : tsupport χC ⊆ U)
    (hh_loc : ∀ I ∈ powersetCard (q + 1) (Finset.univ : Finset ι),
      LocallyIntegrable (fun z ↦ χC z * g I z) μ)
    (m : ℕ) {M : Finset ι} (hM : M ∈ powersetCard (q + 2) (Finset.univ : Finset ι))
    (x : ι → ℂ) :
    delBarCoeff (fun I ↦ mollifyForm μ m fun z ↦ χC z * g I z) M x =
      mollifyForm μ m (fun z ↦ χC z * β M z +
        ∑ j ∈ M, (-1 : ℂ) ^ #{i ∈ M | i < j} * dbarC χC j z * g (M.erase j) z) x := by
  let η := mollKer μ m x
  obtain ⟨hη_sm, hη_cpt⟩ := contDiff_hasCompactSupport_mollKer (μ := μ) m x
  have hts_prod : tsupport (χC * η) ⊆ U :=
    (tsupport_mul_subset_left (f := χC) (g := η)).trans hχC_sub
  have htest := hweak.2.2 (χC * η) (hχC_sm.mul hη_sm) hχC_cpt.mul_right hts_prod M hM
  have hleib (j : ι) (y : ι → ℂ) :
      conjWirtingerDeriv (χC * η) y (Pi.single j 1) =
        χC y * dbarC η j y + dbarC χC j y * η y := by
    have hm_eq := DFunLike.congr_fun
      (conjWirtingerDeriv_fun_mul (hχC_sm.differentiable (by simp) y)
        (hη_sm.differentiable (by simp) y)) (Pi.single j 1)
    change conjWirtingerDeriv (fun t ↦ χC t * η t) y (Pi.single j 1) = _
    rw [hm_eq]
    simp only [dbarC, add_apply, smul_apply, smul_eq_mul]; ring
  simp_rw [hleib, mul_add] at htest
  have hMem_erase (j : ι) (hj : j ∈ M) :
      M.erase j ∈ powersetCard (q + 1) (Finset.univ : Finset ι) :=
    Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by
      rw [Finset.card_erase_of_mem hj, (Finset.mem_powersetCard.1 hM).2]; rfl⟩
  have hi1 (j : ι) (hj : j ∈ M) :
      Integrable (fun y ↦ (χC y * g (M.erase j) y) * dbarC η j y) μ :=
    (hh_loc _ (hMem_erase j hj)).integrable_smul_right_of_hasCompactSupport
      ((hη_sm.of_le (by simp)).continuous_conjWirtingerDeriv_apply _)
      (hasCompactSupport_conjWirtingerDeriv' hη_cpt _)
  have hi2 (j : ι) (hj : j ∈ M) :
      Integrable (fun y ↦ (dbarC χC j y * g (M.erase j) y) * η y) μ :=
    (locallyIntegrableOn_integrable_mul_left (hweak.1 _ (hMem_erase j hj))
      (((hχC_sm.of_le (by simp)).continuous_conjWirtingerDeriv_apply _).mul hη_sm.continuous)
      ((hasCompactSupport_conjWirtingerDeriv' hχC_cpt _).mul_right)
      ((tsupport_mul_subset_left).trans
        ((tsupport_conjWirtingerDeriv_subset' _ _).trans hχC_sub))).congr
      (.of_forall fun _ ↦ by simp only [dbarC, Pi.mul_apply]; ring)
  have hsplit (j : ι) (hj : j ∈ M) :
      ∫ y, g (M.erase j) y * (χC y * dbarC η j y) +
          g (M.erase j) y * (dbarC χC j y * η y) ∂μ =
        ∫ y, (χC y * g (M.erase j) y) * dbarC η j y ∂μ +
          ∫ y, (dbarC χC j y * g (M.erase j) y) * η y ∂μ :=
    (integral_congr_ae (.of_forall fun _ ↦ by ring)).trans (integral_add (hi1 j hj) (hi2 j hj))
  have hiβ : Integrable (fun y ↦ χC y * β M y * η y) μ :=
    (locallyIntegrableOn_integrable_mul_left (hweak.2.1 M hM)
      (hχC_sm.continuous.mul hη_sm.continuous) hχC_cpt.mul_right
      ((tsupport_mul_subset_left).trans hχC_sub)).congr
      (.of_forall fun _ ↦ by simp only [Pi.mul_apply]; ring)
  have hsum_eq :
      ∑ j ∈ M, (-1 : ℂ) ^ #{i ∈ M | i < j} *
          ∫ y, g (M.erase j) y * (χC y * dbarC η j y) +
            g (M.erase j) y * (dbarC χC j y * η y) ∂μ =
        ∑ j ∈ M, (-1 : ℂ) ^ #{i ∈ M | i < j} *
            ∫ y, (χC y * g (M.erase j) y) * dbarC η j y ∂μ +
          ∑ j ∈ M, (-1 : ℂ) ^ #{i ∈ M | i < j} *
            ∫ y, (dbarC χC j y * g (M.erase j) y) * η y ∂μ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ by rw [hsplit j hj, mul_add]
  rw [hsum_eq] at htest
  rw [delBarCoeff_def, mollifyForm_eq_integral]
  have hL :
      ∑ j ∈ M, (-1 : ℂ) ^ #{i ∈ M | i < j} •
          conjWirtingerDeriv (mollifyForm μ m fun z ↦ χC z * g (M.erase j) z) x (Pi.single j 1) =
        -∑ j ∈ M, (-1 : ℂ) ^ #{i ∈ M | i < j} *
          ∫ y, (χC y * g (M.erase j) y) * dbarC η j y ∂μ := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    change (-1 : ℂ) ^ #{i ∈ M | i < j} • dbarC (mollifyForm μ m _) j x = _
    rw [dbarC_mollifyForm_eq (hh_loc _ (hMem_erase j hj)) m j x, smul_eq_mul, mul_neg]
  have hR :
      ∫ y, (χC y * β M y + ∑ j ∈ M, (-1 : ℂ) ^ #{i ∈ M | i < j} *
            dbarC χC j y * g (M.erase j) y) * η y ∂μ =
        ∫ y, β M y * (χC * η) y ∂μ +
          ∑ j ∈ M, (-1 : ℂ) ^ #{i ∈ M | i < j} *
            ∫ y, (dbarC χC j y * g (M.erase j) y) * η y ∂μ := by
    have hpt :
        (fun y ↦ (χC y * β M y + ∑ j ∈ M, (-1 : ℂ) ^ #{i ∈ M | i < j} *
            dbarC χC j y * g (M.erase j) y) * η y) =
          fun y ↦ χC y * β M y * η y + ∑ j ∈ M, (-1 : ℂ) ^ #{i ∈ M | i < j} *
            ((dbarC χC j y * g (M.erase j) y) * η y) := by
      ext y; simp only [add_mul, Finset.sum_mul, mul_assoc]
    rw [hpt, integral_add hiβ (integrable_finsetSum M fun j hj ↦ (hi2 j hj).const_mul _),
      integral_finsetSum M fun j hj ↦ (hi2 j hj).const_mul _]
    congr 1
    · exact integral_congr_ae (.of_forall fun y ↦ by simp only [Pi.mul_apply]; ring)
    · exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
  rw [hL, show mollKer μ m x = η from rfl, hR]
  linear_combination -htest

theorem weightedDelBarAdj_mollifyForm_cutoff_eq {U : Set (ι → ℂ)}
    {φ φ_ext : (ι → ℂ) → ℝ} (hφ_ext : ContDiff ℝ 2 φ_ext) {q : ℕ}
    {g θ : Finset ι → (ι → ℂ) → ℂ} (hweak : HasWeakDelBarAdjOn μ U φ q g θ)
    {χ : (ι → ℂ) → ℝ} (hχ_sm : ContDiff ℝ ∞ χ) (hχ_cpt : HasCompactSupport χ)
    (hχ_sub : tsupport χ ⊆ U) (hφ_eq : ∀ z ∈ tsupport χ, φ_ext =ᶠ[𝓝 z] φ)
    (hh_loc : ∀ I ∈ powersetCard (q + 1) (Finset.univ : Finset ι),
      LocallyIntegrable (fun z ↦ (χ z : ℂ) * g I z) μ)
    (m : ℕ) {K : Finset ι} (hK : K ∈ powersetCard q (Finset.univ : Finset ι)) (x : ι → ℂ) :
    let χC : (ι → ℂ) → ℂ := fun z ↦ (χ z : ℂ)
    let dφ (j : ι) (z : ι → ℂ) : ℂ := wderivC (fun y ↦ (φ_ext y : ℂ)) j z
    let divTerm (z : ι → ℂ) : ℂ := χC z * θ K z -
      ∑ j ∈ Finset.univ \ K, (-1 : ℂ) ^ #{i ∈ K | i < j} *
        wderivC χC j z * g (insert j K) z
    let rawDiv (z : ι → ℂ) : ℂ := divTerm z -
      ∑ j ∈ Finset.univ \ K, (-1 : ℂ) ^ #{i ∈ K | i < j} *
        dφ j z * (χC z * g (insert j K) z)
    weightedDelBarAdj φ_ext (fun I ↦ mollifyForm μ m fun z ↦ χC z * g I z) K x =
      mollifyForm μ m rawDiv x +
        ∑ j ∈ Finset.univ \ K, (-1 : ℂ) ^ #{i ∈ K | i < j} *
          dφ j x * mollifyForm μ m (fun z ↦ χC z * g (insert j K) z) x := by
  intro χC dφ divTerm rawDiv
  let η := mollKer μ m x
  obtain ⟨hη_sm, hη_cpt⟩ := contDiff_hasCompactSupport_mollKer (μ := μ) m x
  have hχC_sm : ContDiff ℝ ∞ χC := ofRealCLM.contDiff.comp hχ_sm
  have hχC_cpt : HasCompactSupport χC := hχ_cpt.comp_left ofReal_zero
  have hχC_sub : tsupport χC ⊆ U := (tsupport_comp_subset ofReal_zero χ).trans hχ_sub
  have hdφ_cont (j : ι) : Continuous (dφ j) :=
    (ofRealCLM.contDiff.comp (hφ_ext.of_le (by norm_num))).continuous_wirtingerDeriv_apply _
  let u_re : (ι → ℂ) → ℝ := fun y ↦
    Real.exp (φ_ext y) * (χ y *
      (ContDiffBump.shrinking (c := (0 : ι → ℂ)) one_pos m).normed μ (x - y))
  let w_test : (ι → ℂ) → ℂ := fun y ↦ (u_re y : ℂ)
  have hw_eq : w_test = fun t ↦ (Real.exp (φ_ext t) : ℂ) * (χC * η) t := by
    ext; simp [w_test, u_re, χC, η, mollKer]
  have hw_c2 : ContDiff ℝ 2 w_test :=
    hw_eq ▸ ((ofRealCLM.contDiff.comp (Real.contDiff_exp.comp hφ_ext)).mul
      ((hχC_sm.mul hη_sm).of_le (by simp)))
  have hw_ts : tsupport w_test ⊆ tsupport χ := by
    rw [hw_eq]
    exact (tsupport_mul_subset_right).trans
      ((tsupport_mul_subset_left).trans (tsupport_comp_subset ofReal_zero χ))
  have hw_cpt : HasCompactSupport w_test :=
    hχ_cpt.of_isClosed_subset (isClosed_tsupport _) hw_ts
  have htest := hweak.2.2 K hK w_test hw_c2 hw_cpt (hw_ts.trans hχ_sub)
  have hMem_ins (j : ι) (hj : j ∈ Finset.univ \ K) :
      insert j K ∈ powersetCard (q + 1) (Finset.univ : Finset ι) :=
    Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by
      rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.1 hj).2,
        (Finset.mem_powersetCard.1 hK).2]⟩
  have hd_w_pt (j : ι) (y : ι → ℂ) :
      conj (conjWirtingerDeriv w_test y (Pi.single j 1)) * g (insert j K) y * Real.exp (-φ y) =
        (dφ j y * (χC y * g (insert j K) y) + wderivC χC j y * g (insert j K) y) * η y +
          (χC y * g (insert j K) y) * wderivC η j y := by
    by_cases hy : y ∈ tsupport χ
    · have hφy : φ_ext y = φ y := (hφ_eq y hy).self_of_nhds
      rw [← hφy]
      have hconj : conj (conjWirtingerDeriv w_test y (Pi.single j 1)) =
          wirtingerDeriv w_test y (Pi.single j 1) := by
        simpa only [conj_conj] using
          congrArg conj (conjWirtingerDeriv_ofReal_comp_apply u_re y (Pi.single j 1))
      have htw := exp_mul_wirtingerDeriv_exp_neg_mul (φ := -φ_ext) (w := χC * η)
        (hφ_ext.differentiable (by norm_num) y).neg
        ((hχC_sm.differentiable (by simp) y).mul (hη_sm.differentiable (by simp) y)) j
      simp only [Pi.neg_apply, neg_neg] at htw
      have hleib := wirtingerDeriv_smul_apply
        (hχC_sm.differentiable (by simp) y) (hη_sm.differentiable (by simp) y) (Pi.single j 1)
      simp only [smul_eq_mul] at hleib
      have hd_negφ :
          wirtingerDeriv (fun t ↦ ((-φ_ext t : ℝ) : ℂ)) y (Pi.single j 1) = -dφ j y := by
        dsimp only [dφ, wderivC]
        rw [show (fun t ↦ ((-φ_ext t : ℝ) : ℂ)) = -(fun t ↦ (φ_ext t : ℂ)) by ext; simp,
          wirtingerDeriv_apply, fderiv_neg, wirtingerDeriv_apply]
        simp only [neg_apply, smul_eq_mul]; ring
      rw [hconj, hw_eq, show wirtingerDeriv (fun t ↦ (Real.exp (φ_ext t) : ℂ) * (χC * η) t) y
            (Pi.single j 1) * g (insert j K) y * (Real.exp (-φ_ext y) : ℂ) =
          ((Real.exp (-φ_ext y) : ℂ) * wirtingerDeriv
            (fun t ↦ (Real.exp (φ_ext t) : ℂ) * (χC * η) t) y
            (Pi.single j 1)) * g (insert j K) y by ring,
        htw, twistedWirtingerDeriv_def, show χC * η = fun t ↦ χC t * η t from rfl, hleib]
      dsimp only [Pi.neg_apply, wderivC]
      rw [hd_negφ]; ring
    · have hχ0 : χ =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.1 hy
      have hχC0 : χC =ᶠ[𝓝 y] 0 := hχ0.mono fun t ht ↦ by simp [χC, ht]
      have hw0 : w_test =ᶠ[𝓝 y] 0 := hχC0.mono fun t ht ↦ by simp [hw_eq, ht]
      rw [hw0.conjWirtingerDeriv_eq, hχC0.self_of_nhds,
        show wderivC χC j y = 0 from by
          rw [wderivC, hχC0.wirtingerDeriv_eq, wirtingerDeriv_apply]; simp]
      simp
  have hw_rhs (y : ι → ℂ) : conj (w_test y) * θ K y * Real.exp (-φ y) = χC y * θ K y * η y := by
    by_cases hy : y ∈ tsupport χ
    · have hφy : φ_ext y = φ y := (hφ_eq y hy).self_of_nhds
      rw [← hφy, show conj (w_test y) = (Real.exp (φ_ext y) : ℂ) * (χC y * η y) by
        dsimp only [w_test]; rw [conj_ofReal]; simp [u_re, χC, η, mollKer]]
      have hexp : (Real.exp (φ_ext y) : ℂ) * (Real.exp (-φ_ext y) : ℂ) = 1 := by
        rw [← ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ofReal_one]
      linear_combination (χC y * η y * θ K y) * hexp
    · have h0 : χ y = 0 := image_eq_zero_of_notMem_tsupport hy
      simp [w_test, u_re, χC, h0]
  have hi_12 (j : ι) (hj : j ∈ Finset.univ \ K) :
      Integrable (fun y ↦ (dφ j y * (χC y * g (insert j K) y) +
        wderivC χC j y * g (insert j K) y) * η y) μ :=
    (((hh_loc _ (hMem_ins j hj)).integrable_smul_left_of_hasCompactSupport
        ((hdφ_cont j).mul hη_sm.continuous) hη_cpt.mul_left).add
      (locallyIntegrableOn_integrable_mul_left (hweak.1 _ (hMem_ins j hj))
        (((hχC_sm.of_le (by simp)).continuous_wirtingerDeriv_apply _).mul hη_sm.continuous)
        ((hasCompactSupport_wirtingerDeriv' hχC_cpt _).mul_right)
        ((tsupport_mul_subset_left).trans
          ((tsupport_wirtingerDeriv_subset' _ _).trans hχC_sub)))).congr
      (.of_forall fun _ ↦ by simp only [wderivC, χC, Pi.add_apply, Pi.mul_apply, smul_eq_mul]; ring)
  have hi_3 (j : ι) (hj : j ∈ Finset.univ \ K) :
      Integrable (fun y ↦ (χC y * g (insert j K) y) * wderivC η j y) μ :=
    (hh_loc _ (hMem_ins j hj)).integrable_smul_right_of_hasCompactSupport
      ((hη_sm.of_le (by simp)).continuous_wirtingerDeriv_apply _)
      (hasCompactSupport_wirtingerDeriv' hη_cpt _)
  have hi_θ : Integrable (fun y ↦ χC y * θ K y * η y) μ :=
    (locallyIntegrableOn_integrable_mul_left (hweak.2.1 K hK)
      (hχC_sm.continuous.mul hη_sm.continuous) hχC_cpt.mul_right
      ((tsupport_mul_subset_left).trans hχC_sub)).congr
      (.of_forall fun _ ↦ by simp only [Pi.mul_apply]; ring)
  have hsum_split :
      ∑ j ∈ Finset.univ \ K, (-1 : ℂ) ^ #{i ∈ K | i < j} *
          ∫ y, conj (conjWirtingerDeriv w_test y (Pi.single j 1)) *
            g (insert j K) y * Real.exp (-φ y) ∂μ =
        ∫ y, ∑ j ∈ Finset.univ \ K, (-1 : ℂ) ^ #{i ∈ K | i < j} *
            ((dφ j y * (χC y * g (insert j K) y) +
              wderivC χC j y * g (insert j K) y) * η y) ∂μ +
          ∑ j ∈ Finset.univ \ K, (-1 : ℂ) ^ #{i ∈ K | i < j} *
            ∫ y, (χC y * g (insert j K) y) * wderivC η j y ∂μ := by
    rw [integral_finsetSum _ fun j hj ↦ (hi_12 j hj).const_mul _, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp_rw [hd_w_pt j]
    rw [integral_add (hi_12 j hj) (hi_3 j hj), integral_const_mul, mul_add]
  rw [hsum_split] at htest
  have htest_rhs : ∫ y, conj (w_test y) * θ K y * Real.exp (-φ y) ∂μ =
      ∫ y, χC y * θ K y * η y ∂μ :=
    integral_congr_ae (.of_forall hw_rhs)
  rw [htest_rhs] at htest
  have hconv_raw :
      mollifyForm μ m rawDiv x =
        ∫ y, χC y * θ K y * η y ∂μ -
          ∫ y, ∑ j ∈ Finset.univ \ K, (-1 : ℂ) ^ #{i ∈ K | i < j} *
            ((dφ j y * (χC y * g (insert j K) y) +
              wderivC χC j y * g (insert j K) y) * η y) ∂μ := by
    rw [mollifyForm_eq_integral,
      ← integral_sub hi_θ (integrable_finsetSum _ fun j hj ↦ (hi_12 j hj).const_mul _)]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    simp only [rawDiv, divTerm, η, sub_mul, Finset.sum_mul, add_mul]
    have hcomb :
        ∑ j ∈ Finset.univ \ K, (-1 : ℂ) ^ #{i ∈ K | i < j} * wderivC χC j y *
            g (insert j K) y * mollKer μ m x y +
          ∑ j ∈ Finset.univ \ K, (-1 : ℂ) ^ #{i ∈ K | i < j} * dφ j y *
            (χC y * g (insert j K) y) * mollKer μ m x y =
        ∑ j ∈ Finset.univ \ K, (-1 : ℂ) ^ #{i ∈ K | i < j} *
          (dφ j y * (χC y * g (insert j K) y) * mollKer μ m x y +
            wderivC χC j y * g (insert j K) y * mollKer μ m x y) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    linear_combination -hcomb
  rw [weightedDelBarAdj_def, ← Finset.sum_neg_distrib,
    Finset.sum_congr rfl fun j hj ↦ show
      -((-1 : ℂ) ^ #{i ∈ K | i < j} *
          twistedWirtingerDeriv φ_ext j (mollifyForm μ m fun z ↦ χC z * g (insert j K) z) x) =
        (-1 : ℂ) ^ #{i ∈ K | i < j} * ∫ y, (χC y * g (insert j K) y) * wderivC η j y ∂μ +
          (-1 : ℂ) ^ #{i ∈ K | i < j} * dφ j x *
            mollifyForm μ m (fun z ↦ χC z * g (insert j K) z) x by
      rw [twistedWirtingerDeriv_def, ← wderivC,
        wderivC_mollifyForm_eq (hh_loc _ (hMem_ins j hj)) m j x]
      dsimp only [dφ, wderivC, η]; ring,
    Finset.sum_add_distrib, hconv_raw]
  linear_combination htest

omit [LinearOrder ι] [MeasurableSpace (ι → ℂ)] [BorelSpace (ι → ℂ)] in
private lemma exists_global_weight_agree_on_compact {U K : Set (ι → ℂ)} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) {φ : (ι → ℂ) → ℝ} (hφ : ContDiffOn ℝ 2 φ U) :
    ∃ φ_ext : (ι → ℂ) → ℝ, ContDiff ℝ 2 φ_ext ∧ ∀ z ∈ K, φ_ext =ᶠ[𝓝 z] φ := by
  obtain ⟨ζ, hζ_cinf, -, hζ1, -, hζs⟩ := hK.exists_contDiff_cutoff_eventuallyEq_one hU hKU
  refine ⟨fun z ↦ ζ z • φ z,
    hφ.contDiff_smul_of_tsupport_subset hU (hζ_cinf.of_le (by simp)).contDiffOn hζs,
    fun z hz ↦ (hζ1 z hz).mono fun y hy ↦ by simp [hy]⟩

/-- **General-Degree Cutoff Compound Hörmander–Friedrichs Estimate**: for any open `U ⊆ ι → ℂ`,
any `C²` real weight `φ` on `U`, any `L²(U)` `(0, q + 1)`-form `g` with weak `∂̄ g = β` and weak
`ϑ_φ g = θ` in `L²(U)`, and any smooth compactly supported cutoff `χ ∈ C^∞_c(U)`, passing
`Complex.morrey_kohn_hormander_identity` through Friedrichs mollification yields the exact compound
Levi curvature lower bound for `χ • g`. -/
theorem cutoff_compound_hormander_estimate {U : Set (ι → ℂ)} (hU : IsOpen U)
    {φ : (ι → ℂ) → ℝ} (hφ : ContDiffOn ℝ 2 φ U) (q : ℕ)
    {g β θ : Finset ι → (ι → ℂ) → ℂ}
    (hg_mem : ∀ I ∈ powersetCard (q + 1) (Finset.univ : Finset ι), MemLp (g I) 2 (μ.restrict U))
    (hβ_mem : ∀ M ∈ powersetCard (q + 2) (Finset.univ : Finset ι), MemLp (β M) 2 (μ.restrict U))
    (hθ_mem : ∀ K ∈ powersetCard q (Finset.univ : Finset ι), MemLp (θ K) 2 (μ.restrict U))
    (hweak_dbar : HasWeakDelBarFormOn μ U (q + 1) g β)
    (hweak_adj : HasWeakDelBarAdjOn μ U φ q g θ)
    {χ : (ι → ℂ) → ℝ} (hχ_sm : ContDiff ℝ ∞ χ) (hχ_cpt : HasCompactSupport χ)
    (hχ_sub : tsupport χ ⊆ U) :
    let χC : (ι → ℂ) → ℂ := fun z ↦ (χ z : ℂ)
    let h : Finset ι → (ι → ℂ) → ℂ := fun I z ↦ χC z * g I z
    ∑ K ∈ powersetCard q (Finset.univ : Finset ι),
        ∫ z, (leviForm φ z (signedFormSlice h K z) (signedFormSlice h K z)).re *
          Real.exp (-φ z) ∂μ ≤
      ∑ M ∈ powersetCard (q + 2) (Finset.univ : Finset ι),
          ∫ z, ‖χC z * β M z + ∑ j ∈ M, (-1 : ℂ) ^ #{i ∈ M | i < j} *
            conjWirtingerDeriv χC z (Pi.single j 1) * g (M.erase j) z‖ ^ 2 *
            Real.exp (-φ z) ∂μ +
        ∑ K ∈ powersetCard q (Finset.univ : Finset ι),
          ∫ z, ‖χC z * θ K z - ∑ j ∈ Finset.univ \ K, (-1 : ℂ) ^ #{i ∈ K | i < j} *
            wirtingerDeriv χC z (Pi.single j 1) * g (insert j K) z‖ ^ 2 *
            Real.exp (-φ z) ∂μ := by
  intro χC h
  let K0 : Set (ι → ℂ) := tsupport χ
  have hK0_cpt : IsCompact K0 := hχ_cpt
  obtain ⟨δ, hδ_pos, hB_sub, hB_cpt⟩ := exists_compact_pad_subset hU hK0_cpt hχ_sub
  let B : Set (ι → ℂ) := K0 + closedBall (0 : ι → ℂ) δ
  have hK0_sub_B : K0 ⊆ B := fun z hz ↦ ⟨z, hz, 0, mem_closedBall_self hδ_pos.le, add_zero z⟩
  obtain ⟨φ_ext, hφ_ext_c2, hφ_ext_eq⟩ := exists_global_weight_agree_on_compact hU hB_cpt hB_sub hφ
  have hχC_sm : ContDiff ℝ ∞ χC := ofRealCLM.contDiff.comp hχ_sm
  have hχC_cpt : HasCompactSupport χC := hχ_cpt.comp_left ofReal_zero
  have hχC_ts : tsupport χC ⊆ K0 := tsupport_comp_subset ofReal_zero χ
  have hχC_zero {z : ι → ℂ} (hz : z ∉ K0) : χC z = 0 := by
    simp [χC, image_eq_zero_of_notMem_tsupport hz]
  have hdχ_zero (j : ι) {z : ι → ℂ} (hz : z ∉ K0) :
      dbarC χC j z = 0 ∧ wderivC χC j z = 0 := by
    have hev : χC =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.1 fun hm ↦ hz (hχC_ts hm)
    exact ⟨by rw [dbarC, hev.conjWirtingerDeriv_eq, conjWirtingerDeriv_apply]; simp,
      by rw [wderivC, hev.wirtingerDeriv_eq, wirtingerDeriv_apply]; simp⟩
  have hsub {p a : (ι → ℂ) → ℂ} (hp : MemLp p 2 (μ.restrict U)) (ha : Continuous a)
      (ha0 : ∀ z, z ∉ K0 → a z = 0) :=
    memLp_mul_of_memLp_restrict_of_zero_outside hU hK0_cpt hχ_sub hp ha ha0
  have hh_prop (I : Finset ι) (hI : I ∈ powersetCard (q + 1) (Finset.univ : Finset ι)) :
      MemLp (h I) 2 μ ∧ tsupport (h I) ⊆ K0 :=
    hsub (hg_mem I hI) hχC_sm.continuous fun _ ↦ hχC_zero
  have hh_loc (I : Finset ι) (hI : I ∈ powersetCard (q + 1) (Finset.univ : Finset ι)) :
      LocallyIntegrable (h I) μ := (hh_prop I hI).1.locallyIntegrable (by norm_num)
  have hsub_sum {s : Finset ι} {F : ι → (ι → ℂ) → ℂ}
      (hF : ∀ j ∈ s, MemLp (F j) 2 μ ∧ tsupport (F j) ⊆ K0) :
      MemLp (fun z ↦ ∑ j ∈ s, F j z) 2 μ ∧ tsupport (fun z ↦ ∑ j ∈ s, F j z) ⊆ K0 :=
    ⟨memLp_finsetSum s fun j hj ↦ (hF j hj).1,
      closure_minimal (fun _ hz ↦ by_contra fun hz0 ↦ hz (Finset.sum_eq_zero fun j hj ↦
        image_eq_zero_of_notMem_tsupport fun hm ↦ hz0 ((hF j hj).2 hm))) hK0_cpt.isClosed⟩
  let curlTerm (M : Finset ι) (z : ι → ℂ) : ℂ :=
    χC z * β M z + ∑ j ∈ M, (-1 : ℂ) ^ #{i ∈ M | i < j} * dbarC χC j z * g (M.erase j) z
  have hcurl_prop (M : Finset ι) (hM : M ∈ powersetCard (q + 2) (Finset.univ : Finset ι)) :
      MemLp (curlTerm M) 2 μ ∧ tsupport (curlTerm M) ⊆ K0 := by
    have h1 := hsub (hβ_mem M hM) hχC_sm.continuous fun _ ↦ hχC_zero
    have h2 := hsub_sum (s := M) (F := fun j z ↦
      ((-1 : ℂ) ^ #{i ∈ M | i < j} * dbarC χC j z) * g (M.erase j) z) fun j hj ↦ by
      have hKm : M.erase j ∈ powersetCard (q + 1) (Finset.univ : Finset ι) :=
        Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by
          rw [Finset.card_erase_of_mem hj, (Finset.mem_powersetCard.1 hM).2]; rfl⟩
      exact hsub (hg_mem _ hKm)
        (continuous_const.mul ((hχC_sm.of_le (by simp)).continuous_conjWirtingerDeriv_apply _))
        fun _ hz ↦ by simp [(hdχ_zero j hz).1]
    exact ⟨h1.1.add h2.1, (tsupport_add _ _).trans (union_subset h1.2 h2.2)⟩
  let dφ (j : ι) (z : ι → ℂ) : ℂ := wderivC (fun y ↦ (φ_ext y : ℂ)) j z
  have hdφ_cont (j : ι) : Continuous (dφ j) :=
    (ofRealCLM.contDiff.comp (hφ_ext_c2.of_le (by norm_num))).continuous_wirtingerDeriv_apply _
  let divTerm (K : Finset ι) (z : ι → ℂ) : ℂ :=
    χC z * θ K z - ∑ j ∈ Finset.univ \ K, (-1 : ℂ) ^ #{i ∈ K | i < j} *
      wderivC χC j z * g (insert j K) z
  let rawDiv (K : Finset ι) (z : ι → ℂ) : ℂ :=
    divTerm K z - ∑ j ∈ Finset.univ \ K, (-1 : ℂ) ^ #{i ∈ K | i < j} *
      dφ j z * h (insert j K) z
  have hdiv_prop (K : Finset ι) (hK : K ∈ powersetCard q (Finset.univ : Finset ι)) :
      MemLp (divTerm K) 2 μ ∧ tsupport (divTerm K) ⊆ K0 := by
    have h1 := hsub (hθ_mem K hK) hχC_sm.continuous fun _ ↦ hχC_zero
    have h2 := hsub_sum (s := Finset.univ \ K) (F := fun j z ↦
      ((-1 : ℂ) ^ #{i ∈ K | i < j} * wderivC χC j z) * g (insert j K) z) fun j hj ↦ by
      have hIm : insert j K ∈ powersetCard (q + 1) (Finset.univ : Finset ι) :=
        Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by
          rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.1 hj).2,
            (Finset.mem_powersetCard.1 hK).2]⟩
      exact hsub (hg_mem _ hIm)
        (continuous_const.mul ((hχC_sm.of_le (by simp)).continuous_wirtingerDeriv_apply _))
        fun _ hz ↦ by simp [(hdχ_zero j hz).2]
    exact ⟨h1.1.sub h2.1, (tsupport_sub _ _).trans (union_subset h1.2 h2.2)⟩
  have hraw_prop (K : Finset ι) (hK : K ∈ powersetCard q (Finset.univ : Finset ι)) :
      MemLp (rawDiv K) 2 μ ∧ tsupport (rawDiv K) ⊆ K0 := by
    have h1 := hdiv_prop K hK
    have h2 := hsub_sum (s := Finset.univ \ K) (F := fun j z ↦
      ((-1 : ℂ) ^ #{i ∈ K | i < j} * dφ j z * χC z) * g (insert j K) z) fun j hj ↦ by
      have hIm : insert j K ∈ powersetCard (q + 1) (Finset.univ : Finset ι) :=
        Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by
          rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.1 hj).2,
            (Finset.mem_powersetCard.1 hK).2]⟩
      exact hsub (hg_mem _ hIm)
        ((continuous_const.mul (hdφ_cont j)).mul hχC_sm.continuous)
        fun _ hz ↦ by simp [hχC_zero hz]
    have heq : (fun z ↦ ∑ j ∈ Finset.univ \ K, (-1 : ℂ) ^ #{i ∈ K | i < j} *
        dφ j z * h (insert j K) z) =
        fun z ↦ ∑ j ∈ Finset.univ \ K,
          ((-1 : ℂ) ^ #{i ∈ K | i < j} * dφ j z * χC z) * g (insert j K) z := by
      ext z; refine Finset.sum_congr rfl fun j _ ↦ by dsimp [h]; ring
    rw [show rawDiv K = fun z ↦ divTerm K z - ∑ j ∈ Finset.univ \ K,
        ((-1 : ℂ) ^ #{i ∈ K | i < j} * dφ j z * χC z) * g (insert j K) z from by
      ext z; dsimp only [rawDiv, h]; congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring]
    exact ⟨h1.1.sub h2.1, (tsupport_sub _ _).trans (union_subset h1.2 h2.2)⟩
  have hrOut_ev : ∀ᶠ m in atTop,
      (ContDiffBump.shrinking (c := (0 : ι → ℂ)) one_pos m).rOut ≤ δ :=
    (ContDiffBump.tendsto_rOut_shrinking (c := (0 : ι → ℂ)) one_pos).eventually
      (ge_mem_nhds hδ_pos)
  let fm (m : ℕ) (I : Finset ι) : (ι → ℂ) → ℂ :=
    if I ∈ powersetCard (q + 1) (Finset.univ : Finset ι) then mollifyForm μ m (h I) else 0
  have hfm_c2 (m : ℕ) (I : Finset ι) : ContDiff ℝ 2 (fm m I) := by
    dsimp only [fm]
    split_ifs with hI
    · exact (contDiff_mollifyForm (hh_loc I hI) m).of_le (by simp)
    · exact contDiff_const
  have hfm_ts : ∀ᶠ m in atTop, ∀ I, tsupport (fm m I) ⊆ B := by
    filter_upwards [hrOut_ev] with m hm I
    dsimp only [fm]
    split_ifs with hI
    · exact tsupport_mollifyForm_subset (hh_prop I hI).2 hm
    · simp
  have hexp_cont : Continuous fun z ↦ Real.exp (-φ_ext z) :=
    Real.continuous_exp.comp hφ_ext_c2.continuous.neg
  -- Step 1: Convergence of the `∂̄` term
  have hlim_dbar (M : Finset ι) (hM : M ∈ powersetCard (q + 2) (Finset.univ : Finset ι)) :
      Tendsto (fun m ↦ ∫ z, ‖delBarCoeff (fm m) M z‖ ^ 2 * Real.exp (-φ_ext z) ∂μ) atTop
        (𝓝 (∫ z, ‖curlTerm M z‖ ^ 2 * Real.exp (-φ_ext z) ∂μ)) := by
    have hpt (m : ℕ) (z : ι → ℂ) : delBarCoeff (fm m) M z = mollifyForm μ m (curlTerm M) z := by
      have hcongr : delBarCoeff (fm m) M z =
          delBarCoeff (fun I ↦ mollifyForm μ m (h I)) M z := by
        rw [delBarCoeff_def, delBarCoeff_def]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hKm : M.erase j ∈ powersetCard (q + 1) (Finset.univ : Finset ι) :=
          Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by
            rw [Finset.card_erase_of_mem hj, (Finset.mem_powersetCard.1 hM).2]; rfl⟩
        simp only [fm, hKm, ↓reduceIte]
      rw [hcongr]
      exact delBarCoeff_mollifyForm_cutoff_eq hweak_dbar hχC_sm hχC_cpt
        (hχC_ts.trans hχ_sub) hh_loc m hM z
    simp_rw [hpt]
    exact tendsto_integral_norm_sq_mul_weight_eventually hexp_cont (fun _ ↦ Real.exp_nonneg _)
      hB_cpt (hcurl_prop M hM).1
      (hrOut_ev.mono fun m hm ↦
        (contDiff_mollifyForm ((hcurl_prop M hM).1.locallyIntegrable (by norm_num)) m).continuous
          |>.memLp_of_hasCompactSupport
            (.of_support_subset_isCompact hB_cpt
              ((subset_tsupport _).trans (tsupport_mollifyForm_subset (hcurl_prop M hM).2 hm))))
      (fun _ hz ↦ image_eq_zero_of_notMem_tsupport fun hm ↦ hz (hK0_sub_B ((hcurl_prop M hM).2 hm)))
      (hrOut_ev.mono fun m hm _ hz ↦ image_eq_zero_of_notMem_tsupport fun hmem ↦
        hz (tsupport_mollifyForm_subset (hcurl_prop M hM).2 hm hmem))
      (tendsto_eLpNorm_mollifyForm_sub (hcurl_prop M hM).1)
  -- Step 2: Convergence of the `ϑ_{φ_ext}` term
  choose Md hMd using fun j ↦ hB_cpt.exists_bound_of_continuousOn (hdφ_cont j).continuousOn
  have hlim_adj (K : Finset ι) (hK : K ∈ powersetCard q (Finset.univ : Finset ι)) :
      Tendsto (fun m ↦ ∫ z, ‖weightedDelBarAdj φ_ext (fm m) K z‖ ^ 2 * Real.exp (-φ_ext z) ∂μ)
        atTop (𝓝 (∫ z, ‖divTerm K z‖ ^ 2 * Real.exp (-φ_ext z) ∂μ)) := by
    have hMem_ins (j : ι) (hj : j ∈ Finset.univ \ K) :
        insert j K ∈ powersetCard (q + 1) (Finset.univ : Finset ι) :=
      Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by
        rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.1 hj).2,
          (Finset.mem_powersetCard.1 hK).2]⟩
    have hAm_eq (m : ℕ) (z : ι → ℂ) :
        weightedDelBarAdj φ_ext (fm m) K z =
          weightedDelBarAdj φ_ext (fun I ↦ mollifyForm μ m (h I)) K z := by
      rw [weightedDelBarAdj_def, weightedDelBarAdj_def]
      congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [fm, hMem_ins j hj, ↓reduceIte]
    have hpt_diff (m : ℕ) (z : ι → ℂ) :
        weightedDelBarAdj φ_ext (fm m) K z - divTerm K z =
          (mollifyForm μ m (rawDiv K) z - rawDiv K z) +
            ∑ j ∈ Finset.univ \ K, (-1 : ℂ) ^ #{i ∈ K | i < j} *
              dφ j z * (mollifyForm μ m (h (insert j K)) z - h (insert j K) z) := by
      rw [hAm_eq, weightedDelBarAdj_mollifyForm_cutoff_eq hφ_ext_c2 hweak_adj hχ_sm hχ_cpt hχ_sub
        (fun w hw ↦ hφ_ext_eq w (hK0_sub_B hw)) hh_loc m hK z,
        show divTerm K z = rawDiv K z + ∑ j ∈ Finset.univ \ K, (-1 : ℂ) ^ #{i ∈ K | i < j} *
          dφ j z * h (insert j K) z by simp [rawDiv]]
      simp only [h, rawDiv, divTerm, χC, dφ, mul_sub, Finset.sum_sub_distrib]; ring
    have hAm_supp : ∀ᶠ m in atTop, ∀ z, z ∉ B → weightedDelBarAdj φ_ext (fm m) K z = 0 := by
      filter_upwards [hfm_ts] with m hm z hz
      rw [weightedDelBarAdj_def, neg_eq_zero]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hev := notMem_tsupport_iff_eventuallyEq.1 fun hmem ↦ hz (hm (insert j K) hmem)
      rw [twistedWirtingerDeriv_def, hev.wirtingerDeriv_eq, hev.self_of_nhds,
        wirtingerDeriv_apply]; simp
    have hAm_mem : ∀ᶠ m in atTop, MemLp (weightedDelBarAdj φ_ext (fm m) K) 2 μ := by
      filter_upwards [hAm_supp] with m hsupp
      refine (Continuous.neg (continuous_finsetSum (Finset.univ \ K) fun j _ ↦
        continuous_const.mul
          ((((hfm_c2 m _).of_le (by norm_num)).continuous_wirtingerDeriv_apply _).sub
            ((hdφ_cont j).mul (hfm_c2 m _).continuous)))).memLp_of_hasCompactSupport
        (HasCompactSupport.intro hB_cpt hsupp)
    let err (m : ℕ) : ℝ≥0∞ := eLpNorm (mollifyForm μ m (rawDiv K) - rawDiv K) 2 μ +
      ∑ j ∈ Finset.univ \ K, ‖Md j‖ₑ *
        eLpNorm (mollifyForm μ m (h (insert j K)) - h (insert j K)) 2 μ
    have herr_lim : Tendsto err atTop (𝓝 0) := by
      simpa only [err, add_zero, Finset.sum_const_zero, mul_zero] using
        (tendsto_eLpNorm_mollifyForm_sub (hraw_prop K hK).1).add
          (tendsto_finsetSum (Finset.univ \ K) fun j hj ↦
            ENNReal.Tendsto.const_mul
              (tendsto_eLpNorm_mollifyForm_sub (hh_prop _ (hMem_ins j hj)).1) (Or.inr eNorm_ne_top))
    have hAm_le : ∀ᶠ m in atTop,
        eLpNorm (weightedDelBarAdj φ_ext (fm m) K - divTerm K) 2 μ ≤ err m := by
      filter_upwards [hrOut_ev, hAm_mem] with m hm hAm_m
      let r0 := mollifyForm μ m (rawDiv K) - rawDiv K
      let r1 (j : ι) := mollifyForm μ m (h (insert j K)) - h (insert j K)
      let dom : (ι → ℂ) → ℝ :=
        (fun z ↦ ‖r0 z‖) + ∑ j ∈ Finset.univ \ K, fun z ↦ ‖Md j‖ * ‖r1 j z‖
      have hzero_out {q₀ : (ι → ℂ) → ℂ} (hq₀ : tsupport q₀ ⊆ K0) {z : ι → ℂ} (hz : z ∉ B) :
          mollifyForm μ m q₀ z - q₀ z = 0 := by
        simp [image_eq_zero_of_notMem_tsupport fun hmem ↦
            hz (tsupport_mollifyForm_subset hq₀ hm hmem),
          image_eq_zero_of_notMem_tsupport fun hmem ↦ hz (hK0_sub_B (hq₀ hmem))]
      refine (eLpNorm_mono_ae (g := dom) (hAm_m.sub (hdiv_prop K hK).1).aestronglyMeasurable
        (.of_forall fun z ↦ (?_ : _ ≤ dom z).trans (le_abs_self (dom z)))).trans ?_
      · simp only [dom, Pi.add_apply, Finset.sum_apply, Pi.sub_apply, hpt_diff m z]
        by_cases hz : z ∈ B
        · refine (norm_add_le _ _).trans (add_le_add_right ((norm_sum_le _ _).trans
            (Finset.sum_le_sum fun j _ ↦ ?_)) _)
          rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
          exact mul_le_mul_of_nonneg_right ((hMd j z hz).trans (le_abs_self _)) (norm_nonneg _)
        · have hsum0 : ∑ j ∈ Finset.univ \ K, (-1 : ℂ) ^ #{i ∈ K | i < j} *
              dφ j z * (mollifyForm μ m (h (insert j K)) z - h (insert j K) z) = 0 :=
            Finset.sum_eq_zero fun j hj ↦ by
              rw [hzero_out (hh_prop _ (hMem_ins j hj)).2 hz, mul_zero]
          rw [hsum0, hzero_out (hraw_prop K hK).2 hz, add_zero, norm_zero]
          exact add_nonneg (norm_nonneg _)
            (Finset.sum_nonneg fun j _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
      · refine (eLpNorm_add_le (by norm_num)).trans ?_
        rw [eLpNorm_norm r0 ((contDiff_mollifyForm ((hraw_prop K hK).1.locallyIntegrable
          (by norm_num)) m).continuous.aestronglyMeasurable.sub
            (hraw_prop K hK).1.aestronglyMeasurable)]
        refine add_le_add_right ((eLpNorm_sum_le (by norm_num)).trans
          (Finset.sum_le_sum fun j hj ↦ ?_)) _
        rw [show (fun z ↦ ‖Md j‖ * ‖r1 j z‖) = ‖Md j‖ • fun z ↦ ‖r1 j z‖ from rfl,
          eLpNorm_const_smul,
          eLpNorm_norm (r1 j) ((contDiff_mollifyForm (hh_loc _ (hMem_ins j hj))
            m).continuous.aestronglyMeasurable.sub
              (hh_prop _ (hMem_ins j hj)).1.aestronglyMeasurable), eNorm_norm]
    exact tendsto_integral_norm_sq_mul_weight_eventually hexp_cont (fun _ ↦ Real.exp_nonneg _)
      hB_cpt (hdiv_prop K hK).1 hAm_mem
      (fun _ hz ↦ image_eq_zero_of_notMem_tsupport fun hm ↦ hz (hK0_sub_B ((hdiv_prop K hK).2 hm)))
      hAm_supp
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds herr_lim
        (.of_forall fun _ ↦ zero_le) hAm_le)
  -- Step 3: Convergence of the compound Levi curvature sum
  have hlim_levi (K : Finset ι) (hK : K ∈ powersetCard q (Finset.univ : Finset ι)) :
      Tendsto (fun m ↦ ∫ z, (leviForm φ_ext z (signedFormSlice (fm m) K z)
          (signedFormSlice (fm m) K z)).re * Real.exp (-φ_ext z) ∂μ) atTop
        (𝓝 (∫ z, (leviForm φ_ext z (signedFormSlice h K z) (signedFormSlice h K z)).re *
          Real.exp (-φ_ext z) ∂μ)) := by
    have hMem_ins (j : ι) (hj : j ∈ Finset.univ \ K) :
        insert j K ∈ powersetCard (q + 1) (Finset.univ : Finset ι) :=
      Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by
        rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.1 hj).2,
          (Finset.mem_powersetCard.1 hK).2]⟩
    have hlevi_cont (j k : ι) : Continuous fun z ↦
        leviForm φ_ext z (Pi.single j 1) (Pi.single k 1) * (Real.exp (-φ_ext z) : ℂ) := by
      have hf2 : Continuous fun z ↦ fderiv ℝ (fderiv ℝ φ_ext) z :=
        ((hφ_ext_c2.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero)
      have heval (u v : ι → ℂ) : Continuous fun z ↦ fderiv ℝ (fderiv ℝ φ_ext) z u v :=
        ((ContinuousLinearMap.apply ℝ ℝ v).continuous).comp
          (((ContinuousLinearMap.apply ℝ ((ι → ℂ) →L[ℝ] ℝ) u).continuous).comp hf2)
      have hre : Continuous fun z ↦ (leviForm φ_ext z (Pi.single j 1) (Pi.single k 1)).re := by
        simp only [TauCeti.re_leviForm_apply]
        exact ((heval _ _).add (heval _ _)).div_const 4
      have him : Continuous fun z ↦ (leviForm φ_ext z (Pi.single j 1) (Pi.single k 1)).im := by
        simp only [TauCeti.im_leviForm_apply]
        exact ((heval _ _).sub (heval _ _)).div_const 4
      have hL : Continuous fun z ↦ leviForm φ_ext z (Pi.single j 1) (Pi.single k 1) := by
        rw [show (fun z ↦ leviForm φ_ext z (Pi.single j 1) (Pi.single k 1)) =
            fun z ↦ ((leviForm φ_ext z (Pi.single j 1) (Pi.single k 1)).re : ℂ) +
              ((leviForm φ_ext z (Pi.single j 1) (Pi.single k 1)).im : ℂ) * Complex.I from
          funext fun z ↦ (Complex.re_add_im _).symm]
        exact (Complex.continuous_ofReal.comp hre).add
          ((Complex.continuous_ofReal.comp him).mul continuous_const)
      exact hL.mul (Complex.continuous_ofReal.comp hexp_cont)
    have hexpand (F : Finset ι → (ι → ℂ) → ℂ) (z : ι → ℂ) :
        (leviForm φ_ext z (signedFormSlice F K z) (signedFormSlice F K z)).re *
            Real.exp (-φ_ext z) =
          ∑ j ∈ Finset.univ \ K, ∑ k ∈ Finset.univ \ K,
            ((-1 : ℂ) ^ #{i ∈ K | i < j} * (-1 : ℂ) ^ #{i ∈ K | i < k} *
              (leviForm φ_ext z (Pi.single j 1) (Pi.single k 1) * (Real.exp (-φ_ext z) : ℂ)) *
              conj (F (insert j K) z) * F (insert k K) z).re := by
      have hpi (v : ι → ℂ) :
          leviForm φ_ext z v v = ∑ j : ι, ∑ k : ι,
            conj (v j) * v k * leviForm φ_ext z (Pi.single j 1) (Pi.single k 1) := by
        conv_lhs =>
          rw [show v = ∑ j, v j • Pi.single j (1 : ℂ) by ext; simp [Pi.single_apply]]
        simp only [map_sum, LinearMap.sum_apply, map_smulₛₗ, LinearMap.smul_apply,
          RingHom.id_apply, starRingEnd_apply, smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hpi, ← Finset.sum_sdiff (Finset.subset_univ K),
        show ∑ j ∈ K, ∑ k : ι, conj (signedFormSlice F K z j) * signedFormSlice F K z k *
            leviForm φ_ext z (Pi.single j 1) (Pi.single k 1) = 0 from
          Finset.sum_eq_zero fun j hj ↦ by simp [signedFormSlice_of_mem F z hj],
        add_zero, Complex.re_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [← Finset.sum_sdiff (Finset.subset_univ K),
        show ∑ k ∈ K, conj (signedFormSlice F K z j) * signedFormSlice F K z k *
            leviForm φ_ext z (Pi.single j 1) (Pi.single k 1) = 0 from
          Finset.sum_eq_zero fun k hk ↦ by simp [signedFormSlice_of_mem F z hk],
        add_zero, Complex.re_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [signedFormSlice_of_notMem F z (Finset.mem_sdiff.1 hj).2,
        signedFormSlice_of_notMem F z (Finset.mem_sdiff.1 hk).2]
      have hre_r (x : ℂ) (r : ℝ) : x.re * r = (x * (r : ℂ)).re := by
        rw [mul_comm, ← Complex.re_ofReal_mul, mul_comm]
      rw [hre_r]
      congr 1
      simp only [map_mul, map_pow, map_neg, map_one]; ring
    have hterm_lim (j : ι) (hj : j ∈ Finset.univ \ K) (k : ι) (hk : k ∈ Finset.univ \ K) :
        Tendsto (fun m ↦ ∫ z,
          (((-1 : ℂ) ^ #{i ∈ K | i < j} * (-1 : ℂ) ^ #{i ∈ K | i < k} *
            (leviForm φ_ext z (Pi.single j 1) (Pi.single k 1) * (Real.exp (-φ_ext z) : ℂ))) *
            conj (fm m (insert j K) z) * fm m (insert k K) z).re ∂μ) atTop
        (𝓝 (∫ z, (((-1 : ℂ) ^ #{i ∈ K | i < j} * (-1 : ℂ) ^ #{i ∈ K | i < k} *
            (leviForm φ_ext z (Pi.single j 1) (Pi.single k 1) * (Real.exp (-φ_ext z) : ℂ))) *
            conj (h (insert j K) z) * h (insert k K) z).re ∂μ)) := by
      have hIj := hMem_ins j hj
      have hIk := hMem_ins k hk
      have hfm_eq_j (m : ℕ) : fm m (insert j K) = mollifyForm μ m (h (insert j K)) := by
        simp only [fm, hIj, ↓reduceIte]
      have hfm_eq_k (m : ℕ) : fm m (insert k K) = mollifyForm μ m (h (insert k K)) := by
        simp only [fm, hIk, ↓reduceIte]
      simp_rw [hfm_eq_j, hfm_eq_k]
      exact tendsto_integral_re_mul_conj_moll (continuous_const.mul (hlevi_cont j k)) hB_cpt
        (hh_prop _ hIj).1 (hh_prop _ hIk).1
        (fun _ hz ↦ image_eq_zero_of_notMem_tsupport fun hm ↦ hz (hK0_sub_B ((hh_prop _ hIj).2 hm)))
        (hrOut_ev.mono fun m hm ↦ (contDiff_mollifyForm (hh_loc _ hIj) m).continuous
          |>.memLp_of_hasCompactSupport (.of_support_subset_isCompact hB_cpt
            ((subset_tsupport _).trans (tsupport_mollifyForm_subset (hh_prop _ hIj).2 hm))))
        (hrOut_ev.mono fun m hm ↦ (contDiff_mollifyForm (hh_loc _ hIk) m).continuous
          |>.memLp_of_hasCompactSupport (.of_support_subset_isCompact hB_cpt
            ((subset_tsupport _).trans (tsupport_mollifyForm_subset (hh_prop _ hIk).2 hm))))
        (hrOut_ev.mono fun m hm _ hz ↦ image_eq_zero_of_notMem_tsupport fun hmem ↦
          hz (tsupport_mollifyForm_subset (hh_prop _ hIj).2 hm hmem))
        (hrOut_ev.mono fun m hm _ hz ↦ image_eq_zero_of_notMem_tsupport fun hmem ↦
          hz (tsupport_mollifyForm_subset (hh_prop _ hIk).2 hm hmem))
        (tendsto_eLpNorm_mollifyForm_sub (hh_prop _ hIj).1)
        (tendsto_eLpNorm_mollifyForm_sub (hh_prop _ hIk).1)
    have hsum_lim := tendsto_finsetSum (Finset.univ \ K) fun j hj ↦
      tendsto_finsetSum (Finset.univ \ K) fun k hk ↦ hterm_lim j hj k hk
    have hint_h (j : ι) (hj : j ∈ Finset.univ \ K) (k : ι) (hk : k ∈ Finset.univ \ K) :
        Integrable (fun z ↦
          (((-1 : ℂ) ^ #{i ∈ K | i < j} * (-1 : ℂ) ^ #{i ∈ K | i < k} *
            (leviForm φ_ext z (Pi.single j 1) (Pi.single k 1) * (Real.exp (-φ_ext z) : ℂ))) *
            conj (h (insert j K) z) * h (insert k K) z).re) μ := by
      have hIj := hMem_ins j hj
      have hIk := hMem_ins k hk
      obtain ⟨M, hM⟩ := hB_cpt.exists_bound_of_continuousOn
        (continuous_const.mul (hlevi_cont j k)).continuousOn
      have hwp : MemLp (fun z ↦ conj ((-1 : ℂ) ^ #{i ∈ K | i < j} * (-1 : ℂ) ^ #{i ∈ K | i < k} *
          (leviForm φ_ext z (Pi.single j 1) (Pi.single k 1) * (Real.exp (-φ_ext z) : ℂ))) *
          h (insert j K) z) 2 μ :=
        MemLp.of_le_mul (c := max M 0) (hh_prop _ hIj).1
          ((continuous_conj.comp (continuous_const.mul (hlevi_cont j k))).aestronglyMeasurable.mul
            (hh_prop _ hIj).1.aestronglyMeasurable)
          (.of_forall fun z ↦ by
            by_cases hz : z ∈ B
            · rw [norm_mul, Complex.norm_conj]
              exact mul_le_mul_of_nonneg_right ((hM z hz).trans (le_max_left _ _)) (norm_nonneg _)
            · simp [image_eq_zero_of_notMem_tsupport fun hm ↦
                hz (hK0_sub_B ((hh_prop _ hIj).2 hm))])
      have hprod : Integrable (fun z ↦
          ((-1 : ℂ) ^ #{i ∈ K | i < j} * (-1 : ℂ) ^ #{i ∈ K | i < k} *
            (leviForm φ_ext z (Pi.single j 1) (Pi.single k 1) * (Real.exp (-φ_ext z) : ℂ))) *
            conj (h (insert j K) z) * h (insert k K) z) μ :=
        (L2.integrable_inner (𝕜 := ℂ) (hwp.toLp _) ((hh_prop _ hIk).1.toLp _)).congr <| by
          filter_upwards [hwp.coeFn_toLp, (hh_prop _ hIk).1.coeFn_toLp] with z hz1 hz2
          change ⟪(hwp.toLp _ : (ι → ℂ) → ℂ) z, ((hh_prop _ hIk).1.toLp _ : (ι → ℂ) → ℂ) z⟫_ℂ = _
          rw [hz1, hz2, RCLike.inner_apply]
          simp only [map_mul, conj_conj]; ring
      exact RCLike.reCLM.integrable_comp hprod
    have hlim_eq :
        (∑ j ∈ Finset.univ \ K, ∑ k ∈ Finset.univ \ K, ∫ z,
          (((-1 : ℂ) ^ #{i ∈ K | i < j} * (-1 : ℂ) ^ #{i ∈ K | i < k} *
            (leviForm φ_ext z (Pi.single j 1) (Pi.single k 1) * (Real.exp (-φ_ext z) : ℂ))) *
            conj (h (insert j K) z) * h (insert k K) z).re ∂μ) =
        ∫ z, (leviForm φ_ext z (signedFormSlice h K z) (signedFormSlice h K z)).re *
          Real.exp (-φ_ext z) ∂μ := by
      simp_rw [hexpand h]
      symm
      rw [integral_finsetSum _ fun j hj ↦ integrable_finsetSum _ fun k hk ↦ hint_h j hj k hk]
      exact Finset.sum_congr rfl fun j hj ↦ integral_finsetSum _ fun k hk ↦ hint_h j hj k hk
    rw [← hlim_eq]
    refine hsum_lim.congr' (hfm_ts.mono fun m hm ↦ ?_)
    simp_rw [hexpand (fm m)]
    have hint_m (j : ι) (hj : j ∈ Finset.univ \ K) (k : ι) (hk : k ∈ Finset.univ \ K) :
        Integrable (fun z ↦
          (((-1 : ℂ) ^ #{i ∈ K | i < j} * (-1 : ℂ) ^ #{i ∈ K | i < k} *
            (leviForm φ_ext z (Pi.single j 1) (Pi.single k 1) * (Real.exp (-φ_ext z) : ℂ))) *
            conj (fm m (insert j K) z) * fm m (insert k K) z).re) μ := by
      have hc : Continuous fun z ↦
          (((-1 : ℂ) ^ #{i ∈ K | i < j} * (-1 : ℂ) ^ #{i ∈ K | i < k} *
            (leviForm φ_ext z (Pi.single j 1) (Pi.single k 1) * (Real.exp (-φ_ext z) : ℂ))) *
            conj (fm m (insert j K) z) * fm m (insert k K) z).re :=
        Complex.continuous_re.comp
          (((continuous_const.mul (hlevi_cont j k)).mul
            (continuous_conj.comp (hfm_c2 m _).continuous)).mul (hfm_c2 m _).continuous)
      refine hc.integrable_of_hasCompactSupport (.of_support_subset_isCompact hB_cpt fun z hz ↦ ?_)
      by_contra hzB
      exact hz (by simp [image_eq_zero_of_notMem_tsupport fun hmem ↦ hzB (hm _ hmem)])
    symm
    rw [integral_finsetSum _ fun j hj ↦ integrable_finsetSum _ fun k hk ↦ hint_m j hj k hk]
    exact Finset.sum_congr rfl fun j hj ↦ integral_finsetSum _ fun k hk ↦ hint_m j hj k hk
  -- Step 4: Apply morrey_kohn_hormander_identity to fm m with weight φ_ext and pass to m → ∞
  have hmkh : ∀ᶠ m in atTop,
      ∑ K ∈ powersetCard q (Finset.univ : Finset ι),
          ∫ z, (leviForm φ_ext z (signedFormSlice (fm m) K z)
            (signedFormSlice (fm m) K z)).re * Real.exp (-φ_ext z) ∂μ ≤
        ∑ M ∈ powersetCard (q + 2) (Finset.univ : Finset ι),
            ∫ z, ‖delBarCoeff (fm m) M z‖ ^ 2 * Real.exp (-φ_ext z) ∂μ +
          ∑ K ∈ powersetCard q (Finset.univ : Finset ι),
            ∫ z, ‖weightedDelBarAdj φ_ext (fm m) K z‖ ^ 2 * Real.exp (-φ_ext z) ∂μ := by
    filter_upwards [hfm_ts] with m hm
    have hid := morrey_kohn_hormander_identity (μ := μ) isOpen_univ hφ_ext_c2.contDiffOn q
      (hfm_c2 m) (fun I ↦ HasCompactSupport.of_support_subset_isCompact hB_cpt
        ((subset_tsupport _).trans (hm I))) (fun _ ↦ subset_univ _)
    have hgrad_nn : 0 ≤ ∑ I ∈ powersetCard (q + 1) (Finset.univ : Finset ι), ∑ k : ι,
        ∫ z, ‖conjWirtingerDeriv (fm m I) z (Pi.single k 1)‖ ^ 2 * Real.exp (-φ_ext z) ∂μ :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)
    linarith
  have hineq_ext := le_of_tendsto_of_tendsto
    (tendsto_finsetSum _ fun K hK ↦ hlim_levi K hK)
    ((tendsto_finsetSum _ fun M hM ↦ hlim_dbar M hM).add
      (tendsto_finsetSum _ fun K hK ↦ hlim_adj K hK))
    hmkh
  -- Step 5: Replace φ_ext by φ on K0 ⊆ B
  have hrepl_L :
      ∑ K ∈ powersetCard q (Finset.univ : Finset ι),
          ∫ z, (leviForm φ z (signedFormSlice h K z) (signedFormSlice h K z)).re *
            Real.exp (-φ z) ∂μ =
        ∑ K ∈ powersetCard q (Finset.univ : Finset ι),
          ∫ z, (leviForm φ_ext z (signedFormSlice h K z) (signedFormSlice h K z)).re *
            Real.exp (-φ_ext z) ∂μ := by
    refine Finset.sum_congr rfl fun K _ ↦ integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only
    by_cases hz : z ∈ K0
    · have hev := hφ_ext_eq z (hK0_sub_B hz)
      rw [TauCeti.leviForm_congr_of_eventuallyEq hev.symm, ← hev.self_of_nhds]
    · have h0 : signedFormSlice h K z = 0 := funext fun j ↦ by
        by_cases hj : j ∈ K <;> simp [hj, h, hχC_zero hz]
      simp [h0]
  have hrepl_R1 :
      ∑ M ∈ powersetCard (q + 2) (Finset.univ : Finset ι),
          ∫ z, ‖curlTerm M z‖ ^ 2 * Real.exp (-φ z) ∂μ =
        ∑ M ∈ powersetCard (q + 2) (Finset.univ : Finset ι),
          ∫ z, ‖curlTerm M z‖ ^ 2 * Real.exp (-φ_ext z) ∂μ := by
    refine Finset.sum_congr rfl fun M _ ↦ integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only
    by_cases hz : z ∈ K0
    · rw [← (hφ_ext_eq z (hK0_sub_B hz)).self_of_nhds]
    · have h0 : curlTerm M z = 0 := by
        simp [curlTerm, hχC_zero hz, fun j ↦ (hdχ_zero j hz).1]
      simp [h0]
  have hrepl_R2 :
      ∑ K ∈ powersetCard q (Finset.univ : Finset ι),
          ∫ z, ‖divTerm K z‖ ^ 2 * Real.exp (-φ z) ∂μ =
        ∑ K ∈ powersetCard q (Finset.univ : Finset ι),
          ∫ z, ‖divTerm K z‖ ^ 2 * Real.exp (-φ_ext z) ∂μ := by
    refine Finset.sum_congr rfl fun K _ ↦ integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only
    by_cases hz : z ∈ K0
    · rw [← (hφ_ext_eq z (hK0_sub_B hz)).self_of_nhds]
    · have h0 : divTerm K z = 0 := by
        simp [divTerm, hχC_zero hz, fun j ↦ (hdχ_zero j hz).2]
      simp [h0]
  rw [hrepl_L]
  change _ ≤ ∑ M ∈ powersetCard (q + 2) (Finset.univ : Finset ι),
      ∫ z, ‖curlTerm M z‖ ^ 2 * Real.exp (-φ z) ∂μ +
    ∑ K ∈ powersetCard q (Finset.univ : Finset ι),
      ∫ z, ‖divTerm K z‖ ^ 2 * Real.exp (-φ z) ∂μ
  rw [hrepl_R1, hrepl_R2]
  exact hineq_ext

end GeneralFriedrichs

end Complex
