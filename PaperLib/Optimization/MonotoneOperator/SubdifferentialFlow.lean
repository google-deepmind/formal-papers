module

public import PaperLib.Analysis.GradientFlow.HilbertSubdifferential
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import PaperLib.Optimization.VariationalAnalysis.ProximalAverage
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.Analysis.GradientFlow.EVI.Semigroup

import PaperLib.Analysis.GradientFlow.EVIFunctional.Asymptotics
import PaperLib.Analysis.GradientFlow.EVIFunctional.Basic
import PaperLib.Analysis.GradientFlow.EVIGeneration.Converse
import PaperLib.Analysis.GradientFlow.EVIRegularity
import PaperLib.Optimization.MonotoneOperator.PairMonotonicity.WeakConvergence
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.LocallyConvex.WeakSpace.Liminf
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Subdifferential Differential Inclusions, Minimal Selection, and Bruck Asymptotics

Hilbert-space subdifferential gradient flows `u'(t) + ∂φ(u(t)) ∋ 0` for proper, lower
semicontinuous, convex extended-real functionals `φ: H → EReal` (Brézis 1973, Theorems 3.1 and
3.11; Bruck 1975; Aubin–Cellina, Ch. 3.2):

1. **Metric projection & `Γ₀(H)` bridges**: identification of `TauCeti.minimalSubgradient` with
   `Optimization.metricProj` onto the subdifferential fiber at `0`, and compatibility between
   `VariationalAnalysis.InGamma0` and `TauCeti.IsProper`.
2. **Brézis–Komura equivalence (`EVI_0` ↔ subdifferential differential inclusion)**:
   contraction and uniqueness of solutions to `-u'(t) ∈ ∂φ(u(t))`, derivation of `EVI_λ` from
   strong subdifferential trajectories for any lower semicontinuous `φ`, and full equivalence
   `IsSubdifferentialGradientCurve 0 φ u ↔ IsEVISolution 0 φ u` with semigroup representation
   `u t = eviFlow 0 φ t.toNNReal (u 0)` on Hilbert spaces.
3. **Minimal selection principle, right-continuity & Lipschitz regularity**: instant subdifferential
   regularization `(∂φ(u t)).Nonempty` for `t > 0`, `‖∂°φ(u t)‖`-Lipschitz continuity on `[t, ∞)`,
   antitonicity of `s ↦ ‖∂°φ(u s)‖`, right-differentiability `D⁺u(t) = -∂°φ(u t)`, right-continuity
   of `s ↦ -∂°φ(u s)`, and two-sided differentiability off a countable subset of `(0, ∞)`.
4. **Bruck–Brézis asymptotic convergence**: Fejér antitonicity `AntitoneOn (t ↦ ‖u t - z‖) (Ici 0)`
   toward minimizers `z`, weak convergence `u(t) ⇀ x* ∈ argmin φ` whenever `argmin φ` is nonempty,
   and strong convergence `u(t) → x*` in proper (hence finite-dimensional) Hilbert spaces.
5. **Sharpness witnesses**: finite-time extinction and right-derivative jump for `φ(x) = |x|` on
   `ℝ` (right-continuous, not left-continuous, not differentiable at the hitting time `t = 1`), and
   unbounded trajectory divergence `u(t) = log(1 + t) → +∞` for `φ(x) = exp(-x)` when
   `argmin φ = ∅`.

## Main declarations

- **Metric projection & `Γ₀(H)` bridges**:
  `MonotoneOperator.inGamma0_iff_isProper`, `MonotoneOperator.isProper_of_inGamma0`,
  `MonotoneOperator.minimalSubgradient_eq_metricProj`,
  `MonotoneOperator.minimalSubgradient_zero_eq_metricProj`.
- **Contraction, uniqueness & Brézis–Komura equivalence**
:
  `MonotoneOperator.mem_closure_ne_top_zero_of_isSubdifferentialGradientCurve`,
  `MonotoneOperator.antitoneOn_norm_sub_of_isSubdifferentialGradientCurve`,
  `MonotoneOperator.eqOn_of_isSubdifferentialGradientCurve`,
  `MonotoneOperator.isEVISolution_of_isSubdifferentialGradientCurve`,
  `MonotoneOperator.isEVISolution_zero_of_isSubdifferentialGradientCurve`,
  `MonotoneOperator.isSubdifferentialGradientCurve_of_isEVISolution`,
  `MonotoneOperator.isSubdifferentialGradientCurve_zero_iff_isEVISolution`,
  `MonotoneOperator.isSubdifferentialGradientCurve_zero_iff_isEVISolution_of_inGamma0`,
  `MonotoneOperator.eq_eviFlow_of_isSubdifferentialGradientCurve`,
  `MonotoneOperator.existsUnique_isSubdifferentialGradientCurve_of_mem_closure`.
- **Minimal selection, right-continuity & Lipschitz**
:
  `MonotoneOperator.subdifferential_nonempty_of_isEVISolution_pos`,
  `MonotoneOperator.subdifferential_nonempty_of_isEVISolution_nonneg_of_zero`,
  `MonotoneOperator.norm_sub_le_norm_minimalSubgradient_mul_of_isEVISolution`,
  `MonotoneOperator.lipschitzOnWith_Ici_of_isEVISolution`,
  `MonotoneOperator.lipschitzOnWith_Ici_zero_of_isEVISolution`,
  `MonotoneOperator.lipschitzOnWith_Ici_of_inGamma0`,
  `MonotoneOperator.antitoneOn_norm_minimalSubgradient_Ici_of_isEVISolution`,
  `MonotoneOperator.antitoneOn_norm_minimalSubgradient_Ioi_of_isEVISolution`,
  `MonotoneOperator.hasDerivWithinAt_Ici_neg_minimalSubgradient_of_isEVISolution`,
  `MonotoneOperator.derivWithin_Ici_eq_neg_minimalSubgradient_of_isEVISolution`,
  `MonotoneOperator.hasDerivWithinAt_Ici_of_inGamma0`,
  `MonotoneOperator.continuousWithinAt_minimalSubgradient_Ici_of_isEVISolution`,
  `MonotoneOperator.continuousWithinAt_neg_minimalSubgradient_Ici_of_isEVISolution`,
  `MonotoneOperator.continuousWithinAt_neg_minimalSubgradient_Ici_of_inGamma0`,
  `MonotoneOperator.continuousAt_minimalSubgradient_of_continuousAt_norm`,
  `MonotoneOperator.hasDerivAt_neg_minimalSubgradient_of_continuousAt_norm`,
  `MonotoneOperator.countable_not_hasDerivAt_of_isEVISolution`.
- **Bruck–Brézis asymptotic convergence**:
  `MonotoneOperator.antitoneOn_norm_sub_of_isMin_of_isEVISolution`,
  `MonotoneOperator.tendsto_apply_iInf_of_isSubdifferentialGradientCurve`,
  `MonotoneOperator.existsUnique_tendsto_toWeakSpace_of_isEVISolution`,
  `MonotoneOperator.exists_tendsto_toWeakSpace_of_isEVISolution`,
  `MonotoneOperator.exists_tendsto_toWeakSpace_of_inGamma0`,
  `MonotoneOperator.exists_tendsto_atTop_of_properSpace_of_isEVISolution`,
  `MonotoneOperator.exists_tendsto_atTop_of_properSpace_of_inGamma0`.
- **Nonsmooth & unattained-minimum witnesses**:
  `MonotoneOperator.absPotential`, `MonotoneOperator.absPotential_def`,
  `MonotoneOperator.absPotential_apply`, `MonotoneOperator.absFlowTrajectory`,
  `MonotoneOperator.absFlowTrajectory_def`, `MonotoneOperator.absFlowTrajectory_apply`,
  `MonotoneOperator.inGamma0_absPotential`, `MonotoneOperator.minimalSubgradient_absPotential_pos`,
  `MonotoneOperator.minimalSubgradient_absPotential_zero`,
  `MonotoneOperator.isSubdifferentialGradientCurve_absFlowTrajectory`,
  `MonotoneOperator.isEVISolution_absFlowTrajectory`,
  `MonotoneOperator.absFlowTrajectory_jump_witness`, `MonotoneOperator.expNegPotential`,
  `MonotoneOperator.expNegPotential_def`, `MonotoneOperator.expNegPotential_apply`,
  `MonotoneOperator.expNegFlowTrajectory`, `MonotoneOperator.expNegFlowTrajectory_def`,
  `MonotoneOperator.expNegFlowTrajectory_apply`, `MonotoneOperator.inGamma0_expNegPotential`,
  `MonotoneOperator.isSubdifferentialGradientCurve_expNegFlowTrajectory`,
  `MonotoneOperator.isEVISolution_expNegFlowTrajectory`,
  `MonotoneOperator.expNegFlowTrajectory_divergence_witness`.

## References

* Gabriel P. Langlois, Akwum Onwunta, Jérôme Darbon, *Continuous-time analysis and algorithms
  for linear and convex quadratic programs via exactly solvable differential inclusions*,
  arXiv:2610.30300 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace MonotoneOperator

/-! ### Metric projection and `Γ₀(H)` bridges -/

section MetricProjBridge

/-- Equivalence between `VariationalAnalysis.InGamma0 φ` and `(TauCeti.IsProper φ,
LowerSemicontinuous φ, Convex epigraph)`. -/
theorem inGamma0_iff_isProper {E : Type*} [AddCommMonoid E] [SMul ℝ E] [TopologicalSpace E]
    {φ : E → EReal} :
    VariationalAnalysis.InGamma0 φ ↔
      TauCeti.IsProper φ ∧ LowerSemicontinuous φ ∧
        Convex ℝ {p : E × ℝ | φ p.1 ≤ (p.2 : EReal)} := by
  rw [VariationalAnalysis.inGamma0_iff, VariationalAnalysis.isProperPotential_iff,
    TauCeti.isProper_iff]

/-- Every `φ` in `VariationalAnalysis.InGamma0` satisfies `TauCeti.IsProper φ`. -/
theorem isProper_of_inGamma0 {E : Type*} [AddCommMonoid E] [SMul ℝ E] [TopologicalSpace E]
    {φ : E → EReal} (hφ : VariationalAnalysis.InGamma0 φ) :
    TauCeti.IsProper φ :=
  (inGamma0_iff_isProper.mp hφ).1

/-- On a Hilbert space `H`, `TauCeti.minimalSubgradient lam φ x` coincides unconditionally with
`Optimization.metricProj (TauCeti.strongSubdifferential lam φ x) 0`. -/
theorem minimalSubgradient_eq_metricProj {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (lam : ℝ) (φ : H → EReal) (x : H) :
    TauCeti.minimalSubgradient lam φ x =
      Optimization.metricProj (TauCeti.strongSubdifferential lam φ x) 0 := by
  set C := TauCeti.strongSubdifferential lam φ x
  by_cases hne : C.Nonempty
  · rw [Optimization.eq_metricProj_iff hne (TauCeti.isClosed_strongSubdifferential lam φ x)
      (TauCeti.convex_strongSubdifferential lam φ x)]
    refine ⟨TauCeti.minimalSubgradient_mem hne, fun v hv ↦ ?_⟩
    have hchar := ((TauCeti.eq_minimalSubgradient_iff hne).mp rfl).2 v hv
    rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq]
    linarith
  · rw [TauCeti.minimalSubgradient_of_empty (Set.not_nonempty_iff_eq_empty.mp hne),
      Optimization.metricProj_of_not fun h ↦ hne h.1]

/-- Metric projection bridge at `λ = 0`: `TauCeti.minimalSubgradient 0 φ x` equals
`Optimization.metricProj (TauCeti.subdifferential (innerₗ H) φ x) 0` unconditionally. -/
theorem minimalSubgradient_zero_eq_metricProj {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (φ : H → EReal) (x : H) :
    TauCeti.minimalSubgradient 0 φ x =
      Optimization.metricProj (TauCeti.subdifferential (innerₗ H) φ x) 0 := by
  rw [← TauCeti.strongSubdifferential_zero φ x, minimalSubgradient_eq_metricProj]

end MetricProjBridge

/-! ### Contraction, uniqueness, and subdifferential trajectories → `EVI` -/

section SubdiffToEVI

private lemma absolutelyContinuousOnInterval_half_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {w : ℝ → E} {a b : ℝ} (hw : AbsolutelyContinuousOnInterval w a b) :
    AbsolutelyContinuousOnInterval (fun r ↦ ‖w r‖ ^ 2 / 2) a b := by
  have hsmooth : ContDiff ℝ 1 (fun z : E ↦ ‖z‖ ^ 2 / 2) := (contDiff_norm_sq ℝ).div_const 2
  exact hw.comp_of_contDiffAt (φ := fun z : E ↦ ‖z‖ ^ 2 / 2) fun _ _ ↦ hsmooth.contDiffAt

/-- Every subdifferential gradient trajectory `u` satisfies `u 0 ∈ closure {x | φ x ≠ ⊤}`. -/
theorem mem_closure_ne_top_zero_of_isSubdifferentialGradientCurve {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {lam : ℝ} {φ : H → EReal} {u : ℝ → H}
    (hu : TauCeti.IsSubdifferentialGradientCurve lam φ u) :
    u 0 ∈ closure {x : H | φ x ≠ ⊤} := by
  obtain ⟨hcont, -, hfin, -⟩ := TauCeti.isSubdifferentialGradientCurve_def _ _ _ |>.mp hu
  refine mem_closure_iff_seq_limit.mpr ⟨fun n : ℕ ↦ u (1 / ((n : ℝ) + 1)),
    fun n ↦ (hfin (by positivity)).1, (hcont 0 (mem_Ici.mpr le_rfl)).tendsto.comp ?_⟩
  exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    tendsto_one_div_add_atTop_nhds_zero_nat
    (Eventually.of_forall fun n ↦ mem_Ici.mpr (by positivity))

/-- Nonexpansive contraction of subdifferential trajectories: for any `φ : H → EReal` on a real
inner product space, `t ↦ ‖u t - v t‖` is antitone on `[0, ∞)` along any two trajectories of
`-u'(t) ∈ ∂φ(u(t))`. -/
theorem antitoneOn_norm_sub_of_isSubdifferentialGradientCurve {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {φ : H → EReal} {u v : ℝ → H}
    (hu : TauCeti.IsSubdifferentialGradientCurve 0 φ u)
    (hv : TauCeti.IsSubdifferentialGradientCurve 0 φ v) :
    AntitoneOn (fun t ↦ ‖u t - v t‖) (Ici 0) := by
  obtain ⟨hu_c, hu_ac, -, hu_ae⟩ := TauCeti.isSubdifferentialGradientCurve_def _ _ _ |>.mp hu
  obtain ⟨hv_c, hv_ac, -, hv_ae⟩ := TauCeti.isSubdifferentialGradientCurve_def _ _ _ |>.mp hv
  have hpos : ∀ ⦃a b : ℝ⦄, 0 < a → a ≤ b → ‖u b - v b‖ ≤ ‖u a - v a‖ := by
    intro a b ha hab
    set g : ℝ → ℝ := fun r ↦ ‖u r - v r‖ ^ 2 / 2
    have hg_ac : AbsolutelyContinuousOnInterval g a b :=
      absolutelyContinuousOnInterval_half_norm_sq ((hu_ac ha hab).sub (hv_ac ha hab))
    have hle_zero : deriv g ≤ᵐ[volume.restrict (Icc a b)] fun _ ↦ (0 : ℝ) := by
      rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hu_ae, hv_ae] with r hur hvr hrI
      obtain ⟨du, hdu, hmem_u⟩ := hur (ha.trans_le hrI.1)
      obtain ⟨dv, hdv, hmem_v⟩ := hvr (ha.trans_le hrI.1)
      have hdg : HasDerivAt g ⟪u r - v r, du - dv⟫_ℝ r := by
        simpa [g, mul_div_cancel_left₀ _ (two_ne_zero' ℝ)] using ((hdu.sub hdv).norm_sq.div_const 2)
      have hmono := TauCeti.lam_mul_norm_sub_sq_le_inner_of_mem_strongSubdifferential hmem_u hmem_v
      rw [zero_mul, show -du - -dv = -(du - dv) by abel, inner_neg_left] at hmono
      rw [hdg.deriv, real_inner_comm]; linarith
    have hint : ∫ r in a..b, deriv g r ≤ ∫ _ in a..b, (0 : ℝ) :=
      intervalIntegral.integral_mono_ae_restrict hab hg_ac.intervalIntegrable_deriv
        intervalIntegrable_const hle_zero
    rw [hg_ac.integral_deriv_eq_sub, intervalIntegral.integral_zero] at hint
    nlinarith [show ‖u b - v b‖ ^ 2 ≤ ‖u a - v a‖ ^ 2 by dsimp [g] at hint; linarith,
      norm_nonneg (u b - v b), norm_nonneg (u a - v a)]
  intro s hs t _ hst
  rcases eq_or_lt_of_le (mem_Ici.mp hs) with rfl | hs_pos
  · rcases eq_or_lt_of_le hst with rfl | ht_pos
    · exact le_rfl
    · refine ge_of_tendsto (((hu_c 0 (mem_Ici.mpr le_rfl)).sub
        (hv_c 0 (mem_Ici.mpr le_rfl))).norm.mono Ioi_subset_Ici_self).tendsto ?_
      filter_upwards [Ioo_mem_nhdsGT ht_pos] with a ⟨ha0, hat⟩ using hpos ha0 hat.le
  · exact hpos hs_pos hst

/-- Uniqueness of solutions to `-u'(t) ∈ ∂φ(u(t))` on `[0, ∞)` when `u 0 = v 0`. -/
theorem eqOn_of_isSubdifferentialGradientCurve {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {φ : H → EReal} {u v : ℝ → H}
    (hu : TauCeti.IsSubdifferentialGradientCurve 0 φ u)
    (hv : TauCeti.IsSubdifferentialGradientCurve 0 φ v) (h₀ : u 0 = v 0) :
    EqOn u v (Ici 0) := fun t ht ↦ by
  have hle : ‖u t - v t‖ ≤ ‖u 0 - v 0‖ :=
    antitoneOn_norm_sub_of_isSubdifferentialGradientCurve hu hv (mem_Ici.mpr le_rfl) ht
      (mem_Ici.mp ht)
  rw [h₀, sub_self, norm_zero] at hle
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

/-- **Komura–Brézis trajectory-to-`EVI_λ` theorem.** On any real inner product space `H`, if
`φ : H → EReal` is lower semicontinuous, every `TauCeti.IsSubdifferentialGradientCurve lam φ u`
satisfies `TauCeti.IsEVISolution lam φ u`. -/
theorem isEVISolution_of_isSubdifferentialGradientCurve {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {lam : ℝ} {φ : H → EReal} {u : ℝ → H}
    (hlsc : LowerSemicontinuous φ) (hu : TauCeti.IsSubdifferentialGradientCurve lam φ u) :
    TauCeti.IsEVISolution lam φ u := by
  obtain ⟨hu_c, hu_ac, hu_fin, hu_ae⟩ := TauCeti.isSubdifferentialGradientCurve_def _ _ _ |>.mp hu
  refine ⟨hu_c, fun ht ↦ (hu_fin ht).1, fun ht ↦ (hu_fin ht).2, fun {y} hy {t} ht ↦ ?_⟩
  have hy_bot : φ y ≠ ⊥ := by
    have hne : ¬ (Ioo t (t + 1) ⊆ {r : ℝ | ¬ (0 < r → ∃ v : H, HasDerivAt u v r ∧
        -v ∈ TauCeti.strongSubdifferential lam φ (u r))}) := fun hsub ↦ by
      have h0 : volume (Ioo t (t + 1)) = 0 := measure_mono_null hsub (ae_iff.mp hu_ae)
      rw [Real.volume_Ioo] at h0; simp at h0
    obtain ⟨r, hrI, hr_ok⟩ := Set.not_subset.mp hne
    simp only [Set.mem_ofPred_eq, not_not] at hr_ok
    obtain ⟨v, -, hmem⟩ := hr_ok (ht.trans hrI.1)
    exact TauCeti.apply_ne_bot_of_mem_strongSubdifferential hmem y
  set g : ℝ → ℝ := fun r ↦ dist (u r) y ^ 2 / 2
  have hg_eq : ∀ r, g r = ‖u r - y‖ ^ 2 / 2 := fun r ↦ by simp [g, dist_eq_norm]
  set rhs_real : ℝ := (φ y).toReal - (φ (u t)).toReal - lam * g t
  suffices hsup :
      limsup (fun s ↦ ((slope g t s : ℝ) : EReal)) (𝓝[>] t) ≤ (rhs_real : EReal) by
    refine (add_le_add_left hsup _).trans_eq ?_
    rw [← EReal.coe_toReal hy hy_bot, ← EReal.coe_toReal (hu_fin ht).1 (hu_fin ht).2,
      ← EReal.coe_sub, ← EReal.coe_add]
    congr 1; dsimp only [rhs_real, g]; ring
  refine le_of_forall_gt_imp_ge_of_dense fun z hz ↦ ?_
  rcases eq_or_ne z ⊤ with rfl | hz_top
  · exact le_top
  set c : ℝ := z.toReal
  have hzc : (c : EReal) = z := EReal.coe_toReal hz_top (ne_bot_of_gt hz)
  rw [← hzc, EReal.coe_lt_coe_iff] at hz
  set η : ℝ := (c - rhs_real) / 2
  have hη : 0 < η := by dsimp [η]; linarith
  have hu_ct : ContinuousAt u t := hu_c.continuousAt (Ici_mem_nhds ht)
  have hg_ct : ContinuousAt (fun r ↦ lam * g r) t := by
    simp_rw [hg_eq]
    exact continuousAt_const.mul (((hu_ct.sub continuousAt_const).norm.pow 2).div_const 2)
  have hφ_ev : ∀ᶠ r in 𝓝 t, (((φ (u t)).toReal - η : ℝ) : EReal) < φ (u r) := by
    refine hu_ct.tendsto.eventually ((hlsc.isOpen_preimage _).mem_nhds ?_)
    change (((φ (u t)).toReal - η : ℝ) : EReal) < φ (u t)
    conv_rhs => rw [← EReal.coe_toReal (hu_fin ht).1 (hu_fin ht).2]
    rw [EReal.coe_lt_coe_iff]; linarith
  have hg_ev : ∀ᶠ r in 𝓝 t, |lam * g r - lam * g t| < η :=
    hg_ct.tendsto.eventually (Metric.ball_mem_nhds _ hη) |>.mono fun r hr ↦ by
      simpa [Real.dist_eq] using hr
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.eventually_nhds_iff.mp (hφ_ev.and hg_ev)
  set δ := min δ₁ (t / 2)
  have hδ : 0 < δ := lt_min hδ₁ (half_pos ht)
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right t hδ)] with s ⟨hts, hstδ⟩
  have h_ac_g : AbsolutelyContinuousOnInterval g t s := by
    have hg_fun : g = fun r ↦ ‖u r - y‖ ^ 2 / 2 := funext hg_eq
    rw [hg_fun]
    exact absolutelyContinuousOnInterval_half_norm_sq ((hu_ac ht hts.le).sub
      (LipschitzWith.const y).lipschitzOnWith.absolutelyContinuousOnInterval)
  have hae_le : deriv g ≤ᵐ[volume.restrict (Icc t s)] fun _ ↦ c := by
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hu_ae, (countable_singleton t).ae_notMem volume] with r hur hrt_ne ⟨hrt, hrs⟩
    have hrt' : t < r := lt_of_le_of_ne hrt (Ne.symm hrt_ne)
    have hr0 : 0 < r := ht.trans hrt'
    obtain ⟨v, hv, hmem⟩ := hur hr0
    have hdg : HasDerivAt g ⟪u r - y, v⟫_ℝ r := by
      have hd' : HasDerivAt (fun τ ↦ ‖u τ - y‖ ^ 2 / 2) ⟪u r - y, v⟫_ℝ r := by
        simpa [mul_div_cancel_left₀ _ (two_ne_zero' ℝ)] using
          ((hv.sub (hasDerivAt_const r y)).norm_sq.div_const 2)
      exact hd'.congr_of_eventuallyEq (Eventually.of_forall hg_eq)
    rw [hdg.deriv]
    have hsub := TauCeti.toReal_add_le_toReal_of_mem_strongSubdifferential hmem hy
    have hdist_r : dist r t < δ₁ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hrt')]
      linarith [hrs, hstδ, min_le_left δ₁ (t / 2)]
    obtain ⟨hφ_r, hg_r⟩ := hball hdist_r
    rw [← EReal.coe_toReal (hu_fin hr0).1 (hu_fin hr0).2, EReal.coe_lt_coe_iff] at hφ_r
    have hin : ⟪u r - y, v⟫_ℝ = ⟪-v, y - u r⟫_ℝ := by
      rw [inner_neg_left, ← inner_neg_right, neg_sub, real_inner_comm]
    have hquad : lam / 2 * ‖y - u r‖ ^ 2 = lam * g r := by
      rw [hg_eq, norm_sub_rev]; ring
    rw [hquad, ← hin] at hsub
    have hlam_bd : lam * g t - η < lam * g r := by linarith [(abs_lt.mp hg_r).1]
    dsimp [η, rhs_real] at hφ_r hlam_bd
    linarith
  have hint_le : ∫ r in t..s, deriv g r ≤ ∫ _ in t..s, c :=
    intervalIntegral.integral_mono_ae_restrict hts.le h_ac_g.intervalIntegrable_deriv
      intervalIntegrable_const hae_le
  rw [h_ac_g.integral_deriv_eq_sub, intervalIntegral.integral_const, smul_eq_mul] at hint_le
  rw [← hzc, EReal.coe_le_coe_iff, slope_def_field]
  exact (div_le_iff₀ (sub_pos.mpr hts)).mpr (by linarith)

/-- Specialization of `isEVISolution_of_isSubdifferentialGradientCurve` to `λ = 0`. -/
theorem isEVISolution_zero_of_isSubdifferentialGradientCurve {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {φ : H → EReal} {u : ℝ → H}
    (hlsc : LowerSemicontinuous φ) (hu : TauCeti.IsSubdifferentialGradientCurve 0 φ u) :
    TauCeti.IsEVISolution 0 φ u :=
  isEVISolution_of_isSubdifferentialGradientCurve hlsc hu

end SubdiffToEVI

/-! ### Minimal selection principle, right-continuity, and `EVI_0` ↔ subdifferential equivalence -/

section MinimalSelectionAndEquivalence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma exists_weak_subseq_norm_le {v : ℕ → H} {R : ℝ} (hR : ∀ n, ‖v n‖ ≤ R) :
    ∃ (w : H) (k : ℕ → ℕ), StrictMono k ∧ ‖w‖ ≤ R ∧
      ∀ y : H, Tendsto (fun n ↦ ⟪v (k n), y⟫_ℝ) atTop (𝓝 ⟪w, y⟫_ℝ) := by
  have hK := TauCeti.isSeqCompact_toWeakSpace_of_isCompact
    (TauCeti.isCompact_toWeakSpace_closedBall (𝕜 := ℝ) (E := H)
      TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace 0 R)
  obtain ⟨_, ⟨w, hw, rfl⟩, k, hk, hlim⟩ := hK (x := fun n ↦ toWeakSpace ℝ H (v n))
    fun n ↦ mem_image_of_mem _ (mem_closedBall_zero_iff.mpr (hR n))
  refine ⟨w, k, hk, mem_closedBall_zero_iff.mp hw, fun y ↦ ?_⟩
  have heval : Tendsto (fun n ↦ ⟪y, v (k n)⟫_ℝ) atTop (𝓝 ⟪y, w⟫_ℝ) :=
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim) (innerSL ℝ y)
  simpa only [real_inner_comm y] using heval

omit [CompleteSpace H] in
private lemma mem_subdifferential_of_weak_limit {φ : H → EReal} (hbot : ∀ z, φ z ≠ ⊥)
    (hlsc : LowerSemicontinuous φ) {p w : ℕ → H} {x₀ w_lim : H} {M : ℝ}
    (hp : Tendsto p atTop (𝓝 x₀)) (hM : ∀ n, ‖w n‖ ≤ M)
    (hw_mem : ∀ n, w n ∈ TauCeti.strongSubdifferential 0 φ (p n))
    (hw_weak : ∀ y : H, Tendsto (fun n ↦ ⟪w n, y⟫_ℝ) atTop (𝓝 ⟪w_lim, y⟫_ℝ))
    (hx_top : φ x₀ ≠ ⊤) :
    w_lim ∈ TauCeti.strongSubdifferential 0 φ x₀ := by
  rw [TauCeti.mem_strongSubdifferential_iff]
  refine ⟨hbot x₀, hx_top, fun y ↦ ?_⟩
  rw [zero_div, zero_mul, add_zero]
  rcases eq_or_ne (φ y) ⊤ with hyt | hyt
  · exact hyt ▸ le_top
  rw [← EReal.coe_toReal hx_top (hbot x₀), ← EReal.coe_toReal hyt (hbot y), ← EReal.coe_add,
    EReal.coe_le_coe_iff]
  have hlim_in : Tendsto (fun n ↦ ⟪w n, y - p n⟫_ℝ) atTop (𝓝 ⟪w_lim, y - x₀⟫_ℝ) := by
    have hsplit (n : ℕ) : ⟪w n, y - p n⟫_ℝ = ⟪w n, y - x₀⟫_ℝ + ⟪w n, x₀ - p n⟫_ℝ := by
      rw [← inner_add_right, sub_add_sub_cancel]
    simp_rw [hsplit]
    have hrem : Tendsto (fun n ↦ ⟪w n, x₀ - p n⟫_ℝ) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun n ↦ M * ‖x₀ - p n‖) (fun n ↦ ?_) ?_
      · rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm (w n) (x₀ - p n)).trans
          (mul_le_mul_of_nonneg_right (hM n) (norm_nonneg _))
      · have hp0 : Tendsto (fun n ↦ ‖x₀ - p n‖) atTop (𝓝 0) := by
          simpa [Function.comp_def, dist_comm, dist_eq_norm] using
            tendsto_iff_dist_tendsto_zero.mp hp
        simpa using hp0.const_mul M
    simpa using (hw_weak (y - x₀)).add hrem
  by_contra! hgt
  set δ := (φ x₀).toReal + ⟪w_lim, y - x₀⟫_ℝ - (φ y).toReal
  have hδ : 0 < δ := sub_pos.mpr hgt
  have hφ_ev : ∀ᶠ n in atTop, (((φ x₀).toReal - δ / 3 : ℝ) : EReal) < φ (p n) := by
    refine hp.eventually ((hlsc.isOpen_preimage _).mem_nhds ?_)
    change (((φ x₀).toReal - δ / 3 : ℝ) : EReal) < φ x₀
    conv_rhs => rw [← EReal.coe_toReal hx_top (hbot x₀)]
    rw [EReal.coe_lt_coe_iff]; linarith
  have hin_ev : ∀ᶠ n in atTop, ⟪w_lim, y - x₀⟫_ℝ - δ / 3 < ⟪w n, y - p n⟫_ℝ :=
    hlim_in.eventually (lt_mem_nhds (by linarith))
  obtain ⟨n, hn_φ, hn_in⟩ := (hφ_ev.and hin_ev).exists
  rw [← EReal.coe_toReal (TauCeti.ne_top_of_mem_strongSubdifferential (hw_mem n)) (hbot (p n)),
    EReal.coe_lt_coe_iff] at hn_φ
  have hsub := TauCeti.toReal_add_le_toReal_of_mem_strongSubdifferential (hw_mem n) hyt
  rw [zero_div, zero_mul, add_zero] at hsub
  simp only [δ] at hδ hn_φ hn_in
  linarith

/-- Unified strong-convergence criterion to `minimalSubgradient 0 φ x₀`: if `v : ℕ → H` is
norm-bounded, its positive norm excess above `‖minimalSubgradient 0 φ x₀‖` tends to `0`, and every
weak subsequential limit of `v` belongs to `strongSubdifferential 0 φ x₀`, then `v` converges
strongly in norm to `minimalSubgradient 0 φ x₀`. -/
private lemma tendsto_minimalSubgradient_of_norm_excess {φ : H → EReal} {x₀ : H}
    (hne : (TauCeti.strongSubdifferential 0 φ x₀).Nonempty) {v : ℕ → H} {R : ℝ}
    (hR : ∀ n, ‖v n‖ ≤ R)
    (hexcess : Tendsto (fun n ↦ max (‖v n‖ - ‖TauCeti.minimalSubgradient 0 φ x₀‖) 0) atTop (𝓝 0))
    (hcluster : ∀ (j : ℕ → ℕ), StrictMono j → ∀ ξ : H,
      (∀ y : H, Tendsto (fun n ↦ ⟪v (j n), y⟫_ℝ) atTop (𝓝 ⟪ξ, y⟫_ℝ)) →
      ξ ∈ TauCeti.strongSubdifferential 0 φ x₀) :
    Tendsto v atTop (𝓝 (TauCeti.minimalSubgradient 0 φ x₀)) := by
  set m := TauCeti.minimalSubgradient 0 φ x₀
  refine tendsto_of_subseq_tendsto fun ν hν ↦ ?_
  obtain ⟨σ, -, hνσ⟩ := strictMono_subseq_of_tendsto_atTop hν
  obtain ⟨ξ, k, hk, -, hξ_weak⟩ := exists_weak_subseq_norm_le fun n ↦ hR (ν (σ n))
  set j : ℕ → ℕ := fun n ↦ ν (σ (k n))
  have hj : StrictMono j := hνσ.comp hk
  have hξ_mem : ξ ∈ TauCeti.strongSubdifferential 0 φ x₀ := hcluster j hj ξ hξ_weak
  set e : ℕ → ℝ := fun n ↦ max (‖v (j n)‖ - ‖m‖) 0
  have he_lim : Tendsto e atTop (𝓝 0) := hexcess.comp hj.tendsto_atTop
  have hv_le (n : ℕ) : ‖v (j n)‖ ≤ ‖m‖ + e n := by
    dsimp [e]; linarith [le_max_left (‖v (j n)‖ - ‖m‖) 0]
  have hξ_norm : ‖ξ‖ ≤ ‖m‖ := by
    by_cases hξ0 : ‖ξ‖ = 0
    · rw [hξ0]; exact norm_nonneg m
    · have hξ_pos : 0 < ‖ξ‖ := lt_of_le_of_ne (norm_nonneg ξ) (Ne.symm hξ0)
      have hin_lim : Tendsto (fun n ↦ ⟪v (j n), ξ⟫_ℝ) atTop (𝓝 (‖ξ‖ ^ 2)) := by
        simpa [real_inner_self_eq_norm_sq] using hξ_weak ξ
      have hup_lim : Tendsto (fun n ↦ (‖m‖ + e n) * ‖ξ‖) atTop (𝓝 (‖m‖ * ‖ξ‖)) := by
        simpa using ((tendsto_const_nhds (x := ‖m‖)).add he_lim).mul_const ‖ξ‖
      have hsq : ‖ξ‖ ^ 2 ≤ ‖m‖ * ‖ξ‖ :=
        le_of_tendsto_of_tendsto hin_lim hup_lim (Eventually.of_forall fun n ↦
          (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hv_le n) (norm_nonneg ξ)))
      exact le_of_mul_le_mul_right (by rwa [sq] at hsq) hξ_pos
  obtain ⟨u_min, -, hu_uniq⟩ := TauCeti.existsUnique_minimal_norm_strongSubdifferential hne
  have hm_eq : m = u_min :=
    hu_uniq m ⟨TauCeti.minimalSubgradient_mem hne, fun w hw ↦ TauCeti.norm_minimalSubgradient_le hw⟩
  have hξ_eq : ξ = m :=
    (hu_uniq ξ ⟨hξ_mem, fun w hw ↦ hξ_norm.trans (TauCeti.norm_minimalSubgradient_le hw)⟩).trans
      hm_eq.symm
  refine ⟨fun n ↦ σ (k n), tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  have hsq_zero : Tendsto (fun n ↦ (‖m‖ + e n) ^ 2 - 2 * ⟪v (j n), m⟫_ℝ + ‖m‖ ^ 2)
      atTop (𝓝 0) := by
    have hm_in := hξ_weak m
    rw [hξ_eq, real_inner_self_eq_norm_sq] at hm_in
    have h1 := ((((tendsto_const_nhds (x := ‖m‖)).add he_lim).pow 2).sub
      (hm_in.const_mul 2)).add (tendsto_const_nhds (x := ‖m‖ ^ 2))
    have hzero : (‖m‖ + 0) ^ 2 - 2 * ‖m‖ ^ 2 + ‖m‖ ^ 2 = 0 := by ring
    rw [hzero] at h1
    exact h1
  have hnorm_sq : Tendsto (fun n ↦ ‖v (j n) - m‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ sq_nonneg _) (fun n ↦ by
      rw [norm_sub_sq_real]
      have hvn := hv_le n
      have hme : 0 ≤ ‖m‖ + e n := (norm_nonneg _).trans hvn
      nlinarith [norm_nonneg (v (j n))]) hsq_zero
  simpa using (Real.continuous_sqrt.tendsto 0).comp hnorm_sq |>.congr fun n ↦
    Real.sqrt_sq (norm_nonneg _)

/-- Instant subdifferential regularization: along an `EVI_0` trajectory `u` of a proper lower
semicontinuous convex functional `φ`, `(TauCeti.subdifferential (innerₗ H) φ (u t)).Nonempty` holds
for every `t > 0`. -/
theorem subdifferential_nonempty_of_isEVISolution_pos {φ : H → EReal} {u : ℝ → H}
    (hφ : TauCeti.IsProper φ) (hlsc : LowerSemicontinuous φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hu : TauCeti.IsEVISolution 0 φ u) {t : ℝ} (ht : 0 < t) :
    (TauCeti.subdifferential (innerₗ H) φ (u t)).Nonempty := by
  have hgc := TauCeti.geodesicallyConvex_zero_of_convex_epigraph hφ.ne_bot hconv
  rw [← TauCeti.strongSubdifferential_zero]
  exact (TauCeti.descendingSlope_ne_top_iff_strongSubdifferential_nonempty hφ hlsc hgc
    (hu.apply_ne_top ht)).mp (hu.descendingSlope_ne_top hlsc ht)

/-- When `(∂φ(u 0)).Nonempty`, `(∂φ(u t)).Nonempty` holds for all `t ≥ 0` along an `EVI_0`
trajectory. -/
theorem subdifferential_nonempty_of_isEVISolution_nonneg_of_zero {φ : H → EReal} {u : ℝ → H}
    (hφ : TauCeti.IsProper φ) (hlsc : LowerSemicontinuous φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hu : TauCeti.IsEVISolution 0 φ u)
    (hne₀ : (TauCeti.subdifferential (innerₗ H) φ (u 0)).Nonempty) {t : ℝ} (ht : 0 ≤ t) :
    (TauCeti.subdifferential (innerₗ H) φ (u t)).Nonempty := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · exact hne₀
  · exact subdifferential_nonempty_of_isEVISolution_pos hφ hlsc hconv hu ht_pos

/-- **Lipschitz speed bound on `[t, ∞)`.** Whenever `t ≥ 0` and `(∂φ(u t)).Nonempty`, an `EVI_0`
trajectory `u` satisfies `‖u s₂ - u s₁‖ ≤ ‖minimalSubgradient 0 φ (u t)‖ * (s₂ - s₁)` for all
`t ≤ s₁ ≤ s₂`. -/
theorem norm_sub_le_norm_minimalSubgradient_mul_of_isEVISolution {φ : H → EReal} {u : ℝ → H}
    (hφ : TauCeti.IsProper φ) (hlsc : LowerSemicontinuous φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hu : TauCeti.IsEVISolution 0 φ u) {t : ℝ} (ht : 0 ≤ t)
    (hne : (TauCeti.subdifferential (innerₗ H) φ (u t)).Nonempty)
    {s₁ s₂ : ℝ} (hs₁ : t ≤ s₁) (hs₁₂ : s₁ ≤ s₂) :
    ‖u s₂ - u s₁‖ ≤ ‖TauCeti.minimalSubgradient 0 φ (u t)‖ * (s₂ - s₁) := by
  rcases eq_or_lt_of_le hs₁₂ with rfl | hlt
  · simp
  have hgc := TauCeti.geodesicallyConvex_zero_of_convex_epigraph hφ.ne_bot hconv
  have hne' : (TauCeti.strongSubdifferential 0 φ (u t)).Nonempty := by
    rwa [TauCeti.strongSubdifferential_zero]
  have hsl_eq := TauCeti.descendingSlope_eq_ofReal_norm_minimalSubgradient hφ hlsc hgc hne'
  have hsl_top : TauCeti.descendingSlope φ (u t) ≠ ⊤ := hsl_eq ▸ ENNReal.ofReal_ne_top
  set h := s₂ - s₁
  have hstep_t := hgc.dist_add_le_of_isEVISolution hlsc hu ht (sub_pos.mpr hlt)
    (TauCeti.ne_top_of_mem_strongSubdifferential (TauCeti.minimalSubgradient_mem hne'))
    hsl_top (by norm_num)
  rw [hsl_eq, ENNReal.toReal_ofReal (norm_nonneg _), zero_mul, zero_div, add_zero, div_one]
    at hstep_t
  have hcontr := (hu.comp_add_const ht).dist_le
    (hu.comp_add_const (by dsimp [h]; linarith : 0 ≤ t + h)) hlsc (sub_nonneg.mpr hs₁)
  simp only [zero_mul, neg_zero, Real.exp_zero, one_mul, zero_add] at hcontr
  rw [show s₁ - t + t = s₁ by ring, show s₁ - t + (t + h) = s₂ by dsimp [h]; ring] at hcontr
  rw [← dist_eq_norm, dist_comm]
  exact hcontr.trans hstep_t

/-- `LipschitzOnWith` formulation on `Ici t`. -/
theorem lipschitzOnWith_Ici_of_isEVISolution {φ : H → EReal} {u : ℝ → H}
    (hφ : TauCeti.IsProper φ) (hlsc : LowerSemicontinuous φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hu : TauCeti.IsEVISolution 0 φ u) {t : ℝ} (ht : 0 ≤ t)
    (hne : (TauCeti.subdifferential (innerₗ H) φ (u t)).Nonempty) :
    LipschitzOnWith (Real.toNNReal ‖TauCeti.minimalSubgradient 0 φ (u t)‖) u (Ici t) := by
  refine LipschitzOnWith.of_dist_le_mul fun s₁ hs₁ s₂ hs₂ ↦ ?_
  rw [Real.coe_toNNReal _ (norm_nonneg _)]
  rcases le_total s₁ s₂ with hle | hle
  · rw [dist_comm (u s₁) (u s₂), dist_eq_norm, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle),
      neg_sub]
    exact norm_sub_le_norm_minimalSubgradient_mul_of_isEVISolution hφ hlsc hconv hu ht hne
      (mem_Ici.mp hs₁) hle
  · rw [dist_eq_norm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle)]
    exact norm_sub_le_norm_minimalSubgradient_mul_of_isEVISolution hφ hlsc hconv hu ht hne
      (mem_Ici.mp hs₂) hle

/-- Global `LipschitzOnWith` regularity on `[0, ∞)` whenever `(∂φ(u 0)).Nonempty`. -/
theorem lipschitzOnWith_Ici_zero_of_isEVISolution {φ : H → EReal} {u : ℝ → H}
    (hφ : TauCeti.IsProper φ) (hlsc : LowerSemicontinuous φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hu : TauCeti.IsEVISolution 0 φ u)
    (hne₀ : (TauCeti.subdifferential (innerₗ H) φ (u 0)).Nonempty) :
    LipschitzOnWith (Real.toNNReal ‖TauCeti.minimalSubgradient 0 φ (u 0)‖) u (Ici 0) :=
  lipschitzOnWith_Ici_of_isEVISolution hφ hlsc hconv hu le_rfl hne₀

/-- `InGamma0` wrapper for `lipschitzOnWith_Ici_of_isEVISolution`. -/
theorem lipschitzOnWith_Ici_of_inGamma0 {φ : H → EReal} {u : ℝ → H}
    (hφ : VariationalAnalysis.InGamma0 φ) (hu : TauCeti.IsEVISolution 0 φ u)
    {t : ℝ} (ht : 0 ≤ t) (hne : (TauCeti.subdifferential (innerₗ H) φ (u t)).Nonempty) :
    LipschitzOnWith (Real.toNNReal ‖TauCeti.minimalSubgradient 0 φ (u t)‖) u (Ici t) :=
  lipschitzOnWith_Ici_of_isEVISolution (isProper_of_inGamma0 hφ) hφ.lowerSemicontinuous
    hφ.convex_epigraph hu ht hne

/-- Antitonicity of `s ↦ ‖TauCeti.minimalSubgradient 0 φ (u s)‖` on `[t, ∞)` whenever `t ≥ 0` and
`(∂φ(u t)).Nonempty`. -/
theorem antitoneOn_norm_minimalSubgradient_Ici_of_isEVISolution {φ : H → EReal} {u : ℝ → H}
    (hφ : TauCeti.IsProper φ) (hlsc : LowerSemicontinuous φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hu : TauCeti.IsEVISolution 0 φ u) {t : ℝ} (ht : 0 ≤ t)
    (hne : (TauCeti.subdifferential (innerₗ H) φ (u t)).Nonempty) :
    AntitoneOn (fun s ↦ ‖TauCeti.minimalSubgradient 0 φ (u s)‖) (Ici t) := by
  have hgc := TauCeti.geodesicallyConvex_zero_of_convex_epigraph hφ.ne_bot hconv
  intro s₁ hs₁ s₂ _ hs₁₂
  rcases eq_or_lt_of_le hs₁₂ with rfl | hlt
  · exact le_rfl
  have hs₁_nn : 0 ≤ s₁ := ht.trans (mem_Ici.mp hs₁)
  have hs₂_pos : 0 < s₂ := hs₁_nn.trans_lt hlt
  have hne₁ : (TauCeti.subdifferential (innerₗ H) φ (u s₁)).Nonempty := by
    rcases eq_or_lt_of_le (mem_Ici.mp hs₁) with rfl | hs₁_t
    · exact hne
    · exact subdifferential_nonempty_of_isEVISolution_pos hφ hlsc hconv hu (ht.trans_lt hs₁_t)
  have hne₂' : (TauCeti.strongSubdifferential 0 φ (u s₂)).Nonempty := by
    rw [TauCeti.strongSubdifferential_zero]
    exact subdifferential_nonempty_of_isEVISolution_pos hφ hlsc hconv hu hs₂_pos
  have hsl₂ := TauCeti.descendingSlope_eq_ofReal_norm_minimalSubgradient hφ hlsc hgc hne₂'
  rw [hu.descendingSlope_eq_limsup_edist_div hlsc hs₂_pos] at hsl₂
  have hle_K : limsup (fun h : ℝ ↦ edist (u (s₂ + h)) (u s₂) / ENNReal.ofReal h) (𝓝[>] 0) ≤
      ENNReal.ofReal ‖TauCeti.minimalSubgradient 0 φ (u s₁)‖ := by
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    rw [edist_dist, dist_eq_norm, ← ENNReal.ofReal_div_of_pos hh]
    refine ENNReal.ofReal_le_ofReal ((div_le_iff₀ hh).mpr ?_)
    have hbd := norm_sub_le_norm_minimalSubgradient_mul_of_isEVISolution hφ hlsc hconv hu hs₁_nn
      hne₁ hs₁₂ (by linarith : s₂ ≤ s₂ + h)
    simpa using hbd
  rw [hsl₂] at hle_K
  exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).mp hle_K

/-- Unconditional antitonicity of `s ↦ ‖TauCeti.minimalSubgradient 0 φ (u s)‖` on `(0, ∞)` along
any `EVI_0` trajectory. -/
theorem antitoneOn_norm_minimalSubgradient_Ioi_of_isEVISolution {φ : H → EReal} {u : ℝ → H}
    (hφ : TauCeti.IsProper φ) (hlsc : LowerSemicontinuous φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hu : TauCeti.IsEVISolution 0 φ u) :
    AntitoneOn (fun s ↦ ‖TauCeti.minimalSubgradient 0 φ (u s)‖) (Ioi 0) :=
  fun _ hs₁ _ _ hs₁₂ ↦ antitoneOn_norm_minimalSubgradient_Ici_of_isEVISolution hφ hlsc hconv hu
    (mem_Ioi.mp hs₁).le (subdifferential_nonempty_of_isEVISolution_pos hφ hlsc hconv hu hs₁)
    (mem_Ici.mpr le_rfl) (mem_Ici.mpr hs₁₂) hs₁₂

/-- **Minimal selection principle (Brézis 1973).** Along an `EVI_0` trajectory `u` of a proper
lower semicontinuous convex functional `φ`, at every `t ≥ 0` with `(∂φ(u t)).Nonempty`, `u` is
right-differentiable with right derivative `-TauCeti.minimalSubgradient 0 φ (u t)`. -/
theorem hasDerivWithinAt_Ici_neg_minimalSubgradient_of_isEVISolution {φ : H → EReal} {u : ℝ → H}
    (hφ : TauCeti.IsProper φ) (hlsc : LowerSemicontinuous φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hu : TauCeti.IsEVISolution 0 φ u) {t : ℝ} (ht : 0 ≤ t)
    (hne : (TauCeti.subdifferential (innerₗ H) φ (u t)).Nonempty) :
    HasDerivWithinAt u (-TauCeti.minimalSubgradient 0 φ (u t)) (Ici t) t := by
  set m := TauCeti.minimalSubgradient 0 φ (u t)
  have hne' : (TauCeti.strongSubdifferential 0 φ (u t)).Nonempty := by
    rwa [TauCeti.strongSubdifferential_zero]
  have hut_top : φ (u t) ≠ ⊤ :=
    TauCeti.ne_top_of_mem_strongSubdifferential (TauCeti.minimalSubgradient_mem hne')
  have hdiff_set : Ici t \ ({t} : Set ℝ) = Ioi t := by
    ext x; simp [lt_iff_le_and_ne]
  rw [hasDerivWithinAt_iff_tendsto_slope, hdiff_set, Filter.tendsto_iff_seq_tendsto]
  intro s hs
  obtain ⟨hs_lim, hs_ev⟩ := tendsto_nhdsWithin_iff.mp hs
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hs_ev
  suffices Tendsto (fun n ↦ -slope u t (s (n + N₀))) atTop (𝓝 m) from
    (tendsto_add_atTop_iff_nat N₀).mp (by simpa using this.neg)
  set σ : ℕ → ℝ := fun n ↦ s (n + N₀)
  have hσ_gt (n : ℕ) : t < σ n := mem_Ioi.mp (hN₀ (n + N₀) (Nat.le_add_left N₀ n))
  have hσ_lim : Tendsto σ atTop (𝓝 t) := hs_lim.comp (tendsto_add_atTop_nat N₀)
  set v : ℕ → H := fun n ↦ -slope u t (σ n)
  have hv_norm (n : ℕ) : ‖v n‖ ≤ ‖m‖ := by
    have hh : 0 < σ n - t := sub_pos.mpr (hσ_gt n)
    rw [show v n = -((σ n - t)⁻¹ • (u (σ n) - u t)) by simp [v, slope_def_module],
      norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.le)]
    exact (inv_mul_le_iff₀ hh).mpr (by
      simpa [m, mul_comm] using norm_sub_le_norm_minimalSubgradient_mul_of_isEVISolution hφ hlsc
        hconv hu ht hne le_rfl (hσ_gt n).le)
  have hexcess : Tendsto (fun n ↦ max (‖v n‖ - ‖m‖) 0) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (0 : ℝ))).congr fun n ↦
      (max_eq_right (sub_nonpos.mpr (hv_norm n))).symm
  refine tendsto_minimalSubgradient_of_norm_excess hne' hv_norm hexcess fun j hj ξ hξ_weak ↦ ?_
  have hu_lim : Tendsto (fun n ↦ u (σ (j n))) atTop (𝓝 (u t)) :=
    ((hu.continuousOn.mono (Ici_subset_Ici.mpr ht)) t (mem_Ici.mpr le_rfl)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hσ_lim.comp hj.tendsto_atTop) (Eventually.of_forall fun n ↦ mem_Ici.mpr (hσ_gt (j n)).le))
  rw [TauCeti.mem_strongSubdifferential_iff]
  refine ⟨hφ.ne_bot (u t), hut_top, fun y ↦ ?_⟩
  rw [zero_div, zero_mul, add_zero]
  rcases eq_or_ne (φ y) ⊤ with hyt | hyt
  · exact hyt ▸ le_top
  rw [← EReal.coe_toReal hut_top (hφ.ne_bot (u t)), ← EReal.coe_toReal hyt (hφ.ne_bot y),
    ← EReal.coe_add, EReal.coe_le_coe_iff]
  by_contra! hgt
  set δ := (φ (u t)).toReal + ⟪ξ, y - u t⟫_ℝ - (φ y).toReal
  have hδ : 0 < δ := sub_pos.mpr hgt
  have hφ_ev : ∀ᶠ n in atTop, (((φ (u t)).toReal - δ / 3 : ℝ) : EReal) < φ (u (σ (j n))) := by
    refine hu_lim.eventually ((hlsc.isOpen_preimage _).mem_nhds ?_)
    change (((φ (u t)).toReal - δ / 3 : ℝ) : EReal) < φ (u t)
    conv_rhs => rw [← EReal.coe_toReal hut_top (hφ.ne_bot (u t))]
    rw [EReal.coe_lt_coe_iff]; linarith
  have hin_ev : ∀ᶠ n in atTop, ⟪ξ, y - u t⟫_ℝ - δ / 3 < ⟪v (j n), y - u t⟫_ℝ :=
    (hξ_weak (y - u t)).eventually (lt_mem_nhds (by linarith))
  obtain ⟨n, hn_φ, hn_in⟩ := (hφ_ev.and hin_ev).exists
  have hσ_pos : 0 < σ (j n) := ht.trans_lt (hσ_gt (j n))
  rw [← EReal.coe_toReal (hu.apply_ne_top hσ_pos) (hu.apply_ne_bot hσ_pos),
    EReal.coe_lt_coe_iff] at hn_φ
  have hevi := hu.apply_le_of_nonneg hlsc ht (hσ_gt (j n)) (y := y)
  simp only [zero_mul, Real.exp_zero, one_mul, intervalIntegral.integral_const, smul_eq_mul,
    mul_one, sub_zero] at hevi
  rw [← EReal.coe_toReal (hu.apply_ne_top hσ_pos) (hu.apply_ne_bot hσ_pos),
    ← EReal.coe_toReal hyt (hφ.ne_bot y), ← EReal.coe_add, EReal.coe_le_coe_iff,
    dist_eq_norm, dist_eq_norm] at hevi
  have hh : 0 < σ (j n) - t := sub_pos.mpr (hσ_gt (j n))
  have hsq : ‖u t - y‖ ^ 2 - ‖u (σ (j n)) - y‖ ^ 2 ≤ 2 * ⟪u (σ (j n)) - u t, y - u t⟫_ℝ := by
    rw [show u (σ (j n)) - y = (u t - y) + (u (σ (j n)) - u t) by abel, norm_add_sq_real]
    have hin : ⟪u t - y, u (σ (j n)) - u t⟫_ℝ = -⟪u (σ (j n)) - u t, y - u t⟫_ℝ := by
      rw [← inner_neg_right, neg_sub, real_inner_comm]
    nlinarith [sq_nonneg ‖u (σ (j n)) - u t‖]
  have hdiv : (‖u t - y‖ ^ 2 - ‖u (σ (j n)) - y‖ ^ 2) / (2 * (σ (j n) - t)) ≤
      -⟪v (j n), y - u t⟫_ℝ := by
    calc (‖u t - y‖ ^ 2 - ‖u (σ (j n)) - y‖ ^ 2) / (2 * (σ (j n) - t))
        ≤ (2 * ⟪u (σ (j n)) - u t, y - u t⟫_ℝ) / (2 * (σ (j n) - t)) :=
          div_le_div_of_nonneg_right hsq (by positivity)
      _ = (σ (j n) - t)⁻¹ * ⟪u (σ (j n)) - u t, y - u t⟫_ℝ := by field_simp
      _ = -⟪v (j n), y - u t⟫_ℝ := by
          simp [v, slope_def_module, inner_neg_left, real_inner_smul_left]
  simp only [δ] at hδ hn_φ hn_in
  linarith

/-- `derivWithin` formulation of the minimal selection principle. -/
theorem derivWithin_Ici_eq_neg_minimalSubgradient_of_isEVISolution {φ : H → EReal} {u : ℝ → H}
    (hφ : TauCeti.IsProper φ) (hlsc : LowerSemicontinuous φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hu : TauCeti.IsEVISolution 0 φ u) {t : ℝ} (ht : 0 ≤ t)
    (hne : (TauCeti.subdifferential (innerₗ H) φ (u t)).Nonempty) :
    derivWithin u (Ici t) t = -TauCeti.minimalSubgradient 0 φ (u t) :=
  (hasDerivWithinAt_Ici_neg_minimalSubgradient_of_isEVISolution hφ hlsc hconv hu ht hne).derivWithin
    (uniqueDiffWithinAt_Ici t)

/-- `InGamma0` wrapper for `hasDerivWithinAt_Ici_neg_minimalSubgradient_of_isEVISolution`. -/
theorem hasDerivWithinAt_Ici_of_inGamma0 {φ : H → EReal} {u : ℝ → H}
    (hφ : VariationalAnalysis.InGamma0 φ) (hu : TauCeti.IsEVISolution 0 φ u)
    {t : ℝ} (ht : 0 ≤ t) (hne : (TauCeti.subdifferential (innerₗ H) φ (u t)).Nonempty) :
    HasDerivWithinAt u (-TauCeti.minimalSubgradient 0 φ (u t)) (Ici t) t :=
  hasDerivWithinAt_Ici_neg_minimalSubgradient_of_isEVISolution (isProper_of_inGamma0 hφ)
    hφ.lowerSemicontinuous hφ.convex_epigraph hu ht hne

/-- **Right-continuity of `minimalSubgradient 0 φ (u s)` on `[t, ∞)`.** -/
theorem continuousWithinAt_minimalSubgradient_Ici_of_isEVISolution {φ : H → EReal} {u : ℝ → H}
    (hφ : TauCeti.IsProper φ) (hlsc : LowerSemicontinuous φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hu : TauCeti.IsEVISolution 0 φ u) {t : ℝ} (ht : 0 ≤ t)
    (hne : (TauCeti.subdifferential (innerₗ H) φ (u t)).Nonempty) :
    ContinuousWithinAt (fun s ↦ TauCeti.minimalSubgradient 0 φ (u s)) (Ici t) t := by
  set m : ℝ → H := fun s ↦ TauCeti.minimalSubgradient 0 φ (u s)
  have hne_s : ∀ s ≥ t, (TauCeti.strongSubdifferential 0 φ (u s)).Nonempty := fun s hs ↦ by
    rw [TauCeti.strongSubdifferential_zero]
    rcases eq_or_lt_of_le hs with rfl | hlt
    · exact hne
    · exact subdifferential_nonempty_of_isEVISolution_pos hφ hlsc hconv hu (ht.trans_lt hlt)
  have hant := antitoneOn_norm_minimalSubgradient_Ici_of_isEVISolution hφ hlsc hconv hu ht hne
  rw [ContinuousWithinAt, Filter.tendsto_iff_seq_tendsto]
  intro s hs
  obtain ⟨hs_lim, hs_ev⟩ := tendsto_nhdsWithin_iff.mp hs
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hs_ev
  suffices Tendsto (fun n ↦ m (s (n + N₀))) atTop (𝓝 (m t)) from
    (tendsto_add_atTop_iff_nat N₀).mp this
  set σ : ℕ → ℝ := fun n ↦ s (n + N₀)
  have hσ_ge (n : ℕ) : t ≤ σ n := mem_Ici.mp (hN₀ (n + N₀) (Nat.le_add_left N₀ n))
  have hσ_lim : Tendsto σ atTop (𝓝 t) := hs_lim.comp (tendsto_add_atTop_nat N₀)
  have hm_norm (n : ℕ) : ‖m (σ n)‖ ≤ ‖m t‖ :=
    hant (mem_Ici.mpr le_rfl) (mem_Ici.mpr (hσ_ge n)) (hσ_ge n)
  have hexcess : Tendsto (fun n ↦ max (‖m (σ n)‖ - ‖m t‖) 0) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (0 : ℝ))).congr fun n ↦
      (max_eq_right (sub_nonpos.mpr (hm_norm n))).symm
  refine tendsto_minimalSubgradient_of_norm_excess (hne_s t le_rfl) hm_norm hexcess
    fun j hj ξ hξ_weak ↦ ?_
  have hu_lim : Tendsto (fun n ↦ u (σ (j n))) atTop (𝓝 (u t)) :=
    ((hu.continuousOn.mono (Ici_subset_Ici.mpr ht)) t (mem_Ici.mpr le_rfl)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hσ_lim.comp hj.tendsto_atTop) (Eventually.of_forall fun n ↦ mem_Ici.mpr (hσ_ge (j n))))
  exact mem_subdifferential_of_weak_limit hφ.ne_bot hlsc hu_lim (fun n ↦ hm_norm (j n))
    (fun n ↦ TauCeti.minimalSubgradient_mem (hne_s _ (hσ_ge (j n)))) hξ_weak
    (TauCeti.ne_top_of_mem_strongSubdifferential (TauCeti.minimalSubgradient_mem (hne_s t le_rfl)))

/-- Right-continuity of the right derivative `s ↦ -TauCeti.minimalSubgradient 0 φ (u s)` on
`[t, ∞)`. -/
theorem continuousWithinAt_neg_minimalSubgradient_Ici_of_isEVISolution {φ : H → EReal} {u : ℝ → H}
    (hφ : TauCeti.IsProper φ) (hlsc : LowerSemicontinuous φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hu : TauCeti.IsEVISolution 0 φ u) {t : ℝ} (ht : 0 ≤ t)
    (hne : (TauCeti.subdifferential (innerₗ H) φ (u t)).Nonempty) :
    ContinuousWithinAt (fun s ↦ -TauCeti.minimalSubgradient 0 φ (u s)) (Ici t) t :=
  (continuousWithinAt_minimalSubgradient_Ici_of_isEVISolution hφ hlsc hconv hu ht hne).neg

/-- `InGamma0` wrapper for `continuousWithinAt_neg_minimalSubgradient_Ici_of_isEVISolution`. -/
theorem continuousWithinAt_neg_minimalSubgradient_Ici_of_inGamma0 {φ : H → EReal} {u : ℝ → H}
    (hφ : VariationalAnalysis.InGamma0 φ) (hu : TauCeti.IsEVISolution 0 φ u)
    {t : ℝ} (ht : 0 ≤ t) (hne : (TauCeti.subdifferential (innerₗ H) φ (u t)).Nonempty) :
    ContinuousWithinAt (fun s ↦ -TauCeti.minimalSubgradient 0 φ (u s)) (Ici t) t :=
  continuousWithinAt_neg_minimalSubgradient_Ici_of_isEVISolution (isProper_of_inGamma0 hφ)
    hφ.lowerSemicontinuous hφ.convex_epigraph hu ht hne

/-- Two-sided norm continuity of `s ↦ TauCeti.minimalSubgradient 0 φ (u s)` at every continuity
point `t > 0` of `s ↦ ‖TauCeti.minimalSubgradient 0 φ (u s)‖`. -/
theorem continuousAt_minimalSubgradient_of_continuousAt_norm {φ : H → EReal} {u : ℝ → H}
    (hφ : TauCeti.IsProper φ) (hlsc : LowerSemicontinuous φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hu : TauCeti.IsEVISolution 0 φ u) {t : ℝ} (ht : 0 < t)
    (hcont : ContinuousAt (fun s ↦ ‖TauCeti.minimalSubgradient 0 φ (u s)‖) t) :
    ContinuousAt (fun s ↦ TauCeti.minimalSubgradient 0 φ (u s)) t := by
  set m : ℝ → H := fun s ↦ TauCeti.minimalSubgradient 0 φ (u s)
  have hne_pos : ∀ s > 0, (TauCeti.strongSubdifferential 0 φ (u s)).Nonempty := fun s hs ↦ by
    rw [TauCeti.strongSubdifferential_zero]
    exact subdifferential_nonempty_of_isEVISolution_pos hφ hlsc hconv hu hs
  have hant := antitoneOn_norm_minimalSubgradient_Ioi_of_isEVISolution hφ hlsc hconv hu
  rw [ContinuousAt, Filter.tendsto_iff_seq_tendsto]
  intro s hs
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hs.eventually (Ioi_mem_nhds (half_lt_self ht)))
  suffices Tendsto (fun n ↦ m (s (n + N₀))) atTop (𝓝 (m t)) from
    (tendsto_add_atTop_iff_nat N₀).mp this
  set σ : ℕ → ℝ := fun n ↦ s (n + N₀)
  have hσ_gt (n : ℕ) : t / 2 < σ n := hN₀ (n + N₀) (Nat.le_add_left N₀ n)
  have hσ_pos (n : ℕ) : 0 < σ n := (half_pos ht).trans (hσ_gt n)
  have hσ_lim : Tendsto σ atTop (𝓝 t) := hs.comp (tendsto_add_atTop_nat N₀)
  have hm_bd (n : ℕ) : ‖m (σ n)‖ ≤ ‖m (t / 2)‖ := hant (half_pos ht) (hσ_pos n) (hσ_gt n).le
  have hexcess : Tendsto (fun n ↦ max (‖m (σ n)‖ - ‖m t‖) 0) atTop (𝓝 0) := by
    have hct_m : ContinuousAt (fun s ↦ ‖m s‖) t := hcont
    have h1 := ((hct_m.tendsto.comp hσ_lim).sub (tendsto_const_nhds (x := ‖m t‖))).max
      (tendsto_const_nhds (x := (0 : ℝ)))
    simpa using h1
  refine tendsto_minimalSubgradient_of_norm_excess (hne_pos t ht) hm_bd hexcess
    fun j hj ξ hξ_weak ↦ ?_
  have hu_lim : Tendsto (fun n ↦ u (σ (j n))) atTop (𝓝 (u t)) :=
    (hu.continuousOn.continuousAt (Ici_mem_nhds ht)).tendsto.comp (hσ_lim.comp hj.tendsto_atTop)
  exact mem_subdifferential_of_weak_limit hφ.ne_bot hlsc hu_lim (fun n ↦ hm_bd (j n))
    (fun n ↦ TauCeti.minimalSubgradient_mem (hne_pos _ (hσ_pos (j n)))) hξ_weak
    (TauCeti.ne_top_of_mem_strongSubdifferential (TauCeti.minimalSubgradient_mem (hne_pos t ht)))

/-- Two-sided differentiability `HasDerivAt u (-TauCeti.minimalSubgradient 0 φ (u t)) t` at every
continuity point `t > 0` of `s ↦ ‖TauCeti.minimalSubgradient 0 φ (u s)‖`. -/
theorem hasDerivAt_neg_minimalSubgradient_of_continuousAt_norm {φ : H → EReal} {u : ℝ → H}
    (hφ : TauCeti.IsProper φ) (hlsc : LowerSemicontinuous φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hu : TauCeti.IsEVISolution 0 φ u) {t : ℝ} (ht : 0 < t)
    (hcont : ContinuousAt (fun s ↦ ‖TauCeti.minimalSubgradient 0 φ (u s)‖) t) :
    HasDerivAt u (-TauCeti.minimalSubgradient 0 φ (u t)) t := by
  set m : ℝ → H := fun s ↦ TauCeti.minimalSubgradient 0 φ (u s)
  have hm_cont := continuousAt_minimalSubgradient_of_continuousAt_norm hφ hlsc hconv hu ht hcont
  set f : ℝ → H := fun s ↦ u s + (s - t) • m t
  have hf_cont : ∀ ⦃a b : ℝ⦄, 0 ≤ a → ContinuousOn f (Icc a b) := fun a b ha ↦
    (hu.continuousOn.mono fun x (hx : x ∈ Icc a b) ↦ mem_Ici.mpr (ha.trans hx.1)).add
      (((continuous_id.sub continuous_const).smul continuous_const).continuousOn)
  have hf_rderiv : ∀ s > 0, HasDerivWithinAt f (-m s + m t) (Ici s) s := fun s hs ↦ by
    have hd1 := hasDerivWithinAt_Ici_neg_minimalSubgradient_of_isEVISolution hφ hlsc hconv hu hs.le
      (subdifferential_nonempty_of_isEVISolution_pos hφ hlsc hconv hu hs)
    have hd2 : HasDerivWithinAt (fun r : ℝ ↦ (r - t) • m t) (m t) (Ici s) s := by
      simpa [one_smul] using ((hasDerivAt_id s).sub_const t).hasDerivWithinAt.smul_const (m t)
    exact hd1.add hd2
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.continuousAt_iff.mp hm_cont ε hε
  set δ := min δ₁ (t / 2)
  filter_upwards [Metric.ball_mem_nhds 0 (lt_min hδ₁ (half_pos ht))] with h hh
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
  have hth_pos : 0 < t + h := by linarith [(abs_lt.mp hh).1, min_le_right δ₁ (t / 2)]
  have h_eq : u (t + h) - u t - h • (-m t) = f (t + h) - f t := by
    dsimp only [f]; module
  rw [h_eq, Real.norm_eq_abs]
  rcases le_total 0 h with hh0 | hh0
  · have hseg := norm_image_sub_le_of_norm_deriv_right_le_segment
      (f := f) (f' := fun x ↦ -m x + m t) (a := t) (b := t + h) (C := ε) (hf_cont ht.le)
      (fun x hx ↦ hf_rderiv x (ht.trans_le hx.1))
      (fun x hx ↦ by
        have hdx : dist x t < δ₁ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
          linarith [hx.2, (abs_lt.mp hh).2, min_le_left δ₁ (t / 2)]
        rw [show -m x + m t = -(m x - m t) by abel, norm_neg, ← dist_eq_norm]
        exact (hball hdx).le)
      (t + h) ⟨by linarith, le_rfl⟩
    simpa [abs_of_nonneg hh0] using hseg
  · have hseg := norm_image_sub_le_of_norm_deriv_right_le_segment
      (f := f) (f' := fun x ↦ -m x + m t) (a := t + h) (b := t) (C := ε) (hf_cont hth_pos.le)
      (fun x hx ↦ hf_rderiv x (hth_pos.trans_le hx.1))
      (fun x hx ↦ by
        have hdx : dist x t < δ₁ := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hx.2)]
          linarith [hx.1, (abs_lt.mp hh).1, min_le_left δ₁ (t / 2)]
        rw [show -m x + m t = -(m x - m t) by abel, norm_neg, ← dist_eq_norm]
        exact (hball hdx).le)
      t ⟨by linarith, le_rfl⟩
    rw [norm_sub_rev (f (t + h)) (f t), abs_of_nonpos hh0]
    simpa using hseg

/-- The set of positive times where an `EVI_0` trajectory `u` fails to have two-sided derivative
`-minimalSubgradient 0 φ (u t)` is at most countable. -/
theorem countable_not_hasDerivAt_of_isEVISolution {φ : H → EReal} {u : ℝ → H}
    (hφ : TauCeti.IsProper φ) (hlsc : LowerSemicontinuous φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hu : TauCeti.IsEVISolution 0 φ u) :
    {t : ℝ | 0 < t ∧ ¬ HasDerivAt u (-TauCeti.minimalSubgradient 0 φ (u t)) t}.Countable := by
  set g : ℝ → ℝ := fun s ↦ ‖TauCeti.minimalSubgradient 0 φ (u s)‖
  have hant := antitoneOn_norm_minimalSubgradient_Ioi_of_isEVISolution hφ hlsc hconv hu
  set g_ext : ℕ → ℝ → ℝ := fun n s ↦ g (max s ((n : ℝ) + 1)⁻¹)
  have hg_ant (n : ℕ) : Antitone (g_ext n) := fun _ _ hs₁₂ ↦ by
    have hc : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
    exact hant (lt_of_lt_of_le hc (le_max_right _ _))
      (lt_of_lt_of_le hc (le_max_right _ _)) (max_le_max_right _ hs₁₂)
  refine (countable_iUnion fun n ↦ (hg_ant n).countable_not_continuousAt).mono ?_
  rintro t ⟨ht, hnd⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt ht
  rw [one_div] at hn
  refine mem_iUnion.mpr ⟨n, fun hcg ↦ hnd ?_⟩
  have heq : g =ᶠ[𝓝 t] g_ext n := by
    filter_upwards [Ioi_mem_nhds hn] with s (hs : ((n : ℝ) + 1)⁻¹ < s)
    change g s = g (max s ((n : ℝ) + 1)⁻¹)
    rw [max_eq_left hs.le]
  exact hasDerivAt_neg_minimalSubgradient_of_continuousAt_norm hφ hlsc hconv hu ht
    (hcg.congr heq.symm)

/-- **Brézis `EVI_0`-to-subdifferential theorem.** On a Hilbert space `H`, for proper lower
semicontinuous convex `φ : H → EReal`, every `TauCeti.IsEVISolution 0 φ u` satisfies
`TauCeti.IsSubdifferentialGradientCurve 0 φ u`. -/
theorem isSubdifferentialGradientCurve_of_isEVISolution {φ : H → EReal} {u : ℝ → H}
    (hφ : TauCeti.IsProper φ) (hlsc : LowerSemicontinuous φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hu : TauCeti.IsEVISolution 0 φ u) :
    TauCeti.IsSubdifferentialGradientCurve 0 φ u := by
  rw [TauCeti.isSubdifferentialGradientCurve_def]
  refine ⟨hu.continuousOn, ?_, fun t ht ↦ ⟨hu.apply_ne_top ht, hu.apply_ne_bot ht⟩, ?_⟩
  · intro a b ha hab
    have hne_a := subdifferential_nonempty_of_isEVISolution_pos hφ hlsc hconv hu ha
    exact ((lipschitzOnWith_Ici_of_isEVISolution hφ hlsc hconv hu ha.le hne_a).mono
      (by rw [uIcc_of_le hab]; exact Icc_subset_Ici_self)).absolutelyContinuousOnInterval
  · filter_upwards [(countable_not_hasDerivAt_of_isEVISolution hφ hlsc hconv hu).ae_notMem volume]
      with t ht_ok ht_pos
    have hd : HasDerivAt u (-TauCeti.minimalSubgradient 0 φ (u t)) t := by
      by_contra hnd; exact ht_ok ⟨ht_pos, hnd⟩
    have hne_t : (TauCeti.strongSubdifferential 0 φ (u t)).Nonempty := by
      rw [TauCeti.strongSubdifferential_zero]
      exact subdifferential_nonempty_of_isEVISolution_pos hφ hlsc hconv hu ht_pos
    refine ⟨-TauCeti.minimalSubgradient 0 φ (u t), hd, ?_⟩
    rw [neg_neg]
    exact TauCeti.minimalSubgradient_mem hne_t

/-- **Brézis–Komura equivalence.** On a Hilbert space `H`, for proper lower semicontinuous convex
`φ : H → EReal`, `IsSubdifferentialGradientCurve 0 φ u ↔ IsEVISolution 0 φ u`. -/
theorem isSubdifferentialGradientCurve_zero_iff_isEVISolution {φ : H → EReal} {u : ℝ → H}
    (hφ : TauCeti.IsProper φ) (hlsc : LowerSemicontinuous φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)}) :
    TauCeti.IsSubdifferentialGradientCurve 0 φ u ↔ TauCeti.IsEVISolution 0 φ u :=
  ⟨isEVISolution_zero_of_isSubdifferentialGradientCurve hlsc,
    isSubdifferentialGradientCurve_of_isEVISolution hφ hlsc hconv⟩

/-- `InGamma0` wrapper for `isSubdifferentialGradientCurve_zero_iff_isEVISolution`. -/
theorem isSubdifferentialGradientCurve_zero_iff_isEVISolution_of_inGamma0
    {φ : H → EReal} {u : ℝ → H} (hφ : VariationalAnalysis.InGamma0 φ) :
    TauCeti.IsSubdifferentialGradientCurve 0 φ u ↔ TauCeti.IsEVISolution 0 φ u :=
  isSubdifferentialGradientCurve_zero_iff_isEVISolution (isProper_of_inGamma0 hφ)
    hφ.lowerSemicontinuous hφ.convex_epigraph

/-- Semigroup representation: every `IsSubdifferentialGradientCurve 0 φ u` of a lower
semicontinuous `φ` satisfies `u t = TauCeti.eviFlow 0 φ t.toNNReal (u 0)` for all `t ≥ 0`. -/
theorem eq_eviFlow_of_isSubdifferentialGradientCurve {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {φ : E → EReal} {u : ℝ → E}
    (hlsc : LowerSemicontinuous φ) (hu : TauCeti.IsSubdifferentialGradientCurve 0 φ u)
    {t : ℝ} (ht : 0 ≤ t) :
    u t = TauCeti.eviFlow 0 φ t.toNNReal (u 0) := by
  have heq := (isEVISolution_zero_of_isSubdifferentialGradientCurve hlsc hu).eviFlow_eq hlsc
    t.toNNReal
  rwa [Real.coe_toNNReal t ht, eq_comm] at heq

/-- **Existence and uniqueness of subdifferential gradient trajectories on `closure(dom φ)`.** -/
theorem existsUnique_isSubdifferentialGradientCurve_of_mem_closure {φ : H → EReal}
    (hφ : TauCeti.IsProper φ) (hlsc : LowerSemicontinuous φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)})
    {x₀ : H} (hx₀ : x₀ ∈ closure {x : H | φ x ≠ ⊤}) :
    ∃ u : ℝ → H, TauCeti.IsSubdifferentialGradientCurve 0 φ u ∧ u 0 = x₀ ∧
      ∀ v : ℝ → H, TauCeti.IsSubdifferentialGradientCurve 0 φ v → v 0 = x₀ →
        EqOn v u (Ici 0) := by
  have hdom : x₀ ∈ TauCeti.eviDomain 0 φ := by
    rwa [TauCeti.eviDomain_zero_eq_closure_of_convex_epigraph hφ hconv hlsc]
  set u : ℝ → H := fun t ↦ TauCeti.eviFlow 0 φ t.toNNReal x₀
  have hu_sub := isSubdifferentialGradientCurve_of_isEVISolution hφ hlsc hconv
    (TauCeti.isEVISolution_eviFlow hdom)
  have hu0 : u 0 = x₀ := by simp [u]
  exact ⟨u, hu_sub, hu0, fun v hv hv0 ↦
    eqOn_of_isSubdifferentialGradientCurve hv hu_sub (hv0.trans hu0.symm)⟩

end MinimalSelectionAndEquivalence

/-! ### Asymptotic convergence: Bruck's weak convergence and proper-space strong convergence -/

section Asymptotics

/-- Continuous-time Fejér antitonicity `AntitoneOn (t ↦ ‖u t - z‖) (Ici 0)` toward any global
minimizer `z` of `φ`. -/
theorem antitoneOn_norm_sub_of_isMin_of_isEVISolution {E : Type*} [NormedAddCommGroup E]
    {φ : E → EReal} {u : ℝ → E}
    (hφ : TauCeti.IsProper φ) (hlsc : LowerSemicontinuous φ)
    (hu : TauCeti.IsEVISolution 0 φ u) {z : E} (hz : ∀ y : E, φ z ≤ φ y) :
    AntitoneOn (fun t ↦ ‖u t - z‖) (Ici 0) := by
  obtain ⟨x₀, hx₀⟩ := hφ.exists_ne_top
  have hz_evi : TauCeti.IsEVISolution 0 φ (fun _ ↦ z) :=
    TauCeti.isEVISolution_const_zero_iff.mpr
      ⟨ne_top_of_le_ne_top hx₀ (hz x₀), hφ.ne_bot z, hz⟩
  intro s hs t _ hst
  simpa [dist_eq_norm, sub_add_cancel] using
    (hu.comp_add_const (mem_Ici.mp hs)).dist_le hz_evi hlsc (sub_nonneg.mpr hst)

/-- Energy convergence `φ(u t) → ⨅ y, φ y` along any subdifferential gradient trajectory. -/
theorem tendsto_apply_iInf_of_isSubdifferentialGradientCurve {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {φ : E → EReal} {u : ℝ → E}
    (hlsc : LowerSemicontinuous φ) (hu : TauCeti.IsSubdifferentialGradientCurve 0 φ u) :
    Tendsto (fun t ↦ φ (u t)) atTop (𝓝 (⨅ y : E, φ y)) :=
  (isEVISolution_zero_of_isSubdifferentialGradientCurve hlsc hu).tendsto_apply_iInf_of_zero hlsc

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma opial_along_tendsto_atTop {φ : H → EReal} {u : ℝ → H}
    (hφ : TauCeti.IsProper φ) (hlsc : LowerSemicontinuous φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hu : TauCeti.IsEVISolution 0 φ u)
    (hS : {z : H | ∀ y : H, φ z ≤ φ y}.Nonempty)
    {τ : ℕ → ℝ} (hτ : Tendsto τ atTop atTop) :
    ∃! xStar : H, xStar ∈ {z : H | ∀ y : H, φ z ≤ φ y} ∧
      Tendsto (fun n ↦ toWeakSpace ℝ H (u (τ n))) atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
  have hquasi : QuasiconvexOn ℝ univ φ := fun a ↦ by
    cases a with
    | bot => exact fun x hx ↦ False.elim (hφ.ne_bot x (le_bot_iff.mp hx.2))
    | top => exact fun _ _ _ _ _ _ _ _ _ ↦ ⟨mem_univ _, le_top⟩
    | coe r =>
      intro x hx y hy s t hs ht hst
      have hsr : s * r + t * r = r := by linear_combination r * hst
      exact ⟨mem_univ _, by
        simpa only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, hsr, mem_ofPred_eq] using
          hconv (x := (x, r)) (y := (y, r)) hx.2 hy.2 hs ht hst⟩
  refine PaperLib.MonotoneOperator.opial_tendsto_toWeakSpace_of_tendsto_norm_sub hS
    (x := fun n ↦ u (τ n)) (fun z hz ↦ ?_) (fun ν hν w hw_weak ↦ ?_)
  · have hant := antitoneOn_norm_sub_of_isMin_of_isEVISolution hφ hlsc hu hz
    let g : Ici (0 : ℝ) → ℝ := fun t ↦ ‖u t - z‖
    have hlim_sub : Tendsto g atTop (𝓝 (⨅ t : Ici (0 : ℝ), g t)) :=
      tendsto_atTop_ciInf (fun a b hab ↦ hant a.property b.property hab)
        ⟨0, forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩
    have hlim_all : Tendsto (fun t : ℝ ↦ ‖u t - z‖) atTop (𝓝 (⨅ t : Ici (0 : ℝ), g t)) :=
      Metric.tendsto_atTop.mpr fun ε hε ↦ by
        obtain ⟨⟨T, _⟩, hT⟩ := Metric.tendsto_atTop.mp hlim_sub ε hε
        exact ⟨max T 0, fun t ht ↦ hT ⟨t, (le_max_right T 0).trans ht⟩
          ((le_max_left T 0).trans ht)⟩
    exact ⟨⨅ t : Ici (0 : ℝ), g t, hlim_all.comp hτ⟩
  · have hφ_sub := (hu.tendsto_apply_iInf_of_zero hlsc).comp (hτ.comp hν.tendsto_atTop)
    have hle : φ w ≤ ⨅ y : H, φ y :=
      (hquasi.le_liminf_of_tendsto_weak (hlsc.lowerSemicontinuousWithinAt univ w)
        (Eventually.of_forall fun _ ↦ mem_univ _) hw_weak).trans_eq hφ_sub.liminf_eq
    exact fun y ↦ hle.trans (iInf_le φ y)

/-- **Bruck's weak convergence theorem (uniqueness form).** When `{z : H | ∀ y, φ z ≤ φ y}` is
nonempty, every `EVI_0` trajectory `u` converges weakly as `t → +∞` to a unique minimizer
`xStar`. -/
theorem existsUnique_tendsto_toWeakSpace_of_isEVISolution {φ : H → EReal} {u : ℝ → H}
    (hφ : TauCeti.IsProper φ) (hlsc : LowerSemicontinuous φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hu : TauCeti.IsEVISolution 0 φ u)
    (hS : {z : H | ∀ y : H, φ z ≤ φ y}.Nonempty) :
    ∃! xStar : H, (∀ y : H, φ xStar ≤ φ y) ∧
      Tendsto (fun t ↦ toWeakSpace ℝ H (u t)) atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
  obtain ⟨xStar, ⟨hxStar_min, hxStar_nat⟩, _⟩ :=
    opial_along_tendsto_atTop hφ hlsc hconv hu hS tendsto_natCast_atTop_atTop
  have hweak : Tendsto (fun t ↦ toWeakSpace ℝ H (u t)) atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
    intro f
    rw [Filter.tendsto_iff_seq_tendsto]
    intro τ hτ
    let μ : ℕ → ℝ := fun m ↦ if Even m then ((m / 2 : ℕ) : ℝ) else τ (m / 2)
    have hμ_atTop : Tendsto μ atTop atTop := by
      rw [Filter.tendsto_atTop]
      intro B
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
        (Filter.tendsto_atTop.mp (tendsto_natCast_atTop_atTop (R := ℝ)) B)
      obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (Filter.tendsto_atTop.mp hτ B)
      refine eventually_atTop.mpr ⟨2 * max N₁ N₂ + 2, fun m hm ↦ ?_⟩
      have hdiv : max N₁ N₂ ≤ m / 2 := by omega
      dsimp [μ]; split_ifs
      · exact hN₁ (m / 2) ((le_max_left N₁ N₂).trans hdiv)
      · exact hN₂ (m / 2) ((le_max_right N₁ N₂).trans hdiv)
    obtain ⟨yStar, ⟨-, hy_lim⟩, -⟩ := opial_along_tendsto_atTop hφ hlsc hconv hu hS hμ_atTop
    have heven_f : Tendsto (fun k : ℕ ↦ f (u (μ (2 * k)))) atTop (𝓝 (f yStar)) :=
      ((TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hy_lim) f).comp
        (strictMono_mul_left_of_pos (by norm_num : 0 < 2)).tendsto_atTop
    have hnat_f := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hxStar_nat) f
    have heven_eq : (fun k : ℕ ↦ f (u (μ (2 * k)))) = fun k : ℕ ↦ f (u (k : ℝ)) := by
      ext k; simp [μ, even_two_mul k]
    rw [heven_eq] at heven_f
    have hfy : f yStar = f xStar := tendsto_nhds_unique heven_f hnat_f
    have hodd_f : Tendsto (fun k : ℕ ↦ f (u (μ (2 * k + 1)))) atTop (𝓝 (f yStar)) :=
      ((TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hy_lim) f).comp
        (strictMono_nat_of_lt_succ fun _ ↦ by omega).tendsto_atTop
    have hodd_eq : (fun k : ℕ ↦ f (u (μ (2 * k + 1)))) = fun k : ℕ ↦ f (u (τ k)) := by
      ext k
      have hdiv : (2 * k + 1) / 2 = k := by omega
      simp [μ, hdiv]
    rwa [hodd_eq, hfy] at hodd_f
  refine ⟨xStar, ⟨hxStar_min, hweak⟩, fun y hy ↦ ?_⟩
  exact (toWeakSpace ℝ H).injective (tendsto_nhds_unique hy.2 hweak)

/-- **Bruck's weak convergence theorem (existential form).** -/
theorem exists_tendsto_toWeakSpace_of_isEVISolution {φ : H → EReal} {u : ℝ → H}
    (hφ : TauCeti.IsProper φ) (hlsc : LowerSemicontinuous φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hu : TauCeti.IsEVISolution 0 φ u)
    (hS : {z : H | ∀ y : H, φ z ≤ φ y}.Nonempty) :
    ∃ xStar ∈ {z : H | ∀ y : H, φ z ≤ φ y},
      Tendsto (fun t ↦ toWeakSpace ℝ H (u t)) atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
  obtain ⟨xStar, ⟨hmin, hweak⟩, -⟩ :=
    existsUnique_tendsto_toWeakSpace_of_isEVISolution hφ hlsc hconv hu hS
  exact ⟨xStar, hmin, hweak⟩

/-- `InGamma0` wrapper for `exists_tendsto_toWeakSpace_of_isEVISolution`. -/
theorem exists_tendsto_toWeakSpace_of_inGamma0 {φ : H → EReal} {u : ℝ → H}
    (hφ : VariationalAnalysis.InGamma0 φ) (hu : TauCeti.IsEVISolution 0 φ u)
    (hS : {z : H | ∀ y : H, φ z ≤ φ y}.Nonempty) :
    ∃ xStar ∈ {z : H | ∀ y : H, φ z ≤ φ y},
      Tendsto (fun t ↦ toWeakSpace ℝ H (u t)) atTop (𝓝 (toWeakSpace ℝ H xStar)) :=
  exists_tendsto_toWeakSpace_of_isEVISolution (isProper_of_inGamma0 hφ) hφ.lowerSemicontinuous
    hφ.convex_epigraph hu hS

/-- **Strong asymptotic convergence in proper (finite-dimensional) Hilbert spaces.** -/
theorem exists_tendsto_atTop_of_properSpace_of_isEVISolution [ProperSpace H]
    {φ : H → EReal} {u : ℝ → H}
    (hφ : TauCeti.IsProper φ) (hlsc : LowerSemicontinuous φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hu : TauCeti.IsEVISolution 0 φ u)
    (hS : {z : H | ∀ y : H, φ z ≤ φ y}.Nonempty) :
    ∃ xStar ∈ {z : H | ∀ y : H, φ z ≤ φ y},
      Tendsto u atTop (𝓝 xStar) ∧ Tendsto (fun t ↦ φ (u t)) atTop (𝓝 (φ xStar)) := by
  obtain ⟨xStar, hxStar_min, hweak⟩ :=
    exists_tendsto_toWeakSpace_of_isEVISolution hφ hlsc hconv hu hS
  have hant := antitoneOn_norm_sub_of_isMin_of_isEVISolution hφ hlsc hu hxStar_min
  have hstrong : Tendsto u atTop (𝓝 xStar) := by
    rw [Filter.tendsto_iff_seq_tendsto]
    intro τ hτ
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (Filter.tendsto_atTop.mp hτ 0)
    suffices Tendsto (fun n ↦ u (τ (n + N₁))) atTop (𝓝 xStar) from
      (tendsto_add_atTop_iff_nat N₁).mp this
    set σ : ℕ → ℝ := fun n ↦ τ (n + N₁)
    have hσ_nn (n : ℕ) : 0 ≤ σ n := hN₁ (n + N₁) (Nat.le_add_left N₁ n)
    have hσ_atTop : Tendsto σ atTop atTop := hτ.comp (tendsto_add_atTop_nat N₁)
    have hcomp : IsCompact (closedBall xStar ‖u 0 - xStar‖) :=
      isCompact_closedBall xStar ‖u 0 - xStar‖
    refine tendsto_of_subseq_tendsto fun ν hν ↦ ?_
    obtain ⟨ρ, -, hνρ⟩ := strictMono_subseq_of_tendsto_atTop hν
    obtain ⟨w, -, k, hk, hw_lim⟩ :=
      hcomp.tendsto_subseq (x := fun n ↦ u (σ (ν (ρ n)))) fun n ↦ by
        rw [mem_closedBall, dist_eq_norm]
        exact hant (mem_Ici.mpr le_rfl) (mem_Ici.mpr (hσ_nn (ν (ρ n)))) (hσ_nn (ν (ρ n)))
    set j : ℕ → ℕ := fun n ↦ ν (ρ (k n))
    have hj_atTop := hσ_atTop.comp (hνρ.comp hk).tendsto_atTop
    have hin_strong : Tendsto (fun n ↦ ⟪w - xStar, u (σ (j n))⟫_ℝ) atTop (𝓝 ⟪w - xStar, w⟫_ℝ) :=
      (continuous_const.inner continuous_id).continuousAt.tendsto.comp hw_lim
    have hin_weak :
        Tendsto (fun n ↦ ⟪w - xStar, u (σ (j n))⟫_ℝ) atTop (𝓝 ⟪w - xStar, xStar⟫_ℝ) :=
      ((TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hweak)
        (innerSL ℝ (w - xStar))).comp hj_atTop
    have heq_in := tendsto_nhds_unique hin_strong hin_weak
    have hw_eq : w = xStar := sub_eq_zero.mp (inner_self_eq_zero (𝕜 := ℝ) |>.mp (by
      rw [inner_sub_right, heq_in, sub_self]))
    exact ⟨fun n ↦ ρ (k n), hw_eq ▸ hw_lim⟩
  have hiInf : (⨅ y : H, φ y) = φ xStar := le_antisymm (iInf_le φ xStar) (le_iInf hxStar_min)
  exact ⟨xStar, hxStar_min, hstrong, hiInf ▸ hu.tendsto_apply_iInf_of_zero hlsc⟩

/-- `InGamma0` wrapper for `exists_tendsto_atTop_of_properSpace_of_isEVISolution`. -/
theorem exists_tendsto_atTop_of_properSpace_of_inGamma0 [ProperSpace H]
    {φ : H → EReal} {u : ℝ → H}
    (hφ : VariationalAnalysis.InGamma0 φ) (hu : TauCeti.IsEVISolution 0 φ u)
    (hS : {z : H | ∀ y : H, φ z ≤ φ y}.Nonempty) :
    ∃ xStar ∈ {z : H | ∀ y : H, φ z ≤ φ y},
      Tendsto u atTop (𝓝 xStar) ∧ Tendsto (fun t ↦ φ (u t)) atTop (𝓝 (φ xStar)) :=
  exists_tendsto_atTop_of_properSpace_of_isEVISolution (isProper_of_inGamma0 hφ)
    hφ.lowerSemicontinuous hφ.convex_epigraph hu hS

end Asymptotics

/-! ### Nonsmooth finite-time jump and unattained-minimum divergence witnesses -/

section Witnesses

/-- Nonsmooth absolute-value potential `absPotential x = |x|` on `ℝ` valued in `EReal`. -/
def absPotential (x : ℝ) : EReal := ((|x| : ℝ) : EReal)

/-- Definitional unfolding of `absPotential`. -/
theorem absPotential_def : absPotential = fun x : ℝ ↦ ((|x| : ℝ) : EReal) := by rfl

/-- Pointwise evaluation of `absPotential`. -/
@[simp, grind =]
theorem absPotential_apply (x : ℝ) : absPotential x = ((|x| : ℝ) : EReal) := by rfl

/-- Exact subdifferential-flow trajectory `absFlowTrajectory t = max (1 - t) 0` for `absPotential`
starting at `1`. -/
def absFlowTrajectory (t : ℝ) : ℝ := max (1 - t) 0

/-- Definitional unfolding of `absFlowTrajectory`. -/
theorem absFlowTrajectory_def : absFlowTrajectory = fun t : ℝ ↦ max (1 - t) 0 := by rfl

/-- Pointwise evaluation of `absFlowTrajectory`. -/
@[simp, grind =]
theorem absFlowTrajectory_apply (t : ℝ) : absFlowTrajectory t = max (1 - t) 0 := by rfl

/-- `absPotential` belongs to `VariationalAnalysis.InGamma0`. -/
theorem inGamma0_absPotential : VariationalAnalysis.InGamma0 absPotential := by
  rw [inGamma0_iff_isProper, TauCeti.isProper_iff]
  refine ⟨⟨fun x ↦ by rw [absPotential_apply]; exact EReal.coe_ne_bot _,
      ⟨0, by rw [absPotential_apply]; exact EReal.coe_ne_top _⟩⟩,
    by rw [absPotential_def]
       exact (continuous_coe_real_ereal.comp continuous_abs).lowerSemicontinuous, ?_⟩
  intro ⟨x, rx⟩ hx ⟨y, ry⟩ hy a b ha hb _
  simp only [Set.mem_ofPred_eq, absPotential_apply, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    at hx hy ⊢
  change ((|a * x + b * y| : ℝ) : EReal) ≤ ((a * rx + b * ry : ℝ) : EReal)
  rw [EReal.coe_le_coe_iff] at hx hy ⊢
  calc |a * x + b * y|
      ≤ |a * x| + |b * y| := abs_add_le _ _
    _ = a * |x| + b * |y| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * rx + b * ry := add_le_add (mul_le_mul_of_nonneg_left hx ha)
        (mul_le_mul_of_nonneg_left hy hb)

private lemma mem_subdifferential_absPotential_pos_iff {x v : ℝ} (hx : 0 < x) :
    v ∈ TauCeti.subdifferential (innerₗ ℝ) absPotential x ↔ v = 1 := by
  rw [← TauCeti.strongSubdifferential_zero, TauCeti.mem_strongSubdifferential_iff]
  simp only [absPotential_apply, ne_eq, EReal.coe_ne_bot, EReal.coe_ne_top, not_false_eq_true,
    true_and, zero_div, zero_mul, add_zero, RCLike.inner_apply, conj_trivial, ← EReal.coe_add,
    EReal.coe_le_coe_iff, abs_of_pos hx]
  constructor
  · intro hv
    have h1 := hv (x + 1)
    rw [abs_of_pos (by linarith)] at h1
    have h2 := hv 0
    rw [abs_zero] at h2
    have hge : 1 ≤ v := by nlinarith
    linarith
  · rintro rfl y
    linarith [le_abs_self y]

private lemma mem_subdifferential_absPotential_zero_iff {v : ℝ} :
    v ∈ TauCeti.subdifferential (innerₗ ℝ) absPotential 0 ↔ v ∈ Icc (-1 : ℝ) 1 := by
  rw [← TauCeti.strongSubdifferential_zero, TauCeti.mem_strongSubdifferential_iff]
  simp only [absPotential_apply, abs_zero, EReal.coe_zero, ne_eq, EReal.zero_ne_bot,
    EReal.zero_ne_top, not_false_eq_true, true_and, sub_zero, zero_div, zero_mul, add_zero,
    zero_add, RCLike.inner_apply, conj_trivial, EReal.coe_le_coe_iff, mem_Icc]
  constructor
  · intro hv
    have h1 := hv 1
    have h2 := hv (-1)
    norm_num at h1 h2
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hlo, hhi⟩ y
    rcases le_total 0 y with hy | hy
    · rw [abs_of_nonneg hy]; nlinarith
    · rw [abs_of_nonpos hy]; nlinarith

/-- For `x > 0`, the minimal-norm subgradient of `absPotential` at `x` is `1`. -/
theorem minimalSubgradient_absPotential_pos {x : ℝ} (hx : 0 < x) :
    TauCeti.minimalSubgradient 0 absPotential x = 1 := by
  have h1 : (1 : ℝ) ∈ TauCeti.strongSubdifferential 0 absPotential x := by
    rw [TauCeti.strongSubdifferential_zero, mem_subdifferential_absPotential_pos_iff hx]
  have hm := TauCeti.minimalSubgradient_mem ⟨1, h1⟩
  rwa [TauCeti.strongSubdifferential_zero, mem_subdifferential_absPotential_pos_iff hx] at hm

/-- At `x = 0`, the minimal-norm subgradient of `absPotential` is `0`. -/
@[simp, grind =]
theorem minimalSubgradient_absPotential_zero :
    TauCeti.minimalSubgradient 0 absPotential 0 = 0 := by
  have h0 : (0 : ℝ) ∈ TauCeti.strongSubdifferential 0 absPotential 0 := by
    rw [TauCeti.strongSubdifferential_zero, mem_subdifferential_absPotential_zero_iff]
    exact ⟨by norm_num, by norm_num⟩
  simpa using TauCeti.norm_minimalSubgradient_le h0

/-- `absFlowTrajectory` is a subdifferential gradient trajectory of `absPotential`. -/
theorem isSubdifferentialGradientCurve_absFlowTrajectory :
    TauCeti.IsSubdifferentialGradientCurve 0 absPotential absFlowTrajectory := by
  have hlip : LipschitzWith 1 absFlowTrajectory := by
    have h1 : LipschitzWith 1 (fun t : ℝ ↦ 1 - t) := by
      simpa using (LipschitzWith.const (1 : ℝ)).sub LipschitzWith.id
    rw [absFlowTrajectory_def]
    simpa using h1.max (LipschitzWith.const (0 : ℝ))
  rw [TauCeti.isSubdifferentialGradientCurve_def]
  refine ⟨hlip.continuous.continuousOn,
    fun a b _ _ ↦ hlip.lipschitzOnWith.absolutelyContinuousOnInterval,
    fun t _ ↦ by rw [absPotential_apply]; exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩, ?_⟩
  filter_upwards [(countable_singleton (1 : ℝ)).ae_notMem volume] with t ht1 _
  rcases lt_trichotomy t 1 with hlt | rfl | hgt
  · refine ⟨-1, ?_, ?_⟩
    · have heq : absFlowTrajectory =ᶠ[𝓝 t] fun s : ℝ ↦ 1 - s := by
        filter_upwards [Iio_mem_nhds hlt] with s (hs : s < 1)
        simp [absFlowTrajectory_apply, max_eq_left (sub_nonneg.mpr hs.le)]
      have hd : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
        simpa using (hasDerivAt_id' t).const_sub (1 : ℝ)
      exact hd.congr_of_eventuallyEq heq
    · rw [neg_neg, TauCeti.strongSubdifferential_zero, absFlowTrajectory_apply,
        max_eq_left (sub_nonneg.mpr hlt.le),
        mem_subdifferential_absPotential_pos_iff (sub_pos.mpr hlt)]
  · exact False.elim (ht1 rfl)
  · refine ⟨0, ?_, ?_⟩
    · have heq : absFlowTrajectory =ᶠ[𝓝 t] fun _ : ℝ ↦ (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hgt] with s (hs : 1 < s)
        simp [absFlowTrajectory_apply, max_eq_right (sub_nonpos.mpr hs.le)]
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq heq
    · rw [neg_zero, TauCeti.strongSubdifferential_zero, absFlowTrajectory_apply,
        max_eq_right (sub_nonpos.mpr hgt.le), mem_subdifferential_absPotential_zero_iff]
      exact ⟨by norm_num, by norm_num⟩

/-- `absFlowTrajectory` is an `EVI_0` solution for `absPotential`. -/
theorem isEVISolution_absFlowTrajectory :
    TauCeti.IsEVISolution 0 absPotential absFlowTrajectory :=
  isEVISolution_zero_of_isSubdifferentialGradientCurve inGamma0_absPotential.lowerSemicontinuous
    isSubdifferentialGradientCurve_absFlowTrajectory

/-- **Nonsmooth finite-time jump witness (`|x|` on `ℝ`).** Along `absFlowTrajectory t = max(1-t,0)`,
`u` hits `0` at `t = 1`, `derivWithin` jumps from `-1` on `[0, 1)` to `0` on `[1, ∞)` while
`‖minimalSubgradient‖` drops strictly from `1` to `0`, and `-minimalSubgradient` is right-continuous
at `1` but neither left-continuous nor differentiable at `1`. -/
theorem absFlowTrajectory_jump_witness :
    VariationalAnalysis.InGamma0 absPotential ∧
      TauCeti.IsEVISolution 0 absPotential absFlowTrajectory ∧
      (∀ t ≥ 1, absFlowTrajectory t = 0) ∧
      (∀ t ∈ Ico (0 : ℝ) 1,
        derivWithin absFlowTrajectory (Ici t) t = -1 ∧
          ‖TauCeti.minimalSubgradient 0 absPotential (absFlowTrajectory t)‖ = 1) ∧
      (∀ t ≥ 1,
        derivWithin absFlowTrajectory (Ici t) t = 0 ∧
          ‖TauCeti.minimalSubgradient 0 absPotential (absFlowTrajectory t)‖ = 0) ∧
      ContinuousWithinAt
        (fun s ↦ -TauCeti.minimalSubgradient 0 absPotential (absFlowTrajectory s)) (Ici 1) 1 ∧
      ¬ ContinuousWithinAt
        (fun s ↦ -TauCeti.minimalSubgradient 0 absPotential (absFlowTrajectory s)) (Iio 1) 1 ∧
      ¬ DifferentiableAt ℝ absFlowTrajectory 1 := by
  have hg := inGamma0_absPotential
  have hevi := isEVISolution_absFlowTrajectory
  have hhit : ∀ t ≥ 1, absFlowTrajectory t = 0 := fun t ht ↦ by
    rw [absFlowTrajectory_apply, max_eq_right (sub_nonpos.mpr ht)]
  have hne_all : ∀ x : ℝ, (TauCeti.subdifferential (innerₗ ℝ) absPotential x).Nonempty := by
    intro x
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · refine ⟨-1, ?_⟩
      rw [← TauCeti.strongSubdifferential_zero, TauCeti.mem_strongSubdifferential_iff]
      simp only [absPotential_apply, ne_eq, EReal.coe_ne_bot, EReal.coe_ne_top, not_false_eq_true,
        true_and, zero_div, zero_mul, add_zero, RCLike.inner_apply, conj_trivial, ← EReal.coe_add,
        EReal.coe_le_coe_iff, abs_of_neg hx]
      intro y; linarith [neg_le_abs y]
    · exact ⟨0, mem_subdifferential_absPotential_zero_iff.mpr ⟨by norm_num, by norm_num⟩⟩
    · exact ⟨1, (mem_subdifferential_absPotential_pos_iff hx).mpr rfl⟩
  refine ⟨hg, hevi, hhit, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ⟨ht0, ht1⟩
    have hut : 0 < absFlowTrajectory t := by
      rw [absFlowTrajectory_apply, max_eq_left (sub_nonneg.mpr ht1.le)]; linarith
    have hm := minimalSubgradient_absPotential_pos hut
    refine ⟨?_, by rw [hm]; norm_num⟩
    rw [derivWithin_Ici_eq_neg_minimalSubgradient_of_isEVISolution (isProper_of_inGamma0 hg)
      hg.lowerSemicontinuous hg.convex_epigraph hevi ht0 (hne_all _), hm]
  · intro t ht1
    have hm : TauCeti.minimalSubgradient 0 absPotential (absFlowTrajectory t) = 0 := by
      rw [hhit t ht1, minimalSubgradient_absPotential_zero]
    refine ⟨?_, by rw [hm, norm_zero]⟩
    rw [derivWithin_Ici_eq_neg_minimalSubgradient_of_isEVISolution (isProper_of_inGamma0 hg)
      hg.lowerSemicontinuous hg.convex_epigraph hevi (by linarith) (hne_all _), hm, neg_zero]
  · exact continuousWithinAt_neg_minimalSubgradient_Ici_of_inGamma0 hg hevi (by norm_num)
      (hne_all _)
  · intro hleft
    have hval1 : -TauCeti.minimalSubgradient 0 absPotential (absFlowTrajectory 1) = 0 := by
      rw [hhit 1 le_rfl, minimalSubgradient_absPotential_zero, neg_zero]
    rw [ContinuousWithinAt, hval1] at hleft
    have hev : (fun s ↦ -TauCeti.minimalSubgradient 0 absPotential (absFlowTrajectory s)) =ᶠ[𝓝[<] 1]
        fun _ : ℝ ↦ (-1 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin] with s (hs : s < 1)
      have hus : 0 < absFlowTrajectory s := by
        rw [absFlowTrajectory_apply, max_eq_left (sub_nonneg.mpr hs.le)]; linarith
      rw [minimalSubgradient_absPotential_pos hus]
    have heq : (-1 : ℝ) = 0 :=
      tendsto_nhds_unique ((tendsto_const_nhds (x := (-1 : ℝ))).congr' hev.symm) hleft
    norm_num at heq
  · intro hdiff
    have hr := hdiff.hasDerivAt.hasDerivWithinAt (s := Ici 1)
    have hl := hdiff.hasDerivAt.hasDerivWithinAt (s := Iic 1)
    have hr0 : HasDerivWithinAt absFlowTrajectory 0 (Ici 1) 1 := by
      have := hasDerivWithinAt_Ici_of_inGamma0 hg hevi (t := 1) (by norm_num) (hne_all _)
      rwa [hhit 1 le_rfl, minimalSubgradient_absPotential_zero, neg_zero] at this
    have hl1 : HasDerivWithinAt absFlowTrajectory (-1) (Iic 1) 1 := by
      have heq : EqOn absFlowTrajectory (fun s : ℝ ↦ 1 - s) (Iic 1) := fun s hs ↦ by
        rw [absFlowTrajectory_apply, max_eq_left (sub_nonneg.mpr (mem_Iic.mp hs))]
      have hd : HasDerivWithinAt (fun s : ℝ ↦ 1 - s) (-1) (Iic 1) 1 := by
        simpa using ((hasDerivAt_id' (1 : ℝ)).const_sub (1 : ℝ)).hasDerivWithinAt
      exact hd.congr heq (heq (mem_Iic.mpr le_rfl))
    have h0 := (hr.derivWithin (uniqueDiffWithinAt_Ici 1)).symm.trans
      (hr0.derivWithin (uniqueDiffWithinAt_Ici 1))
    have hm1 := (hl.derivWithin (uniqueDiffWithinAt_Iic 1)).symm.trans
      (hl1.derivWithin (uniqueDiffWithinAt_Iic 1))
    linarith

/-- Smooth strictly convex unattained potential `expNegPotential x = exp (-x)` on `ℝ`. -/
noncomputable def expNegPotential (x : ℝ) : EReal := ((Real.exp (-x) : ℝ) : EReal)

/-- Definitional unfolding of `expNegPotential`. -/
theorem expNegPotential_def : expNegPotential = fun x : ℝ ↦ ((Real.exp (-x) : ℝ) : EReal) := by
  rfl

/-- Pointwise evaluation of `expNegPotential`. -/
@[simp, grind =]
theorem expNegPotential_apply (x : ℝ) : expNegPotential x = ((Real.exp (-x) : ℝ) : EReal) := by
  rfl

/-- Exact gradient-flow trajectory `expNegFlowTrajectory t = log (1 + t)` for `expNegPotential`. -/
noncomputable def expNegFlowTrajectory (t : ℝ) : ℝ := Real.log (1 + t)

/-- Definitional unfolding of `expNegFlowTrajectory`. -/
theorem expNegFlowTrajectory_def : expNegFlowTrajectory = fun t : ℝ ↦ Real.log (1 + t) := by rfl

/-- Pointwise evaluation of `expNegFlowTrajectory`. -/
@[simp, grind =]
theorem expNegFlowTrajectory_apply (t : ℝ) : expNegFlowTrajectory t = Real.log (1 + t) := by rfl

/-- `expNegPotential` belongs to `VariationalAnalysis.InGamma0`. -/
theorem inGamma0_expNegPotential : VariationalAnalysis.InGamma0 expNegPotential := by
  rw [inGamma0_iff_isProper, TauCeti.isProper_iff]
  refine ⟨⟨fun x ↦ by rw [expNegPotential_apply]; exact EReal.coe_ne_bot _,
      ⟨0, by rw [expNegPotential_apply]; exact EReal.coe_ne_top _⟩⟩,
    by rw [expNegPotential_def]
       exact (continuous_coe_real_ereal.comp
         (Real.continuous_exp.comp continuous_neg)).lowerSemicontinuous, ?_⟩
  intro ⟨x, rx⟩ hx ⟨y, ry⟩ hy a b ha hb hab
  simp only [Set.mem_ofPred_eq, expNegPotential_apply, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    at hx hy ⊢
  change ((Real.exp (-(a * x + b * y)) : ℝ) : EReal) ≤ ((a * rx + b * ry : ℝ) : EReal)
  rw [EReal.coe_le_coe_iff] at hx hy ⊢
  set z := a * x + b * y
  have h1 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (z - x)) (Real.exp_pos (-z)).le
  have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (z - y)) (Real.exp_pos (-z)).le
  rw [← Real.exp_add, show -z + (z - x) = -x by ring] at h1
  rw [← Real.exp_add, show -z + (z - y) = -y by ring] at h2
  have hcomb : a * (Real.exp (-z) * (z - x + 1)) + b * (Real.exp (-z) * (z - y + 1)) =
      Real.exp (-z) := by linear_combination Real.exp (-z) * (z + 1) * hab
  nlinarith [mul_le_mul_of_nonneg_left (h1.trans hx) ha,
    mul_le_mul_of_nonneg_left (h2.trans hy) hb]

private lemma neg_exp_neg_mem_subdifferential_expNegPotential (x : ℝ) :
    -Real.exp (-x) ∈ TauCeti.strongSubdifferential 0 expNegPotential x := by
  rw [TauCeti.mem_strongSubdifferential_iff]
  simp only [expNegPotential_apply, ne_eq, EReal.coe_ne_bot, EReal.coe_ne_top, not_false_eq_true,
    true_and, zero_div, zero_mul, add_zero, RCLike.inner_apply, conj_trivial, ← EReal.coe_add,
    EReal.coe_le_coe_iff]
  intro y
  have hmul := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(y - x))) (Real.exp_pos (-x)).le
  rw [← Real.exp_add, show -x + -(y - x) = -y by ring] at hmul
  linarith

/-- `expNegFlowTrajectory` is a subdifferential gradient trajectory of `expNegPotential`. -/
theorem isSubdifferentialGradientCurve_expNegFlowTrajectory :
    TauCeti.IsSubdifferentialGradientCurve 0 expNegPotential expNegFlowTrajectory := by
  have hcd : ContDiffOn ℝ 1 expNegFlowTrajectory (Ici 0) := by
    rw [expNegFlowTrajectory_def]
    exact ContDiffOn.log (contDiffOn_const.add contDiffOn_id) fun t ht ↦ by linarith [mem_Ici.mp ht]
  rw [TauCeti.isSubdifferentialGradientCurve_def]
  refine ⟨hcd.continuousOn, fun a b ha hab ↦ ?_,
    fun t _ ↦ by rw [expNegPotential_apply]; exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩,
    Eventually.of_forall fun t ht ↦ ⟨(1 + t)⁻¹, ?_, ?_⟩⟩
  · refine (hcd.mono ?_).absolutelyContinuousOnInterval
    rw [uIcc_of_le hab]; exact fun t ht ↦ mem_Ici.mpr (ha.le.trans ht.1)
  · have hd : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := (hasDerivAt_id' t).const_add (1 : ℝ)
    simpa [expNegFlowTrajectory_def, one_div] using hd.log (by linarith : 1 + t ≠ 0)
  · have hexp_eq : -(1 + t)⁻¹ = -Real.exp (-expNegFlowTrajectory t) := by
      rw [expNegFlowTrajectory_apply, Real.exp_neg, Real.exp_log (by linarith)]
    rw [hexp_eq]
    exact neg_exp_neg_mem_subdifferential_expNegPotential _

/-- `expNegFlowTrajectory` is an `EVI_0` solution for `expNegPotential`. -/
theorem isEVISolution_expNegFlowTrajectory :
    TauCeti.IsEVISolution 0 expNegPotential expNegFlowTrajectory :=
  isEVISolution_zero_of_isSubdifferentialGradientCurve inGamma0_expNegPotential.lowerSemicontinuous
    isSubdifferentialGradientCurve_expNegFlowTrajectory

/-- **Unattained-minimum divergence witness (`exp (-x)` on `ℝ`).** `expNegPotential` lies in
`InGamma0` with `φ(u t) → 0`, yet `argmin φ = ∅` and `u(t) = log(1 + t) → +∞` has neither a strong
nor a weak limit in `ℝ`. -/
theorem expNegFlowTrajectory_divergence_witness :
    VariationalAnalysis.InGamma0 expNegPotential ∧
      TauCeti.IsEVISolution 0 expNegPotential expNegFlowTrajectory ∧
      {z : ℝ | ∀ y : ℝ, expNegPotential z ≤ expNegPotential y} = ∅ ∧
      Tendsto (fun t ↦ expNegPotential (expNegFlowTrajectory t)) atTop (𝓝 0) ∧
      Tendsto expNegFlowTrajectory atTop atTop ∧
      ¬ (∃ xStar : ℝ, Tendsto expNegFlowTrajectory atTop (𝓝 xStar)) ∧
      ¬ (∃ xStar : ℝ,
        Tendsto (fun t ↦ toWeakSpace ℝ ℝ (expNegFlowTrajectory t)) atTop
          (𝓝 (toWeakSpace ℝ ℝ xStar))) := by
  have hg := inGamma0_expNegPotential
  have hevi := isEVISolution_expNegFlowTrajectory
  have hemp : {z : ℝ | ∀ y : ℝ, expNegPotential z ≤ expNegPotential y} = ∅ := by
    ext z
    simp only [Set.mem_ofPred_eq, expNegPotential_apply, EReal.coe_le_coe_iff, mem_empty_iff_false,
      iff_false]
    exact fun hz ↦ not_le_of_gt (Real.exp_lt_exp.mpr (by linarith)) (hz (z + 1))
  have hdiv : Tendsto expNegFlowTrajectory atTop atTop := by
    rw [expNegFlowTrajectory_def]
    exact Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left atTop 1 tendsto_id)
  have henergy : Tendsto (fun t ↦ expNegPotential (expNegFlowTrajectory t)) atTop (𝓝 0) := by
    have hreal : Tendsto (fun t : ℝ ↦ Real.exp (-Real.log (1 + t))) atTop (𝓝 0) := by
      refine (tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_left atTop 1 tendsto_id)).congr' ?_
      filter_upwards [Ioi_mem_atTop (0 : ℝ)] with t (ht : 0 < t)
      dsimp only [Function.comp_apply, id_eq]
      rw [Real.exp_neg, Real.exp_log (by linarith)]
    exact ((continuous_coe_real_ereal.tendsto 0).comp hreal).congr fun t ↦
      (expNegPotential_apply (expNegFlowTrajectory t)).symm
  have hno_strong : ¬ (∃ xStar : ℝ, Tendsto expNegFlowTrajectory atTop (𝓝 xStar)) :=
    fun ⟨xStar, hlim⟩ ↦ not_tendsto_nhds_of_tendsto_atTop hdiv xStar hlim
  have hno_weak : ¬ (∃ xStar : ℝ,
      Tendsto (fun t ↦ toWeakSpace ℝ ℝ (expNegFlowTrajectory t)) atTop
        (𝓝 (toWeakSpace ℝ ℝ xStar))) := fun ⟨xStar, hweak⟩ ↦
    hno_strong ⟨xStar, (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hweak)
      (ContinuousLinearMap.id ℝ ℝ)⟩
  exact ⟨hg, hevi, hemp, henergy, hdiv, hno_strong, hno_weak⟩

end Witnesses

end MonotoneOperator
