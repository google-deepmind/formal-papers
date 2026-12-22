module

public import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.Basic
public import PaperLib.Analysis.SeveralComplexVariablesDbar.WeylRegularity
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog

import PaperLib.Analysis.SeveralComplexVariablesDbar.FriedrichsApproximation.WeightedSpace
import PaperLib.Analysis.SeveralComplexVariablesDbar.Hypoellipticity
import PaperLib.Analysis.SeveralComplexVariablesDbar.PseudoconvexHormander
import PaperLib.Analysis.SeveralComplexVariablesDbar.SubharmonicMollification
import PaperLib.Data.EReal.ENNReal
import PaperLib.Data.EReal.Lattice
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.MeasureTheory.Function.Lp.UniformConvex
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Hörmander's 1D Weighted `L²` `∂̄`-Existence Theorem for General Subharmonic Weights

This module proves Hörmander's one-dimensional weighted `L²` `∂̄`-existence theorem for arbitrary
(possibly singular, `EReal`-valued, not identically `-∞`) subharmonic weights on `ℂ` under standard
Lean axioms, using smooth monotone radial mollification from
`PaperLib.Analysis.SeveralComplexVariablesDbar.SubharmonicMollification`, weak `L²` compactness,
monotone convergence, and smooth `C^∞` hypoelliptic regularity.

## Main declarations

* `Complex.HasWeakDelBar1D`, `Complex.hasWeakDelBar1D_def`, `Complex.hasWeakDelBar1D_iff`,
  `Complex.hasWeakDelBar1D_iff_hasWeakDelBarOn_fin_one`, `Complex.HasWeakDelBar1D.congr_ae`,
  `Complex.hasWeakDelBar1D_of_contDiff`,
  `Complex.exists_hasWeakDelBar1D_and_not_hasWeakDelBar1D`: 1D distributional `∂̄` interface.
* `Complex.exists_hasWeakDelBar1D_hormander_l2_subharmonic`,
  `Complex.exists_contDiff_hormander_l2_subharmonic`,
  `Complex.exists_hasWeakDelBar1D_hormander_l2_subharmonic_real`,
  `Complex.exists_contDiff_hormander_l2_subharmonic_log_norm_witness`: Hörmander's 1D weighted `L²`
  `∂̄`-existence theorem for general `EReal` and real-valued subharmonic weights, its smooth `C^∞`
  upgrade, and an active singular-weight witness `u(z) = log ‖z‖`.

## References

* Adi Glücksam, Shira Tanny, *On the (Dis)connection Between Growth and Primitive Periodic
  Points*, arXiv:2503.20034 (2025) (source licensed under CC BY 4.0).
-/

public section

open ComplexConjugate Filter InnerProductSpace MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff ENNReal NNReal Pointwise Topology

namespace Complex

private lemma upperSemicontinuous_of_psh_univ {u : ℂ → EReal}
    (hu : IsPlurisubharmonicOn u Set.univ) : UpperSemicontinuous u := fun x y hy ↦ by
  simpa [nhdsWithin_univ] using hu.upperSemicontinuousOn x (mem_univ x) y hy

/-! ### 1D Distributional `∂̄` and Hörmander's Weighted `L²` Theorem -/

section SingularHormander1D

/-- One-dimensional distributional Cauchy--Riemann equation `∂̄α = g` on `ℂ`. -/
def HasWeakDelBar1D (α g : ℂ → ℂ) : Prop :=
  LocallyIntegrable α volume ∧ LocallyIntegrable g volume ∧
    ∀ η : ℂ → ℂ, ContDiff ℝ ∞ η → HasCompactSupport η →
      ∫ z : ℂ, α z * TauCeti.conjWirtingerDeriv η z 1 = -∫ z : ℂ, g z * η z

/-- Explicit unfolding of `Complex.HasWeakDelBar1D`. -/
theorem hasWeakDelBar1D_def (α g : ℂ → ℂ) :
    HasWeakDelBar1D α g = (LocallyIntegrable α volume ∧ LocallyIntegrable g volume ∧
      ∀ η : ℂ → ℂ, ContDiff ℝ ∞ η → HasCompactSupport η →
        ∫ z : ℂ, α z * TauCeti.conjWirtingerDeriv η z 1 = -∫ z : ℂ, g z * η z) := by rfl

/-- Characterization of `Complex.HasWeakDelBar1D`. -/
@[simp, grind =]
theorem hasWeakDelBar1D_iff {α g : ℂ → ℂ} :
    HasWeakDelBar1D α g ↔ LocallyIntegrable α volume ∧ LocallyIntegrable g volume ∧
      ∀ η : ℂ → ℂ, ContDiff ℝ ∞ η → HasCompactSupport η →
        ∫ z : ℂ, α z * TauCeti.conjWirtingerDeriv η z 1 = -∫ z : ℂ, g z * η z := by rfl

private noncomputable def fin1Meas : (Fin 1 → ℂ) ≃ᵐ ℂ := MeasurableEquiv.funUnique (Fin 1) ℂ

private noncomputable def fin1Cont : (Fin 1 → ℂ) ≃L[ℝ] ℂ :=
  ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℂ

private lemma fin_one_eq_const (z : Fin 1 → ℂ) : (fun _ : Fin 1 ↦ z 0) = z :=
  funext fun i ↦ by rw [Subsingleton.elim i 0]

private lemma locallyIntegrable_comp_funUnique_iff {f : ℂ → ℂ} :
    LocallyIntegrable f volume ↔
      LocallyIntegrableOn (fun z : Fin 1 → ℂ ↦ f (z 0)) Set.univ volume := by
  have hmp : MeasurePreserving fin1Meas volume volume := volume_preserving_funUnique (Fin 1) ℂ
  rw [locallyIntegrableOn_univ]
  refine ⟨fun hf ↦ locallyIntegrable_iff.2 fun K hK ↦ ?_,
    fun hf ↦ locallyIntegrable_iff.2 fun K hK ↦ ?_⟩
  · change IntegrableOn (f ∘ fin1Meas) K volume
    rw [← show fin1Meas ⁻¹' (fin1Cont '' K) = K by
      ext z; simp only [mem_preimage, mem_image]
      exact ⟨fun ⟨x, hxK, hx⟩ ↦
        (funext fun i ↦ by rw [Subsingleton.elim i 0]; exact hx : x = z) ▸ hxK,
        fun hz ↦ ⟨z, hz, rfl⟩⟩]
    exact (hmp.integrableOn_comp_preimage fin1Meas.measurableEmbedding).2
      (hf.integrableOn_isCompact (hK.image fin1Cont.continuous))
  · change IntegrableOn ((fun z : Fin 1 → ℂ ↦ f (z 0)) ∘ fin1Meas.symm) K volume
    rw [← show fin1Meas.symm ⁻¹' (fin1Cont.symm '' K) = K by
      ext w; simp only [mem_preimage, mem_image]
      refine ⟨fun ⟨x, hxK, hx⟩ ↦ ?_, fun hw ↦ ⟨w, hw, rfl⟩⟩
      have hxw : x = w := by simpa [fin1Meas, fin1Cont] using congrFun hx 0
      rwa [← hxw]]
    exact ((hmp.symm fin1Meas).integrableOn_comp_preimage fin1Meas.symm.measurableEmbedding).2
      (hf.integrableOn_isCompact (hK.image fin1Cont.symm.continuous))

private lemma conjWirtingerDeriv_funUnique_eq {ψ : (Fin 1 → ℂ) → ℂ} (hψ : ContDiff ℝ 1 ψ)
    (w : ℂ) :
    TauCeti.conjWirtingerDeriv (fun t : ℂ ↦ ψ (fun _ ↦ t)) w 1 =
      TauCeti.conjWirtingerDeriv ψ (fun _ ↦ w) (Pi.single 0 1) := by
  change TauCeti.conjWirtingerDeriv (ψ ∘ fin1Cont.symm) w 1 =
    TauCeti.conjWirtingerDeriv ψ (fin1Cont.symm w) (Pi.single 0 1)
  rw [TauCeti.conjWirtingerDeriv_apply_eq_conjWirtingerDeriv_line
    ((hψ.comp fin1Cont.symm.contDiff).differentiable one_ne_zero w),
    show (fun t : ℂ ↦ (ψ ∘ fin1Cont.symm) (w + t • (1 : ℂ))) =
      fun t : ℂ ↦ ψ (fin1Cont.symm w + t • Pi.single 0 1) by
      ext t; simp only [Function.comp_apply, smul_eq_mul, mul_one]
      congr 1; ext i; obtain rfl : i = 0 := Subsingleton.elim i 0; simp [fin1Cont],
    ← TauCeti.conjWirtingerDeriv_apply_eq_conjWirtingerDeriv_line
      (hψ.differentiable one_ne_zero (fin1Cont.symm w))]

/-- Equivalence of `Complex.HasWeakDelBar1D` on `ℂ` and `Complex.HasWeakDelBarOn` on `Fin 1 → ℂ`. -/
theorem hasWeakDelBar1D_iff_hasWeakDelBarOn_fin_one {α g : ℂ → ℂ} :
    HasWeakDelBar1D α g ↔
      HasWeakDelBarOn volume Set.univ (fun z : Fin 1 → ℂ ↦ α (z 0)) (fun _ z ↦ g (z 0)) := by
  have hmp : MeasurePreserving fin1Meas volume volume := volume_preserving_funUnique (Fin 1) ℂ
  rw [hasWeakDelBar1D_iff, hasWeakDelBarOn_iff]
  refine ⟨fun ⟨hα, hg, hibp⟩ ↦ ⟨locallyIntegrable_comp_funUnique_iff.1 hα,
    fun _ ↦ locallyIntegrable_comp_funUnique_iff.1 hg, fun ψ hψ hψc _ j ↦ ?_⟩,
    fun ⟨hα, hg, hibp⟩ ↦ ⟨locallyIntegrable_comp_funUnique_iff.2 hα,
      locallyIntegrable_comp_funUnique_iff.2 (hg 0), fun η hη hηc ↦ ?_⟩⟩
  · obtain rfl : j = 0 := Subsingleton.elim j 0; let η : ℂ → ℂ := fun w ↦ ψ (fun _ ↦ w)
    have hLHS : ∫ z : Fin 1 → ℂ, α (z 0) * TauCeti.conjWirtingerDeriv ψ z (Pi.single 0 1) =
        ∫ w : ℂ, α w * TauCeti.conjWirtingerDeriv η w 1 := by
      rw [← hmp.integral_comp fin1Meas.measurableEmbedding
        (fun w ↦ α w * TauCeti.conjWirtingerDeriv η w 1)]
      exact integral_congr_ae (ae_of_all _ fun z ↦ by
        change α (z 0) * TauCeti.conjWirtingerDeriv ψ z (Pi.single 0 1) =
          α (z 0) * TauCeti.conjWirtingerDeriv η (z 0) 1
        rw [conjWirtingerDeriv_funUnique_eq (hψ.of_le (by simp)) (z 0), fin_one_eq_const])
    have hRHS : ∫ z : Fin 1 → ℂ, g (z 0) * ψ z = ∫ w : ℂ, g w * η w := by
      rw [← hmp.integral_comp fin1Meas.measurableEmbedding (fun w ↦ g w * η w)]
      exact integral_congr_ae (ae_of_all _ fun z ↦ by
        change g (z 0) * ψ z = g (z 0) * ψ (fun _ ↦ z 0); rw [fin_one_eq_const])
    rw [hLHS, hRHS,
      hibp η (hψ.comp fin1Cont.symm.contDiff) (hψc.comp_homeomorph fin1Cont.symm.toHomeomorph)]
  · let ψ : (Fin 1 → ℂ) → ℂ := fun z ↦ η (z 0)
    have hψ_sm : ContDiff ℝ ∞ ψ := hη.comp fin1Cont.contDiff
    have hLHS : ∫ z : Fin 1 → ℂ, α (z 0) * TauCeti.conjWirtingerDeriv ψ z (Pi.single 0 1) =
        ∫ w : ℂ, α w * TauCeti.conjWirtingerDeriv η w 1 := by
      rw [← hmp.integral_comp fin1Meas.measurableEmbedding
        (fun w ↦ α w * TauCeti.conjWirtingerDeriv η w 1)]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      change α (z 0) * TauCeti.conjWirtingerDeriv ψ z (Pi.single 0 1) =
        α (z 0) * TauCeti.conjWirtingerDeriv η (z 0) 1
      have hdw := conjWirtingerDeriv_funUnique_eq (hψ_sm.of_le (by simp)) (z 0)
      rw [fin_one_eq_const] at hdw; simpa [ψ] using congrArg (α (z 0) * ·) hdw.symm
    rw [← hLHS, ← hmp.integral_comp fin1Meas.measurableEmbedding (fun w ↦ g w * η w)]
    exact hibp ψ hψ_sm (hηc.comp_homeomorph fin1Cont.toHomeomorph) (subset_univ _) 0

/-- Almost-everywhere replacement preserves `Complex.HasWeakDelBar1D`. -/
theorem HasWeakDelBar1D.congr_ae {α α' g : ℂ → ℂ} (h : HasWeakDelBar1D α g)
    (hae : α =ᵐ[volume] α') : HasWeakDelBar1D α' g :=
  ⟨h.1.congr hae, h.2.1, fun η hη hηc ↦ by
    rw [← h.2.2 η hη hηc]
    exact integral_congr_ae (hae.symm.mono fun z hz ↦ by dsimp only; rw [hz])⟩

/-- Classical smooth bridge for `Complex.HasWeakDelBar1D`. -/
theorem hasWeakDelBar1D_of_contDiff {α : ℂ → ℂ} (hα : ContDiff ℝ 1 α) :
    HasWeakDelBar1D α (fun z ↦ TauCeti.conjWirtingerDeriv α z 1) := by
  have hα_fin : ContDiff ℝ 1 (fun z : Fin 1 → ℂ ↦ α (z 0)) := hα.comp fin1Cont.contDiff
  rw [hasWeakDelBar1D_iff_hasWeakDelBarOn_fin_one]
  refine (hasWeakDelBarOn_of_contDiffOn (μ := volume) isOpen_univ hα_fin.contDiffOn).congr_ae_deriv
    isOpen_univ fun j ↦ ae_of_all _ fun z ↦ ?_
  obtain rfl : j = 0 := Subsingleton.elim j 0
  have hdw := conjWirtingerDeriv_funUnique_eq hα_fin (z 0); rw [fin_one_eq_const] at hdw
  exact hdw.symm

/-- **Positive and negative witnesses for `Complex.HasWeakDelBar1D`.** -/
theorem exists_hasWeakDelBar1D_and_not_hasWeakDelBar1D :
    (∃ α g : ℂ → ℂ, α ≠ 0 ∧ HasWeakDelBar1D α g) ∧
      (∃ α g : ℂ → ℂ, LocallyIntegrable α volume ∧ LocallyIntegrable g volume ∧
        ¬ HasWeakDelBar1D α g) := by
  refine ⟨⟨conjCLE, fun _ ↦ 1, fun h0 ↦ by simpa using congrFun h0 1, ?_⟩,
    ⟨fun _ ↦ 0, fun _ ↦ 1, locallyIntegrable_const 0, locallyIntegrable_const 1, fun hweak ↦ ?_⟩⟩
  · have hbar : (fun z : ℂ ↦ TauCeti.conjWirtingerDeriv (conjCLE : ℂ → ℂ) z 1) = fun _ ↦ 1 := by
      ext z; rw [TauCeti.conjWirtingerDeriv_apply, conjCLE.hasFDerivAt.fderiv]
      simp [smul_eq_mul]; norm_num
    rw [← hbar]; exact hasWeakDelBar1D_of_contDiff (conjCLE.contDiff (n := 1))
  · let χ : ContDiffBump (0 : ℂ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
    have heq := (hasWeakDelBar1D_iff.1 hweak).2.2 (fun z ↦ (χ z : ℂ))
      (ofRealCLM.contDiff.comp χ.contDiff) (χ.hasCompactSupport.comp_left ofReal_zero)
    simp only [zero_mul, integral_zero, one_mul] at heq
    have hpos : 0 < ∫ z : ℂ, χ z ∂volume :=
      χ.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero χ.hasCompactSupport
        (fun _ ↦ χ.nonneg) ((χ.one_of_mem_closedBall (mem_closedBall_self zero_le_one)).trans_ne
          one_ne_zero)
    exact ((ofRealCLM.integral_comp_comm (χ.continuous.integrable_of_hasCompactSupport
      χ.hasCompactSupport)).trans_ne (ofReal_ne_zero.2 hpos.ne')) (neg_eq_zero.1 heq.symm)

private lemma exists_smooth_approx_hormander_1d {φ : ℂ → ℝ} (hφ_sm : ContDiff ℝ ∞ φ)
    (hφ_psh : IsPlurisubharmonicOn (fun z ↦ (φ z : EReal)) Set.univ)
    {g : ℂ → ℂ} (hg_loc : LocallyIntegrable g volume)
    (hg_int : Integrable (fun z ↦ ‖g z‖ ^ 2 * Real.exp (-φ z)) volume) :
    ∃ α : ℂ → ℂ, HasWeakDelBar1D α g ∧
      Integrable (fun z ↦ ‖α z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ 2 * Real.exp (-φ z)) volume ∧
      ∫ z : ℂ, ‖α z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ 2 * Real.exp (-φ z) ≤
        2⁻¹ * ∫ z : ℂ, ‖g z‖ ^ 2 * Real.exp (-φ z) := by
  have hmp : MeasurePreserving fin1Meas volume volume := volume_preserving_funUnique (Fin 1) ℂ
  let Φ : (Fin 1 → ℂ) → ℝ := fun z ↦ φ (z 0)
  have hΦ_c2 : ContDiffOn ℝ 2 Φ Set.univ :=
    ((hφ_sm.of_le (by simp)).comp fin1Cont.contDiff).contDiffOn
  have hΦ_psh : IsPlurisubharmonicOn (fun z ↦ (Φ z : EReal)) Set.univ := by
    simpa [Φ] using hφ_psh.comp_continuousLinearMap
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 ↦ ℂ) (0 : Fin 1))
  obtain ⟨u, hu_weak, hu_int, hu_le⟩ :=
    exists_hasWeakDelBarOn_hormander_l2_psh_weight_of_isPseudoconvex isPseudoconvex_univ
      hΦ_c2 hΦ_psh
      (isWeakDelBarClosedOn_of_subsingleton fun _ ↦ locallyIntegrable_comp_funUnique_iff.1 hg_loc)
      (fun _ ↦ by
        rw [integrableOn_univ]
        exact (hmp.integrable_comp_emb fin1Meas.measurableEmbedding).2 hg_int)
  let α : ℂ → ℂ := fun w ↦ u (fun _ ↦ w)
  have hu_rew : (fun z : Fin 1 → ℂ ↦ ‖u z‖ ^ 2 / (1 + ∑ j : Fin 1, ‖z j‖ ^ 2) ^ 2 *
        Real.exp (-Φ z)) =
      fun z ↦ ‖α (fin1Meas z)‖ ^ 2 / (1 + ‖fin1Meas z‖ ^ 2) ^ 2 * Real.exp (-φ (fin1Meas z)) := by
    ext z; simp [α, Φ, fin1Meas, fin_one_eq_const]
  rw [integrableOn_univ, hu_rew] at hu_int
  rw [Measure.restrict_univ, hu_rew, hmp.integral_comp fin1Meas.measurableEmbedding
      (fun w ↦ ‖α w‖ ^ 2 / (1 + ‖w‖ ^ 2) ^ 2 * Real.exp (-φ w)),
    Fin.sum_univ_one, show (∫ z : Fin 1 → ℂ, ‖g (z 0)‖ ^ 2 * Real.exp (-Φ z)) =
      ∫ w : ℂ, ‖g w‖ ^ 2 * Real.exp (-φ w) from
      hmp.integral_comp fin1Meas.measurableEmbedding (fun w ↦ ‖g w‖ ^ 2 * Real.exp (-φ w))] at hu_le
  exact ⟨α, hasWeakDelBar1D_iff_hasWeakDelBarOn_fin_one.2 (by
      rwa [show (fun z : Fin 1 → ℂ ↦ α (z 0)) = u from funext fun z ↦ by
        simp [α, fin_one_eq_const]]),
    (hmp.integrable_comp_emb fin1Meas.measurableEmbedding).1 hu_int, hu_le⟩

private lemma weakLimit_hasWeakDelBar1D {ψ₀ : ℂ → ℝ} (hψ₀_cont : Continuous ψ₀)
    {g : ℂ → ℂ} (hg_loc : LocallyIntegrable g volume) {α_seq : ℕ → ℂ → ℂ}
    (hα_weak : ∀ k, HasWeakDelBar1D (α_seq k) g)
    (hα_mem : ∀ k, MemLp (α_seq k) 2 (expWeightMeasure volume ψ₀))
    {A_lim : Lp ℂ 2 (expWeightMeasure volume ψ₀)} {τ : ℕ → ℕ}
    (hweak : ∀ ℓ : StrongDual ℂ (Lp ℂ 2 (expWeightMeasure volume ψ₀)),
      Tendsto (fun j ↦ ℓ ((hα_mem (τ j)).toLp (α_seq (τ j)))) atTop (𝓝 (ℓ A_lim))) :
    HasWeakDelBar1D (A_lim : ℂ → ℂ) g := by
  let ν₀ := expWeightMeasure volume ψ₀; let α : ℂ → ℂ := (A_lim : ℂ → ℂ)
  have hα_mem₀ : MemLp α 2 ν₀ := Lp.memLp A_lim
  obtain ⟨hα_meas, hα_int₀⟩ := (memLp_two_expWeightMeasure_iff hψ₀_cont.measurable).1 hα_mem₀
  refine ⟨locallyIntegrable_iff.2 fun K hK ↦ by
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hψ₀_cont.continuousOn
    refine ((integrableOn_const (C := (1 : ℝ)) hK.measure_lt_top.ne (by simp)).add
      (hα_int₀.integrableOn.const_mul (Real.exp M))).mono' hα_meas.restrict ?_
    filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    have hψM : ψ₀ z ≤ M := (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM z hz)
    have hexp : 1 ≤ Real.exp M * Real.exp (-ψ₀ z) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
    dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (‖α z‖ - 1), sq_nonneg ‖α z‖],
    hg_loc, fun η hη hηc ↦ ?_⟩
  let dη : ℂ → ℂ := fun z ↦ TauCeti.conjWirtingerDeriv η z 1
  have hdη_cont : Continuous dη :=
    ((((hη.of_le (m := 1) (by simp)).continuous_fderiv one_ne_zero).clm_apply
      (continuous_const (y := (1 : ℂ)))).add ((((hη.of_le (m := 1) (by simp)).continuous_fderiv
      one_ne_zero).clm_apply (continuous_const (y := I))).const_smul I)).const_smul (2 : ℂ)⁻¹
      |>.congr fun z ↦ by simp [dη, TauCeti.conjWirtingerDeriv_apply]
  have hdη_cpt : HasCompactSupport dη := hηc.of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal (fun z hz ↦ by_contra fun h ↦ Function.mem_support.1 hz <| by
      change TauCeti.conjWirtingerDeriv η z 1 = 0
      rw [(notMem_tsupport_iff_eventuallyEq.1 h).conjWirtingerDeriv_eq,
        TauCeti.conjWirtingerDeriv_apply]; simp) (isClosed_tsupport η))
  let w : ℂ → ℂ := fun z ↦ (Real.exp (ψ₀ z) : ℂ) * conj (dη z)
  have hw_cont : Continuous w :=
    (ofRealCLM.continuous.comp (Real.continuous_exp.comp hψ₀_cont)).mul
      (conjCLE.continuous.comp hdη_cont)
  have hw_mem : MemLp w 2 ν₀ := (memLp_two_expWeightMeasure_iff hψ₀_cont.measurable).2
    ⟨hw_cont.aestronglyMeasurable, ((hw_cont.norm.pow 2).mul
      (Real.continuous_exp.comp hψ₀_cont.neg)).integrable_of_hasCompactSupport
      (((hdη_cpt.comp_left (map_zero conj)).mul_left).norm.comp_left
        (zero_pow two_ne_zero)).mul_right⟩
  let W : Lp ℂ 2 ν₀ := hw_mem.toLp w
  have hinner_eq (p : ℂ → ℂ) (hp : MemLp p 2 ν₀) : ⟪W, hp.toLp p⟫_ℂ = ∫ z : ℂ, p z * dη z := by
    rw [inner_toLp_expWeightMeasure hψ₀_cont.measurable hw_mem hp]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    simp only [w, map_mul, conj_ofReal, conj_conj]
    have hexp : (Real.exp (ψ₀ z) : ℂ) * (Real.exp (-ψ₀ z) : ℂ) = 1 := by
      rw [← ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ofReal_one]
    linear_combination p z * dη z * hexp
  have hlim_W := hweak (innerSL ℂ W)
  rw [innerSL_apply_apply, Lp.ext hα_mem₀.coeFn_toLp.symm, hinner_eq _ hα_mem₀] at hlim_W
  exact tendsto_nhds_unique hlim_W (by
    simp [fun j ↦ (hinner_eq _ (hα_mem (τ j))).trans ((hα_weak (τ j)).2.2 η hη hηc)])

private lemma weakLimit_ball_l2_bound {φ ψ : ℕ → ℂ → ℝ} (hφ_cont : ∀ m, Continuous (φ m))
    (hψ_cont : ∀ m, Continuous (ψ m)) (hψ_eq : ∀ m z, ψ m z = φ m z + 2 * Real.log (1 + ‖z‖ ^ 2))
    {α_seq : ℕ → ℂ → ℂ} {C_bound : ℝ} (hC_nn : 0 ≤ C_bound)
    (hα_mem : ∀ m k, m ≤ k → MemLp (α_seq k) 2 (expWeightMeasure volume (ψ m)))
    (hα_norm : ∀ m k, m ≤ k → ∫ z : ℂ, ‖α_seq k z‖ ^ 2 * Real.exp (-ψ m z) ≤ C_bound)
    {A_lim : Lp ℂ 2 (expWeightMeasure volume (ψ 0))} {τ : ℕ → ℕ} (hτ_mono : StrictMono τ)
    (hweak : ∀ ℓ : StrongDual ℂ (Lp ℂ 2 (expWeightMeasure volume (ψ 0))),
      Tendsto (fun j ↦ ℓ ((hα_mem 0 (τ j) (Nat.zero_le _)).toLp (α_seq (τ j)))) atTop (𝓝 (ℓ A_lim)))
    (m : ℕ) :
    IntegrableOn (fun z ↦ ‖(A_lim : ℂ → ℂ) z‖ ^ 2 * Real.exp (-ψ m z))
        (ball (0 : ℂ) ((m : ℝ) + 1)) volume ∧
      ∫ z in ball (0 : ℂ) ((m : ℝ) + 1), ‖(A_lim : ℂ → ℂ) z‖ ^ 2 * Real.exp (-ψ m z) ≤ C_bound := by
  let α : ℂ → ℂ := (A_lim : ℂ → ℂ); let ν₀ := expWeightMeasure volume (ψ 0)
  let B : Set ℂ := ball (0 : ℂ) ((m : ℝ) + 1); have hα_mem₀ : MemLp α 2 ν₀ := Lp.memLp A_lim
  obtain ⟨hα_meas, hα_int₀⟩ := (memLp_two_expWeightMeasure_iff (hψ_cont 0).measurable).1 hα_mem₀
  obtain ⟨Cm, hCm⟩ := (isCompact_closedBall (0 : ℂ) ((m : ℝ) + 1)).exists_bound_of_continuousOn
    ((hφ_cont 0).sub (hφ_cont m)).continuousOn
  have hdiff_le : ∀ z ∈ B, φ 0 z - φ m z ≤ Cm := fun z hz ↦
    (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hCm z (ball_subset_closedBall hz))
  have hexp_shift (z : ℂ) : Real.exp (φ 0 z - φ m z) * Real.exp (-ψ 0 z) = Real.exp (-ψ m z) := by
    rw [← Real.exp_add]; congr 1; rw [hψ_eq 0 z, hψ_eq m z]; ring
  have hint_B : IntegrableOn (fun z ↦ ‖α z‖ ^ 2 * Real.exp (-ψ m z)) B volume :=
    (hα_int₀.integrableOn.const_mul (Real.exp Cm)).mono' ((hα_meas.norm.pow 2).mul
      (Real.continuous_exp.comp (hψ_cont m).neg).aestronglyMeasurable).restrict (by
      filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le), ← hexp_shift z]
      linarith [mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (hdiff_le z hz))
        (mul_nonneg (sq_nonneg ‖α z‖) (Real.exp_pos (-ψ 0 z)).le)])
  let w : ℂ → ℂ := B.indicator fun z ↦ (Real.exp (φ 0 z - φ m z) : ℂ) * α z
  have hw_meas : AEStronglyMeasurable w volume := ((ofRealCLM.continuous.comp
    (Real.continuous_exp.comp ((hφ_cont 0).sub (hφ_cont m)))).aestronglyMeasurable.mul
      hα_meas).indicator measurableSet_ball
  have hw_mem : MemLp w 2 ν₀ := (memLp_two_expWeightMeasure_iff (hψ_cont 0).measurable).2 ⟨hw_meas,
    (hα_int₀.const_mul (Real.exp Cm ^ 2)).mono'
      ((hw_meas.norm.pow 2).mul (Real.continuous_exp.comp (hψ_cont 0).neg).aestronglyMeasurable)
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
        by_cases hz : z ∈ B
        · simp only [w, indicator_of_mem hz, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow]
          linarith [mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.2 (hdiff_le z hz)) 2)
            (mul_nonneg (sq_nonneg ‖α z‖) (Real.exp_pos (-ψ 0 z)).le)]
        · simp only [w, indicator_of_notMem hz, norm_zero, zero_pow two_ne_zero, zero_mul]
          exact mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le))⟩
  let W : Lp ℂ 2 ν₀ := hw_mem.toLp w; let J : ℝ := ∫ z in B, ‖α z‖ ^ 2 * Real.exp (-ψ m z)
  have hJ_nn : 0 ≤ J := setIntegral_nonneg measurableSet_ball fun z _ ↦
    mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hWA_eq : ‖⟪W, A_lim⟫_ℂ‖ = J := by
    rw [Lp.ext hα_mem₀.coeFn_toLp.symm, inner_toLp_expWeightMeasure (hψ_cont 0).measurable hw_mem,
      show (fun z ↦ conj (w z) * α z * (Real.exp (-ψ 0 z) : ℂ)) =
        fun z ↦ ofRealCLM (B.indicator (fun z ↦ ‖α z‖ ^ 2 * Real.exp (-ψ m z)) z) by
        ext z; by_cases hz : z ∈ B
        · simp only [w, indicator_of_mem hz, map_mul, conj_ofReal, ofRealCLM_apply, ofReal_mul]
          have hcm : conj (α z) * α z = ((‖α z‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.conj_mul', ofReal_pow]
          have hex : (Real.exp (φ 0 z - φ m z) : ℂ) * (Real.exp (-ψ 0 z) : ℂ) =
              (Real.exp (-ψ m z) : ℂ) := by rw [← ofReal_mul, hexp_shift]
          linear_combination ((Real.exp (φ 0 z - φ m z) : ℂ) * (Real.exp (-ψ 0 z) : ℂ)) * hcm +
            ((‖α z‖ ^ 2 : ℝ) : ℂ) * hex
        · simp [w, indicator_of_notMem hz],
      ofRealCLM.integral_comp_comm ((integrable_indicator_iff measurableSet_ball).2 hint_B),
      integral_indicator measurableSet_ball, ofRealCLM_apply, Complex.norm_real,
      Real.norm_of_nonneg hJ_nn]
  let v : ℂ → ℂ := B.indicator α
  have hv_mem : MemLp v 2 (expWeightMeasure volume (ψ m)) :=
    (memLp_two_expWeightMeasure_iff (hψ_cont m).measurable).2
      ⟨hα_meas.indicator measurableSet_ball,
        ((integrable_indicator_iff measurableSet_ball).2 hint_B).congr (ae_of_all _ fun z ↦ by
          by_cases hz : z ∈ B <;> simp [v, B, hz])⟩
  have hv_norm_sq : ‖hv_mem.toLp v‖ ^ 2 = J := by
    rw [norm_toLp_expWeightMeasure_sq (hψ_cont m).measurable hv_mem]
    change ∫ z : ℂ, ‖v z‖ ^ 2 * Real.exp (-ψ m z) ∂volume =
      ∫ z in B, ‖α z‖ ^ 2 * Real.exp (-ψ m z) ∂volume
    rw [← integral_indicator measurableSet_ball]
    exact integral_congr_ae (ae_of_all _ fun z ↦ by by_cases hz : z ∈ B <;> simp [v, B, hz])
  have hJ_le_prod : J ≤ √J * √C_bound := by
    have hlim := (hweak (innerSL ℂ W)).norm; simp only [innerSL_apply_apply, hWA_eq] at hlim
    refine le_of_tendsto hlim ((eventually_ge_atTop m).mono fun j hj ↦ ?_)
    have hmj : m ≤ τ j := hj.trans (hτ_mono.id_le j)
    rw [show ⟪W, (hα_mem 0 (τ j) (Nat.zero_le _)).toLp (α_seq (τ j))⟫_ℂ =
        ⟪hv_mem.toLp v, (hα_mem m (τ j) hmj).toLp (α_seq (τ j))⟫_ℂ by
      rw [inner_toLp_expWeightMeasure (hψ_cont 0).measurable hw_mem _,
        inner_toLp_expWeightMeasure (hψ_cont m).measurable hv_mem _]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      by_cases hz : z ∈ B
      · simp only [w, v, indicator_of_mem hz, map_mul, conj_ofReal]
        have hex : (Real.exp (φ 0 z - φ m z) : ℂ) * (Real.exp (-ψ 0 z) : ℂ) =
            (Real.exp (-ψ m z) : ℂ) := by rw [← ofReal_mul, hexp_shift]
        linear_combination conj (α z) * α_seq (τ j) z * hex
      · simp [w, v, indicator_of_notMem hz]]
    have h1 : ‖hv_mem.toLp v‖ = √J := by rw [← Real.sqrt_sq (norm_nonneg _), hv_norm_sq]
    have h2 : ‖(hα_mem m (τ j) hmj).toLp (α_seq (τ j))‖ ≤ √C_bound := by
      rw [← Real.sqrt_sq (norm_nonneg _), norm_toLp_expWeightMeasure_sq (hψ_cont m).measurable]
      exact Real.sqrt_le_sqrt (hα_norm m (τ j) hmj)
    exact (norm_inner_le_norm _ _).trans
      (by rw [h1]; exact mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg J))
  refine ⟨hint_B, ?_⟩; change J ≤ C_bound
  rcases hJ_nn.eq_or_lt with h0 | hpos
  · rw [← h0]; exact hC_nn
  · have hrt_le : √J ≤ √C_bound :=
      le_of_mul_le_mul_left (by rwa [Real.mul_self_sqrt hJ_nn]) (Real.sqrt_pos.2 hpos)
    exact (Real.sq_sqrt hJ_nn).symm.trans_le
      ((pow_le_pow_left₀ (Real.sqrt_nonneg J) hrt_le 2).trans_eq (Real.sq_sqrt hC_nn))

/-- **Hörmander's 1D weighted `L²` `∂̄`-existence theorem for general `EReal` subharmonic weights**
(Hörmander, *Notions of Convexity*, Theorem 4.2.1).
For any `EReal`-valued plurisubharmonic weight `u` on `Set.univ ⊆ ℂ` not identically `⊥` and any
locally integrable `g : ℂ → ℂ` with `∫ ‖g z‖² e^{-(u z).toReal} < ∞`, there exists a distributional
solution `α` of `∂̄α = g` on `ℂ` with `∫ ‖α z‖² / (1 + ‖z‖²)² e^{-u} ≤ 2⁻¹ * ∫ ‖g z‖² e^{-u}`. -/
theorem exists_hasWeakDelBar1D_hormander_l2_subharmonic {u : ℂ → EReal}
    (hu : IsPlurisubharmonicOn u Set.univ) (hne : ∃ z₀, u z₀ ≠ ⊥) {g : ℂ → ℂ}
    (hg_loc : LocallyIntegrable g volume)
    (hg_int : Integrable (fun z ↦ ‖g z‖ ^ 2 * Real.exp (-(u z).toReal)) volume) :
    ∃ α : ℂ → ℂ, HasWeakDelBar1D α g ∧
      Integrable (fun z ↦ ‖α z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ 2 * Real.exp (-(u z).toReal)) volume ∧
      ∫ z : ℂ, ‖α z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ 2 * Real.exp (-(u z).toReal) ≤
        2⁻¹ * ∫ z : ℂ, ‖g z‖ ^ 2 * Real.exp (-(u z).toReal) := by
  obtain ⟨U, hU_sm, hU_psh, hU_ge, hU_mono, hU_lim⟩ :=
    exists_contDiff_subharmonic_mollification hu hne
  let φ : ℕ → ℂ → ℝ := fun k ↦ U ((k : ℝ) + 1)⁻¹
  have hφ_sm (k : ℕ) : ContDiff ℝ ∞ (φ k) := hU_sm _ (by positivity)
  have hφ_anti {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (z : ℂ) : φ k₂ z ≤ φ k₁ z :=
    hU_mono _ _ (by positivity) (inv_anti₀ (by positivity) (by gcongr)) z
  have hae_ne : ∀ᵐ z ∂volume, u z ≠ ⊥ := hu.ae_ne_bot hne
  let I_g : ℝ := ∫ z : ℂ, ‖g z‖ ^ 2 * Real.exp (-(u z).toReal)
  have hIg_nn : 0 ≤ I_g := integral_nonneg fun z ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hstep (k : ℕ) : ∃ α_k : ℂ → ℂ, HasWeakDelBar1D α_k g ∧
      Integrable (fun z ↦ ‖α_k z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ 2 * Real.exp (-φ k z)) volume ∧
      ∫ z : ℂ, ‖α_k z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ 2 * Real.exp (-φ k z) ≤ 2⁻¹ * I_g := by
    have hle_ae : ∀ᵐ z ∂volume,
        ‖g z‖ ^ 2 * Real.exp (-φ k z) ≤ ‖g z‖ ^ 2 * Real.exp (-(u z).toReal) := by
      filter_upwards [hae_ne] with z hz
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg (EReal.coe_le_coe_iff.1
        ((EReal.coe_toReal (hu.ne_top (mem_univ z)) hz).trans_le (hU_ge _ (by positivity) z)))))
        (sq_nonneg _)
    have hgk_int : Integrable (fun z ↦ ‖g z‖ ^ 2 * Real.exp (-φ k z)) volume :=
      hg_int.mono' ((hg_loc.aestronglyMeasurable.norm.pow 2).mul
        (Real.continuous_exp.comp (hφ_sm k).continuous.neg).aestronglyMeasurable)
        (hle_ae.mono fun z hz ↦ by
          rwa [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)])
    obtain ⟨α_k, hweak, hint, hle⟩ :=
      exists_smooth_approx_hormander_1d (hφ_sm k) (hU_psh _ (by positivity)) hg_loc hgk_int
    exact ⟨α_k, hweak, hint, hle.trans (mul_le_mul_of_nonneg_left
      (integral_mono_ae hgk_int hg_int hle_ae) (by norm_num))⟩
  choose α_seq hα_weak hα_int hα_le using hstep
  let ψ : ℕ → ℂ → ℝ := fun m z ↦ φ m z + 2 * Real.log (1 + ‖z‖ ^ 2)
  have hψ_cont (m : ℕ) : Continuous (ψ m) :=
    (hφ_sm m).continuous.add (continuous_const.mul
      ((continuous_const.add (continuous_norm.pow 2)).log fun z ↦
        (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg ‖z‖)).ne'))
  have hrew_w (m : ℕ) (p : ℂ → ℂ) (z : ℂ) :
      ‖p z‖ ^ 2 * Real.exp (-ψ m z) = ‖p z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ 2 * Real.exp (-φ m z) := by
    have hs : 0 < 1 + ‖z‖ ^ 2 := by positivity
    have hlog : Real.exp (-(2 * Real.log (1 + ‖z‖ ^ 2))) = ((1 + ‖z‖ ^ 2) ^ 2)⁻¹ := by
      rw [Real.exp_neg, two_mul, Real.exp_add, Real.exp_log hs, ← sq]
    dsimp only [ψ]; rw [neg_add, Real.exp_add, hlog, div_eq_mul_inv]; ring
  have hα_mem_m (m k : ℕ) (hmk : m ≤ k) :
      MemLp (α_seq k) 2 (expWeightMeasure volume (ψ m)) ∧
        ∫ z : ℂ, ‖α_seq k z‖ ^ 2 * Real.exp (-ψ m z) ≤ 2⁻¹ * I_g := by
    have hpt : ∀ z : ℂ, ‖α_seq k z‖ ^ 2 * Real.exp (-ψ m z) ≤
        ‖α_seq k z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ 2 * Real.exp (-φ k z) := fun z ↦ by
      rw [hrew_w m]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg (hφ_anti hmk z)))
        (div_nonneg (sq_nonneg _) (sq_nonneg _))
    have hint_m : Integrable (fun z ↦ ‖α_seq k z‖ ^ 2 * Real.exp (-ψ m z)) volume :=
      (hα_int k).mono' (((hα_weak k).1.aestronglyMeasurable.norm.pow 2).mul
        (Real.continuous_exp.comp (hψ_cont m).neg).aestronglyMeasurable)
        (ae_of_all _ fun z ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]; exact hpt z)
    exact ⟨(memLp_two_expWeightMeasure_iff (hψ_cont m).measurable).2
      ⟨(hα_weak k).1.aestronglyMeasurable, hint_m⟩,
      (integral_mono hint_m (hα_int k) hpt).trans (hα_le k)⟩
  let H₀ := Lp ℂ 2 (expWeightMeasure volume (ψ 0))
  let A : ℕ → H₀ := fun k ↦ (hα_mem_m 0 k (Nat.zero_le k)).1.toLp (α_seq k)
  obtain ⟨Aw, ⟨A_lim, -, rfl⟩, τ, hτ_mono, hτ_lim⟩ :=
    (TauCeti.isSeqCompact_toWeakSpace_of_isCompact (TauCeti.isCompact_toWeakSpace_closedBall
      (MeasureTheory.Lp.surjective_inclusionInDoubleDual (𝕜 := ℂ) (E := ℂ) (p := 2)
        (by norm_num) (by simp)) (0 : H₀) (√(2⁻¹ * I_g))))
      (fun k ↦ mem_image_of_mem _ (by
        rw [mem_closedBall_zero_iff, ← Real.sqrt_sq (norm_nonneg (A k))]
        exact Real.sqrt_le_sqrt (by
          rw [norm_toLp_expWeightMeasure_sq (hψ_cont 0).measurable]
          exact (hα_mem_m 0 k (Nat.zero_le k)).2)))
  have hweak (ℓ : StrongDual ℂ H₀) : Tendsto (fun j ↦ ℓ (A (τ j))) atTop (𝓝 (ℓ A_lim)) :=
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hτ_lim) ℓ
  let α : ℂ → ℂ := (A_lim : ℂ → ℂ)
  have hα_meas : AEStronglyMeasurable α volume :=
    ((memLp_two_expWeightMeasure_iff (hψ_cont 0).measurable).1 (Lp.memLp A_lim)).1
  have hinv_cont : Continuous fun z : ℂ ↦ ((1 + ‖z‖ ^ 2) ^ 2)⁻¹ :=
    ((continuous_const.add (continuous_norm.pow 2)).pow 2).inv₀ fun z ↦
      pow_ne_zero 2 (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg ‖z‖)).ne'
  have hdiv_meas : AEStronglyMeasurable (fun z : ℂ ↦ ‖α z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ 2) volume :=
    ((hα_meas.norm.pow 2).mul hinv_cont.aestronglyMeasurable).congr
      (ae_of_all _ fun z ↦ by simp only [Pi.mul_apply, Pi.pow_apply, div_eq_mul_inv])
  let F : ℕ → ℂ → ℝ≥0∞ := fun m z ↦ (ball (0 : ℂ) ((m : ℝ) + 1)).indicator
    (fun z ↦ ENNReal.ofReal (‖α z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ 2 * Real.exp (-φ m z))) z
  have hF_meas (m : ℕ) : AEMeasurable (F m) volume :=
    (hdiv_meas.mul (Real.continuous_exp.comp
      (hφ_sm m).continuous.neg).aestronglyMeasurable).aemeasurable.ennreal_ofReal.indicator
      measurableSet_ball
  have hF_mono_pt (z : ℂ) : Monotone fun m ↦ F m z := fun m₁ m₂ hm ↦ by
    by_cases hz₁ : z ∈ ball (0 : ℂ) ((m₁ : ℝ) + 1)
    · have hz₂ : z ∈ ball (0 : ℂ) ((m₂ : ℝ) + 1) := by
        rw [mem_ball] at hz₁ ⊢; exact hz₁.trans_le (by gcongr)
      simp only [F, indicator_of_mem hz₁, indicator_of_mem hz₂]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 (neg_le_neg (hφ_anti hm z))) (div_nonneg (sq_nonneg _) (sq_nonneg _)))
    · simp only [F, indicator_of_notMem hz₁, zero_le]
  have hF_sup : ∀ᵐ z ∂volume, (⨆ m : ℕ, F m z) =
      ENNReal.ofReal (‖α z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ 2 * Real.exp (-(u z).toReal)) := by
    filter_upwards [hae_ne] with z hz
    have hφ_lim : Tendsto (fun m ↦ φ m z) atTop (𝓝 (u z).toReal) :=
      EReal.tendsto_coe.1 ((EReal.coe_toReal (hu.ne_top (mem_univ z)) hz).symm ▸ hU_lim z)
    obtain ⟨N, hN⟩ := exists_nat_gt ‖z‖
    refine tendsto_nhds_unique (tendsto_atTop_iSup (hF_mono_pt z))
      ((ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_const_nhds.mul (Real.continuous_exp.continuousAt.tendsto.comp hφ_lim.neg))).congr'
        ((eventually_ge_atTop N).mono fun m hm ↦ ?_))
    have hzm : z ∈ ball (0 : ℂ) ((m : ℝ) + 1) := by
      rw [mem_ball_zero_iff]; linarith [hN, (Nat.cast_le (α := ℝ)).2 hm]
    simp only [F, indicator_of_mem hzm, Function.comp_apply]
  have hlint_le : ∫⁻ z : ℂ, ENNReal.ofReal
      (‖α z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ 2 * Real.exp (-(u z).toReal)) ∂volume ≤
      ENNReal.ofReal (2⁻¹ * I_g) := by
    rw [← lintegral_congr_ae hF_sup, lintegral_iSup' hF_meas (ae_of_all _ hF_mono_pt)]
    refine iSup_le fun m ↦ ?_
    obtain ⟨hint_B, hle_B⟩ := weakLimit_ball_l2_bound (fun k ↦ (hφ_sm k).continuous) hψ_cont
      (fun _ _ ↦ rfl) (mul_nonneg (by norm_num) hIg_nn)
      (fun k₁ k₂ hk ↦ (hα_mem_m k₁ k₂ hk).1) (fun k₁ k₂ hk ↦ (hα_mem_m k₁ k₂ hk).2)
      hτ_mono hweak m
    have hFm_eq : ∫⁻ z : ℂ, F m z ∂volume =
        ENNReal.ofReal (∫ z in ball (0 : ℂ) ((m : ℝ) + 1), ‖α z‖ ^ 2 * Real.exp (-ψ m z)) := by
      dsimp only [F]; rw [lintegral_indicator measurableSet_ball,
        ← ofReal_integral_eq_lintegral_ofReal (hint_B.congr (ae_of_all _ fun z ↦ hrew_w m α z))
          (ae_of_all _ fun z ↦ mul_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))
            (Real.exp_pos _).le)]
      congr 1; exact setIntegral_congr_fun measurableSet_ball fun z _ ↦ (hrew_w m α z).symm
    rw [hFm_eq]; exact ENNReal.ofReal_le_ofReal hle_B
  have hα_u_int : Integrable
      (fun z : ℂ ↦ ‖α z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ 2 * Real.exp (-(u z).toReal)) volume :=
    ⟨hdiv_meas.mul (Real.continuous_exp.measurable.comp
      (upperSemicontinuous_of_psh_univ hu).measurable.ereal_toReal.neg).aestronglyMeasurable, by
      rw [HasFiniteIntegral, show (fun z : ℂ ↦
          ‖‖α z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ 2 * Real.exp (-(u z).toReal)‖ₑ) =
        fun z ↦ ENNReal.ofReal (‖α z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ 2 * Real.exp (-(u z).toReal)) from
        funext fun z ↦ Real.eNorm_eq_ofReal
          (mul_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)) (Real.exp_pos _).le)]
      exact hlint_le.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨α, weakLimit_hasWeakDelBar1D (hψ_cont 0) hg_loc hα_weak
    (fun k ↦ (hα_mem_m 0 k (Nat.zero_le k)).1) hweak, hα_u_int, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num) hIg_nn),
    ofReal_integral_eq_lintegral_ofReal hα_u_int
      (ae_of_all _ fun z ↦ mul_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))
        (Real.exp_pos _).le)]
  exact hlint_le

/-- **Smooth classical Hörmander 1D weighted `L²` `∂̄`-existence theorem for general `EReal`
subharmonic weights.** For `g` smooth (`C^∞`), yields a `C^∞` pointwise solution `α` of `∂̄α = g`
with the same weighted `L²` integrability and `≤ 2⁻¹ * ∫ ‖g‖² e^{-u}` bound. -/
theorem exists_contDiff_hormander_l2_subharmonic {u : ℂ → EReal}
    (hu : IsPlurisubharmonicOn u Set.univ) (hne : ∃ z₀, u z₀ ≠ ⊥) {g : ℂ → ℂ}
    (hg_sm : ContDiff ℝ ∞ g)
    (hg_int : Integrable (fun z ↦ ‖g z‖ ^ 2 * Real.exp (-(u z).toReal)) volume) :
    ∃ α : ℂ → ℂ, ContDiff ℝ ∞ α ∧ (∀ z : ℂ, TauCeti.conjWirtingerDeriv α z 1 = g z) ∧
      Integrable (fun z ↦ ‖α z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ 2 * Real.exp (-(u z).toReal)) volume ∧
      ∫ z : ℂ, ‖α z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ 2 * Real.exp (-(u z).toReal) ≤
        2⁻¹ * ∫ z : ℂ, ‖g z‖ ^ 2 * Real.exp (-(u z).toReal) := by
  obtain ⟨α₀, hα₀_weak, hα₀_int, hα₀_le⟩ :=
    exists_hasWeakDelBar1D_hormander_l2_subharmonic hu hne hg_sm.continuous.locallyIntegrable hg_int
  obtain ⟨v, hv_sm, hv_dbar, hv_ae⟩ := exists_contDiffOn_ae_eq_of_hasWeakDelBarOn isOpen_univ
    (fun _ ↦ (hg_sm.comp fin1Cont.contDiff).contDiffOn)
    (isDelBarClosedOn_iff.2 fun _ _ i j ↦ Subsingleton.elim i j ▸ rfl)
    (hasWeakDelBar1D_iff_hasWeakDelBarOn_fin_one.1 hα₀_weak)
  let α : ℂ → ℂ := fun w ↦ v (fun _ ↦ w)
  have hae : α =ᵐ[volume] α₀ := by
    rw [Measure.restrict_univ] at hv_ae
    exact ((volume_preserving_funUnique (Fin 1) ℂ).symm fin1Meas).quasiMeasurePreserving.ae hv_ae
  have hae_w : (fun z : ℂ ↦ ‖α z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ 2 * Real.exp (-(u z).toReal)) =ᵐ[volume]
      fun z ↦ ‖α₀ z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ 2 * Real.exp (-(u z).toReal) :=
    hae.mono fun z hz ↦ by simp [hz]
  exact ⟨α, (contDiffOn_univ.1 hv_sm).comp fin1Cont.symm.contDiff, fun w ↦ by
    rw [conjWirtingerDeriv_funUnique_eq ((contDiffOn_univ.1 hv_sm).of_le (by simp)) w]
    exact hv_dbar (fun _ ↦ w) (mem_univ _) 0,
    hα₀_int.congr hae_w.symm, (integral_congr_ae hae_w).trans_le hα₀_le⟩

/-- **Hörmander's 1D weighted `L²` `∂̄`-existence theorem for real-valued subharmonic weights.** -/
theorem exists_hasWeakDelBar1D_hormander_l2_subharmonic_real {u : ℂ → ℝ}
    (hu : IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) Set.univ) {g : ℂ → ℂ}
    (hg_loc : LocallyIntegrable g volume)
    (hg_int : Integrable (fun z ↦ ‖g z‖ ^ 2 * Real.exp (-u z)) volume) :
    ∃ α : ℂ → ℂ, HasWeakDelBar1D α g ∧
      Integrable (fun z ↦ ‖α z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ 2 * Real.exp (-u z)) volume ∧
      ∫ z : ℂ, ‖α z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ 2 * Real.exp (-u z) ≤
        2⁻¹ * ∫ z : ℂ, ‖g z‖ ^ 2 * Real.exp (-u z) := by
  simpa only [EReal.toReal_coe] using
    exists_hasWeakDelBar1D_hormander_l2_subharmonic hu ⟨0, EReal.coe_ne_bot (u 0)⟩ hg_loc
      (by simpa only [EReal.toReal_coe] using hg_int)

/-- **Active singular-weight witness for Hörmander's 1D weighted `L²` `∂̄`-existence theorem.**
For `u(z) = ENNReal.log (ENNReal.ofReal ‖z‖)` (`u 0 = ⊥`) and a smooth compactly supported nonzero
`g` supported in `{z : ℂ | 1 < ‖z‖ ∧ ‖z‖ < 2}`, produces a nonzero smooth `α : ℂ → ℂ` solving
`∂̄α = g` pointwise with finite `u`-weighted `L²` norm and the Hörmander estimate. -/
theorem exists_contDiff_hormander_l2_subharmonic_log_norm_witness :
    let u : ℂ → EReal := fun z ↦ ENNReal.log (ENNReal.ofReal ‖z‖)
    u 0 = ⊥ ∧
      ∃ g α : ℂ → ℂ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ g ≠ 0 ∧
        (∀ z ∈ tsupport g, 1 < ‖z‖ ∧ ‖z‖ < 2) ∧ ContDiff ℝ ∞ α ∧ α ≠ 0 ∧
        (∀ z : ℂ, TauCeti.conjWirtingerDeriv α z 1 = g z) ∧
        Integrable (fun z ↦ ‖α z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ 2 * Real.exp (-(u z).toReal)) volume ∧
        ∫ z : ℂ, ‖α z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ 2 * Real.exp (-(u z).toReal) ≤
          2⁻¹ * ∫ z : ℂ, ‖g z‖ ^ 2 * Real.exp (-(u z).toReal) := by
  intro u
  have hu_psh : IsPlurisubharmonicOn u Set.univ :=
    isPlurisubharmonicOn_log_ofReal_norm isOpen_univ differentiableOn_id
  let c : ℂ := (3 / 2 : ℝ); let χ : ContDiffBump c := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  let g : ℂ → ℂ := fun z ↦ (χ z : ℂ)
  have hg_sm : ContDiff ℝ ∞ g := ofRealCLM.contDiff.comp χ.contDiff
  have hg_cpt : HasCompactSupport g := χ.hasCompactSupport.comp_left ofReal_zero
  have hgc : g c = 1 := by
    simp only [g, χ.one_of_mem_closedBall (mem_closedBall_self χ.rIn_pos.le), ofReal_one]
  have hsupp_sub : tsupport g ⊆ closedBall c (1 / 4) :=
    (tsupport_comp_subset ofReal_zero χ).trans (by simpa [χ] using χ.tsupport_eq.subset)
  have hsupp_ann : ∀ z ∈ tsupport g, 1 < ‖z‖ ∧ ‖z‖ < 2 := fun z hz ↦ by
    have hcb : ‖z - c‖ ≤ 1 / 4 := by simpa [mem_closedBall, dist_eq_norm] using hsupp_sub hz
    have hc_norm : ‖c‖ = 3 / 2 := by simp [c]
    have h1 : ‖c‖ - ‖z - c‖ ≤ ‖z‖ := by linarith [norm_sub_norm_le c z, norm_sub_rev c z]
    have h2 : ‖z‖ ≤ ‖c‖ + ‖z - c‖ := by
      have htri := norm_add_le (z - c) c; rw [sub_add_cancel] at htri; linarith
    constructor <;> linarith
  have hg_int : Integrable (fun z ↦ ‖g z‖ ^ 2 * Real.exp (-(u z).toReal)) volume := by
    refine ((hg_sm.continuous.norm.pow 2).integrable_of_hasCompactSupport
      (hg_cpt.norm.comp_left (zero_pow two_ne_zero))).mono'
      ((hg_sm.continuous.norm.pow 2).aestronglyMeasurable.mul (Real.continuous_exp.measurable.comp
        (upperSemicontinuous_of_psh_univ hu_psh).measurable.ereal_toReal.neg).aestronglyMeasurable)
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
    by_cases hz : z ∈ tsupport g
    · have hgt1 : 1 < ‖z‖ := (hsupp_ann z hz).1
      have hlog_nn : 0 ≤ (u z).toReal := by
        dsimp only [u]; rw [ENNReal.log_ofReal_of_pos (zero_lt_one.trans hgt1), EReal.toReal_coe]
        exact Real.log_nonneg hgt1.le
      exact mul_le_of_le_one_right (sq_nonneg _) (Real.exp_le_one_iff.2 (neg_nonpos.2 hlog_nn))
    · simp [image_eq_zero_of_notMem_tsupport hz]
  obtain ⟨α, hα_sm, hα_dbar, hα_int, hα_le⟩ :=
    exists_contDiff_hormander_l2_subharmonic hu_psh ⟨1, by simp [u]⟩ hg_sm hg_int
  refine ⟨by simp [u], g, α, hg_sm, hg_cpt, fun h0 ↦ one_ne_zero (hgc.symm.trans (congrFun h0 c)),
    hsupp_ann, hα_sm, fun h0 ↦ ?_, hα_dbar, hα_int, hα_le⟩
  have h1 := hα_dbar c
  rw [h0, hgc, show (0 : ℂ → ℂ) = fun _ ↦ (0 : ℂ) from rfl, TauCeti.conjWirtingerDeriv_apply] at h1
  simp at h1

end SingularHormander1D

end Complex
