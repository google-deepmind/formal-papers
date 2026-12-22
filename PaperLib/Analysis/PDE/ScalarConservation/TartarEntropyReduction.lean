/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.ScalarFluxNonlinearity
public import PaperLib.Analysis.PDE.ScalarLaxOleinik.KruzkovBridge

import PaperLib.Analysis.ConservationLaw.DivCurlLp
import PaperLib.Analysis.ConservationLaw.YoungMeasureCompactness
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.W1p.ContDiff
import TauCeti.Analysis.Sobolev.W1p.HolderEmbedding

/-!
# Tartar's Entropy Reduction and $L^1_{\mathrm{loc}}$ Compactness

Establishes Tartar's compensated-compactness entropy reduction for bounded entropy solutions of
genuinely nonlinear one-dimensional scalar conservation laws on $(0, \infty) \times \mathbb{R}$,
yielding strong $L^1_{\mathrm{loc}}$ compactness of uniformly bounded Kružkov entropy solution
sequences under standard Lean axioms.

## Main results

* `PaperLib.ScalarConservation.isDirac_of_tartar_kruzkov_commutation`: a compactly supported
  probability measure on $\mathbb{R}$ satisfying Tartar's commutation relation for all Kružkov
  entropy-flux pairs against a genuinely nonlinear continuous flux is a Dirac measure.
* `PaperLib.ScalarConservation.exists_subseq_tendsto_l1loc_of_interiorEntropy`: any uniformly
  $L^\infty$-bounded sequence of Kružkov entropy solutions on $(0, \infty) \times \mathbb{R}$ with
  genuinely nonlinear continuous flux admits an $L^1_{\mathrm{loc}}$-convergent subsequence whose
  limit is again an interior Kružkov entropy solution.

## References

* L. Tartar, "Compensated compactness and applications to partial differential equations", in
  *Nonlinear Analysis and Mechanics: Heriot-Watt Symposium*, Vol. IV, Research Notes in
  Mathematics, Vol. 39, Pitman, 1979.
* F. Murat, "Compacité par compensation", *Ann. Scuola Norm. Sup. Pisa Cl. Sci.* (4) **5** (1978),
  and "L'injection du cône positif de $H^{-1}$ dans $W^{-1,q}$ est compacte pour tout $q < 2$",
  *J. Math. Pures Appl.* (9) **60** (1981).
* C. M. Dafermos, *Hyperbolic Conservation Laws in Continuum Physics*, 4th ed., Springer, 2016.
-/

public section

noncomputable section

open ScalarConservation

namespace PaperLib.ScalarConservation

open Filter (Tendsto atTop)
open MeasureTheory
open ConservationLaw (HasWeakDivNegSobolevBound abs_planarWedge_le_norm_mul_norm
  exists_abs_integral_planarWedge_le_four hasWeakDivNegSobolevBound_iff planarWedge
  planarWedge_apply planarWedge_def planarWedge_skew planarWedge_smul_left planarWedge_smul_right
  planarWedge_sub_left planarWedge_sub_right)
open TauCeti.PDE (kruzkovFlux real_sign_mul_sub_eq_kruzkovFlux)
open TopologicalSpace (Opens)
open scoped BoundedContinuousFunction Convolution Distributions ENNReal Gradient
  InnerProductSpace NNReal Topology

/-! ### Part 1: Tartar Entropy Reduction for Compactly Supported Probability Measures -/

private lemma int_of_supp {σ : Measure ℝ} [IsFiniteMeasure σ] {R : ℝ}
    (hsupp : σ (Set.Icc (-R) R)ᶜ = 0) {g : ℝ → ℝ} (hg : Continuous g) : Integrable g σ :=
  let ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuousOn
  Integrable.mono' (integrable_const C) hg.aestronglyMeasurable ((ae_iff.mpr hsupp).mono hC)

private lemma integral_sub_eval_eq {σ : Measure ℝ} [IsProbabilityMeasure σ] {g : ℝ → ℝ}
    (hg : Integrable g σ) (k : ℝ) : (∫ y, g y ∂σ) - g k =
      (∫ y in Set.Ioi k, (g y - g k) ∂σ) - ∫ y in Set.Iio k, (g k - g y) ∂σ := by
  have hg' : Integrable (fun y ↦ g y - g k) σ := hg.sub (integrable_const (g k))
  have hs := integral_add_compl (measurableSet_Iic (a := k)) hg'
  rw [Set.compl_Iic, show Set.Iic k = Set.Iio k ∪ {k} by ext y; simp [le_iff_lt_or_eq],
    setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ (Set.mem_Iio.mp h1).ne h2)
      (measurableSet_singleton k) hg'.integrableOn hg'.integrableOn, integral_singleton,
    sub_self, smul_zero, add_zero, integral_sub hg (integrable_const _), integral_const,
    smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul, show
      ∫ y in Set.Iio k, (g y - g k) ∂σ = -∫ y in Set.Iio k, (g k - g y) ∂σ by
      rw [← integral_neg]; congr 1; ext; ring] at hs; linarith

private lemma pos_Iio_Ioi {σ : Measure ℝ} [IsProbabilityMeasure σ] {R : ℝ}
    (hsupp : σ (Set.Icc (-R) R)ᶜ = 0) (hne : σ ≠ Measure.dirac (∫ y : ℝ, y ∂σ)) :
    0 < σ (Set.Iio (∫ y : ℝ, y ∂σ)) ∧ 0 < σ (Set.Ioi (∫ y : ℝ, y ∂σ)) := by
  set uBar : ℝ := ∫ y : ℝ, y ∂σ
  have hcp : 0 < σ ({uBar}ᶜ) := pos_iff_ne_zero.mpr fun h0 ↦ hne <| by
    ext s hs; rw [Measure.dirac_apply' _ hs]; by_cases hu : uBar ∈ s
    · rw [Set.indicator_of_mem hu, Pi.one_apply, ← measure_univ (μ := σ),
        ← measure_add_measure_compl hs, measure_mono_null (Set.compl_subset_compl.mpr
          (Set.singleton_subset_iff.mpr hu)) h0, add_zero]
    · exact (measure_mono_null (Set.subset_compl_singleton_iff.mpr hu) h0).trans
        (Set.indicator_of_notMem hu _).symm
  have hid := int_of_supp hsupp continuous_id
  have hbal : ∫ y in Set.Iio uBar, (uBar - y) ∂σ = ∫ y in Set.Ioi uBar, (y - uBar) ∂σ := by
    have h1 := integral_sub_eval_eq (g := fun y : ℝ ↦ y) hid uBar; rw [sub_self] at h1; linarith
  have hle : σ ({uBar}ᶜ) ≤ σ (Set.Iio uBar) + σ (Set.Ioi uBar) := (measure_mono fun y _ ↦ by
    rcases lt_trichotomy y uBar with h | rfl | h <;> simp_all).trans (measure_union_le _ _)
  have h_null {s : Set ℝ} {g : ℝ → ℝ} (hs : MeasurableSet s) (hp : ∀ y ∈ s, 0 < g y)
      (hi : Integrable g σ) (h0 : ∫ y in s, g y ∂σ = 0) : σ s = 0 :=
    (congr_arg σ (by ext y; simp)).trans (ae_iff.mp (((ae_restrict_iff' hs).mp <|
      (setIntegral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_forall_mem hs fun y hy ↦ (hp y
        hy).le) hi.integrableOn).mp h0).mono fun y hy hm ↦ (hp y hm).ne' (hy hm)))
  refine ⟨pos_iff_ne_zero.mpr fun h0 ↦ ?_, pos_iff_ne_zero.mpr fun h0 ↦ ?_⟩ <;>
    rw [Measure.restrict_eq_zero.mpr h0, integral_zero_measure] at hbal
  · rw [h0, h_null measurableSet_Ioi (fun _ h ↦ sub_pos.mpr h) (hid.sub (integrable_const uBar))
      hbal.symm, add_zero] at hle; exact (hcp.trans_le hle).false
  · rw [h0, h_null measurableSet_Iio (fun _ h ↦ sub_pos.mpr h) ((integrable_const uBar).sub hid)
      hbal, zero_add] at hle; exact (hcp.trans_le hle).false

private lemma setInt_pos {σ : Measure ℝ} [IsFiniteMeasure σ] {s t : Set ℝ}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hst : s ⊆ t) {g : ℝ → ℝ}
    (hg : Integrable g σ) (ht_nn : ∀ y ∈ t, 0 ≤ g y) {c : ℝ} (hc : 0 < c)
    (hs_pos : 0 < σ.real s) (hcs : ∀ y ∈ s, c ≤ g y) : 0 < ∫ y in t, g y ∂σ := by
  have h1 := setIntegral_mono_on (integrableOn_const (hs := measure_ne_top σ _)) hg.integrableOn
    hs hcs; rw [setIntegral_const, smul_eq_mul, mul_comm] at h1
  have h2 := integral_mono_measure (Measure.restrict_mono hst le_rfl)
    (ae_restrict_of_forall_mem ht ht_nn) hg.integrableOn; linarith [mul_pos hc hs_pos]

/-- **Tartar's entropy reduction**: any compactly supported probability measure on `ℝ` satisfying
Tartar's commutation relation for all Kružkov entropy-flux pairs against a genuinely nonlinear
continuous flux `f` is the Dirac mass at its barycenter. -/
theorem isDirac_of_tartar_kruzkov_commutation
    {σ : Measure ℝ} [IsProbabilityMeasure σ] {R : ℝ}
    (hsupp : σ (Set.Icc (-R) R)ᶜ = 0)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_gn : GenuinelyNonlinear f)
    (hcomm : ∀ k₁ k₂ : ℝ, k₁ ≤ k₂ →
      (∫ y in Set.Iio k₁, (k₁ - y) ∂σ) * (∫ y in Set.Ioi k₂, (f y - f k₂) ∂σ) =
        (∫ y in Set.Ioi k₂, (y - k₂) ∂σ) * (∫ y in Set.Iio k₁, (f k₁ - f y) ∂σ)) :
    σ = Measure.dirac (∫ y : ℝ, y ∂σ) := by
  set uBar : ℝ := ∫ y : ℝ, y ∂σ; by_cases hdir : σ = Measure.dirac uBar; · exact hdir
  exfalso; obtain ⟨hIio_pos, hIoi_pos⟩ := pos_Iio_Ioi hsupp hdir
  have h_side {s : Set ℝ} {A : ℕ → Set ℝ} (hsub : s ⊆ ⋃ n, A n) (hs : 0 < σ s) :
      ∃ n, σ (A n) ≠ 0 := by_contra fun h ↦ hs.ne' <|
    measure_mono_null hsub (measure_iUnion_null (by push Not at h; exact h))
  obtain ⟨na, hna⟩ := h_side (A := fun n : ℕ ↦ Set.Iic (uBar - 1 / ((n : ℝ) + 1)))
    (fun _ hy ↦ Set.mem_iUnion.mpr ((exists_nat_one_div_lt (sub_pos.mpr hy)).imp
      fun _ _ ↦ Set.mem_Iic.mpr (by dsimp [uBar]; linarith))) hIio_pos
  obtain ⟨nb, hnb⟩ := h_side (A := fun n : ℕ ↦ Set.Ici (uBar + 1 / ((n : ℝ) + 1)))
    (fun _ hy ↦ Set.mem_iUnion.mpr ((exists_nat_one_div_lt (sub_pos.mpr hy)).imp
      fun _ _ ↦ Set.mem_Ici.mpr (by dsimp [uBar]; linarith))) hIoi_pos
  set a := uBar - 1 / ((na : ℝ) + 1); set b := uBar + 1 / ((nb : ℝ) + 1)
  have ha : a < uBar := by linarith [div_pos one_pos (by positivity : (0 : ℝ) < na + 1)]
  have hb : uBar < b := by linarith [div_pos one_pos (by positivity : (0 : ℝ) < nb + 1)]
  have hid := int_of_supp hsupp continuous_id; have hf_int := int_of_supp hsupp hf_cont
  let Φm k : ℝ := ∫ y in Set.Iio k, (k - y) ∂σ; let Φp k : ℝ := ∫ y in Set.Ioi k, (y - k) ∂σ
  let Ψm k : ℝ := ∫ y in Set.Iio k, (f k - f y) ∂σ; let Ψp k : ℝ := ∫ y in Set.Ioi k, (f y - f k) ∂σ
  have hΦm_pos k (hk : k ∈ Set.Ioo a b) : 0 < Φm k := setInt_pos measurableSet_Iic
    measurableSet_Iio (fun _ hy ↦ lt_of_le_of_lt hy hk.1) ((integrable_const k).sub hid)
    (fun _ hy ↦ sub_nonneg.mpr hy.le) (sub_pos.mpr hk.1)
    (ENNReal.toReal_pos hna (measure_ne_top σ _)) fun _ hy ↦ by linarith [Set.mem_Iic.mp hy]
  have hΦp_pos k (hk : k ∈ Set.Ioo a b) : 0 < Φp k := setInt_pos measurableSet_Ici
    measurableSet_Ioi (fun _ hy ↦ lt_of_lt_of_le hk.2 hy) (hid.sub (integrable_const k))
    (fun _ hy ↦ sub_nonneg.mpr hy.le) (sub_pos.mpr hk.2)
    (ENNReal.toReal_pos hnb (measure_ne_top σ _)) fun _ hy ↦ by linarith [Set.mem_Ici.mp hy]
  have hΦm_u := hΦm_pos uBar ⟨ha, hb⟩; have hΦp_u := hΦp_pos uBar ⟨ha, hb⟩
  let m : ℝ := Ψp uBar / Φp uBar; have hΨp_u : Ψp uBar = m * Φp uBar :=
    (div_mul_cancel₀ _ hΦp_u.ne').symm
  have hk_iff k (hk : k ∈ Set.Ioo a b) : Ψm k = m * Φm k ↔ Ψp k = m * Φp k := by
    have hc := hcomm k k le_rfl; change Φm k * Ψp k = Φp k * Ψm k at hc
    exact ⟨fun h ↦ mul_left_cancel₀ (hΦm_pos k hk).ne' (by rw [h] at hc; linear_combination hc),
      fun h ↦ mul_left_cancel₀ (hΦp_pos k hk).ne' (by rw [h] at hc; linear_combination -hc)⟩
  have hΨm_u : Ψm uBar = m * Φm uBar := (hk_iff uBar ⟨ha, hb⟩).mpr hΨp_u
  have hlin_Ioo k (hk : k ∈ Set.Ioo a b) : Ψp k = m * Φp k ∧ Ψm k = m * Φm k := by
    rcases le_total k uBar with hku | huk
    · have hc := hcomm k uBar hku; change Φm k * Ψp uBar = Φp uBar * Ψm k at hc; rw [hΨp_u] at hc
      have hm : Ψm k = m * Φm k := mul_left_cancel₀ hΦp_u.ne' (by linear_combination -hc)
      exact ⟨(hk_iff k hk).mp hm, hm⟩
    · have hc := hcomm uBar k huk; change Φm uBar * Ψp k = Φp k * Ψm uBar at hc; rw [hΨm_u] at hc
      have hp : Ψp k = m * Φp k := mul_left_cancel₀ hΦm_u.ne' (by linear_combination hc)
      exact ⟨hp, (hk_iff k hk).mpr hp⟩
  let c : ℝ := (∫ y : ℝ, f y ∂σ) - m * uBar
  have heq_Ioo : Set.EqOn f (fun x ↦ m * x + c) (Set.Ioo a b) := fun k hk ↦ by
    obtain ⟨h1, h2⟩ := hlin_Ioo k hk; have hd1 := integral_sub_eval_eq hf_int k
    have hd2 := integral_sub_eval_eq hid k; change (∫ y, f y ∂σ) - f k = Ψp k - Ψm k at hd1
    change uBar - k = Φp k - Φm k at hd2; rw [h1, h2] at hd1; dsimp [c]
    linear_combination -hd1 + m * hd2
  exact genuinelyNonlinear_iff.mp hf_gn a b (ha.trans hb) ⟨m, c, by
    rw [← closure_Ioo (ha.trans hb).ne]
    exact heq_Ioo.closure hf_cont ((continuous_const.mul continuous_id).add continuous_const)⟩

/-! ### Part 2: Compensated Compactness and $L^1_{\mathrm{loc}}$ Limit -/

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private def e0 : E2 := !₂[1, 0]

private def e1 : E2 := !₂[0, 1]

private lemma e01_val : e0 0 = 1 ∧ e0 1 = 0 ∧ e1 0 = 0 ∧ e1 1 = 1 := ⟨rfl, rfl, rfl, rfl⟩

private lemma meas_coord (i : Fin 2) : Measurable (fun x : E2 ↦ x i) :=
  (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).measurable

private lemma inner_e01 (v : E2) : ⟪e0, v⟫_ℝ = v 0 ∧ ⟪e1, v⟫_ℝ = v 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, e01_val]

private lemma inner_lin_left (a b : ℝ) (v : E2) : ⟪a • e0 + b • e1, v⟫_ℝ = a * v 0 + b * v 1 := by
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, (inner_e01 v).1, (inner_e01 v).2]

private lemma diffAt_cd {h : E2 → ℝ} (hh : ContDiff ℝ (⊤ : ℕ∞) h) (x : E2) :
    DifferentiableAt ℝ h x := hh.differentiable (by simp) x

private lemma cont_grad {h : E2 → ℝ} (hh : ContDiff ℝ (⊤ : ℕ∞) h) : Continuous (∇ h) :=
  (hh.of_le (by simp)).continuous_gradient one_ne_zero

private lemma cpt_grad {U : Opens E2} (η : 𝓓(U, ℝ)) :
    HasCompactSupport (∇ (η : E2 → ℝ)) := (η.hasCompactSupport.fderiv ℝ).comp_left (by simp)

private lemma bd_grad_supp {U : Opens E2} (η : 𝓓(U, ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ (∀ x, |η x| ≤ C) ∧ ∀ x, ‖∇ (η : E2 → ℝ) x‖ ≤ C :=
  (η.contDiff.of_le (by simp)).exists_abs_le_and_norm_gradient_le η.hasCompactSupport

private lemma grad_sub {f g : E2 → ℝ} {x : E2} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) : ∇ (fun y ↦ f y - g y) x = ∇ f x - ∇ g x := by
  rw [gradient, gradient, gradient, show (fun y ↦ f y - g y) = f - g from rfl,
    fderiv_sub hf hg, map_sub]

private lemma grad_add_smul {f g : E2 → ℝ} {a b : ℝ} {x : E2} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) : ∇ (fun y ↦ a * f y + b * g y) x = a • ∇ f x + b • ∇ g x := by
  simp only [gradient, show (fun y ↦ a * f y + b * g y) = (fun y ↦ a * f y) + fun y ↦ b * g y
    from rfl, fderiv_add (hf.const_mul a) (hg.const_mul b), fderiv_const_mul hf a,
    fderiv_const_mul hg b, map_add, map_smul]

private lemma grad_tsupport_zero {U : Opens E2} (η : 𝓓(U, ℝ)) {x : E2}
    (hx : x ∉ tsupport (η : E2 → ℝ)) :
    ∇ (η : E2 → ℝ) x = 0 := by rw [gradient, fderiv_eq_zero_of_notMem_tsupport hx, map_zero]

private lemma norm_inner_le_mul {a b : E2} {C₁ C₂ : ℝ} (h1 : ‖a‖ ≤ C₁) (h2 : ‖b‖ ≤ C₂)
    (hC : 0 ≤ C₁) : ‖⟪a, b⟫_ℝ‖ ≤ C₁ * C₂ := (Real.norm_eq_abs _).symm ▸
  (abs_real_inner_le_norm a b).trans (mul_le_mul h1 h2 (norm_nonneg b) hC)

private lemma norm_lin_comb_le {a₁ a₂ M : ℝ} (h1 : |a₁| ≤ M / 2) (h2 : |a₂| ≤ M / 2) :
    ‖a₁ • e0 + a₂ • e1‖ ≤ M := by
  have h01 : ‖e0‖ = 1 ∧ ‖e1‖ = 1 := by constructor <;> rw [← sq_eq_sq₀ (norm_nonneg _)
    zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] <;> simp [e01_val]
  exact (norm_add_le _ _).trans <| by
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, h01.1, h01.2]; linarith

private def e2 : E2 ≃L[ℝ] ℝ × ℝ where
  toFun p := (p 0, p 1); invFun q := !₂[q.1, q.2]
  left_inv p := by ext i; fin_cases i <;> rfl
  right_inv _ := by ext <;> rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  continuous_toFun := (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).prodMk
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)
  continuous_invFun := (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
    (continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_fst; exact continuous_snd])

private def e2Meas : E2 ≃ᵐ ℝ × ℝ := e2.toHomeomorph.toMeasurableEquiv

private lemma e2_mp : MeasurePreserving e2Meas volume volume :=
  (MeasureTheory.volume_preserving_piFinTwo _).comp (PiLp.volume_preserving_ofLp (Fin 2))

private def D : Set (ℝ × ℝ) := Set.Ioi (0 : ℝ) ×ˢ Set.univ

private def Ω : Opens E2 := ⟨e2 ⁻¹' D, (isOpen_Ioi.prod isOpen_univ).preimage e2.continuous⟩

private abbrev ΩS : Set E2 := (Ω : Set E2)

private abbrev TopE2 : Opens E2 := ⊤

private lemma e2_mp_Ω : MeasurePreserving e2Meas (volume.restrict ΩS) (volume.restrict D) :=
  e2_mp.restrict_preimage_emb e2Meas.measurableEmbedding D

private abbrev clampB (B y : ℝ) : ℝ := max (-B) (min B y)

private lemma abs_clampB_le {B : ℝ} (hB : 0 ≤ B) (y : ℝ) : |clampB B y| ≤ B :=
  abs_le.mpr ⟨le_max_left _ _, max_le (neg_le_self hB) (min_le_left _ _)⟩

private lemma clampB_eq_of_abs_le {B y : ℝ} (hy : |y| ≤ B) : clampB B y = y := by
  rw [abs_le] at hy; simp only [clampB, min_eq_right hy.2, max_eq_right hy.1]

private lemma measurable_clampB {α : Type*} [MeasurableSpace α] (B : ℝ) {g : α → ℝ}
    (hg : Measurable g) : Measurable (fun x ↦ clampB B (g x)) :=
  measurable_const.max (measurable_const.min hg)

private abbrev w14Norm (ζ : 𝓓(TopE2, ℝ)) : ℝ :=
  lpNorm (ζ : E2 → ℝ) 4 volume + lpNorm (fun x ↦ ∇ (ζ : E2 → ℝ) x) 4 volume

private lemma lpNorm_eq_restrict {G : Type*} [NormedAddCommGroup G] {g : E2 → G}
    (hg : ∀ x ∉ ΩS, g x = 0) : lpNorm g 4 volume = lpNorm g 4 (volume.restrict ΩS) := by
  rw [← toReal_eLpNorm, ← toReal_eLpNorm, ← eLpNorm_indicator_eq_eLpNorm_restrict
    Ω.isOpen.measurableSet.nullMeasurableSet]
  congr 2; ext x; by_cases hx : x ∈ ΩS <;> simp [hx, hg x]

private lemma intOn_of_bdd_supp {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {K s : Set α} (hK : μ K < ∞) (hKc : MeasurableSet K) {C : ℝ} {g : α → E}
    (hgm : AEStronglyMeasurable g μ) (hgs : ∀ x ∉ K, g x = 0) (hgb : ∀ x ∈ K, ‖g x‖ ≤ C) :
    IntegrableOn g s μ := by
  have hiK := Integrable.mono' (integrableOn_const (C := C) (hs := hK.ne))
    (hgm.mono_measure Measure.restrict_le_self) ((ae_restrict_mem hKc).mono hgb)
  rw [← show K.indicator g = g from funext fun x ↦ by by_cases hx : x ∈ K <;> simp [hx, hgs x]]
  exact ((integrable_indicator_iff hKc).mpr hiK).integrableOn

private lemma intOn_closedBall_of_bdd {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    [MeasureSpace E] [IsLocallyFiniteMeasure (volume : Measure E)] {g : E → ℝ}
    (hgm : AEStronglyMeasurable g volume) {C : ℝ} {p : E} {r : ℝ} (hgb : ∀ᵐ x ∂volume.restrict
      (Metric.closedBall p r), |g x| ≤ C) : IntegrableOn g (Metric.closedBall p r) volume :=
  Integrable.mono' (integrableOn_const (C := C)
      (hs := (isCompact_closedBall _ _).measure_lt_top.ne))
    (hgm.mono_measure Measure.restrict_le_self) (hgb.mono fun _ h ↦ by rwa [Real.norm_eq_abs])

private lemma int_eq_setInt_of_supp {s K : Set E2} (hs : MeasurableSet s) (hKs : K ⊆ s)
    {g : E2 → ℝ} (hg : ∀ x ∉ K, g x = 0) : ∫ x, g x = ∫ x in s, g x := by
  rw [← integral_indicator hs]; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  by_cases hx : x ∈ s <;> [simp [hx]; simp [hx, hg x fun hm ↦ hx (hKs hm)]]

private lemma int_supp_Ω {K : Set E2} (hK : K ⊆ ΩS) {g : E2 → ℝ} (hg : ∀ x ∉ K, g x = 0) :
    ∫ x, g x = ∫ x in ΩS, g x := int_eq_setInt_of_supp Ω.isOpen.measurableSet hK hg

private lemma abs_setInt_le_mul_vol {s : Set E2} (hs : volume s < ∞) {g : E2 → ℝ}
    (hg : IntegrableOn g s volume) {C : ℝ} (hC : ∀ᵐ x ∂volume.restrict s, |g x| ≤ C) :
    |∫ x in s, g x| ≤ C * volume.real s := (Real.norm_eq_abs _).symm ▸
  ((norm_integral_le_integral_norm _).trans <| integral_mono_ae hg.norm
    (integrableOn_const (C := C) (hs := hs.ne)) (hC.mono fun _ h ↦ by simpa using h)).trans_eq
    (by rw [setIntegral_const, smul_eq_mul, mul_comm])

private lemma intOn_inner_grad {U : Opens E2} {F : E2 → E2} {M : ℝ} (hM : 0 ≤ M)
    (hFm : Measurable F) (hFb : ∀ x, ‖F x‖ ≤ M) (η : 𝓓(U, ℝ)) (s : Set E2) :
    IntegrableOn (fun x : E2 ↦ ⟪F x, ∇ (η : E2 → ℝ) x⟫_ℝ) s volume :=
  let ⟨_, _, _, hηg⟩ := bd_grad_supp η
  intOn_of_bdd_supp η.hasCompactSupport.measure_lt_top η.hasCompactSupport.isClosed.measurableSet
    (hFm.aestronglyMeasurable.inner (cont_grad η.contDiff).measurable.aestronglyMeasurable)
    (fun _ hx ↦ by rw [grad_tsupport_zero η hx, inner_zero_right]) fun x _ ↦
      norm_inner_le_mul (hFb x) (hηg x) hM

private lemma intOn_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set α} {C : ℝ}
    {a d : α → ℝ} (ha : AEStronglyMeasurable a (μ.restrict s)) (hab : ∀ᵐ x ∂μ.restrict s, |a x| ≤ C)
    (hdi : IntegrableOn d s μ) : IntegrableOn (fun x ↦ a x * d x) s μ := Integrable.mono'
  (hdi.norm.const_mul C) (ha.mul hdi.aestronglyMeasurable) (hab.mono fun _ hx ↦ by
    rw [norm_mul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right hx (norm_nonneg _))

private lemma intOn_comp_mul {α : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set α}
    {B : ℝ} {g : ℝ → ℝ} (hg : Continuous g) {v : α → ℝ} (hvm : Measurable v)
    (hvb : ∀ x, |v x| ≤ B) {d : α → ℝ} (hd : IntegrableOn d s μ) :
    IntegrableOn (fun x ↦ g (v x) * d x) s μ :=
  let ⟨_, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuousOn
  intOn_mul_le (hg.measurable.comp hvm).aestronglyMeasurable (ae_of_all _ fun x ↦
    (Real.norm_eq_abs _).symm.trans_le (hC _ (abs_le.mp (hvb x)))) hd

private lemma measurable_planarWedge {A B : E2 → E2} (hA : Measurable A) (hB : Measurable B) :
    Measurable (fun x ↦ planarWedge (A x) (B x)) := by
  simp_rw [planarWedge_def]; exact (((meas_coord 0).comp hA).mul ((meas_coord 1).comp hB)).sub
    (((meas_coord 1).comp hA).mul ((meas_coord 0).comp hB))

private def toST (ζ : 𝓓(Ω, ℝ)) : ℝ × ℝ → ℝ := fun q ↦ ζ (e2.symm q)

private lemma nonneg_toST {ζ : 𝓓(Ω, ℝ)} (hζ : ∀ x, 0 ≤ ζ x) :
    IsNonnegSmoothCompactTestOn D (toST ζ) := by
  rw [isNonnegSmoothCompactTestOn_iff, isSmoothCompactTestOn_iff]
  have hsub : tsupport (toST ζ) ⊆ e2 '' tsupport (ζ : E2 → ℝ) := closure_minimal
    (fun q hq ↦ ⟨e2.symm q, subset_closure hq, e2.apply_symm_apply q⟩)
    (ζ.hasCompactSupport.image e2.continuous).isClosed
  exact ⟨⟨ζ.contDiff.comp e2.symm.contDiff, ζ.hasCompactSupport.comp_homeomorph
    e2.symm.toHomeomorph, hsub.trans (by rintro _ ⟨x, hx, rfl⟩; exact ζ.tsupport_subset hx)⟩,
    fun q ↦ hζ (e2.symm q)⟩

private lemma deriv_snd_eq_fderiv {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (p : ℝ × ℝ) :
    deriv (fun w ↦ φ (p.1, w)) p.2 = fderiv ℝ φ p (0, 1) :=
  ((hφ.differentiable one_ne_zero p).hasFDerivAt.comp_hasDerivAt p.2
    (hasDerivAt_iff_hasFDerivAt.mpr (((hasFDerivAt_const p.1 p.2).prodMk
      (hasDerivAt_id p.2)).congr_fderiv
        (ContinuousLinearMap.ext fun _ ↦ Prod.ext (by simp) (by simp))))).deriv

private lemma cont_deriv_fst {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) :
    Continuous (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (s, p.2)) p.1) := by
  simp_rw [deriv_fst_eq_fderiv hφ]; fun_prop

private lemma cont_deriv_snd {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) :
    Continuous (fun p : ℝ × ℝ ↦ deriv (fun w ↦ φ (p.1, w)) p.2) := by
  simp_rw [deriv_snd_eq_fderiv hφ]; fun_prop

private lemma deriv_toST (ζ : 𝓓(Ω, ℝ)) (x : E2) :
    deriv (fun s ↦ toST ζ (s, (e2 x).2)) (e2 x).1 = ∇ (ζ : E2 → ℝ) x 0 ∧
    deriv (fun y ↦ toST ζ ((e2 x).1, y)) (e2 x).2 = ∇ (ζ : E2 → ℝ) x 1 := by
  have hcd : ContDiff ℝ 1 (toST ζ) := (ζ.contDiff.comp e2.symm.contDiff).of_le (by simp)
  have hfd := (diffAt_cd ζ.contDiff (e2.symm (e2 x))).hasFDerivAt.comp (e2 x) e2.symm.hasFDerivAt
  rw [deriv_fst_eq_fderiv hcd (e2 x), deriv_snd_eq_fderiv hcd (e2 x),
    show toST ζ = (ζ : E2 → ℝ) ∘ e2.symm from rfl, hfd.fderiv]
  simp only [e2.symm_apply_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  change (fderiv ℝ (ζ : E2 → ℝ) x) e0 = ∇ (ζ : E2 → ℝ) x 0 ∧ (fderiv ℝ (ζ : E2 → ℝ) x) e1 =
    ∇ (ζ : E2 → ℝ) x 1; simp_rw [← inner_gradient_left]
  exact ⟨(real_inner_comm _ _).trans (inner_e01 _).1, (real_inner_comm _ _).trans (inner_e01 _).2⟩

private abbrev halfNeg (g : ℝ → ℝ) (k y : ℝ) : ℝ := if y < k then g k - g y else 0

private abbrev halfPos (g : ℝ → ℝ) (k y : ℝ) : ℝ := if k < y then g y - g k else 0

private lemma integral_halfNeg {σ : Measure ℝ} {g : ℝ → ℝ} (r : ℝ) :
    ∫ y : ℝ, halfNeg g r y ∂σ = ∫ y in Set.Iio r, (g r - g y) ∂σ := by
  rw [← integral_indicator measurableSet_Iio]; rfl

private lemma integral_halfPos {σ : Measure ℝ} {g : ℝ → ℝ} (r : ℝ) :
    ∫ y : ℝ, halfPos g r y ∂σ = ∫ y in Set.Ioi r, (g y - g r) ∂σ := by
  rw [← integral_indicator measurableSet_Ioi]; rfl

private lemma cont_if_lt_sub_prod {g : ℝ → ℝ} (hg : Continuous g) :
    Continuous (fun p : ℝ × ℝ ↦ if p.1 < p.2 then g p.2 - g p.1 else 0) := by
  rw [show (fun p : ℝ × ℝ ↦ if p.1 < p.2 then g p.2 - g p.1 else 0) = fun p ↦
      if p.1 ≤ p.2 then g p.2 - g p.1 else 0 from funext fun ⟨a, b⟩ ↦ by
    rcases lt_trichotomy a b with h | rfl | h <;>
      [simp [h, h.le]; simp; simp [not_lt_of_gt h, not_le_of_gt h]]]
  exact Continuous.if_le ((hg.comp continuous_snd).sub (hg.comp continuous_fst))
    continuous_const continuous_fst continuous_snd fun _ hp ↦ by simp [hp]

private lemma cont_halfNeg {g : ℝ → ℝ} (hg : Continuous g) (k : ℝ) : Continuous (halfNeg g k) :=
  (cont_if_lt_sub_prod hg).comp (continuous_id.prodMk continuous_const)

private lemma cont_halfPos {g : ℝ → ℝ} (hg : Continuous g) (k : ℝ) : Continuous (halfPos g k) :=
  (cont_if_lt_sub_prod hg).comp (continuous_const.prodMk continuous_id)

private lemma cont_kruzkovFlux {f : ℝ → ℝ} (hf : Continuous f) (k : ℝ) :
    Continuous (fun y ↦ kruzkovFlux f k y) := by
  rw [show (fun y ↦ kruzkovFlux f k y) = fun y ↦ halfPos f k y + halfNeg f k y from
    funext fun y ↦ by
      rw [← real_sign_mul_sub_eq_kruzkovFlux]; rcases lt_trichotomy y k with h | rfl | h <;>
        [simp [halfNeg, halfPos, h, not_lt_of_gt h, Real.sign_of_neg (sub_neg.mpr h)];
         simp [halfNeg, halfPos];
         simp [halfNeg, halfPos, h, not_lt_of_gt h, Real.sign_of_pos (sub_pos.mpr h)]]]
  exact (cont_halfPos hf k).add (cont_halfNeg hf k)

private structure WeakDivSeq (M : ℝ) where
  seq : ℕ → E2 → E2
  lim : E2 → E2
  meas : ∀ r, Measurable (seq r)
  lim_meas : Measurable lim
  bdd : ∀ r x, ‖seq r x‖ ≤ M
  lim_bdd : ∀ x, ‖lim x‖ ≤ M
  nonneg : ∀ r, ∀ θ : 𝓓(Ω, ℝ), (∀ x, 0 ≤ θ x) → 0 ≤ ∫ x in ΩS, ⟪seq r x, ∇ (θ : E2 → ℝ) x⟫_ℝ
  weak : ∀ h : E2 → E2, IntegrableOn h ΩS volume →
    Tendsto (fun r ↦ ∫ x in ΩS, ⟪seq r x, h x⟫_ℝ) atTop (𝓝 (∫ x in ΩS, ⟪lim x, h x⟫_ℝ))

private lemma halfEntropy_nonneg {f : ℝ → ℝ} (hf_cont : Continuous f) {B : ℝ} (hB : 0 ≤ B)
    {u : ℝ → ℝ → ℝ} (hu_meas : Measurable (Function.uncurry u))
    (hu_bdd : ∀ᵐ p ∂volume.restrict D, |u p.1 p.2| ≤ B)
    (hu_ent : TauCeti.PDE.SatisfiesKruzkovEntropy1DOn D f (Function.uncurry u))
    (k : ℝ) {ζ : 𝓓(Ω, ℝ)} (hζ : ∀ x, 0 ≤ ζ x) :
    (0 ≤ ∫ x in ΩS, ⟪halfNeg id k (clampB B (u (e2 x).1 (e2 x).2)) • e0 +
      halfNeg f k (clampB B (u (e2 x).1 (e2 x).2)) • e1, ∇ (ζ : E2 → ℝ) x⟫_ℝ) ∧
    (0 ≤ ∫ x in ΩS, ⟪halfPos id k (clampB B (u (e2 x).1 (e2 x).2)) • e0 +
      halfPos f k (clampB B (u (e2 x).1 (e2 x).2)) • e1, ∇ (ζ : E2 → ℝ) x⟫_ℝ) := by
  let φ := toST ζ; have hφ := nonneg_toST hζ; have hφ_sm := hφ.isSmoothCompactTestOn
  let dt (p : ℝ × ℝ) : ℝ := deriv (fun s ↦ φ (s, p.2)) p.1
  let dx (p : ℝ × ℝ) : ℝ := deriv (fun w ↦ φ (p.1, w)) p.2
  let vc (p : ℝ × ℝ) : ℝ := clampB B (u p.1 p.2); have hvc_m := measurable_clampB B hu_meas
  have hvc_b (p : ℝ × ℝ) : |vc p| ≤ B := abs_clampB_le hB _
  let hdt_i : IntegrableOn dt D volume := (integrable_deriv_t_smoothCompactTest hφ_sm).integrableOn
  let hdx_i : IntegrableOn dx D volume := (integrable_deriv_x_smoothCompactTest hφ_sm).integrableOn
  have hi_w : IntegrableOn (fun p ↦ vc p * dt p + f (vc p) * dx p) D volume :=
    (intOn_comp_mul continuous_id hvc_m hvc_b hdt_i).add (intOn_comp_mul hf_cont hvc_m hvc_b hdx_i)
  have hi_c (c d : ℝ) : IntegrableOn (fun p ↦ c * dt p + d * dx p) D volume :=
    (hdt_i.const_mul c).add (hdx_i.const_mul d)
  have hconst0 (c d : ℝ) : ∫ p in D, (c * dt p + d * dx p) = 0 := by
    rw [integral_add (hdt_i.const_mul c) (hdx_i.const_mul d), integral_const_mul,
      integral_const_mul, integral_deriv_t_smoothCompactTest_eq_zero hφ_sm,
      integral_deriv_x_smoothCompactTest_eq_zero hφ_sm]; ring
  have hent_vc (k0 : ℝ) : 0 ≤ ∫ p in D, (|vc p - k0| * dt p + kruzkovFlux f k0 (vc p) * dx p) :=
    (hu_ent.entropy_ineq k0 hφ).trans_eq <| integral_congr_ae
      ((hu_bdd.mono fun _ ↦ clampB_eq_of_abs_le).mono fun p hp ↦ by
        change |u p.1 p.2 - k0| * dt p + kruzkovFlux f k0 (u p.1 p.2) * dx p = _
        dsimp only [vc]; rw [hp])
  have h_pm (k0 sgn : ℝ) (hk0 : ∀ y ∈ Set.Icc (-B) B, |y - k0| = sgn * (y - k0) ∧
        kruzkovFlux f k0 y = sgn * (f y - f k0)) :
      0 ≤ sgn * ∫ p in D, (vc p * dt p + f (vc p) * dx p) := by
    refine (hent_vc k0).trans_eq ?_; rw [← integral_const_mul sgn, ← sub_zero (∫ p in D, sgn *
      (vc p * dt p + f (vc p) * dx p)), ← hconst0 (sgn * k0) (sgn * f k0), ← integral_sub
      (hi_w.const_mul sgn) (hi_c (sgn * k0) (sgn * f k0))]
    exact integral_congr_ae (ae_of_all _ fun p ↦ by
      obtain ⟨h1, h2⟩ := hk0 (vc p) (abs_le.mp (hvc_b p)); dsimp only; rw [h1, h2]; ring)
  have hweak0 : ∫ p in D, ((vc p - k) * dt p + (f (vc p) - f k) * dx p) = 0 := by
    have h_up := h_pm (B + 1) (-1) fun y hy ↦ ⟨by rw [abs_of_neg (by linarith [hy.2])]; ring,
      by rw [← real_sign_mul_sub_eq_kruzkovFlux, Real.sign_of_neg (by linarith [hy.2])]⟩
    have h_lo := h_pm (-(B + 1)) 1 fun y hy ↦ ⟨by rw [abs_of_pos (by linarith [hy.1])]; ring,
      by rw [← real_sign_mul_sub_eq_kruzkovFlux, Real.sign_of_pos (by linarith [hy.1])]⟩
    rw [show (fun p ↦ (vc p - k) * dt p + (f (vc p) - f k) * dx p) = fun p ↦
        (vc p * dt p + f (vc p) * dx p) - (k * dt p + f k * dx p) from funext fun _ ↦ by ring,
      integral_sub hi_w (hi_c k (f k)), hconst0 k (f k), sub_zero]; linarith
  have hi_entk : IntegrableOn (fun p ↦ |vc p - k| * dt p + kruzkovFlux f k (vc p) * dx p)
      D volume := (intOn_comp_mul (continuous_id.sub (continuous_const (y := k))).abs
    hvc_m hvc_b hdt_i).add (intOn_comp_mul (cont_kruzkovFlux hf_cont k) hvc_m hvc_b hdx_i)
  have hi_wk : IntegrableOn (fun p ↦ (vc p - k) * dt p + (f (vc p) - f k) * dx p) D volume :=
    (hi_w.sub (hi_c k (f k))).congr_fun (fun _ _ ↦ by dsimp; ring)
      (isOpen_Ioi.prod isOpen_univ).measurableSet
  have hsplit (sgn : ℝ) (e1_fn e2_fn : ℝ → ℝ) (he1 : Continuous e1_fn) (he2 : Continuous e2_fn)
      (h1 : ∀ y, |y - k| + sgn * (y - k) = 2 * e1_fn y)
      (h2 : ∀ y, kruzkovFlux f k y + sgn * (f y - f k) = 2 * e2_fn y) :
      0 ≤ ∫ x in ΩS, ⟪e1_fn (vc (e2 x)) • e0 + e2_fn (vc (e2 x)) • e1, ∇ (ζ : E2 → ℝ) x⟫_ℝ := by
    have hD : 0 ≤ ∫ p in D, (e1_fn (vc p) * dt p + e2_fn (vc p) * dx p) := by
      have hsum : 2 * ∫ p in D, (e1_fn (vc p) * dt p + e2_fn (vc p) * dx p) =
          (∫ p in D, (|vc p - k| * dt p + kruzkovFlux f k (vc p) * dx p)) +
          sgn * ∫ p in D, ((vc p - k) * dt p + (f (vc p) - f k) * dx p) := by
        rw [← integral_const_mul sgn, ← integral_add hi_entk (hi_wk.const_mul sgn), ←
          integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun p ↦ by
            linear_combination -(h1 (vc p)) * dt p - (h2 (vc p)) * dx p)
      have hent := hent_vc k; rw [hweak0, mul_zero, add_zero] at hsum; linarith
    rw [← e2_mp_Ω.map_eq, integral_map e2Meas.measurable.aemeasurable (by
      rw [e2_mp_Ω.map_eq]; exact ((intOn_comp_mul he1 hvc_m hvc_b hdt_i).add
        (intOn_comp_mul he2 hvc_m hvc_b hdx_i)).aestronglyMeasurable)] at hD
    refine hD.trans_eq (integral_congr_ae (ae_of_all _ fun x ↦ ?_))
    obtain ⟨hd0, hd1⟩ := deriv_toST ζ x; dsimp [dt, dx, φ]
    rw [show e2Meas x = e2 x from rfl, hd0, hd1, inner_lin_left]
  have halg (y : ℝ) : (|y - k| + (-1) * (y - k) = 2 * halfNeg id k y) ∧
      (kruzkovFlux f k y + (-1) * (f y - f k) = 2 * halfNeg f k y) ∧
      (|y - k| + 1 * (y - k) = 2 * halfPos id k y) ∧
      (kruzkovFlux f k y + 1 * (f y - f k) = 2 * halfPos f k y) := by
    rw [← real_sign_mul_sub_eq_kruzkovFlux]; rcases lt_trichotomy y k with h | rfl | h <;>
      [simp only [halfNeg, halfPos, id, h, ↓reduceIte, h.not_gt, abs_of_neg (sub_neg.mpr h),
        Real.sign_of_neg (sub_neg.mpr h)]; simp [halfNeg, halfPos];
       simp only [halfNeg, halfPos, id, h, ↓reduceIte, h.not_gt, abs_of_pos (sub_pos.mpr h),
        Real.sign_of_pos (sub_pos.mpr h)]] <;> exact ⟨by ring, by ring, by ring, by ring⟩
  exact ⟨hsplit (-1) (halfNeg id k) (halfNeg f k) (cont_halfNeg continuous_id k)
      (cont_halfNeg hf_cont k) (fun y ↦ (halg y).1) (fun y ↦ (halg y).2.1),
    hsplit 1 (halfPos id k) (halfPos f k) (cont_halfPos continuous_id k) (cont_halfPos hf_cont k)
      (fun y ↦ (halg y).2.2.1) (fun y ↦ (halg y).2.2.2)⟩

private lemma orderZero_bound {M : ℝ} (hM : 0 ≤ M) (G : WeakDivSeq M) (φ : 𝓓(Ω, ℝ)) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ r : ℕ, ∀ ψ : 𝓓(TopE2, ℝ), ∀ S : ℝ, 0 ≤ S → (∀ x, |ψ x| ≤ S) →
      |∫ x : E2, ⟪φ x • (G.seq r x - G.lim x), ∇ (ψ : E2 → ℝ) x⟫_ℝ| ≤ C₀ * S := by
  classical
  let K' : Set E2 := tsupport (φ : E2 → ℝ); have hK' := φ.hasCompactSupport
  have hK'Ω : K' ⊆ ΩS := φ.tsupport_subset
  obtain ⟨χ_fn, hχ_cd, hχ_range, hχ_one, hχ_cpt, hχ_ts⟩ :=
    hK'.exists_contDiff_cutoff Ω.isOpen hK'Ω
  let χ : 𝓓(Ω, ℝ) := ⟨χ_fn, hχ_cd, hχ_cpt, hχ_ts⟩
  obtain ⟨M_φ, hM_φ_nn, hφ_bdd, hgradφ_bdd⟩ := bd_grad_supp φ
  let C_χ : ℝ := M * ∫ x in tsupport (χ : E2 → ℝ), ‖∇ (χ : E2 → ℝ) x‖
  have hC_χ_nn : 0 ≤ C_χ := mul_nonneg hM (integral_nonneg fun _ ↦ norm_nonneg _)
  refine ⟨2 * (C_χ * M_φ) + 2 * M * M_φ * volume.real K', by positivity, fun r ψ S hS hψS ↦ ?_⟩
  let w : 𝓓(Ω, ℝ) := ⟨fun x ↦ φ x * ψ x, φ.contDiff.mul ψ.contDiff, hK'.mul_right,
    (tsupport_mul_subset_left (f := (φ : E2 → ℝ)) (g := (ψ : E2 → ℝ))).trans hK'Ω⟩
  let S_w : ℝ := M_φ * S; have hS_w_nn : 0 ≤ S_w := mul_nonneg hM_φ_nn hS
  have hw_bdd (x : E2) : |w x| ≤ S_w :=
    (abs_mul _ _).trans_le (mul_le_mul (hφ_bdd x) (hψS x) (abs_nonneg _) hM_φ_nn)
  have hχ_bound (r' : ℕ) : |∫ x in ΩS, ⟪G.seq r' x, ∇ (χ : E2 → ℝ) x⟫_ℝ| ≤ C_χ := by
    rw [← int_supp_Ω hχ_ts (fun _ hx ↦ by rw [grad_tsupport_zero χ hx, inner_zero_right]),
      int_eq_setInt_of_supp χ.hasCompactSupport.isClosed.measurableSet Set.Subset.rfl
        (fun _ hx ↦ by rw [grad_tsupport_zero χ hx, inner_zero_right]), ← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans <| (integral_mono (IntegrableOn.mono_set
      (intOn_inner_grad hM (G.meas r') (G.bdd r') χ _) hχ_ts).norm (((cont_grad
      χ.contDiff).norm.continuousOn.integrableOn_compact χ.hasCompactSupport).const_mul M)
      fun x ↦ norm_inner_le_mul (G.bdd r' x) le_rfl hM).trans_eq (integral_const_mul _ _)
  have hw_Gr (r' : ℕ) : |∫ x in ΩS, ⟪G.seq r' x, ∇ (w : E2 → ℝ) x⟫_ℝ| ≤ C_χ * M_φ * S := by
    have hpm (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) : 0 ≤ S_w * (∫ x in ΩS, ⟪G.seq r' x,
        ∇ (χ : E2 → ℝ) x⟫_ℝ) + sgn * ∫ x in ΩS, ⟪G.seq r' x, ∇ (w : E2 → ℝ) x⟫_ℝ := by
      have hnn := G.nonneg r' (S_w • χ + sgn • w) fun x ↦ by
        change 0 ≤ S_w * χ x + sgn * w x; by_cases hx : x ∈ K'
        · rw [show χ x = 1 from interior_subset (hχ_one hx), mul_one]
          rcases hsgn with rfl | rfl <;> linarith [abs_le.mp (hw_bdd x)]
        · rw [show w x = 0 by change φ x * ψ x = 0; rw [eq_zero_of_notMem_tsupport hx, zero_mul],
            mul_zero, add_zero]; exact mul_nonneg hS_w_nn (hχ_range ⟨x, rfl⟩).1
      rw [← integral_const_mul S_w, ← integral_const_mul sgn, ← integral_add
          ((intOn_inner_grad hM (G.meas r') (G.bdd r') χ _).const_mul S_w)
          ((intOn_inner_grad hM (G.meas r') (G.bdd r') w _).const_mul sgn)]
      exact hnn.trans_eq (integral_congr_ae (ae_of_all _ fun x ↦ by
        dsimp; rw [show ((S_w • χ + sgn • w : 𝓓(Ω, ℝ)) : E2 → ℝ) = fun y ↦ S_w * χ y + sgn * w y
            from rfl, grad_add_smul (diffAt_cd χ.contDiff x) (diffAt_cd w.contDiff x),
          inner_add_right, real_inner_smul_right, real_inner_smul_right]))
    exact (abs_le.mpr ⟨by linarith [hpm 1 (Or.inl rfl)], by linarith [hpm (-1) (Or.inr rfl)]⟩).trans
      ((mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hχ_bound r')) hS_w_nn).trans_eq
        (by dsimp [S_w]; ring))
  have hw_G₀ : |∫ x in ΩS, ⟪G.lim x, ∇ (w : E2 → ℝ) x⟫_ℝ| ≤ C_χ * M_φ * S := le_of_tendsto
    (G.weak (fun x ↦ ∇ (w : E2 → ℝ) x) ((cont_grad w.contDiff).integrable_of_hasCompactSupport
      (cpt_grad w)).integrableOn).abs (Filter.Eventually.of_forall hw_Gr)
  have hgrad_split (x : E2) :
      φ x • ∇ (ψ : E2 → ℝ) x = ∇ (w : E2 → ℝ) x - ψ x • ∇ (φ : E2 → ℝ) x := by
    have hmul : HasGradientAt (w : E2 → ℝ) (φ x • ∇ (ψ : E2 → ℝ) x + ψ x • ∇ (φ : E2 → ℝ) x) x := by
      rw [hasGradientAt_iff_hasFDerivAt, map_add, map_smul, map_smul]
      exact (hasGradientAt_iff_hasFDerivAt.mp (diffAt_cd φ.contDiff x).hasGradientAt).fun_mul
        (hasGradientAt_iff_hasFDerivAt.mp (diffAt_cd ψ.contDiff x).hasGradientAt)
    rw [hmul.gradient]; abel
  have hi_Grw := intOn_inner_grad hM (G.meas r) (G.bdd r) w ΩS
  have hi_G₀w := intOn_inner_grad hM G.lim_meas G.lim_bdd w ΩS
  have hrem_pt (x : E2) : |ψ x * ⟪G.seq r x - G.lim x, ∇ (φ : E2 → ℝ) x⟫_ℝ| ≤
      S * (2 * M * M_φ) := (abs_mul _ _).trans_le <| mul_le_mul (hψS x)
    ((abs_real_inner_le_norm _ _).trans (mul_le_mul ((norm_sub_le _ _).trans
      ((add_le_add (G.bdd r x) (G.lim_bdd x)).trans_eq (by ring))) (hgradφ_bdd x)
      (norm_nonneg _) (by positivity))) (abs_nonneg _) hS
  have hi_rem : IntegrableOn (fun x : E2 ↦ ψ x * ⟪G.seq r x - G.lim x, ∇ (φ : E2 → ℝ) x⟫_ℝ)
      ΩS volume := intOn_of_bdd_supp hK'.measure_lt_top hK'.isClosed.measurableSet
    (C := S * (2 * M * M_φ)) (ψ.continuous.measurable.aestronglyMeasurable.mul
      (((G.meas r).sub G.lim_meas).aestronglyMeasurable.inner
        (cont_grad φ.contDiff).measurable.aestronglyMeasurable))
    (fun _ hx ↦ by rw [grad_tsupport_zero φ hx, inner_zero_right, mul_zero])
    fun x _ ↦ (Real.norm_eq_abs _).symm.trans_le (hrem_pt x)
  have hmain_eq : ∫ x : E2, ⟪φ x • (G.seq r x - G.lim x), ∇ (ψ : E2 → ℝ) x⟫_ℝ =
      (∫ x in ΩS, ⟪G.seq r x, ∇ (w : E2 → ℝ) x⟫_ℝ) - (∫ x in ΩS, ⟪G.lim x, ∇ (w : E2 → ℝ) x⟫_ℝ) -
        ∫ x in K', ψ x * ⟪G.seq r x - G.lim x, ∇ (φ : E2 → ℝ) x⟫_ℝ := by
    have hi_diff : IntegrableOn (fun x ↦
        ⟪G.seq r x, ∇ (w : E2 → ℝ) x⟫_ℝ - ⟪G.lim x, ∇ (w : E2 → ℝ) x⟫_ℝ) ΩS volume :=
      hi_Grw.sub hi_G₀w
    rw [int_supp_Ω hK'Ω (fun x hx ↦ by simp [eq_zero_of_notMem_tsupport hx]),
      ← int_eq_setInt_of_supp hK'.isClosed.measurableSet Set.Subset.rfl
        (fun _ hx ↦ by rw [grad_tsupport_zero φ hx, inner_zero_right, mul_zero]),
      int_supp_Ω hK'Ω (fun _ hx ↦ by rw [grad_tsupport_zero φ hx, inner_zero_right, mul_zero]),
      ← integral_sub hi_Grw hi_G₀w, ← integral_sub hi_diff hi_rem]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp; rw [real_inner_smul_left, ← real_inner_smul_right, hgrad_split x, inner_sub_right,
      real_inner_smul_right]; simp_rw [inner_sub_left]
  have hrem_bound := (abs_setInt_le_mul_vol hK'.measure_lt_top (IntegrableOn.mono_set hi_rem hK'Ω)
    (ae_of_all _ hrem_pt)).trans_eq (by ring : S * (2 * M * M_φ) * volume.real K' =
      2 * M * M_φ * volume.real K' * S)
  rw [hmain_eq]; exact ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (hw_Gr r)
    hw_G₀)) hrem_bound)).trans_eq (by ring)

private lemma hp4_lt : (Module.finrank ℝ E2 : ℝ≥0) < (4 : ℝ≥0) := by
  rw [finrank_euclideanSpace_fin]; norm_num

private lemma fact14 : Fact (1 ≤ ((4 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩

private def morreyC : ℝ :=
  have := fact14; ‖TauCeti.W1p.morreyEmbedding (mu := (volume : Measure E2)) hp4_lt‖

private lemma morreyC_nonneg : 0 ≤ morreyC :=
  have := fact14; norm_nonneg (TauCeti.W1p.morreyEmbedding (mu := (volume : Measure E2)) hp4_lt)

private lemma morrey_holder (ζ : 𝓓(TopE2, ℝ)) (hζ_norm : w14Norm ζ ≤ 1) :
    (∀ x : E2, |ζ x| ≤ morreyC) ∧ ∀ x y : E2, |ζ x - ζ y| ≤ morreyC * dist x y ^ (1 / 2 : ℝ) := by
  have := fact14; have hα : ((1 - (Module.finrank ℝ E2 : ℝ≥0) / (4 : ℝ≥0) : ℝ≥0) : ℝ) = 1 / 2 :=
    by rw [NNReal.coe_sub (by rw [finrank_euclideanSpace_fin]; norm_num)]; simp; norm_num
  obtain ⟨v, hv_val, _, hv_nv, hv_ng⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_hasCompactSupport (mu := (volume : Measure E2))
      (p := ((4 : ℝ≥0) : ℝ≥0∞)) (ζ.contDiff.of_le (by simp)) ζ.hasCompactSupport
  have hv_le : ‖v‖ ≤ 1 := (TauCeti.W1p.norm_le_norm_value_add_norm_gradient v).trans <| by
    rw [hv_nv, hv_ng]; simpa [w14Norm, toReal_eLpNorm] using hζ_norm
  let H := TauCeti.W1p.morreyEmbedding (mu := (volume : Measure E2)) hp4_lt v
  have hH_norm : ‖H‖ ≤ morreyC := ((TauCeti.W1p.morreyEmbedding (mu := (volume : Measure E2))
    hp4_lt).le_opNorm v).trans (mul_le_of_le_one_right morreyC_nonneg hv_le)
  have hH_eq (x : E2) : H x = ζ x := by rw [TauCeti.W1p.morreyEmbedding_apply_apply,
    TauCeti.W1p.morreyRepresentative_eq_of_ae_eq v hp4_lt ζ.continuous hv_val]
  refine ⟨fun x ↦ by rw [← hH_eq x, ← Real.norm_eq_abs]; exact (H.norm_apply_le x).trans hH_norm,
    fun x y ↦ ?_⟩
  have hed := H.holderWith_nnnorm.edist_le x y
  rw [hH_eq x, hH_eq y, edist_dist, edist_dist, hα, Real.dist_eq,
    ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by positivity), show (‖H‖₊ : ℝ≥0∞) =
      ENNReal.ofReal ‖H‖ by rw [ENNReal.ofReal_eq_coe_nnreal (norm_nonneg H)]; rfl,
    ← ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_le_ofReal_iff (by positivity)] at hed
  exact hed.trans (mul_le_mul_of_nonneg_right hH_norm (Real.rpow_nonneg dist_nonneg _))

private lemma conv_morrey_diff_le {δ : ℝ} (β : ContDiffBump (0 : E2)) (hβR : β.rOut = δ)
    (ζ : 𝓓(TopE2, ℝ)) (hζ_norm : w14Norm ζ ≤ 1) (x : E2) :
    |ζ x - (β.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (ζ : E2 → ℝ)) x| ≤
      morreyC * δ ^ (1 / 2 : ℝ) := by
  have hbi := β.integrable_normed (μ := volume)
  have hi2 := ((β.hasCompactSupport_normed (μ := volume)).convolutionExists_left
    (ContinuousLinearMap.lsmul ℝ ℝ) (β.continuous_normed (μ := volume))
    (ζ.continuous.locallyIntegrable (μ := volume)) x).integrable
  dsimp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul] at hi2
  rw [show ζ x = ∫ t : E2, β.normed volume t * ζ x by
      rw [integral_mul_const, β.integral_normed (μ := volume), one_mul],
    show (β.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (ζ : E2 → ℝ)) x =
      ∫ t : E2, β.normed volume t * ζ (x - t) from rfl, ← integral_sub (hbi.mul_const _) hi2]
  refine (norm_integral_le_of_norm_le
    (f := fun t : E2 ↦ β.normed volume t * ζ x - β.normed volume t * ζ (x - t))
    (hbi.mul_const (morreyC * δ ^ (1 / 2 : ℝ))) (Filter.Eventually.of_forall fun t ↦ ?_)).trans_eq
    (by rw [integral_mul_const, β.integral_normed (μ := volume), one_mul])
  rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (β.nonneg_normed t)]
  by_cases ht : t ∈ Function.support (β.normed volume)
  · have htb : t ∈ Metric.ball (0 : E2) β.rOut := (β.support_normed_eq (μ := volume)) ▸ ht
    rw [Metric.mem_ball, dist_zero_right, hβR] at htb
    have htd : dist x (x - t) < δ := by simpa [dist_eq_norm, sub_sub_cancel] using htb
    exact mul_le_mul_of_nonneg_left (((morrey_holder ζ hζ_norm).2 x (x - t)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg htd.le (by positivity))
        morreyC_nonneg)) (β.nonneg_normed t)
  · simp [Function.notMem_support.mp ht]

private def resBall (R : ℝ) (ζ : 𝓓(TopE2, ℝ)) : ↥(Metric.closedBall (0 : E2) R) →ᵇ ℝ :=
  let : CompactSpace ↥(Metric.closedBall (0 : E2) R) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall 0 R)
  BoundedContinuousFunction.mkOfCompact ⟨fun x ↦ ζ x.val, ζ.continuous.comp continuous_subtypeVal⟩

private lemma tb_res_w14 (R : ℝ) :
    TotallyBounded (resBall R '' {ζ : 𝓓(TopE2, ℝ) | w14Norm ζ ≤ 1}) := by
  have : CompactSpace ↥(Metric.closedBall (0 : E2) R) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall 0 R)
  have hCM := morreyC_nonneg
  have hA_eq : Equicontinuous ((↑) : resBall R '' {ζ : 𝓓(TopE2, ℝ) | w14Norm ζ ≤ 1} →
      ↥(Metric.closedBall (0 : E2) R) → ℝ) := (Metric.uniformEquicontinuous_iff.mpr fun ε' hε' ↦
    ⟨(ε' / (2 * (morreyC + 1))) ^ 2, sq_pos_of_pos (by positivity), fun x y hxy f ↦ by
      obtain ⟨ζ, hζ, hfq⟩ := f.property; rw [← hfq]
      have hpow : dist x.val y.val ^ (1 / 2 : ℝ) ≤ ε' / (2 * (morreyC + 1)) := by
        rw [← Real.sqrt_eq_rpow]
        exact (Real.sqrt_le_sqrt hxy.le).trans_eq (Real.sqrt_sq (by positivity))
      exact (((morrey_holder ζ hζ).2 x.val y.val).trans ((mul_le_mul
        (by linarith : morreyC ≤ morreyC + 1) hpow (by positivity) (by positivity)).trans_eq
          (by field_simp [show morreyC + 1 ≠ 0 by linarith]))).trans_lt
            (half_lt_self hε')⟩).equicontinuous
  exact (BoundedContinuousFunction.arzela_ascoli (Set.Icc (-morreyC) morreyC) isCompact_Icc
    (resBall R '' {ζ : 𝓓(TopE2, ℝ) | w14Norm ζ ≤ 1})
    (fun _ x hf ↦ by obtain ⟨ζ, hζ, rfl⟩ := hf; exact abs_le.mp ((morrey_holder ζ hζ).1 x.val))
    hA_eq).totallyBounded.subset subset_closure

private lemma weakDivBound_of_weakStar {K' : Set E2} (hK' : IsCompact K') (hK'Ω : K' ⊆ ΩS)
    {F : ℕ → E2 → E2} (hF_meas : ∀ r, Measurable (F r)) (hF_supp : ∀ r x, x ∉ K' → F r x = 0)
    {M' : ℝ} (hM' : 0 ≤ M') (hF_bdd : ∀ r x, ‖F r x‖ ≤ M') {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hF_order0 : ∀ r : ℕ, ∀ ψ : 𝓓(TopE2, ℝ), ∀ S : ℝ, 0 ≤ S → (∀ x, |ψ x| ≤ S) →
      |∫ x : E2, ⟪F r x, ∇ (ψ : E2 → ℝ) x⟫_ℝ| ≤ C₀ * S)
    (hF_weak : ∀ h : E2 → E2, Continuous h → HasCompactSupport h →
      Tendsto (fun r ↦ ∫ x : E2, ⟪F r x, h x⟫_ℝ) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) : ∃ N : ℕ, ∀ r ≥ N, HasWeakDivNegSobolevBound Ω 4 (F r) ε := by
  have hCM_nn := morreyC_nonneg; let δ : ℝ := min 1 ((ε / (2 * (C₀ + 1) * (morreyC + 1))) ^ 2)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (sq_pos_of_pos (by positivity))
  have hδ_bound : C₀ * morreyC * δ ^ (1 / 2 : ℝ) ≤ ε / 2 := by
    have hsqrt : δ ^ (1 / 2 : ℝ) ≤ ε / (2 * (C₀ + 1) * (morreyC + 1)) :=
      Real.sqrt_eq_rpow δ ▸ Real.sqrt_le_iff.mpr ⟨by positivity, min_le_right _ _⟩
    exact ((mul_le_mul_of_nonneg_right (mul_le_mul (by linarith : C₀ ≤ C₀ + 1)
      (by linarith : morreyC ≤ morreyC + 1) hCM_nn (by positivity))
      (Real.rpow_nonneg hδ_pos.le _)).trans (mul_le_mul_of_nonneg_left hsqrt
      (by positivity))).trans_eq (by field_simp [show (C₀ + 1) * (morreyC + 1) ≠ 0 by positivity])
  let β : ContDiffBump (0 : E2) := ⟨δ / 2, δ, by positivity, by linarith⟩
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ; let ρ : E2 → ℝ := β.normed volume
  have hρ_supp := β.hasCompactSupport_normed (μ := volume)
  have hρ_cd : ContDiff ℝ (⊤ : ℕ∞) ρ := β.contDiff_normed (μ := volume)
  let conv_tf (ζ : 𝓓(TopE2, ℝ)) : 𝓓(TopE2, ℝ) :=
    ⟨ρ ⋆[L, volume] (ζ : E2 → ℝ), hρ_supp.contDiff_convolution_left L hρ_cd
      (ζ.continuous.locallyIntegrable (μ := volume)), hρ_supp.convolution L ζ.hasCompactSupport,
      Set.subset_univ _⟩
  obtain ⟨R₀, hR₀⟩ := hK'.isBounded.subset_closedBall (0 : E2); let R_K' := max R₀ 0
  have hgradρ_int : Integrable (fun y : E2 ↦ ‖fderiv ℝ ρ y‖) volume :=
    ((hρ_cd.continuous_fderiv (by simp)).norm).integrable_of_hasCompactSupport
      (hρ_supp.fderiv ℝ).norm
  let C_net : ℝ := volume.real K' * M' * ∫ y : E2, ‖fderiv ℝ ρ y‖
  have hC_net : 0 ≤ C_net :=
    mul_nonneg (mul_nonneg ENNReal.toReal_nonneg hM') (integral_nonneg fun _ ↦ norm_nonneg _)
  let η' : ℝ := ε / (4 * (C_net + 1)); have hη'_pos : 0 < η' := by positivity
  obtain ⟨T, hTA, hTfin, hTcov⟩ := (totallyBounded_iff_subset.mp (tb_res_w14 (R_K' + 1)))
    {p | dist p.1 p.2 < η'} (Metric.dist_mem_uniformity hη'_pos)
  choose ζ_rep _ hζ_rep_eq using fun g (hg : g ∈ T) ↦ hTA hg; let T_fin := hTfin.toFinset
  choose N_g hN_g using fun g : T_fin ↦ by
    let u_g := conv_tf (ζ_rep g.val (hTfin.mem_toFinset.mp g.property))
    have hlim := (hF_weak (fun x ↦ ∇ (u_g : E2 → ℝ) x) (cont_grad u_g.contDiff)
      (cpt_grad u_g)).abs; rw [abs_zero] at hlim
    exact (Metric.tendsto_atTop.mp hlim (ε / 4) (by positivity)).imp
      fun _ hN r hr ↦ by simpa only [Real.dist_eq, sub_zero, abs_abs] using (hN r hr).le
  have h_unit : ∀ r ≥ T_fin.attach.sup N_g, ∀ ζ : 𝓓(TopE2, ℝ), w14Norm ζ ≤ 1 →
      |∫ x : E2, ⟪F r x, ∇ (ζ : E2 → ℝ) x⟫_ℝ| ≤ ε := fun r hr ζ hζ ↦ by
    obtain ⟨g, hgT, hg_dist⟩ := Set.mem_iUnion₂.mp (hTcov ⟨ζ, hζ, rfl⟩)
    let ζ_g := ζ_rep g hgT; let ζ₁ : 𝓓(TopE2, ℝ) := ζ - conv_tf ζ
    let ζ₂ : 𝓓(TopE2, ℝ) := conv_tf ζ_g; let cd : 𝓓(TopE2, ℝ) := conv_tf (ζ - ζ_g)
    have hcd_eq : (cd : E2 → ℝ) = fun x ↦ (conv_tf ζ : E2 → ℝ) x - (ζ₂ : E2 → ℝ) x :=
      funext fun x ↦ by
        have hi_c (ψ' : 𝓓(TopE2, ℝ)) := (hρ_supp.convolutionExists_left L
          (β.continuous_normed (μ := volume)) (ψ'.continuous.locallyIntegrable (μ := volume))
          x).integrable
        change (ρ ⋆[L, volume] ((ζ - ζ_g : 𝓓(TopE2, ℝ)) : E2 → ℝ)) x =
          (ρ ⋆[L, volume] (ζ : E2 → ℝ)) x - (ρ ⋆[L, volume] (ζ_g : E2 → ℝ)) x
        rw [convolution_def, convolution_def, convolution_def, ← integral_sub (hi_c ζ) (hi_c ζ_g)]
        exact integral_congr_ae (ae_of_all _ fun t ↦ map_sub (L (ρ t)) _ _)
    have hgrad_decomp (x : E2) : ∇ (ζ : E2 → ℝ) x =
        ∇ (ζ₁ : E2 → ℝ) x + ∇ (cd : E2 → ℝ) x + ∇ (ζ₂ : E2 → ℝ) x := by
      rw [show (ζ₁ : E2 → ℝ) = fun y ↦ ζ y - conv_tf ζ y from rfl, grad_sub (diffAt_cd ζ.contDiff
        x) (diffAt_cd (conv_tf ζ).contDiff x), hcd_eq, grad_sub (diffAt_cd (conv_tf ζ).contDiff x)
        (diffAt_cd ζ₂.contDiff x)]; abel
    have hgrad_cd_K' (x : E2) (hxK' : x ∈ K') :
        ‖∇ (cd : E2 → ℝ) x‖ ≤ (∫ y : E2, ‖fderiv ℝ ρ y‖) * η' := by
      have hx0 := (hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left R₀ 0))) hxK'
      rw [gradient, LinearIsometryEquiv.norm_map,
        show (cd : E2 → ℝ) = ρ ⋆[L, volume] ⇑(ζ - ζ_g) from rfl,
        (hρ_supp.hasFDerivAt_convolution_left L (hρ_cd.of_le (by simp))
          ((ζ - ζ_g).continuous.locallyIntegrable (μ := volume)) x).fderiv, convolution_def]
      refine (norm_integral_le_of_norm_le (hgradρ_int.mul_const η') (Filter.Eventually.of_forall
        fun t ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun d ↦ ?_)).trans_eq
        (integral_mul_const _ _)
      change |fderiv ℝ ρ t d * (ζ (x - t) - ζ_g (x - t))| ≤ ‖fderiv ℝ ρ t‖ * η' * ‖d‖
      rw [abs_mul]; by_cases ht : t ∈ tsupport ρ
      · have htb : t ∈ Metric.closedBall 0 β.rOut := (β.tsupport_normed_eq (μ := volume)) ▸ ht
        have hxt : x - t ∈ Metric.closedBall (0 : E2) (R_K' + 1) := by
          rw [Metric.mem_closedBall, dist_zero_right] at hx0 htb ⊢
          exact (norm_sub_le x t).trans (add_le_add hx0 (htb.trans (min_le_left _ _)))
        have hpt := (BoundedContinuousFunction.dist_coe_le_dist (x := ⟨x - t, hxt⟩)
          (f := resBall (R_K' + 1) ζ) (g := g)).trans hg_dist.le
        rw [← hζ_rep_eq g hgT] at hpt
        exact (mul_le_mul ((fderiv ℝ ρ t).le_opNorm d) hpt (abs_nonneg _)
          (by positivity)).trans_eq (by ring)
      · simp [fderiv_eq_zero_of_notMem_tsupport ht]
    have hi_g {h : E2 → ℝ} (hcd : ContDiff ℝ (⊤ : ℕ∞) h) :
        Integrable (fun x : E2 ↦ ⟪F r x, ∇ h x⟫_ℝ) volume :=
      let ⟨_, hCh⟩ := hK'.exists_bound_of_continuousOn (cont_grad hcd).continuousOn
      integrableOn_univ.mp <| intOn_of_bdd_supp hK'.measure_lt_top hK'.isClosed.measurableSet
        ((hF_meas r).aestronglyMeasurable.inner (cont_grad hcd).measurable.aestronglyMeasurable)
        (fun x hx ↦ by simp [hF_supp r x hx]) fun x hx ↦
          norm_inner_le_mul (hF_bdd r x) (hCh x hx) hM'
    have hi1 := hi_g ζ₁.contDiff; have hi2 := hi_g cd.contDiff; have hi3 := hi_g ζ₂.contDiff
    have hi12 : Integrable (fun x : E2 ↦ ⟪F r x, ∇ (ζ₁ : E2 → ℝ) x⟫_ℝ +
        ⟪F r x, ∇ (cd : E2 → ℝ) x⟫_ℝ) volume := hi1.add hi2
    have hb1 : |∫ x : E2, ⟪F r x, ∇ (ζ₁ : E2 → ℝ) x⟫_ℝ| ≤ ε / 2 :=
      (hF_order0 r ζ₁ (morreyC * δ ^ (1 / 2 : ℝ)) (by positivity)
        (conv_morrey_diff_le β rfl ζ hζ)).trans (by rw [← mul_assoc]; exact hδ_bound)
    have hb2 : |∫ x : E2, ⟪F r x, ∇ (cd : E2 → ℝ) x⟫_ℝ| ≤ ε / 4 := by
      rw [int_eq_setInt_of_supp hK'.isClosed.measurableSet Set.Subset.rfl fun x hx ↦ by
        simp [hF_supp r x hx]]
      have hbd := (ae_restrict_mem (μ := volume) hK'.isClosed.measurableSet).mono fun x hx ↦
        (Real.norm_eq_abs _).symm.trans_le (norm_inner_le_mul (hF_bdd r x) (hgrad_cd_K' x hx) hM')
      exact ((abs_setInt_le_mul_vol hK'.measure_lt_top hi2.integrableOn hbd).trans_eq
        (by dsimp [C_net]; ring)).trans ((mul_le_mul_of_nonneg_right
          (by linarith : C_net ≤ C_net + 1) hη'_pos.le).trans_eq
            (by dsimp [η']; field_simp [show C_net + 1 ≠ 0 by linarith]))
    have hb3 := hN_g ⟨g, hTfin.mem_toFinset.mpr hgT⟩ r
      (le_trans (Finset.le_sup (Finset.mem_attach _ _)) hr)
    have hadd (a b : ℝ) : |a + b| ≤ |a| + |b| :=
      by simpa only [Real.norm_eq_abs] using norm_add_le a b
    rw [show ∫ x : E2, ⟪F r x, ∇ (ζ : E2 → ℝ) x⟫_ℝ = (∫ x : E2, ⟪F r x, ∇ (ζ₁ : E2 → ℝ) x⟫_ℝ) +
        (∫ x : E2, ⟪F r x, ∇ (cd : E2 → ℝ) x⟫_ℝ) + ∫ x : E2, ⟪F r x, ∇ (ζ₂ : E2 → ℝ) x⟫_ℝ from by
      rw [← integral_add hi1 hi2, ← integral_add hi12 hi3]; exact integral_congr_ae (ae_of_all _
        fun x ↦ by dsimp only; rw [hgrad_decomp x, inner_add_right, inner_add_right])]
    exact ((hadd _ _).trans (add_le_add ((hadd _ _).trans (add_le_add hb1 hb2)) hb3)).trans_eq
      (by ring)
  refine ⟨T_fin.attach.sup N_g, fun r hr ↦ hasWeakDivNegSobolevBound_iff.mpr ⟨hε.le, fun ζ ↦ ?_⟩⟩
  let ζ_top : 𝓓(TopE2, ℝ) := ⟨ζ, ζ.contDiff, ζ.hasCompactSupport, Set.subset_univ _⟩
  have hD_eq : w14Norm ζ_top = lpNorm (ζ : E2 → ℝ) 4 (volume.restrict ΩS) +
      lpNorm (fun x ↦ ∇ (ζ : E2 → ℝ) x) 4 (volume.restrict ΩS) := by
    rw [w14Norm, lpNorm_eq_restrict (g := (ζ_top : E2 → ℝ)) fun _ hx ↦
        eq_zero_of_notMem_tsupport (g := (ζ_top : E2 → ℝ)) fun m ↦ hx (ζ.tsupport_subset m),
      lpNorm_eq_restrict (g := fun x ↦ ∇ (ζ_top : E2 → ℝ) x) fun _ hx ↦
        grad_tsupport_zero ζ_top fun m ↦ hx (ζ.tsupport_subset m)]; rfl
  rw [(int_supp_Ω hK'Ω fun x hx ↦ by simp [hF_supp r x hx]).symm, ← hD_eq]
  by_cases hD0 : w14Norm ζ_top = 0
  · have hgrad0 : (fun x ↦ ∇ (ζ_top : E2 → ℝ) x) =ᵐ[volume] 0 := (lpNorm_eq_zero (p := 4)
      ((cont_grad ζ_top.contDiff).memLp_of_hasCompactSupport (cpt_grad ζ_top)) (by norm_num)).mp
        ((add_eq_zero_iff_of_nonneg lpNorm_nonneg lpNorm_nonneg).mp hD0).2
    rw [hD0, mul_zero, integral_congr_ae (hgrad0.mono fun x hx ↦ by
      dsimp only [Pi.zero_apply] at hx; change ⟪F r x, ∇ (ζ_top : E2 → ℝ) x⟫_ℝ = 0
      rw [hx, inner_zero_right]), integral_zero, abs_zero]
  · have hD_pos : 0 < w14Norm ζ_top := lt_of_le_of_ne' (add_nonneg lpNorm_nonneg lpNorm_nonneg) hD0
    set Dζ : ℝ := w14Norm ζ_top; let ζ₀ : 𝓓(TopE2, ℝ) := Dζ⁻¹ • ζ_top
    have hg0 (x : E2) : ∇ (ζ₀ : E2 → ℝ) x = Dζ⁻¹ • ∇ (ζ_top : E2 → ℝ) x := by
      simp only [gradient, show (ζ₀ : E2 → ℝ) = fun y ↦ Dζ⁻¹ * ζ_top y from rfl,
        fderiv_const_mul (diffAt_cd ζ_top.contDiff x) Dζ⁻¹, map_smul]
    have hnn : (‖Dζ⁻¹‖₊ : ℝ) = Dζ⁻¹ := by
      rw [Real.nnNorm_of_nonneg (inv_nonneg.mpr hD_pos.le)]; rfl
    have hζ₀_norm : w14Norm ζ₀ ≤ 1 := by
      rw [w14Norm, show (fun x ↦ ∇ (ζ₀ : E2 → ℝ) x) = Dζ⁻¹ • fun x ↦ ∇ (ζ_top : E2 → ℝ) x from
          funext hg0, show (ζ₀ : E2 → ℝ) = Dζ⁻¹ • (ζ_top : E2 → ℝ) from rfl,
        lpNorm_const_smul, lpNorm_const_smul, hnn, ← mul_add, inv_mul_cancel₀ hD_pos.ne']
    have h_scaled := h_unit r hr ζ₀ hζ₀_norm
    rw [show ∫ x : E2, ⟪F r x, ∇ (ζ₀ : E2 → ℝ) x⟫_ℝ = Dζ⁻¹ * ∫ x : E2, ⟪F r x, ∇ (ζ_top : E2 →
        ℝ) x⟫_ℝ by simp_rw [hg0, real_inner_smul_right, integral_const_mul],
      abs_mul, abs_of_pos (inv_pos.mpr hD_pos)] at h_scaled
    exact ((inv_mul_le_iff₀ hD_pos).mp h_scaled).trans_eq (mul_comm _ _)

private lemma memLp4_weakDiv_smul_sub {K' : Set E2} (hK' : IsCompact K') (hK'Ω : K' ⊆ ΩS)
    {M : ℝ} (hM : 0 ≤ M) (G : WeakDivSeq M) (φ : 𝓓(Ω, ℝ)) (hφ_ts : tsupport (φ : E2 → ℝ) ⊆ K') :
    ∃ C_lp : ℝ, 0 ≤ C_lp ∧ ∀ {δ : ℝ}, 0 < δ → ∃ N : ℕ, ∀ r ≥ N,
      Function.support (fun x ↦ φ x • (G.seq r x - G.lim x)) ⊆ K' ∧
      MemLp (fun x ↦ φ x • (G.seq r x - G.lim x)) 4 volume ∧
      lpNorm (fun x ↦ φ x • (G.seq r x - G.lim x)) 4 volume ≤ C_lp ∧
      HasWeakDivNegSobolevBound Ω 4 (fun x ↦ φ x • (G.seq r x - G.lim x)) δ := by
  obtain ⟨M_φ, hM_φ_nn, hφ_bdd, _⟩ := bd_grad_supp φ
  let M' : ℝ := M_φ * (2 * M); have hM' : 0 ≤ M' := by positivity
  let F (r : ℕ) (x : E2) : E2 := φ x • (G.seq r x - G.lim x)
  have hF_m (r : ℕ) := φ.continuous.measurable.smul ((G.meas r).sub G.lim_meas)
  have hF_s (r : ℕ) (x : E2) (hx : x ∉ K') : F r x = 0 := by
    dsimp [F]; rw [eq_zero_of_notMem_tsupport fun hm ↦ hx (hφ_ts hm), zero_smul]
  have hF_b (r : ℕ) (x : E2) : ‖F r x‖ ≤ M' := (norm_smul (φ x) _).trans_le <| mul_le_mul
    (Real.norm_eq_abs _ ▸ hφ_bdd x) ((norm_sub_le _ _).trans ((add_le_add (G.bdd r x)
      (G.lim_bdd x)).trans_eq (by ring))) (norm_nonneg _) hM_φ_nn
  obtain ⟨C₀, hC₀, hF_ord⟩ := orderZero_bound hM G φ
  have hF_w (h : E2 → E2) (hh : Continuous h) (_ : HasCompactSupport h) :
      Tendsto (fun r ↦ ∫ x : E2, ⟪F r x, h x⟫_ℝ) atTop (𝓝 0) := by
    let hφ (x : E2) : E2 := φ x • h x
    obtain ⟨_, hCh⟩ := hK'.exists_bound_of_continuousOn (φ.continuous.smul hh).continuousOn
    have hi_one (G' : E2 → E2) (hGm : Measurable G') (hGb : ∀ x, ‖G' x‖ ≤ M) :
        IntegrableOn (fun x : E2 ↦ ⟪G' x, hφ x⟫_ℝ) ΩS volume := intOn_of_bdd_supp
      hK'.measure_lt_top hK'.isClosed.measurableSet (hGm.aestronglyMeasurable.inner
        (φ.continuous.smul hh).measurable.aestronglyMeasurable) (fun x hx ↦ by
        simp [hφ, eq_zero_of_notMem_tsupport fun hm ↦ hx (hφ_ts hm)]) fun x hx ↦
        norm_inner_le_mul (hGb x) (hCh x hx) ((norm_nonneg _).trans (hGb x))
    have hlim := (G.weak hφ ((φ.continuous.smul hh).integrable_of_hasCompactSupport
      φ.hasCompactSupport.smul_right).integrableOn).sub_const (∫ x in ΩS, ⟪G.lim x, hφ x⟫_ℝ)
    rw [sub_self] at hlim; refine hlim.congr fun r ↦ ?_
    rw [int_supp_Ω hK'Ω (fun x hx ↦ by simp [F, eq_zero_of_notMem_tsupport fun hm ↦
        hx (hφ_ts hm)]),
      ← integral_sub (hi_one (G.seq r) (G.meas r) (G.bdd r)) (hi_one G.lim G.lim_meas G.lim_bdd)]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by
      simp only [F, hφ, inner_sub_left, real_inner_smul_left, real_inner_smul_right]; ring)
  refine ⟨M' * (volume.real K') ^ (4 : ℝ)⁻¹, by positivity, fun {δ} hδ ↦ ?_⟩
  obtain ⟨N, hN⟩ := weakDivBound_of_weakStar hK' hK'Ω hF_m hF_s hM' hF_b hC₀ hF_ord hF_w hδ
  refine ⟨N, fun r hr ↦ ?_⟩
  have heLp : eLpNorm (F r) 4 volume ≤ ENNReal.ofReal M' * volume K' ^ (4 : ℝ)⁻¹ := by
    rw [← show K'.indicator (F r) = F r by ext x; by_cases hx : x ∈ K' <;> simp [hx, hF_s r x],
      eLpNorm_indicator_eq_eLpNorm_restrict hK'.isClosed.measurableSet.nullMeasurableSet]
    exact (eLpNorm_mono_real ((hF_m r).aestronglyMeasurable.mono_measure Measure.restrict_le_self)
      (hF_b r)).trans ((eLpNorm_const' M' (by norm_num) (by norm_num)
        (μ := volume.restrict K')).le.trans_eq (by
        rw [← ofReal_norm, Real.norm_of_nonneg hM', Measure.restrict_apply_univ]; norm_num))
  have hlt : ENNReal.ofReal M' * volume K' ^ (4 : ℝ)⁻¹ < ∞ := ENNReal.mul_lt_top
    ENNReal.ofReal_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) hK'.measure_lt_top.ne)
  have hl4 : lpNorm (F r) 4 volume ≤ M' * (volume.real K') ^ (4 : ℝ)⁻¹ := by
    rw [← toReal_eLpNorm]; exact (ENNReal.toReal_mono hlt.ne heLp).trans_eq (by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM', ← ENNReal.toReal_rpow, Measure.real_def])
  exact ⟨fun x hx ↦ by_contra fun hm ↦ Function.mem_support.mp hx (hF_s r x hm),
    (memLp_iff_eLpNorm_of_pos (by norm_num)).mpr (heLp.trans_lt hlt), hl4, hN r hr⟩

private lemma tendsto_wedge_left {ψ : 𝓓(Ω, ℝ)} {M_ψ : ℝ} (hM_ψ : 0 ≤ M_ψ)
    (hψ_bdd : ∀ x, |ψ x| ≤ M_ψ) {M : ℝ} (G : WeakDivSeq M) (H₀ : E2 → E2)
    (hH₀_meas : Measurable H₀) (hH₀_bdd : ∀ x, ‖H₀ x‖ ≤ M) :
    Tendsto (fun r ↦ ∫ x in ΩS, ψ x * planarWedge (G.seq r x) (H₀ x))
      atTop (𝓝 (∫ x in ΩS, ψ x * planarWedge (G.lim x) (H₀ x))) := by
  let h_perp (x : E2) : E2 := (ψ x * H₀ x 1) • e0 + (-(ψ x * H₀ x 0)) • e1
  have hc : Measurable h_perp := ((ψ.continuous.measurable.mul ((meas_coord 1).comp hH₀_meas)).smul
    measurable_const).add (((ψ.continuous.measurable.mul ((meas_coord 0).comp hH₀_meas)).neg).smul
      measurable_const)
  have hi_hp : IntegrableOn h_perp ΩS volume := intOn_of_bdd_supp
    ψ.hasCompactSupport.measure_lt_top ψ.hasCompactSupport.isClosed.measurableSet
    (C := M_ψ * (2 * M)) hc.aestronglyMeasurable (fun x hx ↦ by
      simp [h_perp, eq_zero_of_notMem_tsupport hx]) fun x _ ↦ by
      have hb (i : Fin 2) : |ψ x * H₀ x i| ≤ M_ψ * (2 * M) / 2 := ((abs_mul _ _).trans_le
        (mul_le_mul (hψ_bdd x) ((PiLp.norm_apply_le _ i).trans (hH₀_bdd x)) (abs_nonneg _)
          hM_ψ)).trans_eq (by ring)
      exact norm_lin_comb_le (hb 1) ((abs_neg _).trans_le (hb 0))
  have heq (F : E2 → E2) (x : E2) : ⟪F x, h_perp x⟫_ℝ = ψ x * planarWedge (F x) (H₀ x) := by
    dsimp [h_perp]; rw [planarWedge_apply, real_inner_comm, inner_lin_left]; ring
  rw [← integral_congr_ae (ae_of_all _ fun x ↦ heq G.lim x)]
  exact (G.weak h_perp hi_hp).congr fun r ↦ integral_congr_ae (ae_of_all _ fun x ↦ heq (G.seq r) x)

private lemma tendsto_wedge {M : ℝ} (hM : 0 ≤ M) (G₁ G₂ : WeakDivSeq M) (ψ : 𝓓(Ω, ℝ)) :
    Tendsto (fun r ↦ ∫ x in ΩS, ψ x * planarWedge (G₁.seq r x) (G₂.seq r x))
      atTop (𝓝 (∫ x in ΩS, ψ x * planarWedge (G₁.lim x) (G₂.lim x))) := by
  obtain ⟨η_fn, hη_cd, _, hη_one, hη_cpt, hη_ts⟩ :=
    ψ.hasCompactSupport.exists_contDiff_cutoff Ω.isOpen ψ.tsupport_subset
  let η : 𝓓(Ω, ℝ) := ⟨η_fn, hη_cd, hη_cpt, hη_ts⟩; let K' : Set E2 := tsupport (η : E2 → ℝ)
  have hK' := η.hasCompactSupport; have hK'Ω : K' ⊆ ΩS := η.tsupport_subset
  have hψ_sub_K' : tsupport (ψ : E2 → ℝ) ⊆ K' := subset_closure.trans' fun x hx ↦ by
    change (η : E2 → ℝ) x ≠ 0
    rw [show (η : E2 → ℝ) x = 1 from interior_subset (hη_one hx)]; norm_num
  have hψη (x : E2) : ψ x * η x = ψ x := by
    by_cases hx : x ∈ tsupport (ψ : E2 → ℝ) <;> [simp [show η x = 1 from
      interior_subset (hη_one hx)]; simp [eq_zero_of_notMem_tsupport hx]]
  obtain ⟨M_ψ, hM_ψ_nn, hψ_bdd, _⟩ := bd_grad_supp ψ
  obtain ⟨C_dc, hC_dc_pos, hdc⟩ := exists_abs_integral_planarWedge_le_four hK' hK'Ω
  obtain ⟨C₁, _, hE_all⟩ := memLp4_weakDiv_smul_sub hK' hK'Ω hM G₁ ψ hψ_sub_K'
  obtain ⟨C₂, _, hB_all⟩ := memLp4_weakDiv_smul_sub hK' hK'Ω hM G₂ η Set.Subset.rfl
  have h_EB_zero : Tendsto (fun r ↦ ∫ x : E2, planarWedge (ψ x • (G₁.seq r x - G₁.lim x))
      (η x • (G₂.seq r x - G₂.lim x))) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    let δ₀ : ℝ := ε / (C_dc * (C₁ + C₂) + 1); have hδ₀ : 0 < δ₀ := by positivity
    obtain ⟨N₁, hN₁⟩ := hE_all hδ₀; obtain ⟨N₂, hN₂⟩ := hB_all hδ₀
    refine ⟨max N₁ N₂, fun r hr ↦ ?_⟩; obtain ⟨hsE, hmE, hlE, hdE⟩ := hN₁ r (le_of_max_le_left hr)
    obtain ⟨hsB, hmB, hlB, hdB⟩ := hN₂ r (le_of_max_le_right hr); rw [Real.dist_eq, sub_zero]
    exact ((hdc _ _ δ₀ δ₀ hsE hsB hmE hmB hdE hdB).trans <| (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add hlE hlB) hC_dc_pos.le) hδ₀.le).trans_eq'
      (by ring)).trans_lt ((mul_lt_mul_of_pos_right (lt_add_one _) hδ₀).trans_eq
        (by dsimp [δ₀]; field_simp))
  let pw (A B : E2 → E2) (x : E2) : ℝ := ψ x * planarWedge (A x) (B x)
  have hwedge_weak₁ := tendsto_wedge_left hM_ψ_nn hψ_bdd G₁ G₂.lim G₂.lim_meas G₂.lim_bdd
  have hneg (F : E2 → E2) : -(∫ x in ΩS, pw F G₁.lim x) = ∫ x in ΩS, pw G₁.lim F x := by
    rw [← integral_neg]; exact integral_congr_ae (ae_of_all _ fun a ↦ by
      dsimp [pw]; rw [planarWedge_skew (F a) (G₁.lim a)]; ring)
  have hwedge_weak₂ := ((tendsto_wedge_left hM_ψ_nn hψ_bdd G₂ G₁.lim
    G₁.lim_meas G₁.lim_bdd).neg).congr fun r ↦ hneg (G₂.seq r)
  rw [hneg G₂.lim] at hwedge_weak₂
  have hi_w (A B : E2 → E2) (hAm : Measurable A) (hBm : Measurable B) (hAb : ∀ x, ‖A x‖ ≤ M)
      (hBb : ∀ x, ‖B x‖ ≤ M) : IntegrableOn (pw A B) ΩS volume :=
    intOn_of_bdd_supp (ψ.hasCompactSupport.measure_lt_top (μ := volume))
      ψ.hasCompactSupport.isClosed.measurableSet (C := M_ψ * (M * M))
      (ψ.continuous.measurable.mul (measurable_planarWedge hAm hBm)).aestronglyMeasurable
      (fun x hx ↦ by simp [pw, eq_zero_of_notMem_tsupport hx]) fun x _ ↦ (Real.norm_eq_abs _
        ).symm.trans_le <| (abs_mul _ _).trans_le (mul_le_mul (hψ_bdd x)
          ((abs_planarWedge_le_norm_mul_norm _ _).trans (mul_le_mul (hAb x) (hBb x) (norm_nonneg _)
            hM)) (abs_nonneg _) hM_ψ_nn)
  have hexpand (r : ℕ) : ∫ x : E2, planarWedge (ψ x • (G₁.seq r x - G₁.lim x))
        (η x • (G₂.seq r x - G₂.lim x)) =
      (∫ x in ΩS, pw (G₁.seq r) (G₂.seq r) x) - (∫ x in ΩS, pw (G₁.seq r) G₂.lim x) -
      (∫ x in ΩS, pw G₁.lim (G₂.seq r) x) + (∫ x in ΩS, pw G₁.lim G₂.lim x) := by
    have h1 := hi_w (G₁.seq r) (G₂.seq r) (G₁.meas r) (G₂.meas r) (G₁.bdd r) (G₂.bdd r)
    have h2 := hi_w (G₁.seq r) G₂.lim (G₁.meas r) G₂.lim_meas (G₁.bdd r) G₂.lim_bdd
    have h3 := hi_w G₁.lim (G₂.seq r) G₁.lim_meas (G₂.meas r) G₁.lim_bdd (G₂.bdd r)
    have h4 := hi_w G₁.lim G₂.lim G₁.lim_meas G₂.lim_meas G₁.lim_bdd G₂.lim_bdd
    have hint12 : IntegrableOn (fun x ↦ pw (G₁.seq r) (G₂.seq r) x - pw (G₁.seq r) G₂.lim x)
        ΩS volume := h1.sub h2
    have hint123 : IntegrableOn (fun x ↦ (pw (G₁.seq r) (G₂.seq r) x - pw (G₁.seq r) G₂.lim x) -
        pw G₁.lim (G₂.seq r) x) ΩS volume := hint12.sub h3
    rw [int_supp_Ω (hψ_sub_K'.trans hK'Ω) (fun x hx ↦ by simp [eq_zero_of_notMem_tsupport hx]),
      ← integral_sub h1 h2, ← integral_sub hint12 h3, ← integral_add hint123 h4]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only [pw]
    rw [planarWedge_smul_left, planarWedge_smul_right, ← mul_assoc, hψη x,
      planarWedge_sub_left, planarWedge_sub_right, planarWedge_sub_right]; ring
  have hcomb := ((h_EB_zero.add hwedge_weak₁).add hwedge_weak₂).sub_const
    (∫ x in ΩS, pw G₁.lim G₂.lim x)
  rw [zero_add, add_sub_cancel_right] at hcomb; exact hcomb.congr fun r ↦ by rw [hexpand r]; ring

private lemma ae_zero_of_testFun {W : E2 → ℝ} (hW_meas : Measurable W) {M_W : ℝ}
    (hW_bdd : ∀ᵐ x ∂volume.restrict ΩS, |W x| ≤ M_W)
    (hW : ∀ ψ : 𝓓(Ω, ℝ), ∫ x in ΩS, ψ x * W x = 0) : W =ᵐ[volume.restrict ΩS] 0 := by
  refine (ae_restrict_iff' Ω.isOpen.measurableSet).mpr
    (Ω.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero (f := W) ?_ fun g hg hcs hts ↦ ?_)
  · intro x hx; obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp Ω.isOpen x hx
    exact ⟨Metric.closedBall x (r / 2), mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds x
      (half_pos hr)), intOn_closedBall_of_bdd hW_meas.aestronglyMeasurable
      (ae_restrict_of_ae_restrict_of_subset ((Metric.closedBall_subset_ball
        (half_lt_self hr)).trans hsub) hW_bdd)⟩
  · rw [int_supp_Ω hts fun _ hx ↦ by simp [eq_zero_of_notMem_tsupport hx]]
    exact hW ⟨g, hg, hcs, hts⟩

private lemma kruzkov_rat_extend {σ : Measure ℝ} [IsProbabilityMeasure σ] {B : ℝ}
    (hsupp : σ (Set.Icc (-B) B)ᶜ = 0) {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hx_rat : ∀ q₁ q₂ : ℚ, q₁ ≤ q₂ → (∫ y in Set.Iio (q₁ : ℝ), ((q₁ : ℝ) - y) ∂σ) *
        (∫ y in Set.Ioi (q₂ : ℝ), (f y - f (q₂ : ℝ)) ∂σ) =
      (∫ y in Set.Ioi (q₂ : ℝ), (y - (q₂ : ℝ)) ∂σ) *
        (∫ y in Set.Iio (q₁ : ℝ), (f (q₁ : ℝ) - f y) ∂σ)) : ∀ k₁ k₂ : ℝ, k₁ ≤ k₂ →
      (∫ y in Set.Iio k₁, (k₁ - y) ∂σ) * (∫ y in Set.Ioi k₂, (f y - f k₂) ∂σ) =
        (∫ y in Set.Ioi k₂, (y - k₂) ∂σ) * (∫ y in Set.Iio k₁, (f k₁ - f y) ∂σ) := by
  classical
  intro k₁ k₂ hk₁₂
  have h1_pos (n : ℕ) : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  choose q₁ hq₁ using fun n : ℕ ↦ exists_rat_btwn (sub_lt_self k₁ (h1_pos n))
  choose q₂ hq₂ using fun n : ℕ ↦ exists_rat_btwn (lt_add_of_pos_right k₂ (h1_pos n))
  have h1d (n : ℕ) : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  have hq₁_lim : Tendsto (fun n ↦ (q₁ n : ℝ)) atTop (𝓝 k₁) := by
    have ht : Tendsto (fun n : ℕ ↦ k₁ - 1 / ((n : ℝ) + 1)) atTop (𝓝 k₁) := by
      simpa using (tendsto_const_nhds (x := k₁)).sub tendsto_one_div_add_atTop_nhds_zero_nat
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds
      (fun n ↦ (hq₁ n).1.le) (fun n ↦ (hq₁ n).2.le)
  have hq₂_lim : Tendsto (fun n ↦ (q₂ n : ℝ)) atTop (𝓝 k₂) := by
    have ht : Tendsto (fun n : ℕ ↦ k₂ + 1 / ((n : ℝ) + 1)) atTop (𝓝 k₂) := by
      simpa using (tendsto_const_nhds (x := k₂)).add tendsto_one_div_add_atTop_nhds_zero_nat
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun n ↦ (hq₂ n).1.le) (fun n ↦ (hq₂ n).2.le)
  let R_all : ℝ := max (max |k₁| |k₂|) B + 1
  obtain ⟨Mf, hMf⟩ := (isCompact_Icc (a := -R_all) (b := R_all)).exists_bound_of_continuousOn
    hf_cont.continuousOn
  let M_all : ℝ := max R_all Mf; have hM_nn : 0 ≤ M_all := le_max_of_le_left (by positivity)
  have hmem {x k : ℝ} (_ : k - 1 ≤ x) (_ : x ≤ k + 1) (_ : |k| ≤ max |k₁| |k₂|) :
      x ∈ Set.Icc (-R_all) R_all := ⟨by linarith [neg_abs_le k, le_max_left (max |k₁| |k₂|) B],
    by linarith [le_abs_self k, le_max_left (max |k₁| |k₂|) B]⟩
  have hB_sub : Set.Icc (-B) B ⊆ Set.Icc (-R_all) R_all := Set.Icc_subset_Icc
    (by linarith [le_max_right (max |k₁| |k₂|) B]) (by linarith [le_max_right (max |k₁| |k₂|) B])
  have hdct_g {g : ℝ → ℝ} (hg : Continuous g) (hgb : ∀ r ∈ Set.Icc (-R_all) R_all, |g r| ≤ M_all) :
      Tendsto (fun n ↦ ∫ y in Set.Iio (q₁ n : ℝ), (g (q₁ n) - g y) ∂σ) atTop
        (𝓝 (∫ y in Set.Iio k₁, (g k₁ - g y) ∂σ)) ∧
      Tendsto (fun n ↦ ∫ y in Set.Ioi (q₂ n : ℝ), (g y - g (q₂ n)) ∂σ) atTop
        (𝓝 (∫ y in Set.Ioi k₂, (g y - g k₂) ∂σ)) := by
    have hbd {x y : ℝ} (hx : x ∈ Set.Icc (-R_all) R_all) (hy : y ∈ Set.Icc (-B) B) :
        |g x - g y| ≤ 2 * M_all := (abs_sub _ _).trans (by linarith [hgb x hx, hgb y (hB_sub hy)])
    have hconv (F : ℕ → ℝ → ℝ) (Fl : ℝ → ℝ) (hFc : ∀ n, Continuous (F n))
        (hFb : ∀ n y, y ∈ Set.Icc (-B) B → |F n y| ≤ 2 * M_all)
        (hFt : ∀ y, Tendsto (fun n ↦ F n y) atTop (𝓝 (Fl y))) :=
      tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * M_all)
        (fun n ↦ (hFc n).aestronglyMeasurable) (integrable_const _) (fun n ↦ (ae_iff.mpr hsupp).mono
          fun y hy ↦ (Real.norm_eq_abs _).symm ▸ hFb n y hy) (ae_of_all _ hFt)
    refine ⟨?_, ?_⟩
    · rw [← integral_halfNeg]; simp_rw [← integral_halfNeg]
      refine hconv (fun n ↦ halfNeg g (q₁ n)) (halfNeg g k₁) (fun n ↦ cont_halfNeg hg (q₁ n))
        (fun n y hy ↦ by
          dsimp only [halfNeg]; split_ifs
          · exact hbd (hmem (by linarith [(hq₁ n).1, h1d n]) (by linarith [(hq₁ n).2])
              (le_max_left |k₁| |k₂|)) hy
          · rw [abs_zero]; linarith) fun y ↦ by
        have ht := (tendsto_const_nhds (x := y)).prodMk hq₁_lim; rw [← nhds_prod_eq] at ht
        exact ((cont_if_lt_sub_prod hg).tendsto (y, k₁)).comp ht
    · rw [← integral_halfPos]; simp_rw [← integral_halfPos]
      refine hconv (fun n ↦ halfPos g (q₂ n)) (halfPos g k₂) (fun n ↦ cont_halfPos hg (q₂ n))
        (fun n y hy ↦ by
          dsimp only [halfPos]; split_ifs
          · exact (abs_sub_comm _ _).trans_le (hbd (hmem (by linarith [(hq₂ n).1])
              (by linarith [(hq₂ n).2, h1d n]) (le_max_right |k₁| |k₂|)) hy)
          · rw [abs_zero]; linarith) fun y ↦ by
        have ht := hq₂_lim.prodMk (tendsto_const_nhds (x := y)); rw [← nhds_prod_eq] at ht
        exact ((cont_if_lt_sub_prod hg).tendsto (k₂, y)).comp ht
  obtain ⟨h_em, h_ep⟩ := hdct_g continuous_id fun r hr ↦ (abs_le.mpr hr).trans (le_max_left _ _)
  obtain ⟨h_fm, h_fp⟩ := hdct_g hf_cont fun r hr ↦
    ((Real.norm_eq_abs _).symm.trans_le (hMf r hr)).trans (le_max_right _ _)
  exact tendsto_nhds_unique (h_em.mul h_fp) ((h_ep.mul h_fm).congr fun n ↦
    (hx_rat (q₁ n) (q₂ n) (Rat.cast_lt.mp ((hq₁ n).2.trans_le (hk₁₂.trans (hq₂ n).1.le))).le).symm)

private lemma kruzkov_rat_ae {f : ℝ → ℝ} (hf_cont : Continuous f) {B : ℝ} (hB : 0 ≤ B) {Mf_B : ℝ}
    (hMf_B : ∀ y ∈ Set.Icc (-B) B, ‖f y‖ ≤ Mf_B) {u : ℕ → ℝ → ℝ → ℝ}
    (hu_meas : ∀ r, Measurable (Function.uncurry (u r)))
    (hu_bdd : ∀ r, ∀ᵐ p ∂volume.restrict D, |u r p.1 p.2| ≤ B)
    (hu_ent : ∀ r, TauCeti.PDE.SatisfiesKruzkovEntropy1DOn D f (Function.uncurry (u r)))
    {φ : ℕ → ℕ} {ν₀ : E2 → Measure ℝ} (hν₀ : IsBoundedYoungMeasure (volume.restrict ΩS) ν₀ B)
    (hconv_vc : ∀ p : ℝ → ℝ, Continuous p → ∀ h : E2 → ℝ, IntegrableOn h ΩS volume →
      Tendsto (fun m ↦ ∫ x in ΩS, p (clampB B (u (φ m) (e2 x).1 (e2 x).2)) * h x)
        atTop (𝓝 (∫ x in ΩS, youngPairing (ν₀ x) p * h x)))
    (q₁ q₂ : ℚ) (hq₁₂ : q₁ ≤ q₂) : ∀ᵐ x ∂volume.restrict ΩS,
      (∫ y in Set.Iio (q₁ : ℝ), ((q₁ : ℝ) - y) ∂(ν₀ x)) *
        (∫ y in Set.Ioi (q₂ : ℝ), (f y - f (q₂ : ℝ)) ∂(ν₀ x)) =
      (∫ y in Set.Ioi (q₂ : ℝ), (y - (q₂ : ℝ)) ∂(ν₀ x)) *
        (∫ y in Set.Iio (q₁ : ℝ), (f (q₁ : ℝ) - f y) ∂(ν₀ x)) := by
  classical
  let vc (r : ℕ) (x : E2) : ℝ := clampB B (u r (e2 x).1 (e2 x).2)
  have hvc_m (r : ℕ) : Measurable (vc r) :=
    measurable_clampB B ((hu_meas r).comp e2.continuous.measurable)
  have hvc_b (r : ℕ) (x : E2) : |vc r x| ≤ B := abs_clampB_le hB _
  have hMf_nn : 0 ≤ Mf_B := (norm_nonneg (f 0)).trans (hMf_B 0 ⟨neg_nonpos.mpr hB, hB⟩)
  let M : ℝ := 2 * (max |(q₁ : ℝ)| |(q₂ : ℝ)| + B + Mf_B + |f q₁| + |f q₂|)
  have hM : 0 ≤ M := by positivity
  let mkF (a₁ a₂ : ℝ → ℝ) (m : ℕ) (x : E2) : E2 := a₁ (vc (φ m) x) • e0 + a₂ (vc (φ m) x) • e1
  let mkG₀ (a₁ a₂ : ℝ → ℝ) (x : E2) : E2 :=
    youngPairing (ν₀ x) a₁ • e0 + youngPairing (ν₀ x) a₂ • e1
  let clamp (F : E2 → E2) (x : E2) : E2 := if ‖F x‖ ≤ M then F x else 0
  have heb (y : ℝ) (hy : y ∈ Set.Icc (-B) B) : |halfNeg id q₁ y| ≤ M / 2 ∧
      |halfNeg f q₁ y| ≤ M / 2 ∧ |halfPos id q₂ y| ≤ M / 2 ∧ |halfPos f q₂ y| ≤ M / 2 := by
    have hfy : |f y| ≤ Mf_B := (Real.norm_eq_abs _).symm.trans_le (hMf_B y hy)
    refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only [halfNeg, halfPos, id] <;> split_ifs <;>
      first | (rw [abs_zero]; positivity) | exact (abs_sub _ _).trans (by
        dsimp [M]; linarith [le_max_left |(q₁ : ℝ)| |(q₂ : ℝ)|, le_max_right |(q₁ : ℝ)| |(q₂ : ℝ)|,
          abs_nonneg (q₁ : ℝ), abs_nonneg (q₂ : ℝ), abs_nonneg (f q₁), abs_nonneg (f q₂),
          abs_le.mpr hy, hfy, hB, hMf_nn])
  have hclamp_ae {a₁ a₂ : ℝ → ℝ} (ha₁ : ∀ y ∈ Set.Icc (-B) B, |a₁ y| ≤ M / 2)
      (ha₂ : ∀ y ∈ Set.Icc (-B) B, |a₂ y| ≤ M / 2) :
      clamp (mkG₀ a₁ a₂) =ᵐ[volume.restrict ΩS] mkG₀ a₁ a₂ := by
    filter_upwards [hν₀.ae_abs_youngPairing_le ha₁, hν₀.ae_abs_youngPairing_le ha₂] with x h1 h2
    exact ite_eq_left_iff.mpr fun hnot ↦ (hnot (norm_lin_comb_le h1 h2)).elim
  let mkSeq : ∀ {a₁ a₂ : ℝ → ℝ}, Continuous a₁ → Continuous a₂ →
      (∀ y ∈ Set.Icc (-B) B, |a₁ y| ≤ M / 2) → (∀ y ∈ Set.Icc (-B) B, |a₂ y| ≤ M / 2) →
      (∀ m, ∀ θ : 𝓓(Ω, ℝ), (∀ x, 0 ≤ θ x) →
        0 ≤ ∫ x in ΩS, ⟪mkF a₁ a₂ m x, ∇ (θ : E2 → ℝ) x⟫_ℝ) → WeakDivSeq M :=
    fun {a₁ a₂} ha₁ ha₂ hb₁ hb₂ hnn ↦ ⟨mkF a₁ a₂, clamp (mkG₀ a₁ a₂),
      fun m ↦ ((ha₁.measurable.comp (hvc_m (φ m))).smul measurable_const).add
        ((ha₂.measurable.comp (hvc_m (φ m))).smul measurable_const),
      let hm := ((hν₀.isYoungMeasure.measurable_youngPairing ha₁.stronglyMeasurable).smul
        measurable_const).add ((hν₀.isYoungMeasure.measurable_youngPairing
        ha₂.stronglyMeasurable).smul measurable_const)
      hm.piecewise (measurableSet_le hm.norm measurable_const) measurable_const,
      fun m x ↦ norm_lin_comb_le (hb₁ _ (abs_le.mp (hvc_b (φ m) x)))
        (hb₂ _ (abs_le.mp (hvc_b (φ m) x))),
      fun x ↦ by by_cases h : ‖mkG₀ a₁ a₂ x‖ ≤ M <;> simp [clamp, h, hM], hnn, fun h hh ↦ by
        have hν_int (a : ℝ → ℝ) (ha : Continuous a) (v : E2 → ℝ) (hv : IntegrableOn v ΩS volume) :=
          let ⟨_, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn ha.continuousOn
          intOn_mul_le (hν₀.isYoungMeasure.measurable_youngPairing
            ha.stronglyMeasurable).aestronglyMeasurable (hν₀.ae_abs_youngPairing_le hC) hv
        have hi0 := (innerSL ℝ e0).integrable_comp hh; have hi1 := (innerSL ℝ e1).integrable_comp hh
        have hdot (u₀ u₁ : ℝ) (w : E2) : u₀ * (innerSL ℝ e0) w + u₁ * (innerSL ℝ e1) w =
            ⟪u₀ • e0 + u₁ • e1, w⟫_ℝ := by
          rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]; rfl
        rw [show ∫ x in ΩS, ⟪clamp (mkG₀ a₁ a₂) x, h x⟫_ℝ = (∫ x in ΩS, youngPairing (ν₀ x) a₁ *
            (innerSL ℝ e0) (h x)) + ∫ x in ΩS, youngPairing (ν₀ x) a₂ * (innerSL ℝ e1) (h x) from by
          rw [← integral_add (hν_int a₁ ha₁ _ hi0) (hν_int a₂ ha₂ _ hi1)]
          exact integral_congr_ae ((hclamp_ae hb₁ hb₂).mono fun x hx ↦ by
            dsimp only; rw [hx]; exact (hdot _ _ _).symm)]
        exact ((hconv_vc a₁ ha₁ _ hi0).add (hconv_vc a₂ ha₂ _ hi1)).congr fun m ↦ by
          rw [← integral_add (intOn_comp_mul ha₁ (hvc_m (φ m)) (hvc_b (φ m)) hi0)
            (intOn_comp_mul ha₂ (hvc_m (φ m)) (hvc_b (φ m)) hi1)]
          exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only [mkF]; rw [hdot])⟩
  let G₁S := mkSeq (cont_halfNeg continuous_id q₁) (cont_halfNeg hf_cont q₁)
    (fun y hy ↦ (heb y hy).1) (fun y hy ↦ (heb y hy).2.1) fun m _ hθ ↦
      (halfEntropy_nonneg hf_cont hB (hu_meas (φ m)) (hu_bdd (φ m)) (hu_ent (φ m)) q₁ hθ).1
  let G₂S := mkSeq (cont_halfPos continuous_id q₂) (cont_halfPos hf_cont q₂)
    (fun y hy ↦ (heb y hy).2.2.1) (fun y hy ↦ (heb y hy).2.2.2) fun m _ hθ ↦
      (halfEntropy_nonneg hf_cont hB (hu_meas (φ m)) (hu_bdd (φ m)) (hu_ent (φ m)) q₂ hθ).2
  have hW_ae := ae_zero_of_testFun (measurable_planarWedge G₁S.lim_meas G₂S.lim_meas)
    (ae_of_all _ fun x ↦ (abs_planarWedge_le_norm_mul_norm _ _).trans
      (mul_le_mul (G₁S.lim_bdd x) (G₂S.lim_bdd x) (norm_nonneg _) hM)) fun ψ ↦ by
    have hlim := tendsto_wedge hM G₁S G₂S ψ
    rw [show (fun m ↦ ∫ x in ΩS, ψ x * planarWedge (G₁S.seq m x) (G₂S.seq m x)) = fun _ ↦ 0 from
      funext fun m ↦ integral_eq_zero_of_ae (ae_of_all _ fun x ↦ by
        dsimp only [G₁S, G₂S, mkSeq, mkF]; rw [planarWedge_apply]
        by_cases hy : vc (φ m) x < q₁ <;>
          [simp [halfPos, not_lt.mpr (hy.le.trans (Rat.cast_le.mpr hq₁₂))]; simp [halfNeg, hy]])]
      at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  filter_upwards [hW_ae, hclamp_ae (fun y hy ↦ (heb y hy).1) (fun y hy ↦ (heb y hy).2.1),
    hclamp_ae (fun y hy ↦ (heb y hy).2.2.1) (fun y hy ↦ (heb y hy).2.2.2)] with x hwx h1 h2
  rw [show G₁S.lim x = mkG₀ (halfNeg id q₁) (halfNeg f q₁) x from h1, show G₂S.lim x =
    mkG₀ (halfPos id q₂) (halfPos f q₂) x from h2, planarWedge_apply] at hwx
  simp only [mkG₀, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e01_val, Fin.isValue, mul_one,
    mul_zero, add_zero, zero_add, Pi.zero_apply] at hwx
  simp_rw [youngPairing_apply, integral_halfNeg, integral_halfPos] at hwx; dsimp only [id] at hwx
  linarith

/-- **Compensated-compactness $L^1_{\mathrm{loc}}$ convergence for interior entropy solutions**:
any uniformly $L^\infty$-bounded sequence of Kružkov entropy solutions on $(0,\infty) \times
\mathbb{R}$ for a genuinely nonlinear continuous flux `f` admits a subsequence converging strongly
in $L^1_{\mathrm{loc}}((0,\infty) \times \mathbb{R})$ to a bounded interior Kružkov entropy
solution. -/
theorem exists_subseq_tendsto_l1loc_of_interiorEntropy
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_gn : GenuinelyNonlinear f)
    {B : ℝ} (hB : 0 ≤ B) {u : ℕ → ℝ → ℝ → ℝ}
    (hu_meas : ∀ r, Measurable (Function.uncurry (u r)))
    (hu_bdd : ∀ r, ∀ᵐ p ∂MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ),
      |u r p.1 p.2| ≤ B)
    (hu_ent : ∀ r, TauCeti.PDE.SatisfiesKruzkovEntropy1DOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) f
      (Function.uncurry (u r))) :
    ∃ (φ : ℕ → ℕ) (u_lim : ℝ → ℝ → ℝ),
      StrictMono φ ∧ Measurable (Function.uncurry u_lim) ∧ (∀ t x, |u_lim t x| ≤ B) ∧
      (∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.univ →
        Filter.Tendsto (fun m ↦ ∫ p in K, |u (φ m) p.1 p.2 - u_lim p.1 p.2|)
          Filter.atTop (nhds 0)) ∧
      TauCeti.PDE.SatisfiesKruzkovEntropy1DOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) f
        (Function.uncurry u_lim) := by
  classical
  let vc (r : ℕ) (x : E2) : ℝ := clampB B (u r (e2 x).1 (e2 x).2)
  have hvc_m (r : ℕ) : Measurable (vc r) :=
    measurable_clampB B ((hu_meas r).comp e2.continuous.measurable)
  have hvc_ae (r : ℕ) : ∀ᵐ x ∂volume.restrict ΩS, vc r x = u r (e2 x).1 (e2 x).2 :=
    (e2_mp_Ω.quasiMeasurePreserving.ae (hu_bdd r)).mono fun _ hx ↦ clampB_eq_of_abs_le hx
  obtain ⟨φ, ν₀, hφ_mono, hν₀, hconv_vc, hL1_iff⟩ := exists_subseq_tendsto_youngMeasure_dirac Ω
    hB hvc_m (fun r ↦ ae_of_all _ fun _ ↦ abs_clampB_le hB _)
  obtain ⟨Mf_B, hMf_B⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_cont.continuousOn
  let u₀_E2 (x : E2) : ℝ := clampB B (youngPairing (ν₀ x) id)
  have hu₀_m : Measurable u₀_E2 := measurable_clampB B
    (hν₀.isYoungMeasure.measurable_youngPairing continuous_id.stronglyMeasurable)
  have hae_dirac : ∀ᵐ x ∂volume.restrict ΩS, ν₀ x = Measure.dirac (u₀_E2 x) := by
    filter_upwards [hν₀.ae_measure_compl_Icc_eq_zero,
      (ae_all_iff.mpr fun p : {p : ℚ × ℚ // p.1 ≤ p.2} ↦ kruzkov_rat_ae hf_cont hB hMf_B
        hu_meas hu_bdd hu_ent hν₀ hconv_vc p.val.1 p.val.2 p.property).mono fun x hx q₁ q₂ hq ↦
          hx ⟨(q₁, q₂), hq⟩,
      hν₀.ae_abs_youngPairing_le (fun y hy ↦ abs_le.mpr hy)] with x hx_supp hx_rat hbar
    have := hν₀.isYoungMeasure.isProbabilityMeasure x
    have hbar' : |youngPairing (ν₀ x) id| ≤ B := hbar
    dsimp only [u₀_E2]; rw [clampB_eq_of_abs_le hbar', youngPairing_apply]
    exact isDirac_of_tartar_kruzkov_commutation hx_supp hf_cont hf_gn
      (kruzkov_rat_extend hx_supp hf_cont hx_rat)
  have hL1_E2 := (hL1_iff u₀_E2 hu₀_m (ae_of_all _ fun x ↦ abs_clampB_le hB _)).mp hae_dirac
  let u_lim (t x : ℝ) : ℝ := u₀_E2 (e2.symm (t, x))
  have hu_lim_m : Measurable (Function.uncurry u_lim) := hu₀_m.comp e2.symm.continuous.measurable
  have hloc_bdd (g : ℝ × ℝ → ℝ) (hg : Measurable g) (Cg : ℝ) (hCg : ∀ p, |g p| ≤ Cg) :
      LocallyIntegrableOn g D (volume : Measure (ℝ × ℝ)) := fun p _ ↦
    ⟨Metric.closedBall p 1, mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds p zero_lt_one),
      intOn_closedBall_of_bdd hg.aestronglyMeasurable (ae_of_all _ hCg)⟩
  refine ⟨φ, u_lim, hφ_mono, hu_lim_m, fun _ _ ↦ abs_clampB_le hB _,
    fun K hK hKD ↦ (hL1_E2 (e2 ⁻¹' K) (e2.toHomeomorph.isCompact_preimage.mpr hK)
      (fun _ hx ↦ hKD hx)).congr fun m ↦ ?_,
    ⟨hloc_bdd _ hu_lim_m B fun _ ↦ abs_clampB_le hB _,
      hloc_bdd (f ∘ Function.uncurry u_lim) (hf_cont.measurable.comp hu_lim_m) Mf_B fun _ ↦
        hMf_B _ (abs_le.mp (abs_clampB_le hB _)), fun k ψ hψ ↦ ?_⟩⟩
  · have hm_sub : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ |u (φ m) p.1 p.2 - u_lim p.1 p.2|)
        (Measure.map e2Meas (volume.restrict (e2Meas ⁻¹' K))) :=
      (continuous_abs.measurable.comp ((hu_meas (φ m)).sub hu_lim_m)).aestronglyMeasurable
    rw [← (e2_mp.restrict_preimage_emb e2Meas.measurableEmbedding K).map_eq,
      integral_map e2Meas.measurable.aemeasurable hm_sub]
    refine integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset
      (show e2Meas ⁻¹' K ⊆ ΩS from fun _ hx ↦ hKD hx) (hvc_ae (φ m))).mono fun x hx ↦ ?_)
    change |vc (φ m) x - u₀_E2 x| = |u (φ m) (e2 x).1 (e2 x).2 - u_lim (e2 x).1 (e2 x).2|
    rw [hx]; dsimp only [u_lim]; rw [show ((e2 x).1, (e2 x).2) = e2 x from rfl, e2.symm_apply_apply]
  have hψ_sm := hψ.isSmoothCompactTestOn
  have hψ_cd1 : ContDiff ℝ 1 ψ := hψ_sm.contDiff.of_le (by simp)
  let dt_D (p : ℝ × ℝ) : ℝ := deriv (fun s ↦ ψ (s, p.2)) p.1
  let dx_D (p : ℝ × ℝ) : ℝ := deriv (fun w ↦ ψ (p.1, w)) p.2
  have hi_e2 {g : ℝ × ℝ → ℝ} (hg : IntegrableOn g D volume) : IntegrableOn (g ∘ e2) ΩS volume :=
    (e2_mp.integrableOn_comp_preimage e2Meas.measurableEmbedding).mpr hg
  have hdt_i := hi_e2 (integrable_deriv_t_smoothCompactTest hψ_sm).integrableOn
  have hdx_i := hi_e2 (integrable_deriv_x_smoothCompactTest hψ_sm).integrableOn
  have h_map_int (w : ℝ × ℝ → ℝ) (w_E2 : E2 → ℝ) (hwm : Measurable w) (hw_E2m : Measurable w_E2)
      (hw_E2b : ∀ x, |w_E2 x| ≤ B) (hwe : ∀ᵐ x ∂volume.restrict ΩS, w_E2 x = w (e2 x)) :
      (∫ x in ΩS, |w_E2 x - k| * (dt_D ∘ e2) x) +
        (∫ x in ΩS, kruzkovFlux f k (w_E2 x) * (dx_D ∘ e2) x) =
      ∫ p in D, (|w p - k| * dt_D p + kruzkovFlux f k (w p) * dx_D p) := by
    have hi1 : IntegrableOn (fun x ↦ |w_E2 x - k| * (dt_D ∘ e2) x) ΩS volume :=
      intOn_comp_mul (continuous_id.sub (continuous_const (y := k))).abs hw_E2m hw_E2b hdt_i
    have hi2 : IntegrableOn (fun x ↦ kruzkovFlux f k (w_E2 x) * (dx_D ∘ e2) x) ΩS volume :=
      intOn_comp_mul (cont_kruzkovFlux hf_cont k) hw_E2m hw_E2b hdx_i
    have hm_D : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ |w p - k| * dt_D p +
        kruzkovFlux f k (w p) * dx_D p) (Measure.map e2Meas (volume.restrict ΩS)) :=
      (((continuous_abs.measurable.comp (hwm.sub measurable_const)).mul (cont_deriv_fst
        hψ_cd1).measurable).add (((cont_kruzkovFlux hf_cont k).measurable.comp hwm).mul
        (cont_deriv_snd hψ_cd1).measurable)).aestronglyMeasurable
    rw [← integral_add hi1 hi2, ← e2_mp_Ω.map_eq, integral_map e2Meas.measurable.aemeasurable hm_D]
    exact integral_congr_ae (hwe.mono fun x hx ↦ by dsimp only; rw [hx]; rfl)
  have hsum := (hconv_vc (fun y ↦ |y - k|) (continuous_id.sub continuous_const).abs _ hdt_i).add
    (hconv_vc (fun y ↦ kruzkovFlux f k y) (cont_kruzkovFlux hf_cont k) _ hdx_i)
  have h_yp (p : ℝ → ℝ) (g : E2 → ℝ) : ∫ x in ΩS, youngPairing (ν₀ x) p * g x =
      ∫ x in ΩS, p (u₀_E2 x) * g x :=
    integral_congr_ae (hae_dirac.mono fun x hx ↦ by dsimp only; rw [hx, youngPairing_dirac])
  change 0 ≤ ∫ p in D, (|Function.uncurry u_lim p - k| * dt_D p +
    kruzkovFlux f k (Function.uncurry u_lim p) * dx_D p)
  rw [← h_map_int (Function.uncurry u_lim) u₀_E2 hu_lim_m hu₀_m (fun x ↦ abs_clampB_le hB _)
    (ae_of_all _ fun x ↦ by
      change u₀_E2 x = u₀_E2 (e2.symm ((e2 x).1, (e2 x).2))
      rw [show ((e2 x).1, (e2 x).2) = e2 x from rfl, e2.symm_apply_apply]),
    ← h_yp (fun y ↦ |y - k|), ← h_yp (kruzkovFlux f k)]
  exact neg_nonpos.mp (le_of_tendsto hsum.neg (Filter.Eventually.of_forall fun m ↦ neg_nonpos.mpr
    (by rw [h_map_int (Function.uncurry (u (φ m))) (vc (φ m)) (hu_meas (φ m)) (hvc_m (φ m))
          (fun _ ↦ abs_clampB_le hB _) (hvc_ae (φ m))]; exact (hu_ent (φ m)).entropy_ineq k hψ)))

end PaperLib.ScalarConservation
