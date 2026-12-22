module

public import PaperLib.Analysis.VortexFilament.PeriodicCurve
public import PaperLib.Analysis.VortexFilament.PeriodicCurveImpulse
public import PaperLib.Analysis.VortexFilament.PeriodicFlow
public import TauCeti.Analysis.Sobolev.Circle.Basic

import PaperLib.Analysis.VortexFilament.PeriodicCubicNLS
import PaperLib.Analysis.VortexFilament.PeriodicHasimotoFrame
import PaperLib.Analysis.VortexFilament.PeriodicHasimotoInit
import PaperLib.Analysis.VortexFilament.PeriodicHasimotoTransform
import PaperLib.Analysis.VortexFilament.PeriodicSchrodingerGroup
import PaperLib.Analysis.VortexFilament.PeriodicSobolevTools
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Compact
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Sobolev.Circle.Derivative
import TauCeti.Analysis.Sobolev.Circle.OfContinuousMap
import TauCeti.Analysis.Sobolev.Circle.Rotation

/-!
# Global $H^4$ Existence for Periodic Da Rios Binormal Curvature Flow

Unconditional proof under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
global $H^4(\mathbb{T}_L; \mathbb{R}^3)$ existence for the periodic Da Rios binormal curvature flow
$$\partial_t x = \partial_s x \wedge \partial_s^2 x$$
on $\mathbb{T}_L = \mathbb{R} / L\mathbb{Z}$ ($L > 0$) starting from any real-valued
arclength-parametrized periodic initial datum $x_0 \in H^4(\mathbb{T}_L; \mathbb{R}^3)$.

The construction combines:
1. the forward periodic parallel-frame Hasimoto transform (`exists_periodicHasimoto_init`),
2. global $H^2$ periodic focusing cubic NLS solutions approximated uniformly by classical $H^4$
   solutions (`exists_periodicCubicNLS_h2_approx`),
3. zero-curvature Lax pair frame reconstruction with holonomy preservation
   (`exists_periodicHasimoto_frame_evolution`),
4. a three-step $C^1 \to H^1 \to H^2 \to H^3$ Sobolev regularity bootstrap for the reconstructed
   tangent vector field, and
5. Bochner integration in $H^2(\mathbb{T}_L; \mathbb{C}^3)$ followed by a final spatial derivative
   lift to $H^4(\mathbb{T}_L; \mathbb{C}^3)$.

## Main declarations

- **Global $H^4$ existence**: `VortexFilament.exists_periodicBinormalSolution`.
-/

public section

namespace VortexFilament

open Complex Matrix Real TauCeti TauCeti.CircleSobolev

open scoped Topology

local notation "E₃" => EuclideanSpace ℂ (Fin 3)
local notation "R₃" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Private Conjugation, Periodic Lifting, and Frame Calculus Helpers -/

section Helpers

private lemma memℓp_conjSobolevE3 {s : ℝ} (u : CircleSobolev s E₃) :
    Memℓp (fun n : ℤ ↦ weight s n • conjVec3 (u.coeff (-n))) 2 := by
  rw [memℓp_weight_smul_iff]
  have hsum := (hasSum_sq_weight_mul_norm_coeff u).summable
  refine (hsum.comp_injective neg_injective).congr fun n ↦ ?_
  simp only [Function.comp_apply, weight_neg_right, norm_conjVec3]

private noncomputable def conjSobolevE3 {s : ℝ} (u : CircleSobolev s E₃) :
    CircleSobolev s E₃ where
  coeff n := conjVec3 (u.coeff (-n))
  memℓp_weight_smul_coeff := memℓp_conjSobolevE3 u

private lemma coeff_conjSobolevE3 {s : ℝ} (u : CircleSobolev s E₃) (n : ℤ) :
    (conjSobolevE3 u).coeff n = conjVec3 (u.coeff (-n)) := rfl

private lemma norm_conjSobolevE3 {s : ℝ} (u : CircleSobolev s E₃) :
    ‖conjSobolevE3 u‖ = ‖u‖ := by
  have h1 := hasSum_norm_sq (conjSobolevE3 u)
  have h2 := (Equiv.neg ℤ).hasSum_iff.mpr (hasSum_norm_sq u)
  have hsq : ‖conjSobolevE3 u‖ ^ 2 = ‖u‖ ^ 2 :=
    h1.unique (h2.congr_fun fun n ↦ by
      simp only [Function.comp_apply, Equiv.neg_apply, coeff_conjSobolevE3, weight_neg_right,
        norm_conjVec3])
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq

private lemma conjSobolevE3_sub {s : ℝ} (u v : CircleSobolev s E₃) :
    conjSobolevE3 (u - v) = conjSobolevE3 u - conjSobolevE3 v :=
  CircleSobolev.ext (funext fun n ↦ by simp [coeff_conjSobolevE3])

private lemma continuous_conjSobolevE3 {s : ℝ} : Continuous (conjSobolevE3 (s := s)) := by
  refine (Isometry.of_dist_eq fun u v ↦ ?_).continuous
  rw [dist_eq_norm, dist_eq_norm, ← conjSobolevE3_sub, norm_conjSobolevE3]

private lemma conj_fourier_mode {L : ℝ} (n : ℤ) (θ : AddCircle L) :
    starRingEnd ℂ (AddCircle.fourier n θ) = AddCircle.fourier (-n) θ := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ
  simp only [AddCircle.fourier_coe_apply, ← Complex.exp_conj, map_div₀, map_mul, map_ofNat,
    Complex.conj_ofReal, Complex.conj_I, map_intCast, Int.cast_neg]
  congr 1; ring

private lemma toContinuousMap_conjSobolevE3 (L : ℝ) [Fact (0 < L)] {s : ℝ} (hs : 1 / 2 < s)
    (u : CircleSobolev s E₃) (θ : AddCircle L) :
    toContinuousMap L hs (conjSobolevE3 u) θ = conjVec3 (toContinuousMap L hs u θ) := by
  have hsum : HasSum (fun n : ℤ ↦ AddCircle.fourier n θ • u.coeff n)
      (toContinuousMap L hs u θ) := by
    simpa only [ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply',
      ContinuousMap.const_apply] using
      (hasSum_toContinuousMap L hs u).mapL (ContinuousMap.evalCLM ℂ θ)
  have hsum_c : HasSum (fun n : ℤ ↦ AddCircle.fourier n θ • (conjSobolevE3 u).coeff n)
      (toContinuousMap L hs (conjSobolevE3 u) θ) := by
    simpa only [ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply',
      ContinuousMap.const_apply] using
      (hasSum_toContinuousMap L hs (conjSobolevE3 u)).mapL (ContinuousMap.evalCLM ℂ θ)
  have hconj := hsum.mapL conjVec3.toContinuousLinearMap
  have hneg := (Equiv.neg ℤ).hasSum_iff.mpr hsum_c
  refine hneg.unique (hconj.congr_fun fun n ↦ ?_)
  simp only [ContinuousLinearEquiv.coe_coe, Function.comp_apply, Equiv.neg_apply,
    conjVec3_smul, conj_fourier_mode, coeff_conjSobolevE3, neg_neg]

private noncomputable def rePeriodic {s : ℝ} (hs : 1 / 2 < s)
    (c : CircleSobolev s ℂ) (v : CircleSobolev s E₃) : CircleSobolev s E₃ :=
  (1 / 2 : ℂ) • (smulPeriodic hs (conjSobolev c) v + smulPeriodic hs c (conjSobolevE3 v))

private lemma continuous_rePeriodic_comp {s : ℝ} (hs : 1 / 2 < s) {X : Type*}
    [TopologicalSpace X] {c : X → CircleSobolev s ℂ} {v : X → CircleSobolev s E₃}
    (hc : Continuous c) (hv : Continuous v) :
    Continuous fun x ↦ rePeriodic hs (c x) (v x) := by
  have h1 : Continuous fun x ↦ smulPeriodic hs (conjSobolev (c x)) (v x) :=
    ((smulPeriodic hs).continuous.comp (continuous_conjSobolev.comp hc)).clm_apply hv
  have h2 : Continuous fun x ↦ smulPeriodic hs (c x) (conjSobolevE3 (v x)) :=
    ((smulPeriodic hs).continuous.comp hc).clm_apply (continuous_conjSobolevE3.comp hv)
  exact (h1.add h2).const_smul (1 / 2 : ℂ)

private lemma toContinuousMap_rePeriodic (L : ℝ) [Fact (0 < L)] {s : ℝ} (hs : 1 / 2 < s)
    (c : CircleSobolev s ℂ) (v : CircleSobolev s E₃) (θ : AddCircle L) :
    toContinuousMap L hs (rePeriodic hs c v) θ =
      ofRealE3 (reE3 (starRingEnd ℂ (toContinuousMap L hs c θ) • toContinuousMap L hs v θ)) := by
  ext i
  simp only [rePeriodic, map_smul, map_add, smul_apply, add_apply,
    toContinuousMap_smulPeriodic, toContinuousMap_conjSobolev, toContinuousMap_conjSobolevE3,
    PiLp.smul_apply, PiLp.add_apply, conjVec3_apply, ofRealE3_apply, reE3_apply, smul_eq_mul]
  set z : ℂ := starRingEnd ℂ (toContinuousMap L hs c θ) * toContinuousMap L hs v θ i
  have hconj : toContinuousMap L hs c θ * starRingEnd ℂ (toContinuousMap L hs v θ i) =
      starRingEnd ℂ z := by
    simp [z]
  rw [hconj, Complex.add_conj]
  push_cast
  ring

private noncomputable def periodicToC (L : ℝ) {E : Type*} [TopologicalSpace E]
    (f : ℝ → E) (hf : Continuous f) (hper : Function.Periodic f L) : C(AddCircle L, E) :=
  ⟨hper.lift, continuous_quot_lift _ hf⟩

private lemma periodicToC_apply (L : ℝ) {E : Type*} [TopologicalSpace E]
    (f : ℝ → E) (hf : Continuous f) (hper : Function.Periodic f L) (s : ℝ) :
    periodicToC L f hf hper (s : AddCircle L) = f s := rfl

private lemma continuous_periodicToC (L : ℝ) [hL : Fact (0 < L)] {E : Type*}
    [PseudoMetricSpace E] {g : ℝ → ℝ → E} (hg : Continuous (Function.uncurry g))
    (hper : ∀ t, Function.Periodic (g t) L) :
    Continuous fun t ↦ periodicToC L (g t)
      (hg.comp (continuous_const.prodMk continuous_id)) (hper t) := by
  rw [Metric.continuous_iff]
  intro t₀ ε hε
  let K : Set (ℝ × ℝ) := Set.Icc (t₀ - 1) (t₀ + 1) ×ˢ Set.Icc (0 : ℝ) L
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have huc := hK.uniformContinuousOn_of_continuous hg.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hdist⟩ := huc (ε / 2) (half_pos hε)
  refine ⟨min δ 1, lt_min hδ zero_lt_one, fun t ht ↦ ?_⟩
  have hlt1 : dist t t₀ < 1 := lt_of_lt_of_le ht (min_le_right _ _)
  have hltδ : dist t t₀ < δ := lt_of_lt_of_le ht (min_le_left _ _)
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  rw [ContinuousMap.dist_le (by positivity)]
  intro θ
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ
  let s : ℝ := Int.fract (x / L) * L
  have hs_mem : s ∈ Set.Icc (0 : ℝ) L := by
    have h0 := Int.fract_nonneg (x / L)
    have h1 := (Int.fract_lt_one (x / L)).le
    exact ⟨mul_nonneg h0 hL.out.le, by nlinarith [hL.out]⟩
  have hx_eq : (x : AddCircle L) = (s : AddCircle L) := by
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
    refine ⟨-⌊x / L⌋, ?_⟩
    simp only [zsmul_eq_mul, Int.cast_neg, neg_mul, s, Int.fract]
    field_simp [hL.out.ne']
    ring
  rw [hx_eq]
  change dist (g t s) (g t₀ s) ≤ ε / 2
  have hmem1 : (t, s) ∈ K := ⟨⟨by linarith [(abs_lt.mp (by simpa [Real.dist_eq] using hlt1)).1],
    by linarith [(abs_lt.mp (by simpa [Real.dist_eq] using hlt1)).2]⟩, hs_mem⟩
  have hmem2 : (t₀, s) ∈ K := ⟨⟨by linarith, by linarith⟩, hs_mem⟩
  have hpd : dist (t, s) (t₀, s) < δ := by
    simpa [Prod.dist_eq, max_eq_left (dist_nonneg (x := t) (y := t₀))] using hltδ
  exact (hdist (t, s) hmem1 (t₀, s) hmem2 hpd).le

private lemma norm_le_of_derivative_circleSobolev_eq {L : ℝ} [Fact (0 < L)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {s t : ℝ} (hs : 0 ≤ s)
    (hst : s + 1 = t) (v : CircleSobolev t E) :
    ‖v‖ ≤ ‖CircleSobolev.inclusion (by linarith : (0 : ℝ) ≤ t) v‖ +
      (L / π) * ‖CircleSobolev.derivative L hst.le v‖ := by
  subst hst
  exact norm_le_of_derivative_circleSobolev hs v

private lemma continuous_of_derivative_circleSobolev {L : ℝ} [hL : Fact (0 < L)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {s t : ℝ} (hs : 0 ≤ s)
    (hst : s + 1 = t) {v : ℝ → CircleSobolev t E}
    (h0 : Continuous fun τ ↦ CircleSobolev.inclusion (by linarith : (0 : ℝ) ≤ t) (v τ))
    (hd : Continuous fun τ ↦ CircleSobolev.derivative L hst.le (v τ)) :
    Continuous v := by
  have hC : 0 < L / π := div_pos hL.out Real.pi_pos
  rw [Metric.continuous_iff] at h0 hd ⊢
  intro t₀ ε hε
  obtain ⟨δ₁, hδ₁, h1⟩ := h0 t₀ (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, h2⟩ := hd t₀ (ε / (2 * (L / π))) (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun τ hτ ↦ ?_⟩
  have hle := norm_le_of_derivative_circleSobolev_eq (L := L) hs hst (v τ - v t₀)
  rw [map_sub, map_sub] at hle
  have hb1 := h1 τ (lt_of_lt_of_le hτ (min_le_left _ _))
  have hb2 := h2 τ (lt_of_lt_of_le hτ (min_le_right _ _))
  rw [dist_eq_norm] at hb1 hb2 ⊢
  calc ‖v τ - v t₀‖
      ≤ ‖CircleSobolev.inclusion (by linarith : (0 : ℝ) ≤ t) (v τ) -
            CircleSobolev.inclusion (by linarith : (0 : ℝ) ≤ t) (v t₀)‖ +
          (L / π) * ‖CircleSobolev.derivative L hst.le (v τ) -
            CircleSobolev.derivative L hst.le (v t₀)‖ := hle
    _ < ε / 2 + (L / π) * (ε / (2 * (L / π))) :=
        add_lt_add hb1 (mul_lt_mul_of_pos_left hb2 hC)
    _ = ε := by field_simp [hL.out.ne', Real.pi_ne_zero]; ring

private lemma exists_c1_h1_of_periodic (L : ℝ) [Fact (0 < L)]
    {f g : ℝ → ℝ → E₃}
    (hf : Continuous (Function.uncurry f)) (hg : Continuous (Function.uncurry g))
    (hf_per : ∀ t, Function.Periodic (f t) L) (hg_per : ∀ t, Function.Periodic (g t) L)
    (hderiv : ∀ t s : ℝ, HasDerivAt (f t) (g t s) s) :
    ∃ u : ℝ → CircleSobolev 1 E₃,
      Continuous u ∧
      (∀ t s : ℝ, toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 1) (u t) (s : AddCircle L) =
        f t s) ∧
      (∀ t : ℝ, CircleSobolev.derivative L (by norm_num : (0 : ℝ) + 1 ≤ 1) (u t) =
        ofContinuousMap L (periodicToC L (g t)
          (hg.comp (continuous_const.prodMk continuous_id)) (hg_per t))) := by
  let fC : ℝ → C(AddCircle L, E₃) := fun t ↦
    periodicToC L (f t) (hf.comp (continuous_const.prodMk continuous_id)) (hf_per t)
  let gC : ℝ → C(AddCircle L, E₃) := fun t ↦
    periodicToC L (g t) (hg.comp (continuous_const.prodMk continuous_id)) (hg_per t)
  have hfC_cont : Continuous fC := continuous_periodicToC L hf hf_per
  have hgC_cont : Continuous gC := continuous_periodicToC L hg hg_per
  choose u hu_map hu_der using fun t ↦
    CircleSobolev.exists_toContinuousMap_eq_and_derivative_eq (T := L) (fC t) (gC t) (hderiv t)
  have hu_cont : Continuous u := by
    refine continuous_of_derivative_circleSobolev (L := L) (s := 0) (t := 1) le_rfl (by norm_num)
      ?_ ?_
    · have heq : (fun t ↦ CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) (u t)) =
          fun t ↦ ofContinuousMap L (fC t) := funext fun t ↦ by
        rw [← hu_map t, ofContinuousMap_toContinuousMap]
      rw [heq]; exact (ofContinuousMap L).continuous.comp hfC_cont
    · have heq : (fun t ↦ CircleSobolev.derivative L (by norm_num : (0 : ℝ) + 1 ≤ 1) (u t)) =
          fun t ↦ ofContinuousMap L (gC t) := funext hu_der
      rw [heq]; exact (ofContinuousMap L).continuous.comp hgC_cont
  exact ⟨u, hu_cont, fun t s ↦ by rw [hu_map t]; rfl, hu_der⟩

private lemma exists_succ_continuous_of_derivative {L : ℝ} [Fact (0 < L)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {s t : ℝ} (hs : 0 ≤ s)
    (hst : s + 1 = t) {u : ℝ → CircleSobolev 1 E} {g : ℝ → CircleSobolev s E}
    (hu : Continuous u) (hg : Continuous g)
    (hder : ∀ τ, CircleSobolev.derivative L (by norm_num : (0 : ℝ) + 1 ≤ 1) (u τ) =
      CircleSobolev.inclusion hs (g τ)) :
    ∃ v : ℝ → CircleSobolev t E,
      Continuous v ∧
      (∀ τ, CircleSobolev.inclusion (by linarith : (0 : ℝ) ≤ t) (v τ) =
        CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) (u τ)) ∧
      (∀ τ, CircleSobolev.derivative L hst.le (v τ) = g τ) := by
  subst hst
  choose v hv_inc hv_der using fun τ ↦
    exists_circleSobolev_succ_of_derivative (L := L) hs (u τ) (g τ) (hder τ)
  have hv_cont : Continuous v :=
    continuous_of_derivative_circleSobolev (L := L) hs rfl
      (by
        rw [show (fun τ ↦ CircleSobolev.inclusion (by linarith : (0 : ℝ) ≤ s + 1) (v τ)) =
            fun τ ↦ CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) (u τ) from funext hv_inc]
        exact (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)).continuous.comp hu)
      (by
        rw [show (fun τ ↦ CircleSobolev.derivative L (le_refl (s + 1)) (v τ)) = g
            from funext hv_der]
        exact hg)
  exact ⟨v, hv_cont, hv_inc, hv_der⟩

private lemma continuous_galileanBoost_curve (L : ℝ) {s : ℝ} (α : ℝ)
    {u : ℝ → CircleSobolev s ℂ} (hu : Continuous u) :
    Continuous fun t ↦ galileanBoost L α t (u t) := by
  have heq : (fun t ↦ galileanBoost L α t (u t)) = fun t : ℝ ↦
      Complex.exp (-Complex.I * ((α : ℂ) ^ 2 * (t : ℂ))) •
        CircleSobolev.rotate (((-2 : ℝ) * α * t : ℝ) : AddCircle L) (u t) :=
    funext fun t ↦ galileanBoost_def L α t (u t)
  rw [heq]
  exact (Complex.continuous_exp.comp
      (continuous_const.mul (continuous_const.mul Complex.continuous_ofReal))).smul
    (CircleSobolev.continuous_rotate.comp
      ((QuotientAddGroup.continuous_mk.comp (continuous_const.mul continuous_id)).prodMk hu))

private lemma hasDerivAt_frameCol {F : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {F' : Matrix (Fin 3) (Fin 3) ℝ} {t : ℝ} (hF : HasDerivAt F F' t) (j : Fin 3) :
    HasDerivAt (fun s ↦ frameCol (F s) j) (frameCol F' j) t := by
  have hev : (fun s ↦ frameCol (F s) j) = fun s ↦ matCLMEquiv (F s) (e3Basis j) :=
    funext fun s ↦ by rw [matCLMEquiv_apply_vec, frameCol_eq_matMulR3]
  rw [hev]
  simpa only [matCLMEquiv_apply_vec, frameCol_eq_matMulR3, map_zero, add_zero] using
    (hasDerivAt_mat_iff_clm.mp hF).clm_apply (hasDerivAt_const t (e3Basis j))

private lemma hasDerivAt_ofRealE3_frameCol {F : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {F' : Matrix (Fin 3) (Fin 3) ℝ} {t : ℝ} (hF : HasDerivAt F F' t) (j : Fin 3) :
    HasDerivAt (fun s ↦ ofRealE3 (frameCol (F s) j)) (ofRealE3 (frameCol F' j)) t :=
  ofRealE3.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_frameCol hF j)

private lemma hasDerivAt_frameNormal {F : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {F' : Matrix (Fin 3) (Fin 3) ℝ} {t : ℝ} (hF : HasDerivAt F F' t) :
    HasDerivAt (fun s ↦ frameNormal (F s)) (frameNormal F') t := by
  have heq : (fun s ↦ frameNormal (F s)) =
      fun s ↦ ofRealE3 (frameCol (F s) 1) + Complex.I • ofRealE3 (frameCol (F s) 2) :=
    funext fun s ↦ frameNormal_def (F s)
  rw [heq, frameNormal_def]
  exact (hasDerivAt_ofRealE3_frameCol hF 1).add
    ((hasDerivAt_ofRealE3_frameCol hF 2).const_smul Complex.I)

private lemma frameCol_mul_rotFrame_zero (F : Matrix (Fin 3) (Fin 3) ℝ) (θ : ℝ) :
    frameCol (F * rotFrame θ) 0 = frameCol F 0 := by
  ext i
  simp [frameCol_apply, Matrix.mul_apply, Fin.sum_univ_three, rotFrame_apply]

private lemma frameCol_mul_hasimotoSpaceMat_one (F : Matrix (Fin 3) (Fin 3) ℝ) (ψ : ℂ) :
    frameCol (F * hasimotoSpaceMat ψ) 1 = -(ψ.re • frameCol F 0) := by
  ext i
  simp [frameCol_apply, Matrix.mul_apply, Fin.sum_univ_three, hasimotoSpaceMat_apply]
  ring

private lemma frameCol_mul_hasimotoSpaceMat_two (F : Matrix (Fin 3) (Fin 3) ℝ) (ψ : ℂ) :
    frameCol (F * hasimotoSpaceMat ψ) 2 = -(ψ.im • frameCol F 0) := by
  ext i
  simp [frameCol_apply, Matrix.mul_apply, Fin.sum_univ_three, hasimotoSpaceMat_apply]
  ring

end Helpers

/-! ### 2. Three-Step Sobolev Bootstrap for the Reconstructed Tangent Field -/

section TangentBootstrap

private lemma exists_frame_c1_h1 (L : ℝ) [Fact (0 < L)]
    (α : ℝ) {w : ℝ → CircleSobolev 2 ℂ} (hw : Continuous w)
    {F : ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hF_cont : Continuous (Function.uncurry F))
    (hF_hol : ∀ t s : ℝ, F t (s + L) = F t s * rotFrame (-α * L))
    (hF_s : ∀ t s : ℝ, HasDerivAt (fun σ ↦ F t σ)
      (F t s * hasimotoSpaceMat (Complex.exp (Complex.I * (α * s : ℝ)) *
        toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 2) (w t) (s : AddCircle L))) s) :
    ∃ (T₁ N₁ : ℝ → CircleSobolev 1 E₃),
      Continuous T₁ ∧ Continuous N₁ ∧
      (∀ t s : ℝ, toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 1) (T₁ t) (s : AddCircle L) =
        ofRealE3 (frameCol (F t s) 0)) ∧
      (∀ t s : ℝ, toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 1) (N₁ t) (s : AddCircle L) =
        Complex.exp (-Complex.I * (α * s : ℝ)) • frameNormal (F t s)) ∧
      (∀ t : ℝ, ∃ gT gN : C(AddCircle L, E₃),
        (∀ s : ℝ, gT (s : AddCircle L) = ofRealE3 (reE3 (starRingEnd ℂ
          (toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 2) (w t) (s : AddCircle L)) •
          (Complex.exp (-Complex.I * (α * s : ℝ)) • frameNormal (F t s))))) ∧
        (∀ s : ℝ, gN (s : AddCircle L) = (-Complex.I * (α : ℂ)) •
          (Complex.exp (-Complex.I * (α * s : ℝ)) • frameNormal (F t s)) -
          toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 2) (w t) (s : AddCircle L) •
            ofRealE3 (frameCol (F t s) 0)) ∧
        CircleSobolev.derivative L (by norm_num : (0 : ℝ) + 1 ≤ 1) (T₁ t) =
          ofContinuousMap L gT ∧
        CircleSobolev.derivative L (by norm_num : (0 : ℝ) + 1 ≤ 1) (N₁ t) =
          ofContinuousMap L gN) := by
  let T_raw : ℝ → ℝ → E₃ := fun t s ↦ ofRealE3 (frameCol (F t s) 0)
  let N_raw : ℝ → ℝ → E₃ := fun t s ↦
    Complex.exp (-Complex.I * (α * s : ℝ)) • frameNormal (F t s)
  have hcol_cont (j : Fin 3) : Continuous fun p : ℝ × ℝ ↦ frameCol (F p.1 p.2) j := by
    have heq : (fun p : ℝ × ℝ ↦ frameCol (F p.1 p.2) j) =
        fun p ↦ WithLp.toLp 2 (fun i ↦ F p.1 p.2 i j) :=
      funext fun p ↦ frameCol_def (F p.1 p.2) j
    rw [heq]
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun i ↦
      (continuous_apply j).comp ((continuous_apply i).comp hF_cont))
  have hT_raw_cont : Continuous (Function.uncurry T_raw) :=
    ofRealE3.continuous.comp (hcol_cont 0)
  have hFN_cont : Continuous fun p : ℝ × ℝ ↦ frameNormal (F p.1 p.2) := by
    have heq : (fun p : ℝ × ℝ ↦ frameNormal (F p.1 p.2)) =
        fun p ↦ ofRealE3 (frameCol (F p.1 p.2) 1) + Complex.I • ofRealE3 (frameCol (F p.1 p.2) 2) :=
      funext fun p ↦ frameNormal_def (F p.1 p.2)
    rw [heq]
    exact (ofRealE3.continuous.comp (hcol_cont 1)).add
      ((ofRealE3.continuous.comp (hcol_cont 2)).const_smul Complex.I)
  have hN_raw_cont : Continuous (Function.uncurry N_raw) :=
    (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.mul continuous_snd)))).smul hFN_cont
  have hT_raw_per : ∀ t, Function.Periodic (T_raw t) L := fun t s ↦ by
    simp only [T_raw, hF_hol t s, frameCol_mul_rotFrame_zero]
  have hN_raw_per : ∀ t, Function.Periodic (N_raw t) L := fun t s ↦ by
    dsimp only [N_raw]
    rw [hF_hol t s, show -α * L = -(α * L) by ring, frameNormal_mul_rotFrame_neg, smul_smul,
      ← Complex.exp_add]
    congr 2; push_cast; ring
  have hw_eval_cont : Continuous fun p : ℝ × ℝ ↦
      toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 2) (w p.1) (p.2 : AddCircle L) :=
    continuous_eval.comp
      ((((toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 2)).continuous.comp hw).comp
        continuous_fst).prodMk (QuotientAddGroup.continuous_mk.comp continuous_snd))
  let gT_raw : ℝ → ℝ → E₃ := fun t s ↦
    ofRealE3 (reE3 (starRingEnd ℂ
      (toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 2) (w t) (s : AddCircle L)) • N_raw t s))
  let gN_raw : ℝ → ℝ → E₃ := fun t s ↦
    (-Complex.I * (α : ℂ)) • N_raw t s -
      toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 2) (w t) (s : AddCircle L) • T_raw t s
  have hgT_raw_cont : Continuous (Function.uncurry gT_raw) :=
    ofRealE3.continuous.comp (reE3.continuous.comp
      ((Complex.conjCLE.continuous.comp hw_eval_cont).smul hN_raw_cont))
  have hgN_raw_cont : Continuous (Function.uncurry gN_raw) :=
    (hN_raw_cont.const_smul (-Complex.I * (α : ℂ))).sub (hw_eval_cont.smul hT_raw_cont)
  have hgT_raw_per : ∀ t, Function.Periodic (gT_raw t) L := fun t s ↦ by
    dsimp only [gT_raw]
    rw [hN_raw_per t s]
    simp only [QuotientAddGroup.mk_add, AddCircle.coe_period, add_zero]
  have hgN_raw_per : ∀ t, Function.Periodic (gN_raw t) L := fun t s ↦ by
    dsimp only [gN_raw]
    rw [hN_raw_per t s, hT_raw_per t s]
    simp only [QuotientAddGroup.mk_add, AddCircle.coe_period, add_zero]
  have hT_deriv (t s : ℝ) : HasDerivAt (T_raw t) (gT_raw t s) s := by
    have h1 := hasDerivAt_ofRealE3_frameCol (hF_s t s) 0
    rw [frameCol_mul_hasimotoSpaceMat_zero] at h1
    have hphase : starRingEnd ℂ (Complex.exp (Complex.I * (α * s : ℝ)) *
          toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 2) (w t) (s : AddCircle L)) •
          frameNormal (F t s) =
        starRingEnd ℂ (toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 2) (w t) (s : AddCircle L)) •
          N_raw t s := by
      dsimp only [N_raw]
      rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
        mul_comm (Complex.exp _), smul_smul, neg_mul]
    rw [hphase] at h1
    exact h1
  have hN_deriv (t s : ℝ) : HasDerivAt (N_raw t) (gN_raw t s) s := by
    have hexp : HasDerivAt (fun σ : ℝ ↦ Complex.exp (-Complex.I * (α * σ : ℝ)))
        ((-Complex.I * (α : ℂ)) * Complex.exp (-Complex.I * (α * s : ℝ))) s := by
      have h1 : HasDerivAt (fun σ : ℝ ↦ α * σ) α s := by
        simpa using (hasDerivAt_id s).const_mul α
      simpa [mul_comm] using (h1.ofReal_comp.const_mul (-Complex.I)).cexp
    have hFN : HasDerivAt (fun σ ↦ frameNormal (F t σ))
        (-((Complex.exp (Complex.I * (α * s : ℝ)) *
          toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 2) (w t) (s : AddCircle L)) •
          T_raw t s)) s := by
      have h1 := hasDerivAt_frameNormal (hF_s t s)
      rw [frameNormal_mul_hasimotoSpaceMat] at h1
      exact h1
    refine (hexp.smul hFN).congr_deriv ?_
    dsimp only [gN_raw, N_raw]
    rw [smul_neg, smul_smul, smul_smul, ← mul_assoc, ← Complex.exp_add,
      show -Complex.I * ((α * s : ℝ) : ℂ) + Complex.I * ((α * s : ℝ) : ℂ) = 0 by ring,
      Complex.exp_zero, one_mul, sub_eq_add_neg, add_comm]
  obtain ⟨T₁, hT₁_cont, hT₁_map, hT₁_der⟩ :=
    exists_c1_h1_of_periodic L hT_raw_cont hgT_raw_cont hT_raw_per hgT_raw_per hT_deriv
  obtain ⟨N₁, hN₁_cont, hN₁_map, hN₁_der⟩ :=
    exists_c1_h1_of_periodic L hN_raw_cont hgN_raw_cont hN_raw_per hgN_raw_per hN_deriv
  exact ⟨T₁, N₁, hT₁_cont, hN₁_cont, hT₁_map, hN₁_map, fun t ↦
    ⟨_, _, fun _ ↦ rfl, fun _ ↦ rfl, hT₁_der t, hN₁_der t⟩⟩

private lemma exists_frame_tangent_h3 (L : ℝ) [Fact (0 < L)]
    (α : ℝ) {w : ℝ → CircleSobolev 2 ℂ} (hw : Continuous w)
    {F : ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hF_cont : Continuous (Function.uncurry F))
    (hF_hol : ∀ t s : ℝ, F t (s + L) = F t s * rotFrame (-α * L))
    (hF_s : ∀ t s : ℝ, HasDerivAt (fun σ ↦ F t σ)
      (F t s * hasimotoSpaceMat (Complex.exp (Complex.I * (α * s : ℝ)) *
        toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 2) (w t) (s : AddCircle L))) s) :
    ∃ T₃ : ℝ → CircleSobolev 3 E₃,
      Continuous T₃ ∧
      (∀ t : ℝ, IsRealPeriodic (T₃ t)) ∧
      (∀ t s : ℝ, toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 3) (T₃ t) (s : AddCircle L) =
        ofRealE3 (frameCol (F t s) 0)) := by
  obtain ⟨T₁, N₁, hT₁_cont, hN₁_cont, hT₁_map, hN₁_map, hder1⟩ :=
    exists_frame_c1_h1 L α hw hF_cont hF_hol hF_s
  choose gT_C gN_C hgT_pt hgN_pt hT₁_der hN₁_der using hder1
  -- Step H¹ → H² for N
  let w₁ : ℝ → CircleSobolev 1 ℂ :=
    fun t ↦ CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (w t)
  have hw₁_cont : Continuous w₁ :=
    (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2)).continuous.comp hw
  let GN₁ : ℝ → CircleSobolev 1 E₃ := fun t ↦
    (-Complex.I * (α : ℂ)) • N₁ t -
      smulPeriodic (by norm_num : (1 / 2 : ℝ) < 1) (w₁ t) (T₁ t)
  have hGN₁_cont : Continuous GN₁ :=
    (hN₁_cont.const_smul (-Complex.I * (α : ℂ))).sub
      (((smulPeriodic (by norm_num : (1 / 2 : ℝ) < 1)).continuous.comp hw₁_cont).clm_apply
        hT₁_cont)
  have hGN₁_map (t : ℝ) : toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 1) (GN₁ t) = gN_C t := by
    ext θ; obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective θ
    simp only [GN₁, map_sub, map_smul, sub_apply, smul_apply,
      toContinuousMap_smulPeriodic, w₁, toContinuousMap_inclusion, hN₁_map t s, hT₁_map t s,
      hgN_pt t s]
  obtain ⟨N₂, hN₂_cont, hN₂_inc, _⟩ :=
    exists_succ_continuous_of_derivative (L := L) (s := 1) (t := 2) (by norm_num) (by norm_num)
      hN₁_cont hGN₁_cont
      (fun t ↦ by rw [hN₁_der t, ← hGN₁_map t, ofContinuousMap_toContinuousMap])
  have hN₂_inc1 (t : ℝ) : CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (N₂ t) = N₁ t :=
    CircleSobolev.inclusion_injective (by norm_num : (0 : ℝ) ≤ 1) (by
      rw [CircleSobolev.inclusion_inclusion]; exact hN₂_inc t)
  -- Step H² → H³ for T
  let GT₂ : ℝ → CircleSobolev 2 E₃ :=
    fun t ↦ rePeriodic (by norm_num : (1 / 2 : ℝ) < 2) (w t) (N₂ t)
  have hGT₂_cont : Continuous GT₂ :=
    continuous_rePeriodic_comp (by norm_num : (1 / 2 : ℝ) < 2) hw hN₂_cont
  have hGT₂_map (t : ℝ) : toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 2) (GT₂ t) = gT_C t := by
    ext θ; obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective θ
    have hN₂s : toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 2) (N₂ t) ↑s =
        Complex.exp (-Complex.I * (α * s : ℝ)) • frameNormal (F t s) := by
      have h := congrArg (fun f : C(AddCircle L, E₃) ↦ f ↑s)
        (toContinuousMap_inclusion (T := L) (by norm_num : (1 / 2 : ℝ) < 1)
          (by norm_num : (1 : ℝ) ≤ 2) (N₂ t))
      rw [hN₂_inc1 t, hN₁_map t s] at h; exact h.symm
    rw [toContinuousMap_rePeriodic, hN₂s, hgT_pt t s]
  obtain ⟨T₃, hT₃_cont, hT₃_inc, _⟩ :=
    exists_succ_continuous_of_derivative (L := L) (s := 2) (t := 3) (by norm_num) (by norm_num)
      hT₁_cont hGT₂_cont
      (fun t ↦ by rw [hT₁_der t, ← hGT₂_map t, ofContinuousMap_toContinuousMap])
  have hT₃_inc1 (t : ℝ) : CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 3) (T₃ t) = T₁ t :=
    CircleSobolev.inclusion_injective (by norm_num : (0 : ℝ) ≤ 1) (by
      rw [CircleSobolev.inclusion_inclusion]; exact hT₃_inc t)
  have hT₃_map (t s : ℝ) :
      toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 3) (T₃ t) (s : AddCircle L) =
        ofRealE3 (frameCol (F t s) 0) := by
    have h := congrArg (fun f : C(AddCircle L, E₃) ↦ f ↑s)
      (toContinuousMap_inclusion (T := L) (by norm_num : (1 / 2 : ℝ) < 1)
        (by norm_num : (1 : ℝ) ≤ 3) (T₃ t))
    rw [hT₃_inc1 t, hT₁_map t s] at h; exact h.symm
  have hT₃_real (t : ℝ) : IsRealPeriodic (T₃ t) := by
    rw [isRealPeriodic_iff_forall_im_eq_zero L (by norm_num : (1 / 2 : ℝ) < 3)]
    intro θ i
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective θ
    rw [hT₃_map t s, ofRealE3_apply, Complex.ofReal_im]
  exact ⟨T₃, hT₃_cont, hT₃_real, hT₃_map⟩

end TangentBootstrap

/-! ### 3. Pointwise Second-Derivative Cross Identity -/

section SecondDerivCross

private lemma toContinuousMap_derivative_cross_tangent (L : ℝ) [Fact (0 < L)]
    (α : ℝ) (w : CircleSobolev 2 ℂ) (F : ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (hF_so : ∀ s : ℝ, F s ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hF_s : ∀ s : ℝ, HasDerivAt F
      (F s * hasimotoSpaceMat (Complex.exp (Complex.I * (α * s : ℝ)) *
        toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 2) w (s : AddCircle L))) s)
    (T : CircleSobolev 3 E₃)
    (hT_map : ∀ s : ℝ, toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 3) T (s : AddCircle L) =
      ofRealE3 (frameCol (F s) 0)) (s : ℝ) :
    toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 1)
        (CircleSobolev.derivative L (by norm_num : (1 : ℝ) + 1 ≤ 2)
          (crossPeriodic (by norm_num : (1 / 2 : ℝ) < 2)
            (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 3) T)
            (CircleSobolev.derivative L (by norm_num : (2 : ℝ) + 1 ≤ 3) T)))
        (s : AddCircle L) =
      ofRealE3 (frameCol (F s * hasimotoTimeMat
        (Complex.exp (Complex.I * (α * s : ℝ)) *
          toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 2) w (s : AddCircle L))
        (Complex.exp (Complex.I * (α * s : ℝ)) *
          (Complex.I * (α : ℂ) *
              toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 2) w (s : AddCircle L) +
            toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 1)
              (CircleSobolev.derivative L (by norm_num : (1 : ℝ) + 1 ≤ 2) w)
              (s : AddCircle L)))) 0) := by
  let ψ : ℝ → ℂ := fun σ ↦
    Complex.exp (Complex.I * (α * σ : ℝ)) *
      toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 2) w (σ : AddCircle L)
  let ψs : ℂ :=
    Complex.exp (Complex.I * (α * s : ℝ)) *
      (Complex.I * (α : ℂ) *
          toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 2) w (s : AddCircle L) +
        toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 1)
          (CircleSobolev.derivative L (by norm_num : (1 : ℝ) + 1 ≤ 2) w) (s : AddCircle L))
  have hψ_deriv : HasDerivAt ψ ψs s := by
    have hexp : HasDerivAt (fun σ : ℝ ↦ Complex.exp (Complex.I * (α * σ : ℝ)))
        ((Complex.I * (α : ℂ)) * Complex.exp (Complex.I * (α * s : ℝ))) s := by
      have h1 : HasDerivAt (fun σ : ℝ ↦ α * σ) α s := by
        simpa using (hasDerivAt_id s).const_mul α
      simpa [mul_comm] using (h1.ofReal_comp.const_mul Complex.I).cexp
    have hw_deriv := CircleSobolev.hasDerivAt_toContinuousMap (T := L)
      (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) + 1 ≤ 2) w s
    convert hexp.mul hw_deriv using 1
    dsimp only [ψs]; ring
  let dT : CircleSobolev 2 E₃ := CircleSobolev.derivative L (by norm_num : (2 : ℝ) + 1 ≤ 3) T
  let ddT : CircleSobolev 1 E₃ := CircleSobolev.derivative L (by norm_num : (1 : ℝ) + 1 ≤ 2) dT
  have hdT_map (σ : ℝ) :
      toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 2) dT (σ : AddCircle L) =
        ofRealE3 ((ψ σ).re • frameCol (F σ) 1 + (ψ σ).im • frameCol (F σ) 2) := by
    have h1 := CircleSobolev.hasDerivAt_toContinuousMap (T := L)
      (by norm_num : (1 / 2 : ℝ) < 2) (by norm_num : (2 : ℝ) + 1 ≤ 3) T σ
    have h2 := hasDerivAt_ofRealE3_frameCol (hF_s σ) 0
    rw [frameCol_mul_hasimotoSpaceMat_zero, reE3_conj_smul_frameNormal] at h2
    have heq_fn : (fun y : ℝ ↦ toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 3) T ↑y) =
        fun y : ℝ ↦ ofRealE3 (frameCol (F y) 0) := funext hT_map
    rw [heq_fn] at h1
    exact h1.unique h2
  have hddT_map :
      toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 1) ddT (s : AddCircle L) =
        ofRealE3 (ψs.re • frameCol (F s) 1 + ψs.im • frameCol (F s) 2 -
          Complex.normSq (ψ s) • frameCol (F s) 0) := by
    have h1 := CircleSobolev.hasDerivAt_toContinuousMap (T := L)
      (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) + 1 ≤ 2) dT s
    have hre : HasDerivAt (fun σ ↦ (ψ σ).re) ψs.re s :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hψ_deriv
    have him : HasDerivAt (fun σ ↦ (ψ σ).im) ψs.im s :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hψ_deriv
    have hc1 := hasDerivAt_frameCol (hF_s s) 1
    have hc2 := hasDerivAt_frameCol (hF_s s) 2
    rw [frameCol_mul_hasimotoSpaceMat_one] at hc1
    rw [frameCol_mul_hasimotoSpaceMat_two] at hc2
    have h2_raw : HasDerivAt
        (fun σ ↦ (ψ σ).re • frameCol (F σ) 1 + (ψ σ).im • frameCol (F σ) 2)
        (ψs.re • frameCol (F s) 1 + ψs.im • frameCol (F s) 2 -
          Complex.normSq (ψ s) • frameCol (F s) 0) s := by
      convert (hre.smul hc1).add (him.smul hc2) using 1
      rw [Complex.normSq_apply, smul_neg, smul_neg, smul_smul, smul_smul, add_smul]
      abel
    have h2 := ofRealE3.hasFDerivAt.comp_hasDerivAt s h2_raw
    have heq_fn : (fun y : ℝ ↦ toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 2) dT ↑y) =
        fun y : ℝ ↦ ofRealE3 ((ψ y).re • frameCol (F y) 1 + (ψ y).im • frameCol (F y) 2) :=
      funext hdT_map
    rw [heq_fn] at h1
    exact h1.unique h2
  have hle := derivative_crossPeriodic L (s := 1) (t := 2) (by norm_num) (by norm_num)
    (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 3) T) dT
  have hder_inc : CircleSobolev.derivative L (by norm_num : (1 : ℝ) + 1 ≤ 2)
      (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 3) T) =
      CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) dT :=
    CircleSobolev.ext (funext fun n ↦ by simp [dT])
  rw [hle, hder_inc, map_add, add_apply, toContinuousMap_crossPeriodic,
    toContinuousMap_crossPeriodic, crossC3_self, zero_add,
    toContinuousMap_inclusion (T := L) (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) ≤ 2),
    toContinuousMap_inclusion (T := L) (by norm_num : (1 / 2 : ℝ) < 2) (by norm_num : (2 : ℝ) ≤ 3),
    hT_map s, hddT_map, crossC3_ofRealE3,
    ← frameCol_mul_hasimotoTimeMat_zero_eq_crossR3 (hF_so s) (ψ s) ψs]

end SecondDerivCross

/-! ### 4. Global $H^4$ Existence for Periodic Da Rios Binormal Curvature Flow -/

section MainTheorem

/-- **Global $H^4$ existence for periodic Da Rios binormal curvature flow** (proved unconditionally
under standard Lean axioms via the periodic Hasimoto transform and 1D periodic focusing cubic NLS):
for every period $L > 0$ and every real-periodic, arclength-parametrized initial datum
$x_0 \in H^4(\mathbb{T}_L; \mathbb{C}^3)$, there exists a global periodic binormal curvature flow
solution $x \colon \mathbb{R} \to H^4(\mathbb{T}_L; \mathbb{C}^3)$ starting at $x(0) = x_0$. -/
theorem exists_periodicBinormalSolution (L : ℝ) [Fact (0 < L)] {x₀ : CircleSobolev 4 E₃}
    (hreal : IsRealPeriodic x₀)
    (harc : IsArclengthPeriodicCurve L (by norm_num : (3 / 2 : ℝ) < 4) x₀) :
    ∃ x : ℝ → CircleSobolev 4 E₃, IsPeriodicBinormalSolution L x x₀ := by
  -- Step 1: Forward Hasimoto transform, H² cubic NLS approximation, and Lax pair frame
  obtain ⟨F₀, α, u₀, F_init, hF₀, hF_init_zero, _, hF_init_deriv, hF_init_col, hF_init_hol⟩ :=
    exists_periodicHasimoto_init L hreal harc
  obtain ⟨u, uSeq, u₀Seq, hu0, hu_cont, huSeq_sol, huSeq_conv⟩ :=
    exists_periodicCubicNLS_h2_approx L u₀
  have hF_init_L : F_init L = F₀ * rotFrame (-α * L) := by
    simpa [zero_add, hF_init_zero] using hF_init_hol 0
  obtain ⟨F, hF_cont, hF_so, hF_zero, hF_hol, hF_s, hF_t⟩ :=
    exists_periodicHasimoto_frame_evolution L hF₀ α u₀ hF_init_zero hF_init_deriv hF_init_L
      hu0 hu_cont
      (fun k ↦ ((isPeriodicCubicNLSClassicalSolution_iff L _ _).mp (huSeq_sol k)).2.1)
      (fun k t ↦ ((isPeriodicCubicNLSClassicalSolution_iff L _ _).mp (huSeq_sol k)).2.2 t)
      huSeq_conv
  let w : ℝ → CircleSobolev 2 ℂ := fun t ↦ galileanBoost L α t (u t)
  have hw_cont : Continuous w := continuous_galileanBoost_curve L α hu_cont
  -- Step 2: Three-step Sobolev bootstrap for the reconstructed tangent field T₃ ∈ C(ℝ; H³)
  obtain ⟨T₃, hT₃_cont, hT₃_real, hT₃_map⟩ :=
    exists_frame_tangent_h3 L α hw_cont hF_cont hF_hol hF_s
  -- Step 3: Bochner integration in H²
  let V : ℝ → CircleSobolev 2 E₃ := fun t ↦
    crossPeriodic (by norm_num : (1 / 2 : ℝ) < 2)
      (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 3) (T₃ t))
      (CircleSobolev.derivative L (by norm_num : (2 : ℝ) + 1 ≤ 3) (T₃ t))
  have hV_cont : Continuous V :=
    ((crossPeriodic (by norm_num : (1 / 2 : ℝ) < 2)).continuous.comp
      ((CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 3)).continuous.comp hT₃_cont)).clm_apply
      ((CircleSobolev.derivative L (by norm_num : (2 : ℝ) + 1 ≤ 3)).continuous.comp hT₃_cont)
  have hV_real (t : ℝ) : IsRealPeriodic (V t) :=
    crossPeriodic_isRealPeriodic _ ((hT₃_real t).inclusion _) ((hT₃_real t).derivative L _)
  let x₂ : ℝ → CircleSobolev 2 E₃ := fun t ↦
    CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) x₀ + ∫ τ in (0 : ℝ)..t, V τ
  have hx₂_zero : x₂ 0 = CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) x₀ := by
    simp [x₂]
  have hx₂_deriv (t : ℝ) : HasDerivAt x₂ (V t) t := by
    have hint := intervalIntegral.integral_hasDerivAt_right (hV_cont.intervalIntegrable 0 t)
      (hV_cont.stronglyMeasurableAtFilter MeasureTheory.volume (𝓝 t)) hV_cont.continuousAt
    exact ((hasDerivAt_const t _).add hint).congr_deriv (zero_add _)
  have hx₂_cont : Continuous x₂ :=
    continuous_iff_continuousAt.mpr fun t ↦ (hx₂_deriv t).continuousAt
  have hx₂_real (t : ℝ) : IsRealPeriodic (x₂ t) := by
    rw [isRealPeriodic_iff_conjVec3]
    intro n
    let cn : CircleSobolev 2 E₃ →L[ℝ] E₃ := (coeffCLM n).restrictScalars ℝ
    let cmn : CircleSobolev 2 E₃ →L[ℝ] E₃ := (coeffCLM (-n)).restrictScalars ℝ
    have hcn (a : CircleSobolev 2 E₃) : cn a = a.coeff n := coeffCLM_apply n a
    have hcmn (a : CircleSobolev 2 E₃) : cmn a = a.coeff (-n) := coeffCLM_apply (-n) a
    have h1 : (x₂ t).coeff (-n) = x₀.coeff (-n) + ∫ τ in (0 : ℝ)..t, (V τ).coeff (-n) := by
      have hcomm := cmn.intervalIntegral_comp_comm (μ := MeasureTheory.volume)
        (hV_cont.intervalIntegrable 0 t)
      rw [← hcmn (x₂ t), show x₂ t = CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) x₀ +
        ∫ τ in (0 : ℝ)..t, V τ from rfl, map_add, ← hcomm, hcmn, coeff_inclusion]
      simp_rw [hcmn]
    have h2 : conjVec3 ((x₂ t).coeff n) =
        conjVec3 (x₀.coeff n) + ∫ τ in (0 : ℝ)..t, conjVec3 ((V τ).coeff n) := by
      have hcomm := (conjVec3.toContinuousLinearMap.comp cn).intervalIntegral_comp_comm
        (μ := MeasureTheory.volume) (hV_cont.intervalIntegrable 0 t)
      have hcomp (a : CircleSobolev 2 E₃) :
          (conjVec3.toContinuousLinearMap.comp cn) a = conjVec3 (a.coeff n) := by
        simp [hcn]
      rw [← hcomp (x₂ t), show x₂ t = CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) x₀ +
        ∫ τ in (0 : ℝ)..t, V τ from rfl, map_add, ← hcomm, hcomp, coeff_inclusion]
      simp_rw [hcomp]
    rw [h1, h2, isRealPeriodic_iff_conjVec3.mp hreal n]
    congr 1
    exact intervalIntegral.integral_congr fun τ _ ↦ isRealPeriodic_iff_conjVec3.mp (hV_real τ) n
  -- Step 4: Spatial derivative identity ∂_s x₂(t) = ι_{3,1}(T₃(t))
  have hx₂_sderiv (t : ℝ) :
      CircleSobolev.derivative L (by norm_num : (1 : ℝ) + 1 ≤ 2) (x₂ t) =
        CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 3) (T₃ t) := by
    refine toContinuousMap_injective L (by norm_num : (1 / 2 : ℝ) < 1)
      (ContinuousMap.ext fun θ ↦ ?_)
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective θ
    let ev : CircleSobolev 2 E₃ →L[ℝ] E₃ :=
      ((ContinuousMap.evalCLM ℂ (s : AddCircle L)).comp
        ((toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 1)).comp
          (CircleSobolev.derivative L (by norm_num : (1 : ℝ) + 1 ≤ 2)))).restrictScalars ℝ
    have hev_x₂ : toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 1)
          (CircleSobolev.derivative L (by norm_num : (1 : ℝ) + 1 ≤ 2) (x₂ t)) (s : AddCircle L) =
        ev (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) x₀) +
          ∫ τ in (0 : ℝ)..t, ev (V τ) := by
      have hcomm := ev.intervalIntegral_comp_comm (μ := MeasureTheory.volume)
        (hV_cont.intervalIntegrable 0 t)
      change ev (x₂ t) = _
      rw [show x₂ t = CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) x₀ +
        ∫ τ in (0 : ℝ)..t, V τ from rfl, map_add, ← hcomm]
    have hev_init : ev (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) x₀) =
        ofRealE3 (frameCol (F 0 s) 0) := by
      change toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 1)
        (CircleSobolev.derivative L (by norm_num : (1 : ℝ) + 1 ≤ 2)
          (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) x₀)) (s : AddCircle L) = _
      have hinc : CircleSobolev.derivative L (by norm_num : (1 : ℝ) + 1 ≤ 2)
          (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) x₀) =
          CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 3)
            (CircleSobolev.derivative L (by norm_num : (3 : ℝ) + 1 ≤ 4) x₀) :=
        CircleSobolev.ext (funext fun n ↦ by simp)
      rw [hinc, toContinuousMap_inclusion (T := L) (by norm_num : (1 / 2 : ℝ) < 1)
          (by norm_num : (1 : ℝ) ≤ 3),
        toContinuousMap_eq_ofRealE3_realRep L (by norm_num : (1 / 2 : ℝ) < 3)
          (hreal.derivative L _),
        hF_zero s, hF_init_col s]
    have hev_V (τ : ℝ) : ev (V τ) =
        ofRealE3 (frameCol (F τ s * hasimotoTimeMat
          (Complex.exp (Complex.I * (α * s : ℝ)) *
            toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 2) (w τ) (s : AddCircle L))
          (Complex.exp (Complex.I * (α * s : ℝ)) *
            (Complex.I * (α : ℂ) *
                toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 2) (w τ) (s : AddCircle L) +
              toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 1)
                (CircleSobolev.derivative L (by norm_num : (1 : ℝ) + 1 ≤ 2) (w τ))
                (s : AddCircle L)))) 0) :=
      toContinuousMap_derivative_cross_tangent L α (w τ) (F τ) (hF_so τ) (hF_s τ) (T₃ τ)
        (hT₃_map τ) s
    have hftc : (∫ τ in (0 : ℝ)..t, ev (V τ)) =
        ofRealE3 (frameCol (F t s) 0) - ofRealE3 (frameCol (F 0 s) 0) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun τ ↦ ofRealE3 (frameCol (F τ s) 0))
        (fun τ _ ↦ by rw [hev_V τ]; exact hasDerivAt_ofRealE3_frameCol (hF_t τ s) 0)
        ((ev.continuous.comp hV_cont).intervalIntegrable 0 t)
    rw [hev_x₂, hev_init, hftc, add_sub_cancel,
      toContinuousMap_inclusion (T := L) (by norm_num : (1 / 2 : ℝ) < 1)
        (by norm_num : (1 : ℝ) ≤ 3), hT₃_map t s]
  -- Step 5: Lift x₂(t) to x(t) ∈ H⁴ and verify all 5 properties of IsPeriodicBinormalSolution
  have hx₂_der0 (t : ℝ) :
      CircleSobolev.derivative L (by norm_num : (0 : ℝ) + 1 ≤ 1)
        (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (x₂ t)) =
      CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 3) (T₃ t) := by
    have h1 : CircleSobolev.derivative L (by norm_num : (0 : ℝ) + 1 ≤ 1)
        (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (x₂ t)) =
        CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
          (CircleSobolev.derivative L (by norm_num : (1 : ℝ) + 1 ≤ 2) (x₂ t)) :=
      CircleSobolev.ext (funext fun n ↦ by simp)
    rw [h1, hx₂_sderiv t, CircleSobolev.inclusion_inclusion]
  obtain ⟨x, hx_cont, hx_inc0, hx_der3'⟩ :=
    exists_succ_continuous_of_derivative (L := L) (s := 3) (t := 4) (by norm_num) (by norm_num)
      ((CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2)).continuous.comp hx₂_cont) hT₃_cont
      hx₂_der0
  have hx_inc2 (t : ℝ) : CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (x t) = x₂ t :=
    CircleSobolev.inclusion_injective (by norm_num : (0 : ℝ) ≤ 2) (by
      rw [CircleSobolev.inclusion_inclusion, hx_inc0 t, Function.comp_apply,
        CircleSobolev.inclusion_inclusion])
  refine ⟨x, (isPeriodicBinormalSolution_iff L x x₀).mpr ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro t _ n i
    have hcoeff (k : ℤ) : (x t).coeff k = (x₂ t).coeff k := by
      simpa [coeff_inclusion] using congrArg (fun a : CircleSobolev 2 E₃ ↦ a.coeff k) (hx_inc2 t)
    rw [hcoeff (-n), hcoeff n]
    exact hx₂_real t n i
  · exact CircleSobolev.inclusion_injective (by norm_num : (2 : ℝ) ≤ 4)
      (by rw [hx_inc2 0, hx₂_zero])
  · simpa only [hx_inc2] using hx₂_cont.continuousOn
  · intro T _
    exact (isCompact_Icc.image hx_cont.norm).bddAbove
  · intro t _
    have hfun : (fun τ ↦ CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (x τ)) = x₂ :=
      funext hx_inc2
    have hrhs : V t = crossPeriodic (by norm_num : (1 / 2 : ℝ) < 2)
        (CircleSobolev.derivative L (by norm_num : (2 : ℝ) + 1 ≤ 4) (x t))
        (derivIter L 2 (by norm_num : (2 : ℝ) + 2 ≤ 4) (x t)) := by
      dsimp only [V]
      have h1 : CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 3) (T₃ t) =
          CircleSobolev.derivative L (by norm_num : (2 : ℝ) + 1 ≤ 4) (x t) := by
        rw [← hx_der3' t]; exact CircleSobolev.ext (funext fun n ↦ by simp)
      have h2 : CircleSobolev.derivative L (by norm_num : (2 : ℝ) + 1 ≤ 3) (T₃ t) =
          derivIter L 2 (by norm_num : (2 : ℝ) + 2 ≤ 4) (x t) := by
        rw [← hx_der3' t]; exact CircleSobolev.ext (funext fun n ↦ by simp [sq, mul_smul])
      rw [h1, h2]
    rw [hfun, ← hrhs]
    exact hx₂_deriv t

end MainTheorem

end VortexFilament

end
