module

public import PaperLib.Analysis.IntegralEquation.Volterra.Defs
public import Mathlib.Analysis.SpecialFunctions.Exponential

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Volterra Continuity, Simplex Factorial Bounds, and Dirichlet–Fubini Identities

This module proves the core analytic estimates and kernel-composition identities for linear
Volterra operators and iterated Volterra kernels on `[a, b]`:
* Additivity, subtraction compatibility, congruence, and continuity preservation on `[a, b]` for
  `MeasureTheory.volterraOp` and `MeasureTheory.iteratedVolterraOp`.
* Joint continuity on `[a, b] × [a, b]` for `MeasureTheory.iteratedVolterraKernel`.
* Simplex factorial norm bounds independent of coupling size:
  $\|(\mathcal{V}_{K, a}^n u)(t)\| \le C (M (t - a))^n / n!$ and
  $\|K_n(t, s)\| \le M^{n + 1} |t - s|^n / n!$, together with norm summability and the exponential
  bound $\|R_K(t, s)\| \le M \exp(M |t - s|)$ for `MeasureTheory.volterraResolventKernel`.
* Dirichlet–Fubini triangular integration exchange establishing kernel composition
  $\int_s^t K_m(t, \tau) \circ K_n(\tau, s)\,d\tau = K_{m + n + 1}(t, s)$ and operator iterate
  representation $(\mathcal{V}_{K, a}^{n + 1} u)(t) = \int_a^t K_n(t, s)(u(s))\,ds$.

## Main declarations

* `MeasureTheory.volterraOp_add`, `MeasureTheory.volterraOp_sub`,
  `MeasureTheory.volterraOp_congr_Icc`, `MeasureTheory.continuousOn_volterraOp`,
  `MeasureTheory.continuousOn_iteratedVolterraOp`.
* `MeasureTheory.norm_iteratedVolterraOp_le`, `MeasureTheory.summable_norm_iteratedVolterraOp`.
* `MeasureTheory.continuousOn_iteratedVolterraKernel`,
  `MeasureTheory.norm_iteratedVolterraKernel_le`,
  `MeasureTheory.summable_norm_iteratedVolterraKernel`,
  `MeasureTheory.norm_volterraResolventKernel_le`.
* `MeasureTheory.integral_iteratedVolterraKernel_comp`,
  `MeasureTheory.iteratedVolterraOp_succ_eq_integral_iteratedVolterraKernel`.

## References

* Mihail Nedjalkov, Mauro Ballicchia, Robert Kosik, Josef Weinbub, *Gauge-Invariant
  Semi-Discrete Wigner Theory*, arXiv:2208.09208 (2022) (source licensed under CC BY 4.0).
-/

public section

open Set intervalIntegral
open scoped Nat Interval

namespace MeasureTheory

/-! ### 1. Parametric Continuity and Triangular Fubini Helpers -/

section ParametricHelpers

private lemma continuousOn_intervalIntegral_Icc {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {a b : ℝ} (hab : a ≤ b) (g : ℝ → ℝ → ℝ → F)
    (hg : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ g p.1.1 p.1.2 p.2)
      ((Icc a b ×ˢ Icc a b) ×ˢ Icc a b)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ ∫ τ in p.2..p.1, g p.1 p.2 τ) (Icc a b ×ˢ Icc a b) := by
  let proj := Set.projIcc a b hab
  let G : (ℝ × ℝ) → ℝ → F := fun p τ ↦ g (proj p.1) (proj p.2) (proj τ)
  have hmap : Continuous (fun p : (ℝ × ℝ) × ℝ ↦
      (((proj p.1.1 : ℝ), (proj p.1.2 : ℝ)), (proj p.2 : ℝ))) := by fun_prop
  have hG : Continuous G.uncurry :=
    hg.comp_continuous hmap fun p ↦ ⟨⟨(proj p.1.1).property, (proj p.1.2).property⟩,
      (proj p.2).property⟩
  have hprim : Continuous fun p : ℝ × ℝ ↦ ∫ τ in p.2..p.1, G p τ := by
    have h1 : Continuous fun p : ℝ × ℝ ↦ ∫ τ in a..p.1, G p τ :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hG continuous_fst
    have h2 : Continuous fun p : ℝ × ℝ ↦ ∫ τ in a..p.2, G p τ :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hG continuous_snd
    have heq : (fun p : ℝ × ℝ ↦ ∫ τ in p.2..p.1, G p τ) =
        fun p : ℝ × ℝ ↦ (∫ τ in a..p.1, G p τ) - (∫ τ in a..p.2, G p τ) := by
      ext p
      have hint1 : IntervalIntegrable (G p) volume a p.2 :=
        (hG.comp (Continuous.prodMk_right p)).intervalIntegrable _ _
      have hint2 : IntervalIntegrable (G p) volume p.2 p.1 :=
        (hG.comp (Continuous.prodMk_right p)).intervalIntegrable _ _
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, add_sub_cancel_left]
    exact heq ▸ h1.sub h2
  refine hprim.continuousOn.congr fun p hp ↦ intervalIntegral.integral_congr fun τ hτ ↦ ?_
  simp [G, proj, Set.projIcc_of_mem hab hp.1, Set.projIcc_of_mem hab hp.2,
    Set.projIcc_of_mem hab (uIcc_subset_Icc hp.2 hp.1 hτ)]

private lemma intervalIntegral_triangular_swap {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {s t : ℝ} (hst : s ≤ t) (g : ℝ → ℝ → F)
    (hg : ContinuousOn g.uncurry (Icc s t ×ˢ Icc s t)) :
    ∫ τ in s..t, ∫ σ in τ..t, g σ τ = ∫ σ in s..t, ∫ τ in s..σ, g σ τ := by
  classical
  let H : ℝ → ℝ → F := fun τ σ ↦ if τ ≤ σ then g σ τ else 0
  have hH_meas : AEStronglyMeasurable H.uncurry (volume.restrict (uIoc s t ×ˢ uIoc s t)) := by
    have hmeas_set : MeasurableSet {p : ℝ × ℝ | p.1 ≤ p.2} :=
      (isClosed_le continuous_fst continuous_snd).measurableSet
    have hg_swap : ContinuousOn (fun p : ℝ × ℝ ↦ g p.2 p.1) (Icc s t ×ˢ Icc s t) :=
      hg.comp continuous_swap.continuousOn fun p hp ↦ ⟨hp.2, hp.1⟩
    have hint_on : IntegrableOn (fun p : ℝ × ℝ ↦ g p.2 p.1) (uIoc s t ×ˢ uIoc s t) volume :=
      (hg_swap.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono (uIoc_of_le hst ▸ Ioc_subset_Icc_self)
          (uIoc_of_le hst ▸ Ioc_subset_Icc_self))
    have h_eq : H.uncurry = Set.indicator {p : ℝ × ℝ | p.1 ≤ p.2} (fun p ↦ g p.2 p.1) := by
      ext ⟨τ, σ⟩; simp [H, Set.indicator_apply]
    exact h_eq ▸ hint_on.aestronglyMeasurable.indicator hmeas_set
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hg
  have hH_int : IntegrableOn H.uncurry (uIoc s t ×ˢ uIoc s t) volume := by
    have hfin : volume (uIoc s t ×ˢ uIoc s t) < ⊤ :=
      lt_of_le_of_lt (measure_mono (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc))
        (isCompact_uIcc.prod isCompact_uIcc).measure_lt_top
    refine Integrable.mono' (integrableOn_const (hs := hfin.ne) (C := max B 0)) hH_meas ?_
    refine ae_restrict_of_forall_mem (measurableSet_uIoc.prod measurableSet_uIoc)
      fun ⟨τ, σ⟩ hmem ↦ ?_
    rw [uIoc_of_le hst] at hmem
    dsimp [H, Function.uncurry]
    split_ifs
    · exact (hB (σ, τ) ⟨Ioc_subset_Icc_self hmem.2, Ioc_subset_Icc_self hmem.1⟩).trans
        (le_max_left _ _)
    · simp
  have hswap := intervalIntegral_intervalIntegral_swap (F := H) (a := s) (b := t) (c := s) (d := t)
    hH_int
  have hL : (∫ τ in s..t, ∫ σ in s..t, H τ σ) = ∫ τ in s..t, ∫ σ in τ..t, g σ τ := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun τ hτ ↦ ?_)
    rw [uIoc_of_le hst] at hτ
    rw [intervalIntegral.integral_of_le hst, intervalIntegral.integral_of_le hτ.2,
      ← Set.inter_eq_self_of_subset_right (Ioc_subset_Ioc_left hτ.1.le),
      ← setIntegral_indicator measurableSet_Ioc]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [ae_iff.2 (show volume {σ : ℝ | ¬ σ ≠ τ} = 0 by simp)] with σ hσne hσ
    simp only [H, Set.indicator_apply, mem_Ioc]
    by_cases hle : τ ≤ σ
    · simp [hle, lt_of_le_of_ne hle (Ne.symm hσne), hσ.2]
    · simp [hle, not_lt.2 (le_of_not_ge hle)]
  have hR : (∫ σ in s..t, ∫ τ in s..t, H τ σ) = ∫ σ in s..t, ∫ τ in s..σ, g σ τ := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun σ hσ ↦ ?_)
    rw [uIoc_of_le hst] at hσ
    rw [intervalIntegral.integral_of_le hst, intervalIntegral.integral_of_le hσ.1.le,
      ← Set.inter_eq_self_of_subset_right (Ioc_subset_Ioc_right hσ.2),
      ← setIntegral_indicator measurableSet_Ioc]
    refine setIntegral_congr_ae measurableSet_Ioc (Filter.Eventually.of_forall fun τ hτ ↦ ?_)
    simp only [H, Set.indicator_apply, mem_Ioc]
    by_cases hle : τ ≤ σ <;> simp [hle, hτ.1]
  rw [← hL, ← hR, hswap]

end ParametricHelpers

/-! ### 2. Continuity and Simplex Factorial Bounds on Iterated Volterra Operators -/

section OperatorBounds

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]

/-- Additivity of `MeasureTheory.volterraOp` on functions continuous on `[a, b]` when the kernel
is continuous on `[a, b] × [a, b]`. -/
theorem volterraOp_add {K : ℝ → ℝ → E →L[𝕜] E} {a b : ℝ} (hab : a ≤ b)
    (hK : ContinuousOn K.uncurry (Icc a b ×ˢ Icc a b))
    {u₁ u₂ : ℝ → E} (hu₁ : ContinuousOn u₁ (Icc a b)) (hu₂ : ContinuousOn u₂ (Icc a b))
    {t : ℝ} (ht : t ∈ Icc a b) :
    volterraOp K a (u₁ + u₂) t = volterraOp K a u₁ t + volterraOp K a u₂ t := by
  have hsub : uIcc a t ⊆ Icc a b := uIcc_subset_Icc ⟨le_rfl, hab⟩ ht
  have hKt : ContinuousOn (K t) (Icc a b) :=
    hK.comp (continuousOn_const.prodMk continuousOn_id) fun s hs ↦ ⟨ht, hs⟩
  simp only [volterraOp_apply, Pi.add_apply, map_add]
  exact intervalIntegral.integral_add ((hKt.clm_apply hu₁).mono hsub).intervalIntegrable
    ((hKt.clm_apply hu₂).mono hsub).intervalIntegrable

/-- Subtraction compatibility of `MeasureTheory.volterraOp` on `[a, b]` for continuous inputs. -/
theorem volterraOp_sub {K : ℝ → ℝ → E →L[𝕜] E} {a b : ℝ} (hab : a ≤ b)
    (hK : ContinuousOn K.uncurry (Icc a b ×ˢ Icc a b))
    {u₁ u₂ : ℝ → E} (hu₁ : ContinuousOn u₁ (Icc a b)) (hu₂ : ContinuousOn u₂ (Icc a b))
    {t : ℝ} (ht : t ∈ Icc a b) :
    volterraOp K a (u₁ - u₂) t = volterraOp K a u₁ t - volterraOp K a u₂ t := by
  rw [sub_eq_add_neg, volterraOp_add hab hK hu₁ hu₂.neg ht, volterraOp_neg_right, sub_eq_add_neg]

/-- Congruence of `MeasureTheory.volterraOp` on `[a, b]` when two inputs agree on `[a, b]`. -/
theorem volterraOp_congr_Icc {K : ℝ → ℝ → E →L[𝕜] E} {a b : ℝ} (hab : a ≤ b)
    {u₁ u₂ : ℝ → E} (hu : EqOn u₁ u₂ (Icc a b)) {t : ℝ} (ht : t ∈ Icc a b) :
    volterraOp K a u₁ t = volterraOp K a u₂ t := by
  simp only [volterraOp_apply]
  exact intervalIntegral.integral_congr fun _ hs ↦ by rw [hu (uIcc_subset_Icc ⟨le_rfl, hab⟩ ht hs)]

/-- Continuity of `volterraOp K a u` on `[a, b]` when `K` is jointly continuous on
`[a, b] × [a, b]` and `u` is continuous on `[a, b]`. -/
theorem continuousOn_volterraOp {K : ℝ → ℝ → E →L[𝕜] E} {a b : ℝ} (hab : a ≤ b)
    (hK : ContinuousOn K.uncurry (Icc a b ×ˢ Icc a b))
    {u : ℝ → E} (hu : ContinuousOn u (Icc a b)) :
    ContinuousOn (volterraOp K a u) (Icc a b) := by
  have hK' : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ K p.1.1 p.2)
      ((Icc a b ×ˢ Icc a b) ×ˢ Icc a b) :=
    hK.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd).continuousOn
      fun p hp ↦ ⟨hp.1.1, hp.2⟩
  have hu' : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ u p.2) ((Icc a b ×ˢ Icc a b) ×ˢ Icc a b) :=
    hu.comp continuous_snd.continuousOn fun _ hp ↦ hp.2
  rw [volterraOp_def]
  exact (continuousOn_intervalIntegral_Icc hab (fun t _ τ ↦ K t τ (u τ)) (hK'.clm_apply hu')).comp
    (continuousOn_id.prodMk continuousOn_const) fun t ht ↦ ⟨ht, ⟨le_rfl, hab⟩⟩

/-- Every iterate `iteratedVolterraOp K a n u` is continuous on `[a, b]` when `K` is jointly
continuous on `[a, b] × [a, b]` and `u` is continuous on `[a, b]`. -/
theorem continuousOn_iteratedVolterraOp {K : ℝ → ℝ → E →L[𝕜] E} {a b : ℝ} (hab : a ≤ b)
    (hK : ContinuousOn K.uncurry (Icc a b ×ˢ Icc a b))
    {u : ℝ → E} (hu : ContinuousOn u (Icc a b)) (n : ℕ) :
    ContinuousOn (iteratedVolterraOp K a n u) (Icc a b) := by
  induction n with
  | zero => exact hu
  | succ _ ih => exact continuousOn_volterraOp hab hK ih

/-- **Simplex factorial bound on iterated Volterra operators.** If `‖K t s‖ ≤ M` on
`[a, b] × [a, b]` and `‖u s‖ ≤ C` on `[a, b]`, then
`‖iteratedVolterraOp K a n u t‖ ≤ C * (M * (t - a)) ^ n / n!` for all `n : ℕ` and `t ∈ [a, b]`. -/
theorem norm_iteratedVolterraOp_le {K : ℝ → ℝ → E →L[𝕜] E} {a b M C : ℝ} (hab : a ≤ b)
    (hKM : ∀ t ∈ Icc a b, ∀ s ∈ Icc a b, ‖K t s‖ ≤ M)
    {u : ℝ → E} (huC : ∀ s ∈ Icc a b, ‖u s‖ ≤ C)
    (n : ℕ) {t : ℝ} (ht : t ∈ Icc a b) :
    ‖iteratedVolterraOp K a n u t‖ ≤ C * (M * (t - a)) ^ n / n ! := by
  have ha_mem : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hKM a ha_mem a ha_mem)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (huC a ha_mem)
  induction n generalizing t with
  | zero => simpa using huC t ht
  | succ m ih =>
    set B := C * M ^ (m + 1) / (m ! : ℝ)
    have hbound : ∀ s ∈ Ι a t, ‖K t s (iteratedVolterraOp K a m u s)‖ ≤ B * |s - a| ^ m := by
      intro s hs
      have hs_Icc : s ∈ Icc a t := by simpa [uIcc_of_le ht.1] using uIoc_subset_uIcc hs
      have hs_ab : s ∈ Icc a b := ⟨hs_Icc.1, hs_Icc.2.trans ht.2⟩
      calc ‖K t s (iteratedVolterraOp K a m u s)‖
          ≤ ‖K t s‖ * ‖iteratedVolterraOp K a m u s‖ := (K t s).le_opNorm _
        _ ≤ M * (C * (M * (s - a)) ^ m / m !) :=
            mul_le_mul (hKM t ht s hs_ab) (ih hs_ab) (norm_nonneg _) hM0
        _ = B * |s - a| ^ m := by
            rw [abs_of_nonneg (sub_nonneg.2 hs_Icc.1)]
            simp only [B, mul_pow, pow_succ']; ring
    rw [iteratedVolterraOp_succ, volterraOp_apply]
    refine (norm_integral_le_abs_of_norm_le
      (ae_restrict_of_forall_mem measurableSet_uIoc hbound)
      ((by fun_prop : Continuous fun s : ℝ ↦ B * |s - a| ^ m).intervalIntegrable _ _)).trans_eq ?_
    have hta : 0 ≤ t - a := sub_nonneg.2 ht.1
    have hint : |∫ s in a..t, |s - a| ^ m| = (t - a) ^ (m + 1) / (m + 1) := by
      rw [abs_intervalIntegral_eq, integral_pow_abs_sub_uIoc, abs_of_nonneg hta,
        abs_of_nonneg (by positivity)]
    rw [intervalIntegral.integral_const_mul, abs_mul, hint, abs_of_nonneg (by positivity),
      Nat.factorial_succ]
    simp only [B, mul_pow]
    push_cast
    field_simp

/-- Norm summability of `iteratedVolterraOp K a n f t` for `t ∈ [a, b]`. -/
theorem summable_norm_iteratedVolterraOp {K : ℝ → ℝ → E →L[𝕜] E} {a b : ℝ} (hab : a ≤ b)
    (hK : ContinuousOn K.uncurry (Icc a b ×ˢ Icc a b))
    {f : ℝ → E} (hf : ContinuousOn f (Icc a b)) {t : ℝ} (ht : t ∈ Icc a b) :
    Summable fun n ↦ ‖iteratedVolterraOp K a n f t‖ := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hK
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun n ↦ norm_iteratedVolterraOp_le hab (fun t' ht' s' hs' ↦ hM (t', s') ⟨ht', hs'⟩) hC n ht) ?_
  exact ((Real.summable_pow_div_factorial (M * (t - a))).mul_left C).congr
    fun _ ↦ (mul_div_assoc _ _ _).symm

/-- Application of a continuous `𝕜`-linear endomorphism commutes with the Bochner interval
integral on a complete space `E`. -/
private lemma clm_apply_intervalIntegral [CompleteSpace E] (L : E →L[𝕜] E)
    {c d : ℝ} {g : ℝ → E} (hg : IntervalIntegrable g volume c d) :
    L (∫ τ in c..d, g τ) = ∫ τ in c..d, L (g τ) :=
  ((L.toAddMonoidHom.toRealLinearMap L.continuous).intervalIntegral_comp_comm hg).symm

end OperatorBounds

/-! ### 3. Iterated Kernel Bounds and Dirichlet–Fubini Identities -/

section KernelBoundsAndFubini

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E]

local instance : SMulCommClass 𝕜 ℝ E := SMulCommClass.symm ℝ 𝕜 E

/-- Joint continuity of `iteratedVolterraKernel K n` on `[a, b] × [a, b]` when `K` is jointly
continuous on `[a, b] × [a, b]`. -/
theorem continuousOn_iteratedVolterraKernel {K : ℝ → ℝ → E →L[𝕜] E} {a b : ℝ} (hab : a ≤ b)
    (hK : ContinuousOn K.uncurry (Icc a b ×ˢ Icc a b)) (n : ℕ) :
    ContinuousOn (iteratedVolterraKernel K n).uncurry (Icc a b ×ˢ Icc a b) := by
  induction n with
  | zero => exact hK
  | succ n ih =>
    have h1 : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ K p.1.1 p.2)
        ((Icc a b ×ˢ Icc a b) ×ˢ Icc a b) :=
      hK.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd).continuousOn
        fun p hp ↦ ⟨hp.1.1, hp.2⟩
    have h2 : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ iteratedVolterraKernel K n p.2 p.1.2)
        ((Icc a b ×ˢ Icc a b) ×ˢ Icc a b) :=
      ih.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst)).continuousOn
        fun p hp ↦ ⟨hp.2, hp.1.2⟩
    exact continuousOn_intervalIntegral_Icc hab
      (fun t s τ ↦ K t τ ∘L iteratedVolterraKernel K n τ s) (h1.clm_comp h2)

/-- **Simplex factorial bound on iterated Volterra kernels.** If `‖K t s‖ ≤ M` on
`[a, b] × [a, b]`, then for every `n : ℕ` and all `t, s ∈ [a, b]`,
`‖iteratedVolterraKernel K n t s‖ ≤ M ^ (n + 1) * |t - s| ^ n / n!`. -/
theorem norm_iteratedVolterraKernel_le {K : ℝ → ℝ → E →L[𝕜] E} {a b M : ℝ} (hab : a ≤ b)
    (hKM : ∀ t ∈ Icc a b, ∀ s ∈ Icc a b, ‖K t s‖ ≤ M)
    (n : ℕ) {t s : ℝ} (ht : t ∈ Icc a b) (hs : s ∈ Icc a b) :
    ‖iteratedVolterraKernel K n t s‖ ≤ M ^ (n + 1) * |t - s| ^ n / n ! := by
  have ha_mem : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hKM a ha_mem a ha_mem)
  induction n generalizing t s with
  | zero => simpa using hKM t ht s hs
  | succ n ih =>
    set B := M ^ (n + 2) / (n ! : ℝ)
    have hbound : ∀ τ ∈ Ι s t,
        ‖K t τ ∘L iteratedVolterraKernel K n τ s‖ ≤ B * |τ - s| ^ n := by
      intro τ hτ
      have hτ_ab : τ ∈ Icc a b := uIcc_subset_Icc hs ht (uIoc_subset_uIcc hτ)
      calc ‖K t τ ∘L iteratedVolterraKernel K n τ s‖
          ≤ ‖K t τ‖ * ‖iteratedVolterraKernel K n τ s‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ M * (M ^ (n + 1) * |τ - s| ^ n / n !) :=
            mul_le_mul (hKM t ht τ hτ_ab) (ih hτ_ab hs) (norm_nonneg _) hM0
        _ = B * |τ - s| ^ n := by simp only [B, pow_succ']; ring
    rw [iteratedVolterraKernel_succ]
    refine (norm_integral_le_abs_of_norm_le
      (ae_restrict_of_forall_mem measurableSet_uIoc hbound)
      ((by fun_prop : Continuous fun τ : ℝ ↦ B * |τ - s| ^ n).intervalIntegrable _ _)).trans_eq ?_
    have hint : |∫ τ in s..t, |τ - s| ^ n| = |t - s| ^ (n + 1) / (n + 1) := by
      rw [abs_intervalIntegral_eq, integral_pow_abs_sub_uIoc, abs_of_nonneg (by positivity)]
    rw [intervalIntegral.integral_const_mul, abs_mul, hint, abs_of_nonneg (by positivity),
      Nat.factorial_succ]
    simp only [B, pow_succ']
    push_cast
    field_simp

/-- Norm summability of `iteratedVolterraKernel K n t s` on `[a, b] × [a, b]`. -/
theorem summable_norm_iteratedVolterraKernel {K : ℝ → ℝ → E →L[𝕜] E} {a b : ℝ} (hab : a ≤ b)
    (hK : ContinuousOn K.uncurry (Icc a b ×ˢ Icc a b))
    {t s : ℝ} (ht : t ∈ Icc a b) (hs : s ∈ Icc a b) :
    Summable fun n ↦ ‖iteratedVolterraKernel K n t s‖ := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hK
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun n ↦ norm_iteratedVolterraKernel_le hab (fun t' ht' s' hs' ↦ hM (t', s') ⟨ht', hs'⟩)
      n ht hs) ?_
  refine ((Real.summable_pow_div_factorial (M * |t - s|)).mul_left M).congr fun n ↦ ?_
  rw [mul_pow, pow_succ']
  ring

/-- **Exponential bound on the Volterra resolvent kernel.** For `K` jointly continuous and bounded
by `M` on `[a, b] × [a, b]`, `‖volterraResolventKernel K t s‖ ≤ M * Real.exp (M * |t - s|)` for all
`t, s ∈ [a, b]`. -/
theorem norm_volterraResolventKernel_le {K : ℝ → ℝ → E →L[𝕜] E} {a b M : ℝ} (hab : a ≤ b)
    (hK : ContinuousOn K.uncurry (Icc a b ×ˢ Icc a b))
    (hKM : ∀ t ∈ Icc a b, ∀ s ∈ Icc a b, ‖K t s‖ ≤ M)
    {t s : ℝ} (ht : t ∈ Icc a b) (hs : s ∈ Icc a b) :
    ‖volterraResolventKernel K t s‖ ≤ M * Real.exp (M * |t - s|) := by
  have hsum_norm := summable_norm_iteratedVolterraKernel hab hK ht hs
  have hsum_maj := (Real.summable_pow_div_factorial (M * |t - s|)).mul_left M
  rw [volterraResolventKernel_apply]
  calc ‖∑' n : ℕ, iteratedVolterraKernel K n t s‖
      ≤ ∑' n : ℕ, ‖iteratedVolterraKernel K n t s‖ := norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' n : ℕ, M * ((M * |t - s|) ^ n / (n ! : ℝ)) :=
        hsum_norm.tsum_le_tsum (fun n ↦ (norm_iteratedVolterraKernel_le hab hKM n ht hs).trans_eq
          (by rw [mul_pow, pow_succ']; ring)) hsum_maj
    _ = M * ∑' n : ℕ, (M * |t - s|) ^ n / (n ! : ℝ) := tsum_mul_left
    _ = M * Real.exp (M * |t - s|) := by rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

private noncomputable def precompRealCLM (L : E →L[𝕜] E) : (E →L[𝕜] E) →L[ℝ] (E →L[𝕜] E) :=
  LinearMap.mkContinuous
    { toFun := fun T ↦ L ∘L T
      map_add' := fun T₁ T₂ ↦ ContinuousLinearMap.comp_add L T₁ T₂
      map_smul' := fun r T ↦ by
        ext x
        exact (L.toAddMonoidHom.toRealLinearMap L.continuous).map_smul r (T x) }
    ‖L‖ fun T ↦ ContinuousLinearMap.opNorm_comp_le L T

private noncomputable def postcompRealCLM (R : E →L[𝕜] E) : (E →L[𝕜] E) →L[ℝ] (E →L[𝕜] E) :=
  LinearMap.mkContinuous
    { toFun := fun T ↦ T ∘L R
      map_add' := fun T₁ T₂ ↦ ContinuousLinearMap.add_comp T₁ T₂ R
      map_smul' := fun _ _ ↦ rfl }
    ‖R‖ fun T ↦ (ContinuousLinearMap.opNorm_comp_le T R).trans_eq (mul_comm _ _)

private noncomputable def evalRealCLM (v : E) : (E →L[𝕜] E) →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun T ↦ T v
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    ‖v‖ fun T ↦ (T.le_opNorm v).trans_eq (mul_comm _ _)

/-- **Dirichlet–Fubini kernel composition identity.** On a Banach space `E`, for any `m, n : ℕ`
and `a ≤ s ≤ t ≤ b`, composing `K_m` and `K_n` over `[s, t]` produces `K_{m + n + 1}(t, s)`. -/
theorem integral_iteratedVolterraKernel_comp [CompleteSpace E]
    {K : ℝ → ℝ → E →L[𝕜] E} {a b : ℝ}
    (hK : ContinuousOn K.uncurry (Icc a b ×ˢ Icc a b))
    (m n : ℕ) {s t : ℝ} (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) :
    (∫ τ in s..t, iteratedVolterraKernel K m t τ ∘L iteratedVolterraKernel K n τ s) =
      iteratedVolterraKernel K (m + n + 1) t s := by
  have hab : a ≤ b := has.trans (hst.trans htb)
  induction m generalizing s t with
  | zero => rw [zero_add, iteratedVolterraKernel_zero, iteratedVolterraKernel_succ]
  | succ m ih =>
    have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc has htb
    have hKm := continuousOn_iteratedVolterraKernel hab hK m
    have hKn := continuousOn_iteratedVolterraKernel hab hK n
    have ht_ab : t ∈ Icc a b := ⟨has.trans hst, htb⟩
    have hs_ab : s ∈ Icc a b := ⟨has, hst.trans htb⟩
    have hstep1 :
        (∫ τ in s..t, iteratedVolterraKernel K (m + 1) t τ ∘L iteratedVolterraKernel K n τ s) =
          ∫ τ in s..t, ∫ σ in τ..t,
            (K t σ ∘L iteratedVolterraKernel K m σ τ) ∘L iteratedVolterraKernel K n τ s := by
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [uIcc_of_le hst] at hτ
      have h1 : ContinuousOn (K t) (Icc a b) :=
        hK.comp (continuousOn_const.prodMk continuousOn_id) fun x hx ↦ ⟨ht_ab, hx⟩
      have h2 : ContinuousOn (fun σ ↦ iteratedVolterraKernel K m σ τ) (Icc a b) :=
        hKm.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, hsub hτ⟩
      have hint : IntervalIntegrable (fun σ ↦ K t σ ∘L iteratedVolterraKernel K m σ τ)
          volume τ t := ((h1.clm_comp h2).mono
        ((uIcc_of_le hτ.2 ▸ Icc_subset_Icc_left hτ.1).trans hsub)).intervalIntegrable
      exact ((postcompRealCLM (iteratedVolterraKernel K n τ s)).intervalIntegral_comp_comm
        hint).symm
    have hg : ContinuousOn
        (fun p : ℝ × ℝ ↦
          (K t p.1 ∘L iteratedVolterraKernel K m p.1 p.2) ∘L iteratedVolterraKernel K n p.2 s)
        (Icc s t ×ˢ Icc s t) := by
      have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ K t p.1) (Icc s t ×ˢ Icc s t) :=
        hK.comp (continuousOn_const.prodMk continuous_fst.continuousOn)
          fun p hp ↦ ⟨ht_ab, hsub hp.1⟩
      have h2 : ContinuousOn (fun p : ℝ × ℝ ↦ iteratedVolterraKernel K m p.1 p.2)
          (Icc s t ×ˢ Icc s t) := hKm.mono (Set.prod_mono hsub hsub)
      have h3 : ContinuousOn (fun p : ℝ × ℝ ↦ iteratedVolterraKernel K n p.2 s)
          (Icc s t ×ˢ Icc s t) :=
        hKn.comp (continuous_snd.continuousOn.prodMk continuousOn_const)
          fun p hp ↦ ⟨hsub hp.2, hs_ab⟩
      exact (h1.clm_comp h2).clm_comp h3
    rw [hstep1, intervalIntegral_triangular_swap hst
      (fun σ τ ↦ (K t σ ∘L iteratedVolterraKernel K m σ τ) ∘L iteratedVolterraKernel K n τ s) hg]
    have hstep2 :
        (∫ σ in s..t, ∫ τ in s..σ,
          (K t σ ∘L iteratedVolterraKernel K m σ τ) ∘L iteratedVolterraKernel K n τ s) =
        ∫ σ in s..t, K t σ ∘L iteratedVolterraKernel K (m + n + 1) σ s := by
      refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
      rw [uIcc_of_le hst] at hσ
      have hassoc : (∫ τ in s..σ,
          (K t σ ∘L iteratedVolterraKernel K m σ τ) ∘L iteratedVolterraKernel K n τ s) =
          ∫ τ in s..σ,
            K t σ ∘L (iteratedVolterraKernel K m σ τ ∘L iteratedVolterraKernel K n τ s) :=
        intervalIntegral.integral_congr fun _ _ ↦ ContinuousLinearMap.comp_assoc _ _ _
      have h1 : ContinuousOn (fun τ ↦ iteratedVolterraKernel K m σ τ) (Icc a b) :=
        hKm.comp (continuousOn_const.prodMk continuousOn_id) fun x hx ↦ ⟨hsub hσ, hx⟩
      have h2 : ContinuousOn (fun τ ↦ iteratedVolterraKernel K n τ s) (Icc a b) :=
        hKn.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, hs_ab⟩
      have hint : IntervalIntegrable
          (fun τ ↦ iteratedVolterraKernel K m σ τ ∘L iteratedVolterraKernel K n τ s)
          volume s σ := ((h1.clm_comp h2).mono
        ((uIcc_of_le hσ.1 ▸ Icc_subset_Icc_right hσ.2).trans hsub)).intervalIntegrable
      have hcomm :
          (∫ τ in s..σ,
            K t σ ∘L (iteratedVolterraKernel K m σ τ ∘L iteratedVolterraKernel K n τ s)) =
          K t σ ∘L (∫ τ in s..σ,
            iteratedVolterraKernel K m σ τ ∘L iteratedVolterraKernel K n τ s) :=
        (precompRealCLM (K t σ)).intervalIntegral_comp_comm hint
      rw [hassoc, hcomm, ih has hσ.1 (hσ.2.trans htb)]
    rw [hstep2, Nat.succ_add, ← iteratedVolterraKernel_succ]

/-- **Dirichlet–Fubini operator representation identity.** On a Banach space `E`, for any `n : ℕ`
and `t ∈ [a, b]`, the `(n + 1)`-th Volterra iterate equals integration against the `n`-th iterated
Volterra kernel: `iteratedVolterraOp K a (n + 1) u t = ∫ s in a..t, K_n(t, s)(u s)`. -/
theorem iteratedVolterraOp_succ_eq_integral_iteratedVolterraKernel [CompleteSpace E]
    {K : ℝ → ℝ → E →L[𝕜] E} {a b : ℝ} (hab : a ≤ b)
    (hK : ContinuousOn K.uncurry (Icc a b ×ˢ Icc a b))
    {u : ℝ → E} (hu : ContinuousOn u (Icc a b))
    (n : ℕ) {t : ℝ} (ht : t ∈ Icc a b) :
    iteratedVolterraOp K a (n + 1) u t =
      ∫ s in a..t, iteratedVolterraKernel K n t s (u s) := by
  induction n generalizing t with
  | zero => rw [iteratedVolterraOp_succ, iteratedVolterraOp_zero, volterraOp_apply,
      iteratedVolterraKernel_zero]
  | succ n ih =>
    have hKn := continuousOn_iteratedVolterraKernel hab hK n
    have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
    have hstep1 : iteratedVolterraOp K a (n + 2) u t =
        ∫ τ in a..t, ∫ s in a..τ, K t τ (iteratedVolterraKernel K n τ s (u s)) := by
      rw [iteratedVolterraOp_succ, volterraOp_apply]
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [uIcc_of_le ht.1] at hτ
      have hτ_ab : τ ∈ Icc a b := hsub hτ
      rw [ih hτ_ab]
      have h1 : ContinuousOn (iteratedVolterraKernel K n τ) (Icc a b) :=
        hKn.comp (continuousOn_const.prodMk continuousOn_id) fun s hs ↦ ⟨hτ_ab, hs⟩
      have hint : IntervalIntegrable (fun s ↦ iteratedVolterraKernel K n τ s (u s))
          volume a τ := ((h1.clm_apply hu).mono
        ((uIcc_of_le hτ.1).symm ▸ Icc_subset_Icc_right hτ_ab.2)).intervalIntegrable
      exact clm_apply_intervalIntegral (K t τ) hint
    have hg : ContinuousOn
        (fun p : ℝ × ℝ ↦ K t p.1 (iteratedVolterraKernel K n p.1 p.2 (u p.2)))
        (Icc a t ×ˢ Icc a t) := by
      have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ K t p.1) (Icc a t ×ˢ Icc a t) :=
        hK.comp (continuousOn_const.prodMk continuous_fst.continuousOn)
          fun p hp ↦ ⟨ht, hsub hp.1⟩
      have h2 : ContinuousOn (fun p : ℝ × ℝ ↦ iteratedVolterraKernel K n p.1 p.2)
          (Icc a t ×ˢ Icc a t) := hKn.mono (Set.prod_mono hsub hsub)
      have h3 : ContinuousOn (fun p : ℝ × ℝ ↦ u p.2) (Icc a t ×ˢ Icc a t) :=
        hu.comp continuous_snd.continuousOn fun p hp ↦ hsub hp.2
      exact h1.clm_apply (h2.clm_apply h3)
    rw [hstep1, ← intervalIntegral_triangular_swap ht.1
      (fun τ s ↦ K t τ (iteratedVolterraKernel K n τ s (u s))) hg]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs
    have h1 : ContinuousOn (K t) (Icc a b) :=
      hK.comp (continuousOn_const.prodMk continuousOn_id) fun x hx ↦ ⟨ht, hx⟩
    have h2 : ContinuousOn (fun τ ↦ iteratedVolterraKernel K n τ s) (Icc a b) :=
      hKn.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, hsub hs⟩
    have hint : IntervalIntegrable (fun τ ↦ K t τ ∘L iteratedVolterraKernel K n τ s)
        volume s t := ((h1.clm_comp h2).mono
      ((uIcc_of_le hs.2 ▸ Icc_subset_Icc_left hs.1).trans hsub)).intervalIntegrable
    exact (evalRealCLM (u s)).intervalIntegral_comp_comm hint

end KernelBoundsAndFubini

end MeasureTheory
