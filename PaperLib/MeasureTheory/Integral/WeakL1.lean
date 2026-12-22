module

public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual

import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.MeasureTheory.Function.Lp.Dual
import TauCeti.MeasureTheory.Function.L1Space.WeakCompact
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Weak $L^1$ Convergence, Sequential Dunford--Pettis Compactness, and Weighted Lower Semicontinuity

This module develops sequential weak $L^1$ convergence on compact real intervals and locally on
subsets of $\mathbb{R}$, bridges it to `TauCeti`'s weak Banach topology and Dunford--Pettis
compactness on $L^1$, establishes the uniform-integrability continuity modulus, and proves two
weighted weak-$L^1$ lower semicontinuity theorems: the weighted Fatou lower bound and the weighted
quadratic weak-$L^1$ lower semicontinuity inequality.

## Main declarations

- `MeasureTheory.TendstoWeaklyL1On`, `MeasureTheory.tendstoWeaklyL1On_iff`,
  `MeasureTheory.tendstoWeaklyL1On_iff_tendsto_toWeakSpace`: weak $L^1$ convergence on `[a, b]`
  and its equivalence with weak convergence in `Lp ℝ 1 (volume.restrict (Icc a b))`.
- `MeasureTheory.TendstoWeaklyL1LocOn`, `MeasureTheory.tendstoWeaklyL1LocOn_iff`: local weak $L^1$
  convergence on a subset `s ⊆ ℝ`.
- `MeasureTheory.exists_subseq_tendstoWeaklyL1On_of_uniformIntegrable`,
  `MeasureTheory.exists_subseq_tendstoWeaklyL1LocOn_Ici_zero`: sequential Dunford--Pettis
  compactness on compact intervals and via diagonal extraction on `[0, ∞)`.
- `MeasureTheory.unifIntegrableModulus`,
  `MeasureTheory.exists_pos_forall_unifIntegrableModulus_le`,
  `MeasureTheory.tendsto_unifIntegrableModulus_zero`: uniform-integrability continuity modulus and
  uniform vanishing on compact intervals.
- `MeasureTheory.lintegral_mul_liminf_le_liminf_lintegral_mul`: weighted weak-$L^1$ Fatou lower
  bound.
- `MeasureTheory.lintegral_mul_sq_le_liminf_lintegral_mul_sq`: weighted quadratic weak-$L^1$ lower
  semicontinuity via Fenchel--Young duality.
- Non-vacuity and non-tautology witnesses: `MeasureTheory.tendstoWeaklyL1On_const`,
  `MeasureTheory.not_tendstoWeaklyL1On_natCast`,
  `MeasureTheory.exists_tendstoWeaklyL1On_nontrivial`,
  `MeasureTheory.exists_not_tendstoWeaklyL1On_nontrivial`,
  `MeasureTheory.exists_tendstoWeaklyL1LocOn_nontrivial`,
  `MeasureTheory.exists_not_tendstoWeaklyL1LocOn_nontrivial`.
-/

public section

open Filter Set Topology
open scoped ENNReal NNReal Interval

namespace MeasureTheory

/-! ### Weak $L^1$ convergence on compact intervals -/

/-- A sequence `u : ℕ → ℝ → ℝ` converges weakly in `L¹(Icc a b)` to `f : ℝ → ℝ` if every `u k`
and `f` are integrable on `Icc a b` and `∫ x in Icc a b, u k x * g x → ∫ x in Icc a b, f x * g x`
for every essentially bounded `AEStronglyMeasurable` test function `g` on `Icc a b`. -/
def TendstoWeaklyL1On (u : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  (∀ k, IntegrableOn (u k) (Icc a b)) ∧ IntegrableOn f (Icc a b) ∧
    ∀ g : ℝ → ℝ, AEStronglyMeasurable g (volume.restrict (Icc a b)) →
      (∃ C : ℝ, ∀ᵐ x ∂volume.restrict (Icc a b), |g x| ≤ C) →
      Tendsto (fun k ↦ ∫ x in Icc a b, u k x * g x) atTop (𝓝 (∫ x in Icc a b, f x * g x))

@[simp, grind =]
theorem tendstoWeaklyL1On_iff {u : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {a b : ℝ} :
    TendstoWeaklyL1On u f a b ↔
      (∀ k, IntegrableOn (u k) (Icc a b)) ∧ IntegrableOn f (Icc a b) ∧
        ∀ g : ℝ → ℝ, AEStronglyMeasurable g (volume.restrict (Icc a b)) →
          (∃ C : ℝ, ∀ᵐ x ∂volume.restrict (Icc a b), |g x| ≤ C) →
          Tendsto (fun k ↦ ∫ x in Icc a b, u k x * g x) atTop (𝓝 (∫ x in Icc a b, f x * g x)) :=
  Iff.rfl

namespace TendstoWeaklyL1On

lemma integrableOn_seq {u : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {a b : ℝ}
    (h : TendstoWeaklyL1On u f a b) (k : ℕ) :
    IntegrableOn (u k) (Icc a b) :=
  h.1 k

lemma integrableOn_limit {u : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {a b : ℝ}
    (h : TendstoWeaklyL1On u f a b) :
    IntegrableOn f (Icc a b) :=
  h.2.1

lemma tendsto_mul {u : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {a b : ℝ}
    (h : TendstoWeaklyL1On u f a b) {g : ℝ → ℝ}
    (hg : AEStronglyMeasurable g (volume.restrict (Icc a b)))
    (hgb : ∃ C : ℝ, ∀ᵐ x ∂volume.restrict (Icc a b), |g x| ≤ C) :
    Tendsto (fun k ↦ ∫ x in Icc a b, u k x * g x) atTop (𝓝 (∫ x in Icc a b, f x * g x)) :=
  h.2.2 g hg hgb

lemma comp {u : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {a b : ℝ}
    (h : TendstoWeaklyL1On u f a b) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    TendstoWeaklyL1On (u ∘ φ) f a b :=
  ⟨fun k ↦ h.1 (φ k), h.2.1, fun g hg hgb ↦ (h.2.2 g hg hgb).comp hφ⟩

lemma congr_ae {u v : ℕ → ℝ → ℝ} {f f' : ℝ → ℝ} {a b : ℝ}
    (h : TendstoWeaklyL1On u f a b)
    (huv : ∀ k, u k =ᵐ[volume.restrict (Icc a b)] v k)
    (hff' : f =ᵐ[volume.restrict (Icc a b)] f') :
    TendstoWeaklyL1On v f' a b := by
  refine ⟨fun k ↦ (h.1 k).congr (huv k), h.2.1.congr hff', fun g hg hgb ↦ ?_⟩
  have h1 : ∀ k, ∫ x in Icc a b, u k x * g x = ∫ x in Icc a b, v k x * g x := fun k ↦
    integral_congr_ae ((huv k).mono fun x hx ↦ by simp [hx])
  have h2 : ∫ x in Icc a b, f x * g x = ∫ x in Icc a b, f' x * g x :=
    integral_congr_ae (hff'.mono fun x hx ↦ by simp [hx])
  simpa only [h1, h2] using h.2.2 g hg hgb

lemma mono {u : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {a b a' b' : ℝ}
    (h : TendstoWeaklyL1On u f a b) (hsub : Icc a' b' ⊆ Icc a b) :
    TendstoWeaklyL1On u f a' b' := by
  refine ⟨fun k ↦ (h.1 k).mono_set hsub, h.2.1.mono_set hsub, fun g hg ⟨C, hC⟩ ↦ ?_⟩
  let g' : ℝ → ℝ := (Icc a' b').indicator g
  have hg'_meas : AEStronglyMeasurable g' (volume.restrict (Icc a b)) := by
    refine (aestronglyMeasurable_indicator_iff measurableSet_Icc).2 ?_
    rw [Measure.restrict_restrict measurableSet_Icc, inter_eq_self_of_subset_left hsub]
    exact hg
  have hg'_bdd : ∃ C' : ℝ, ∀ᵐ x ∂volume.restrict (Icc a b), |g' x| ≤ C' := by
    refine ⟨max C 0, ?_⟩
    have hC' : ∀ᵐ x ∂volume.restrict (Icc a b), x ∈ Icc a' b' → |g x| ≤ C := by
      rwa [← ae_restrict_iff' measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
        inter_eq_self_of_subset_left hsub]
    filter_upwards [hC'] with x hx
    by_cases hmem : x ∈ Icc a' b'
    · simp only [g', indicator_of_mem hmem]
      exact (hx hmem).trans (le_max_left _ _)
    · simp only [g', indicator_of_notMem hmem, abs_zero]
      exact le_max_right _ _
  have hmul_eq (φ : ℝ → ℝ) :
      ∫ x in Icc a b, φ x * g' x = ∫ x in Icc a' b', φ x * g x := by
    have hpt : (fun x ↦ φ x * g' x) = (Icc a' b').indicator (fun x ↦ φ x * g x) := by
      ext x
      by_cases hx : x ∈ Icc a' b' <;> simp [g', hx]
    rw [hpt, integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
      inter_eq_self_of_subset_left hsub]
  simpa only [hmul_eq] using h.2.2 g' hg'_meas hg'_bdd

lemma tendsto_setIntegral {u : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {a b : ℝ}
    (h : TendstoWeaklyL1On u f a b) {s : Set ℝ} (hs : MeasurableSet s) (hsub : s ⊆ Icc a b) :
    Tendsto (fun k ↦ ∫ x in s, u k x) atTop (𝓝 (∫ x in s, f x)) := by
  have hg : AEStronglyMeasurable (s.indicator (fun _ ↦ (1 : ℝ))) (volume.restrict (Icc a b)) :=
    aestronglyMeasurable_const.indicator hs
  have hgb : ∃ C : ℝ, ∀ᵐ x ∂volume.restrict (Icc a b), |s.indicator (fun _ ↦ (1 : ℝ)) x| ≤ C := by
    refine ⟨1, ae_of_all _ fun x ↦ ?_⟩
    by_cases hx : x ∈ s <;> simp [hx]
  have heq (φ : ℝ → ℝ) :
      ∫ x in Icc a b, φ x * s.indicator (fun _ ↦ (1 : ℝ)) x = ∫ x in s, φ x := by
    have hpt : (fun x ↦ φ x * s.indicator (fun _ ↦ (1 : ℝ)) x) = s.indicator φ := by
      ext x
      by_cases hx : x ∈ s <;> simp [hx]
    rw [hpt, integral_indicator hs, Measure.restrict_restrict hs,
      inter_eq_self_of_subset_left hsub]
  simpa only [heq] using h.2.2 _ hg hgb

lemma tendsto_integral_Icc {u : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {a b : ℝ}
    (h : TendstoWeaklyL1On u f a b) :
    Tendsto (fun k ↦ ∫ x in Icc a b, u k x) atTop (𝓝 (∫ x in Icc a b, f x)) :=
  h.tendsto_setIntegral measurableSet_Icc Subset.rfl

lemma tendsto_intervalIntegral {u : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {a b : ℝ}
    (h : TendstoWeaklyL1On u f a b) (hab : a ≤ b) :
    Tendsto (fun k ↦ ∫ x in a..b, u k x) atTop (𝓝 (∫ x in a..b, f x)) := by
  simpa only [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc] using
    h.tendsto_integral_Icc

/-- Weak $L^1$ convergence on `[a, b]` preserves a.e. nonnegativity. -/
theorem ae_nonneg_of_ae_nonneg {u : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {a b : ℝ}
    (h : TendstoWeaklyL1On u f a b)
    (hu : ∀ k, ∀ᵐ x ∂volume.restrict (Icc a b), 0 ≤ u k x) :
    ∀ᵐ x ∂volume.restrict (Icc a b), 0 ≤ f x := by
  let μ := volume.restrict (Icc a b)
  let f' := h.2.1.aestronglyMeasurable.mk f
  have hff' : f =ᵐ[μ] f' := h.2.1.aestronglyMeasurable.ae_eq_mk
  have hf'_meas : Measurable f' := h.2.1.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  let s : Set ℝ := Icc a b ∩ {x | f' x < 0}
  have hs : MeasurableSet s := measurableSet_Icc.inter (measurableSet_lt hf'_meas measurable_const)
  have hint_nn : 0 ≤ ∫ x in s, f' x := by
    rw [← integral_congr_ae (ae_restrict_of_ae_restrict_of_subset inter_subset_left hff')]
    exact ge_of_tendsto' (h.tendsto_setIntegral hs inter_subset_left) fun k ↦
      integral_nonneg_of_ae (ae_restrict_of_ae_restrict_of_subset inter_subset_left (hu k))
  have hneg_nn : ∀ᵐ x ∂volume.restrict s, (0 : ℝ) ≤ -f' x :=
    (ae_restrict_mem hs).mono fun x hx ↦ neg_nonneg.2 hx.2.le
  have hzero : ∫ x in s, (-f' x) = 0 :=
    le_antisymm (by rw [integral_neg]; linarith) (integral_nonneg_of_ae hneg_nn)
  have hae_zero : ∀ᵐ x ∂volume.restrict s, -f' x = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hneg_nn
      (IntegrableOn.mono_set (h.2.1.congr hff') inter_subset_left).neg).1 hzero
  have hs_null : volume s = 0 := by
    have hbot : ∀ᵐ x ∂volume.restrict s, False := by
      filter_upwards [ae_restrict_mem hs, hae_zero] with x hx hfx
      have hlt : f' x < 0 := hx.2
      linarith
    rw [ae_iff] at hbot
    simpa [Measure.restrict_apply_univ] using hbot
  have hf'_nn : ∀ᵐ x ∂μ, 0 ≤ f' x := by
    rw [ae_iff]
    have hμs : μ {x | f' x < 0} = 0 := by
      rw [Measure.restrict_apply (measurableSet_lt hf'_meas measurable_const), inter_comm]
      exact hs_null
    simpa only [not_le] using hμs
  filter_upwards [hff', hf'_nn] with x hx hnn
  rwa [hx]

/-- Weak $L^1$ limits on `[a, b]` are unique almost everywhere. -/
theorem ae_eq_of_tendstoWeaklyL1On {u : ℕ → ℝ → ℝ} {f f' : ℝ → ℝ} {a b : ℝ}
    (h : TendstoWeaklyL1On u f a b) (h' : TendstoWeaklyL1On u f' a b) :
    f =ᵐ[volume.restrict (Icc a b)] f' := by
  have hsub_zero (p q : ℝ → ℝ) (hp : TendstoWeaklyL1On u p a b) (hq : TendstoWeaklyL1On u q a b) :
      TendstoWeaklyL1On (fun _ _ ↦ 0) (fun x ↦ p x - q x) a b := by
    refine ⟨fun _ ↦ integrableOn_zero, hp.2.1.sub hq.2.1, fun g hg ⟨C, hC⟩ ↦ ?_⟩
    have hlim := (hp.2.2 g hg ⟨C, hC⟩).sub (hq.2.2 g hg ⟨C, hC⟩)
    simp only [sub_self] at hlim
    have hC' : ∀ᵐ x ∂volume.restrict (Icc a b), ‖g x‖ ≤ C :=
      hC.mono fun x hx ↦ by simpa [Real.norm_eq_abs] using hx
    have hi (r : ℝ → ℝ) (hr : IntegrableOn r (Icc a b)) :
        Integrable (fun x ↦ r x * g x) (volume.restrict (Icc a b)) :=
      (hr.bdd_mul hg hC').congr (ae_of_all _ fun x ↦ mul_comm _ _)
    have hzero : ∫ x in Icc a b, (p x - q x) * g x = 0 := by
      have heq : (∫ x in Icc a b, p x * g x) - (∫ x in Icc a b, q x * g x) =
          ∫ x in Icc a b, (p x - q x) * g x := by
        rw [← integral_sub (hi p hp.2.1) (hi q hq.2.1)]
        exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
      rw [← heq]
      exact (tendsto_nhds_unique tendsto_const_nhds hlim).symm
    simp [hzero]
  have h1 := (hsub_zero f f' h h').ae_nonneg_of_ae_nonneg (fun _ ↦ ae_of_all _ fun _ ↦ le_rfl)
  have h2 := (hsub_zero f' f h' h).ae_nonneg_of_ae_nonneg (fun _ ↦ ae_of_all _ fun _ ↦ le_rfl)
  filter_upwards [h1, h2] with x hx1 hx2
  linarith

end TendstoWeaklyL1On

/-! ### Bridge with `TauCeti` weak convergence in `Lp ℝ 1` -/

/-- Weak $L^1$ convergence on `[a, b]` is equivalent to weak convergence in the Banach space
`Lp ℝ 1 (volume.restrict (Icc a b))` via the isometric duality `L^∞ ≃ (L¹)*`. -/
theorem tendstoWeaklyL1On_iff_tendsto_toWeakSpace {u : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {a b : ℝ}
    (hu : ∀ k, IntegrableOn (u k) (Icc a b)) (hf : IntegrableOn f (Icc a b)) :
    TendstoWeaklyL1On u f a b ↔
      Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ 1 (volume.restrict (Icc a b)))
        ((memLp_one_iff_integrable.2 (hu k)).toLp (u k))) atTop
        (𝓝 (toWeakSpace ℝ (Lp ℝ 1 (volume.restrict (Icc a b)))
          ((memLp_one_iff_integrable.2 hf).toLp f))) := by
  let μ : Measure ℝ := volume.restrict (Icc a b)
  have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  constructor
  · intro h φ
    let gLp : Lp ℝ ∞ μ := (Lp.dualEquiv ℝ μ ∞ 1 ENNReal.one_ne_top).symm φ
    have hg_meas : AEStronglyMeasurable (gLp : ℝ → ℝ) μ := Lp.aestronglyMeasurable gLp
    have hg_bdd : ∃ C : ℝ, ∀ᵐ x ∂μ, |(gLp : ℝ → ℝ) x| ≤ C := by
      have hne : eLpNormEssSup (gLp : ℝ → ℝ) μ ≠ ∞ := by
        rw [← eLpNorm_exponent_top hg_meas]
        exact (Lp.memLp gLp).eLpNorm_ne_top
      refine ⟨(eLpNormEssSup (gLp : ℝ → ℝ) μ).toReal, ?_⟩
      filter_upwards [ae_le_eLpNormEssSup (f := (gLp : ℝ → ℝ)) (μ := μ)] with x hx
      have hx' : ENNReal.ofReal |(gLp : ℝ → ℝ) x| ≤ eLpNormEssSup (gLp : ℝ → ℝ) μ := by
        simpa [← ofReal_norm, Real.norm_eq_abs] using hx
      simpa [ENNReal.toReal_ofReal (abs_nonneg _)] using ENNReal.toReal_mono hne hx'
    have heval (v : ℝ → ℝ) (hv : Integrable v μ) :
        φ ((memLp_one_iff_integrable.2 hv).toLp v) = ∫ x, v x * (gLp : ℝ → ℝ) x ∂μ := by
      rw [← Lp.integral_dualEquiv_symm_mul (p := ∞) (q := 1) ENNReal.one_ne_top φ]
      refine integral_congr_ae ?_
      filter_upwards [(memLp_one_iff_integrable.2 hv).coeFn_toLp] with x hx
      rw [hx, mul_comm]
    simpa only [heval _ (hu _), heval _ hf] using h.2.2 (gLp : ℝ → ℝ) hg_meas hg_bdd
  · intro h
    refine ⟨hu, hf, fun g hg ⟨C, hC⟩ ↦ ?_⟩
    have hg_mem : MemLp g ∞ μ :=
      memLp_top_of_bound hg (max C 0)
        (hC.mono fun x hx ↦ by
          rw [Real.norm_eq_abs]
          exact hx.trans (le_max_left _ _))
    let φ : StrongDual ℝ (Lp ℝ 1 μ) := Lp.toDual ℝ μ ∞ 1 (hg_mem.toLp g)
    have heval (v : ℝ → ℝ) (hv : Integrable v μ) :
        φ ((memLp_one_iff_integrable.2 hv).toLp v) = ∫ x, v x * g x ∂μ := by
      simp only [φ, Lp.toDual_apply]
      refine integral_congr_ae ?_
      filter_upwards [hg_mem.coeFn_toLp, (memLp_one_iff_integrable.2 hv).coeFn_toLp] with x hgx hvx
      rw [hgx, hvx, mul_comm]
    simpa only [heval _ (hu _), heval _ hf] using h φ

/-- Convergence in `WeakSpace ℝ (Lp ℝ 1 (volume.restrict (Icc a b)))` implies
`TendstoWeaklyL1On`. -/
theorem tendstoWeaklyL1On_of_tendsto_toWeakSpace {u : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {a b : ℝ}
    (hu : ∀ k, IntegrableOn (u k) (Icc a b)) (hf : IntegrableOn f (Icc a b))
    (hlim : Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ 1 (volume.restrict (Icc a b)))
      ((memLp_one_iff_integrable.2 (hu k)).toLp (u k))) atTop
      (𝓝 (toWeakSpace ℝ (Lp ℝ 1 (volume.restrict (Icc a b)))
        ((memLp_one_iff_integrable.2 hf).toLp f)))) :
    TendstoWeaklyL1On u f a b :=
  (tendstoWeaklyL1On_iff_tendsto_toWeakSpace hu hf).2 hlim

/-! ### Local weak $L^1$ convergence -/

/-- A sequence `u : ℕ → ℝ → ℝ` converges weakly in `L¹_loc(s)` to `f : ℝ → ℝ` if it converges
weakly in `L¹(Icc a b)` to `f` for every compact interval `[a, b] ⊆ s`. -/
def TendstoWeaklyL1LocOn (u : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ a b : ℝ, a ≤ b → Icc a b ⊆ s → TendstoWeaklyL1On u f a b

@[simp, grind =]
theorem tendstoWeaklyL1LocOn_iff {u : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {s : Set ℝ} :
    TendstoWeaklyL1LocOn u f s ↔
      ∀ a b : ℝ, a ≤ b → Icc a b ⊆ s → TendstoWeaklyL1On u f a b :=
  Iff.rfl

namespace TendstoWeaklyL1LocOn

lemma comp {u : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {s : Set ℝ}
    (h : TendstoWeaklyL1LocOn u f s) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    TendstoWeaklyL1LocOn (u ∘ φ) f s :=
  fun a b hab hsub ↦ (h a b hab hsub).comp hφ

lemma mono {u : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {s t : Set ℝ}
    (h : TendstoWeaklyL1LocOn u f s) (hts : t ⊆ s) :
    TendstoWeaklyL1LocOn u f t :=
  fun a b hab hsub ↦ h a b hab (hsub.trans hts)

lemma tendsto_intervalIntegral {u : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {s : Set ℝ}
    (h : TendstoWeaklyL1LocOn u f s) {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ s) :
    Tendsto (fun k ↦ ∫ x in a..b, u k x) atTop (𝓝 (∫ x in a..b, f x)) :=
  (h a b hab hsub).tendsto_intervalIntegral hab

lemma ae_nonneg_of_ae_nonneg_Ici_zero {u : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (h : TendstoWeaklyL1LocOn u f (Ici 0))
    (hu : ∀ k, ∀ᵐ x ∂volume.restrict (Ici 0), 0 ≤ u k x) :
    ∀ᵐ x ∂volume.restrict (Ici 0), 0 ≤ f x := by
  have hcover : Ici (0 : ℝ) = ⋃ N : ℕ, Icc (0 : ℝ) (N : ℝ) := by
    ext x
    simp only [mem_Ici, mem_iUnion, mem_Icc]
    exact ⟨fun hx ↦ ⟨⌈x⌉₊, hx, Nat.le_ceil x⟩, fun ⟨_, hx, _⟩ ↦ hx⟩
  rw [hcover, ae_restrict_iUnion_iff]
  intro N
  have hsub : Icc (0 : ℝ) (N : ℝ) ⊆ Ici 0 := fun x hx ↦ hx.1
  exact (h 0 N (Nat.cast_nonneg N) hsub).ae_nonneg_of_ae_nonneg fun k ↦
    ae_restrict_of_ae_restrict_of_subset hsub (hu k)

end TendstoWeaklyL1LocOn

/-! ### Sequential Dunford--Pettis compactness -/

/-- **Sequential Dunford--Pettis compactness on `[a, b]`**: every uniformly integrable sequence
in `L¹(Icc a b)` admits a subsequence converging weakly in `L¹(Icc a b)`. -/
theorem exists_subseq_tendstoWeaklyL1On_of_uniformIntegrable {u : ℕ → ℝ → ℝ} {a b : ℝ}
    (hu : UniformIntegrable u 1 (volume.restrict (Icc a b))) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ f : ℝ → ℝ, TendstoWeaklyL1On (u ∘ ψ) f a b := by
  let μ : Measure ℝ := volume.restrict (Icc a b)
  have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  let v : ℕ → Lp ℝ 1 μ := fun k ↦ (hu.memLp one_ne_zero k).toLp (u k)
  let A : Set (Lp ℝ 1 μ) := range v
  have hA_ui : UniformIntegrable (fun g : A ↦ (g : ℝ → ℝ)) 1 μ := by
    refine ⟨unifIntegrable_iff.2 fun ε hε ↦ ?_, ?_⟩
    · obtain ⟨δ, hδ, hδu⟩ := unifIntegrable_iff.1 hu.unifIntegrable ε hε
      refine ⟨δ, hδ, fun g s hμs ↦ ?_⟩
      obtain ⟨k, hk⟩ := g.property
      have hae : (g.val : ℝ → ℝ) =ᵐ[μ] u k := hk ▸ (hu.memLp one_ne_zero k).coeFn_toLp
      rw [eLpNorm_congr_ae hae.restrict]
      exact hδu k s hμs
    · refine (iSup_le fun g ↦ ?_).trans_lt hu.iSup_eLpNorm_lt
      obtain ⟨k, hk⟩ := g.property
      have hae : (g.val : ℝ → ℝ) =ᵐ[μ] u k := hk ▸ (hu.memLp one_ne_zero k).coeFn_toLp
      rw [eLpNorm_congr_ae hae]
      exact le_iSup (fun i ↦ eLpNorm (u i) 1 μ) k
  have hcomp : IsCompact (closure (toWeakSpace ℝ (Lp ℝ 1 μ) '' A)) :=
    Lp.isCompact_closure_toWeakSpace_of_uniformIntegrable hA_ui
  obtain ⟨fLp, ψ, hψ, hlim⟩ := TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp
    (u := v) (fun k ↦ mem_range_self k)
  have hu_int : ∀ k, IntegrableOn (u (ψ k)) (Icc a b) :=
    fun k ↦ memLp_one_iff_integrable.1 (hu.memLp one_ne_zero (ψ k))
  have hf_int : IntegrableOn (fLp : ℝ → ℝ) (Icc a b) := L1.integrable_coeFn fLp
  have hlim' : Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ 1 μ)
      ((memLp_one_iff_integrable.2 (hu_int k)).toLp (u (ψ k)))) atTop
      (𝓝 (toWeakSpace ℝ (Lp ℝ 1 μ) ((memLp_one_iff_integrable.2 hf_int).toLp (fLp : ℝ → ℝ)))) := by
    have h1 : ∀ k, (memLp_one_iff_integrable.2 (hu_int k)).toLp (u (ψ k)) = v (ψ k) :=
      fun _ ↦ Lp.ext (MemLp.coeFn_toLp _ |>.trans (MemLp.coeFn_toLp _).symm)
    have h2 : (memLp_one_iff_integrable.2 hf_int).toLp (fLp : ℝ → ℝ) = fLp :=
      Lp.ext (MemLp.coeFn_toLp _)
    simpa only [h1, h2] using hlim
  exact ⟨ψ, hψ, (fLp : ℝ → ℝ), tendstoWeaklyL1On_of_tendsto_toWeakSpace hu_int hf_int hlim'⟩

/-- Nonnegative sequential Dunford--Pettis compactness on `[a, b]`. -/
theorem exists_subseq_tendstoWeaklyL1On_nonneg_of_uniformIntegrable {u : ℕ → ℝ → ℝ} {a b : ℝ}
    (hu : UniformIntegrable u 1 (volume.restrict (Icc a b)))
    (hnn : ∀ k, ∀ᵐ x ∂volume.restrict (Icc a b), 0 ≤ u k x) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ f : ℝ → ℝ,
      (∀ᵐ x ∂volume.restrict (Icc a b), 0 ≤ f x) ∧ TendstoWeaklyL1On (u ∘ ψ) f a b := by
  obtain ⟨ψ, hψ, f, hf⟩ := exists_subseq_tendstoWeaklyL1On_of_uniformIntegrable hu
  exact ⟨ψ, hψ, f, hf.ae_nonneg_of_ae_nonneg (fun k ↦ hnn (ψ k)), hf⟩

private lemma uniformIntegrable_comp {u : ℕ → ℝ → ℝ} {p : ℝ≥0∞} {μ : Measure ℝ}
    (hu : UniformIntegrable u p μ) (φ : ℕ → ℕ) :
    UniformIntegrable (u ∘ φ) p μ :=
  ⟨unifIntegrable_iff.2 fun ε hε ↦
      let ⟨δ, hδ, h⟩ := unifIntegrable_iff.1 hu.unifIntegrable ε hε
      ⟨δ, hδ, fun k s hμs ↦ h (φ k) s hμs⟩,
    (iSup_comp_le _ φ).trans_lt hu.iSup_eLpNorm_lt⟩

private noncomputable def diagonalSubseqBuild {u : ℕ → ℝ → ℝ}
    (hu : ∀ T : ℝ, 0 < T → UniformIntegrable u 1 (volume.restrict (Icc 0 T))) :
    (N : ℕ) → {p : (ℕ → ℕ) × (ℝ → ℝ) //
      StrictMono p.1 ∧ TendstoWeaklyL1On (u ∘ p.1) p.2 0 ((N : ℝ) + 1)}
  | 0 => by
    have h0 := exists_subseq_tendstoWeaklyL1On_of_uniformIntegrable
      (hu ((0 : ℕ) + 1 : ℝ) (by positivity))
    exact ⟨(Classical.choose h0, Classical.choose (Classical.choose_spec h0).2),
      (Classical.choose_spec h0).1,
      Classical.choose_spec (Classical.choose_spec h0).2⟩
  | N + 1 => by
    let prev := diagonalSubseqBuild hu N
    have hN := exists_subseq_tendstoWeaklyL1On_of_uniformIntegrable
      (uniformIntegrable_comp (hu (((N + 1 : ℕ) : ℝ) + 1) (by positivity)) prev.val.1)
    exact ⟨(prev.val.1 ∘ Classical.choose hN, Classical.choose (Classical.choose_spec hN).2),
      prev.property.1.comp (Classical.choose_spec hN).1,
      Classical.choose_spec (Classical.choose_spec hN).2⟩

/-- **Local sequential Dunford--Pettis compactness on `[0, ∞)`**: a sequence that is uniformly
integrable on every `[0, T]` (`T > 0`) admits a diagonal subsequence converging weakly in
`L¹_loc([0, ∞))`. -/
theorem exists_subseq_tendstoWeaklyL1LocOn_Ici_zero {u : ℕ → ℝ → ℝ}
    (hu : ∀ T : ℝ, 0 < T → UniformIntegrable u 1 (volume.restrict (Icc 0 T))) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ f : ℝ → ℝ, TendstoWeaklyL1LocOn (u ∘ ψ) f (Ici 0) := by
  let φ : ℕ → ℕ → ℕ := fun N ↦ (diagonalSubseqBuild hu N).val.1
  let fSeq : ℕ → ℝ → ℝ := fun N ↦ (diagonalSubseqBuild hu N).val.2
  have hφ_mono : ∀ N, StrictMono (φ N) := fun N ↦ (diagonalSubseqBuild hu N).property.1
  have hφ_lim : ∀ N : ℕ, TendstoWeaklyL1On (u ∘ φ N) (fSeq N) 0 ((N : ℝ) + 1) :=
    fun N ↦ (diagonalSubseqBuild hu N).property.2
  have hφ_succ : ∀ N, ∃ σ : ℕ → ℕ, StrictMono σ ∧ φ (N + 1) = φ N ∘ σ := fun N ↦ by
    have hN := exists_subseq_tendstoWeaklyL1On_of_uniformIntegrable
      (uniformIntegrable_comp (hu (((N + 1 : ℕ) : ℝ) + 1) (by positivity)) (φ N))
    exact ⟨Classical.choose hN, (Classical.choose_spec hN).1, rfl⟩
  have hφ_nest : ∀ N d, ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ φ (N + d) = φ N ∘ ρ := by
    intro N d
    induction d with
    | zero => exact ⟨id, strictMono_id, rfl⟩
    | succ d ih =>
      obtain ⟨ρ, hρ, hEq⟩ := ih
      obtain ⟨σ, hσ, hSucc⟩ := hφ_succ (N + d)
      refine ⟨ρ ∘ σ, hρ.comp hσ, ?_⟩
      simpa only [Nat.add_assoc, hEq, Function.comp_assoc] using hSucc
  -- Diagonal subsequence `ψ k = φ k k`.
  let ψ : ℕ → ℕ := fun k ↦ φ k k
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun k ↦ by
    obtain ⟨σ, hσ, hEq⟩ := hφ_succ k
    change φ k k < φ (k + 1) (k + 1)
    rw [hEq, Function.comp_apply]
    exact hφ_mono k (lt_of_lt_of_le (Nat.lt_succ_self k) (hσ.id_le (k + 1)))
  have hψ_lim : ∀ N : ℕ, TendstoWeaklyL1On (u ∘ ψ) (fSeq N) 0 ((N : ℝ) + 1) := fun N ↦ by
    have htail_eq : ∃ τ : ℕ → ℕ, Tendsto τ atTop atTop ∧ ∀ m, ψ (N + m) = φ N (τ m) := by
      choose ρ hρ hEq using fun d ↦ hφ_nest N d
      refine ⟨fun m ↦ ρ m (N + m), ?_, fun m ↦ ?_⟩
      · refine tendsto_atTop_mono (fun m ↦ le_trans (Nat.le_add_left m N) ((hρ m).id_le (N + m)))
          tendsto_id
      · change φ (N + m) (N + m) = φ N (ρ m (N + m))
        rw [hEq m, Function.comp_apply]
    obtain ⟨τ, hτ, hEq⟩ := htail_eq
    have hu_int : ∀ k, IntegrableOn (u (ψ k)) (Icc 0 ((N : ℝ) + 1)) := fun k ↦
      memLp_one_iff_integrable.1 ((hu ((N : ℝ) + 1) (by positivity)).memLp one_ne_zero (ψ k))
    refine ⟨hu_int, (hφ_lim N).2.1, fun g hg hgb ↦ ?_⟩
    have hshift : Tendsto (fun m ↦ ∫ x in Icc 0 ((N : ℝ) + 1), u (ψ (m + N)) x * g x) atTop
        (𝓝 (∫ x in Icc 0 ((N : ℝ) + 1), fSeq N x * g x)) := by
      have := ((hφ_lim N).2.2 g hg hgb).comp hτ
      refine this.congr fun m ↦ ?_
      simp only [Function.comp_apply, Nat.add_comm m N, hEq m]
    exact (tendsto_add_atTop_iff_nat N).1 hshift
  -- Glue the compatible limits `fSeq N` into a single function `f`.
  let f : ℝ → ℝ := fun x ↦ if x < 0 then 0 else fSeq ⌊x⌋₊ x
  have hf_ae : ∀ N : ℕ, f =ᵐ[volume.restrict (Icc 0 ((N : ℝ) + 1))] fSeq N := fun N ↦ by
    have hcov : Icc (0 : ℝ) ((N : ℝ) + 1) ⊆
        (⋃ j ∈ Finset.range (N + 1), Ico (j : ℝ) ((j : ℝ) + 1)) ∪ {((N : ℝ) + 1)} := by
      intro x hx
      rcases lt_or_eq_of_le hx.2 with hlt | rfl
      · left
        refine mem_iUnion₂.2 ⟨⌊x⌋₊, Finset.mem_range.2 ?_, ?_, ?_⟩
        · exact_mod_cast (Nat.floor_lt hx.1).2 (by exact_mod_cast hlt)
        · exact Nat.floor_le hx.1
        · exact Nat.lt_floor_add_one x
      · exact Or.inr rfl
    have hnull : volume ({((N : ℝ) + 1)} : Set ℝ) = 0 := Real.volume_singleton
    have hae_union :
        f =ᵐ[volume.restrict ((⋃ j ∈ Finset.range (N + 1), Ico (j : ℝ) ((j : ℝ) + 1)) ∪
          {((N : ℝ) + 1)})] fSeq N := by
      change ∀ᵐ x ∂volume.restrict ((⋃ j ∈ Finset.range (N + 1), Ico (j : ℝ) ((j : ℝ) + 1)) ∪
        {((N : ℝ) + 1)}), f x = fSeq N x
      rw [ae_restrict_union_iff, ae_restrict_iUnion_iff]
      refine ⟨fun j ↦ ?_, by simp [Measure.restrict_eq_zero.2 hnull]⟩
      by_cases hj : j ∈ Finset.range (N + 1)
      · simp only [hj, iUnion_true]
        have hjle : j ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        have hsub1 : Icc (0 : ℝ) ((j : ℝ) + 1) ⊆ Icc (0 : ℝ) ((N : ℝ) + 1) :=
          Icc_subset_Icc_right (by exact_mod_cast Nat.add_le_add_right hjle 1)
        have heq_jN : fSeq j =ᵐ[volume.restrict (Icc 0 ((j : ℝ) + 1))] fSeq N :=
          (hψ_lim j).ae_eq_of_tendstoWeaklyL1On ((hψ_lim N).mono hsub1)
        have hsub2 : Ico (j : ℝ) ((j : ℝ) + 1) ⊆ Icc (0 : ℝ) ((j : ℝ) + 1) :=
          fun x hx ↦ ⟨(Nat.cast_nonneg j).trans hx.1, hx.2.le⟩
        filter_upwards [ae_restrict_mem measurableSet_Ico,
          ae_restrict_of_ae_restrict_of_subset hsub2 heq_jN] with x hx hxeq
        have hx0 : ¬ x < 0 := not_lt.2 ((Nat.cast_nonneg j).trans hx.1)
        have hfl : ⌊x⌋₊ = j := (Nat.floor_eq_iff ((Nat.cast_nonneg j).trans hx.1)).2 ⟨hx.1, hx.2⟩
        simp [f, hx0, hfl, hxeq]
      · simp [hj]
    exact ae_restrict_of_ae_restrict_of_subset hcov hae_union
  refine ⟨ψ, hψ_mono, f, fun a b hab hsub ↦ ?_⟩
  have ha0 : 0 ≤ a := hsub ⟨le_rfl, hab⟩
  let N : ℕ := ⌈b⌉₊
  have hsubN : Icc a b ⊆ Icc (0 : ℝ) ((N : ℝ) + 1) := fun x hx ↦
    ⟨ha0.trans hx.1, hx.2.trans ((Nat.le_ceil b).trans (by linarith))⟩
  exact ((hψ_lim N).congr_ae (fun _ ↦ EventuallyEq.rfl) (hf_ae N).symm).mono hsubN

/-- Nonnegative local sequential Dunford--Pettis compactness on `[0, ∞)`. -/
theorem exists_subseq_tendstoWeaklyL1LocOn_Ici_zero_nonneg {u : ℕ → ℝ → ℝ}
    (hu : ∀ T : ℝ, 0 < T → UniformIntegrable u 1 (volume.restrict (Icc 0 T)))
    (hnn : ∀ k, ∀ᵐ x ∂volume.restrict (Ici 0), 0 ≤ u k x) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ f : ℝ → ℝ,
      (∀ᵐ x ∂volume.restrict (Ici 0), 0 ≤ f x) ∧ TendstoWeaklyL1LocOn (u ∘ ψ) f (Ici 0) := by
  obtain ⟨ψ, hψ, f, hf⟩ := exists_subseq_tendstoWeaklyL1LocOn_Ici_zero hu
  exact ⟨ψ, hψ, f, hf.ae_nonneg_of_ae_nonneg_Ici_zero (fun k ↦ hnn (ψ k)), hf⟩

/-! ### Uniform-integrability continuity modulus -/

/-- The uniform-integrability continuity modulus of a sequence `u : ℕ → ℝ → ℝ` between `s` and `t`,
defined as `√(⨆ k, ∫ x in Ι s t, |u k x|)`. -/
noncomputable def unifIntegrableModulus (u : ℕ → ℝ → ℝ) (s t : ℝ) : ℝ :=
  Real.sqrt (⨆ k, ∫ x in Ι s t, |u k x|)

lemma unifIntegrableModulus_def (u : ℕ → ℝ → ℝ) (s t : ℝ) :
    unifIntegrableModulus u s t = Real.sqrt (⨆ k, ∫ x in Ι s t, |u k x|) := by
  rfl

lemma unifIntegrableModulus_nonneg (u : ℕ → ℝ → ℝ) (s t : ℝ) :
    0 ≤ unifIntegrableModulus u s t :=
  Real.sqrt_nonneg _

@[simp]
lemma unifIntegrableModulus_self (u : ℕ → ℝ → ℝ) (s : ℝ) :
    unifIntegrableModulus u s s = 0 := by
  simp [unifIntegrableModulus]

lemma unifIntegrableModulus_symm (u : ℕ → ℝ → ℝ) (s t : ℝ) :
    unifIntegrableModulus u s t = unifIntegrableModulus u t s := by
  simp only [unifIntegrableModulus, uIoc_comm]

/-- Under uniform integrability on `[a, b]`, the integrals `∫ x in Ι s t, |u k x|` are uniformly
bounded above for all `s, t ∈ [a, b]`. -/
theorem bddAbove_integral_uIoc_abs_of_uniformIntegrable {u : ℕ → ℝ → ℝ} {a b : ℝ}
    (hu : UniformIntegrable u 1 (volume.restrict (Icc a b)))
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    BddAbove (range fun k ↦ ∫ x in Ι s t, |u k x|) := by
  let C : ℝ≥0 := (⨆ k, eLpNorm (u k) 1 (volume.restrict (Icc a b))).toNNReal
  have hC : ∀ k, eLpNorm (u k) 1 (volume.restrict (Icc a b)) ≤ C := fun k ↦
    (le_iSup (fun i ↦ eLpNorm (u i) 1 (volume.restrict (Icc a b))) k).trans_eq
      (ENNReal.coe_toNNReal hu.iSup_eLpNorm_lt.ne).symm
  refine ⟨C, ?_⟩
  rintro _ ⟨k, rfl⟩
  have hsub : Ι s t ⊆ Icc a b := Ioc_subset_Icc_self.trans (uIcc_subset_Icc hs ht)
  have hint : IntegrableOn (u k) (Icc a b) := memLp_one_iff_integrable.1 (hu.memLp one_ne_zero k)
  have hle : ∫ x in Ι s t, |u k x| ≤ ∫ x in Icc a b, |u k x| :=
    setIntegral_mono_set hint.abs (ae_of_all _ fun _ ↦ abs_nonneg _) hsub.eventuallySubset
  have hnorm : ∫ x in Icc a b, |u k x| ≤ C := by
    have h1 : ENNReal.ofReal (∫ x in Icc a b, |u k x|) =
        eLpNorm (u k) 1 (volume.restrict (Icc a b)) := by
      rw [eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_eNorm hint]
      simp only [Real.norm_eq_abs]
    have h2 : ENNReal.ofReal (∫ x in Icc a b, |u k x|) ≤ ENNReal.ofReal (C : ℝ) := by
      simpa only [h1, ENNReal.ofReal_coe_nnreal] using hC k
    exact (ENNReal.ofReal_le_ofReal_iff C.coe_nonneg).1 h2
  exact hle.trans hnorm

/-- Each individual integral `∫ x in Ι s t, |u k x|` is bounded by the square of the
uniform-integrability continuity modulus when the family of integrals is bounded above. -/
theorem integral_uIoc_abs_le_unifIntegrableModulus_sq {u : ℕ → ℝ → ℝ} {s t : ℝ}
    (hbdd : BddAbove (range fun k ↦ ∫ x in Ι s t, |u k x|)) (k : ℕ) :
    ∫ x in Ι s t, |u k x| ≤ (unifIntegrableModulus u s t) ^ 2 := by
  have hnn : 0 ≤ ⨆ j, ∫ x in Ι s t, |u j x| :=
    le_ciSup_of_le hbdd k (integral_nonneg fun _ ↦ abs_nonneg _)
  rw [unifIntegrableModulus, Real.sq_sqrt hnn]
  exact le_ciSup hbdd k

/-- For a sequence that is uniformly integrable on `[a, b]`, the continuity modulus
`unifIntegrableModulus u s t` vanishes uniformly as `|t - s| → 0` for `s, t ∈ [a, b]`. -/
theorem exists_pos_forall_unifIntegrableModulus_le {u : ℕ → ℝ → ℝ} {a b : ℝ}
    (hu : UniformIntegrable u 1 (volume.restrict (Icc a b)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, |t - s| ≤ δ →
      unifIntegrableModulus u s t ≤ ε := by
  obtain ⟨δ', hδ', hδu⟩ :=
    unifIntegrable_iff.1 hu.unifIntegrable (ENNReal.ofReal (ε ^ 2))
      (ENNReal.ofReal_pos.2 (sq_pos_of_pos hε))
  obtain ⟨δ, hδpos, hδle⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ ≤ δ' := by
    rcases eq_or_ne δ' ∞ with rfl | htop
    · exact ⟨1, one_pos, le_top⟩
    · exact ⟨δ'.toReal, ENNReal.toReal_pos hδ'.ne' htop, (ENNReal.ofReal_toReal htop).le⟩
  refine ⟨δ, hδpos, fun s hs t ht hst ↦ ?_⟩
  have hsub : Ι s t ⊆ Icc a b := Ioc_subset_Icc_self.trans (uIcc_subset_Icc hs ht)
  have hμ : volume.restrict (Icc a b) (Ι s t) ≤ δ' := by
    rw [Measure.restrict_apply measurableSet_uIoc, inter_eq_self_of_subset_left hsub,
      Real.volume_uIoc]
    exact (ENNReal.ofReal_le_ofReal hst).trans hδle
  have hbound : ∀ k, ∫ x in Ι s t, |u k x| ≤ ε ^ 2 := fun k ↦ by
    have hk := hδu k (Ι s t) hμ
    have hint : IntegrableOn (u k) (Ι s t) :=
      IntegrableOn.mono_set (memLp_one_iff_integrable.1 (hu.memLp one_ne_zero k)) hsub
    have heq : eLpNorm (u k) 1 ((volume.restrict (Icc a b)).restrict (Ι s t)) =
        ENNReal.ofReal (∫ x in Ι s t, |u k x|) := by
      rw [Measure.restrict_restrict measurableSet_uIoc, inter_eq_self_of_subset_left hsub,
        eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_eNorm hint]
      simp only [Real.norm_eq_abs]
    rw [heq] at hk
    exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg ε)).1 hk
  have hsup : ⨆ k, ∫ x in Ι s t, |u k x| ≤ ε ^ 2 := ciSup_le hbound
  rw [unifIntegrableModulus]
  exact (Real.sqrt_le_sqrt hsup).trans_eq (Real.sqrt_sq hε.le)

/-- Under uniform integrability on `[a, b]`, the continuity modulus `unifIntegrableModulus u s t`
tends to `0` as `t → s` within `[a, b]`. -/
theorem tendsto_unifIntegrableModulus_zero {u : ℕ → ℝ → ℝ} {a b : ℝ}
    (hu : UniformIntegrable u 1 (volume.restrict (Icc a b)))
    {s : ℝ} (hs : s ∈ Icc a b) :
    Tendsto (fun t ↦ unifIntegrableModulus u s t) (𝓝[Icc a b] s) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hle⟩ := exists_pos_forall_unifIntegrableModulus_le hu (half_pos hε)
  refine ⟨δ, hδ, fun t ht hdist ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (unifIntegrableModulus_nonneg u s t)]
  exact (hle s hs t ht (by simpa [Real.dist_eq] using hdist.le)).trans_lt (half_lt_self hε)

/-! ### Weighted weak-$L^1$ Fatou lower bound -/

/-- **Weighted weak-$L^1$ Fatou lemma**: if nonnegative weights `w k` converge weakly in
`L¹(Icc a b)` to `wStar` and `f k : ℝ → ℝ≥0∞` are `AEMeasurable` on `Icc a b`, then
`∫⁻ x in Icc a b, ofReal (wStar x) * liminf (f · x) ≤
liminf (∫⁻ x in Icc a b, ofReal (w k x) * f k x)`. -/
theorem lintegral_mul_liminf_le_liminf_lintegral_mul
    {w : ℕ → ℝ → ℝ} {wStar : ℝ → ℝ} {a b : ℝ}
    (hw : TendstoWeaklyL1On w wStar a b)
    (hw_nn : ∀ k, ∀ᵐ x ∂volume.restrict (Icc a b), 0 ≤ w k x)
    {f : ℕ → ℝ → ℝ≥0∞}
    (hf : ∀ k, AEMeasurable (f k) (volume.restrict (Icc a b))) :
    ∫⁻ x in Icc a b, ENNReal.ofReal (wStar x) * liminf (fun k ↦ f k x) atTop ≤
      liminf (fun k ↦ ∫⁻ x in Icc a b, ENNReal.ofReal (w k x) * f k x) atTop := by
  let μ : Measure ℝ := volume.restrict (Icc a b)
  have hwStar_nn : ∀ᵐ x ∂μ, 0 ≤ wStar x := hw.ae_nonneg_of_ae_nonneg hw_nn
  have hwStar_meas : AEMeasurable (fun x ↦ ENNReal.ofReal (wStar x)) μ :=
    hw.2.1.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  let infTail : ℕ → ℝ → ℝ≥0∞ := fun m x ↦ ⨅ j : ℕ, f (m + j) x
  let trunc : ℕ → ℕ → ℝ → ℝ≥0∞ := fun m M x ↦ min (M : ℝ≥0∞) (infTail m x)
  have hinf_meas : ∀ m, AEMeasurable (infTail m) μ :=
    fun m ↦ AEMeasurable.iInf fun j ↦ hf (m + j)
  have htrunc_meas : ∀ m M, AEMeasurable (trunc m M) μ :=
    fun m M ↦ aemeasurable_const.min (hinf_meas m)
  have hliminf_eq : ∀ x, liminf (fun k ↦ f k x) atTop = ⨆ m : ℕ, infTail m x := fun x ↦ by
    rw [liminf_eq_iSup_iInf_of_nat]
    refine iSup_congr fun m ↦ le_antisymm ?_ ?_
    · refine le_iInf fun j ↦ iInf₂_le (m + j) (Nat.le_add_right m j)
    · refine le_iInf₂ fun k hk ↦ ?_
      have := iInf_le (fun j : ℕ ↦ f (m + j) x) (k - m)
      rwa [Nat.add_sub_cancel' hk] at this
  have hinf_eq : ∀ m x, infTail m x = ⨆ M : ℕ, trunc m M x := fun m x ↦ by
    refine le_antisymm ?_ (iSup_le fun M ↦ min_le_right _ _)
    by_cases htop : infTail m x = ∞
    · rw [htop]
      refine le_of_eq (ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_).symm
      refine le_trans ?_ (le_iSup (fun M : ℕ ↦ trunc m M x) ⌈(r : ℝ)⌉₊)
      simp only [trunc, htop, min_top_right]
      exact_mod_cast Nat.le_ceil (r : ℝ)
    · refine le_iSup_of_le ⌈(infTail m x).toReal⌉₊ ?_
      have hle : infTail m x ≤ (⌈(infTail m x).toReal⌉₊ : ℝ≥0∞) := by
        calc infTail m x = ENNReal.ofReal (infTail m x).toReal := (ENNReal.ofReal_toReal htop).symm
          _ ≤ ENNReal.ofReal (⌈(infTail m x).toReal⌉₊ : ℝ) :=
              ENNReal.ofReal_le_ofReal (Nat.le_ceil _)
          _ = (⌈(infTail m x).toReal⌉₊ : ℝ≥0∞) := ENNReal.ofReal_natCast _
      simp only [trunc, min_eq_right hle, le_rfl]
  have htrunc_step (m M : ℕ) :
      ∫⁻ x, ENNReal.ofReal (wStar x) * trunc m M x ∂μ ≤
        liminf (fun k ↦ ∫⁻ x, ENNReal.ofReal (w k x) * f k x ∂μ) atTop := by
    let g : ℝ → ℝ := fun x ↦ (trunc m M x).toReal
    have hofReal_g (x : ℝ) : ENNReal.ofReal (g x) = trunc m M x :=
      ENNReal.ofReal_toReal (ne_top_of_le_ne_top (ENNReal.natCast_ne_top M) (min_le_left _ _))
    have hg_meas : AEStronglyMeasurable g μ :=
      (htrunc_meas m M).ennreal_toReal.aestronglyMeasurable
    have hg_bdd : ∃ C : ℝ, ∀ᵐ x ∂μ, |g x| ≤ C :=
      ⟨(M : ℝ), ae_of_all _ fun x ↦ by
        rw [abs_of_nonneg ENNReal.toReal_nonneg]
        exact (ENNReal.toReal_mono (ENNReal.natCast_ne_top M) (min_le_left _ _)).trans_eq
          (by simp)⟩
    have hmul_int (v : ℝ → ℝ) (hv : Integrable v μ) : Integrable (fun x ↦ v x * g x) μ := by
      obtain ⟨C, hC⟩ := hg_bdd
      exact (hv.bdd_mul hg_meas (hC.mono fun x hx ↦ by simpa [Real.norm_eq_abs] using hx)).congr
        (ae_of_all _ fun x ↦ mul_comm _ _)
    have hStar_eq : ENNReal.ofReal (∫ x, wStar x * g x ∂μ) =
        ∫⁻ x, ENNReal.ofReal (wStar x) * trunc m M x ∂μ := by
      rw [ofReal_integral_eq_lintegral_ofReal (hmul_int wStar hw.2.1)
        (hwStar_nn.mono fun x hx ↦ mul_nonneg hx ENNReal.toReal_nonneg)]
      refine lintegral_congr_ae (hwStar_nn.mono fun x hx ↦ ?_)
      dsimp only; rw [ENNReal.ofReal_mul hx, hofReal_g]
    have hlim_enn := (ENNReal.continuous_ofReal.tendsto _).comp (hw.2.2 g hg_meas hg_bdd)
    rw [← hStar_eq, ← hlim_enn.liminf_eq]
    refine liminf_le_liminf (eventually_atTop.2 ⟨m, fun k hk ↦ ?_⟩)
    rw [Function.comp_apply, ofReal_integral_eq_lintegral_ofReal (hmul_int (w k) (hw.1 k))
      ((hw_nn k).mono fun x hx ↦ mul_nonneg hx ENNReal.toReal_nonneg)]
    refine lintegral_mono_ae ((hw_nn k).mono fun x hx ↦ ?_)
    rw [ENNReal.ofReal_mul hx, hofReal_g]
    refine mul_le_mul_right ((min_le_right _ _).trans ?_) _
    have hle := iInf_le (fun j : ℕ ↦ f (m + j) x) (k - m)
    rwa [Nat.add_sub_cancel' hk] at hle
  have hmono_m : Monotone (fun m x ↦ ENNReal.ofReal (wStar x) * infTail m x) := fun m₁ m₂ hle x ↦
    mul_le_mul_right (le_iInf fun j ↦ by
      have h := iInf_le (fun i : ℕ ↦ f (m₁ + i) x) (m₂ - m₁ + j)
      rwa [show m₁ + (m₂ - m₁ + j) = m₂ + j by omega] at h) _
  have hmono_M (m : ℕ) : Monotone (fun M x ↦ ENNReal.ofReal (wStar x) * trunc m M x) :=
    fun M₁ M₂ hle x ↦ mul_le_mul_right (min_le_min_right _ (Nat.cast_le.2 hle)) _
  calc ∫⁻ x, ENNReal.ofReal (wStar x) * liminf (fun k ↦ f k x) atTop ∂μ
      = ∫⁻ x, ⨆ m : ℕ, ENNReal.ofReal (wStar x) * infTail m x ∂μ :=
        lintegral_congr fun x ↦ by rw [hliminf_eq, ENNReal.mul_iSup]
    _ = ⨆ m : ℕ, ∫⁻ x, ENNReal.ofReal (wStar x) * infTail m x ∂μ :=
        lintegral_iSup' (fun m ↦ hwStar_meas.mul (hinf_meas m))
          (ae_of_all _ fun x m₁ m₂ hle ↦ hmono_m hle x)
    _ = ⨆ m : ℕ, ⨆ M : ℕ, ∫⁻ x, ENNReal.ofReal (wStar x) * trunc m M x ∂μ :=
        iSup_congr fun m ↦ (lintegral_congr fun x ↦ by rw [hinf_eq m x, ENNReal.mul_iSup]).trans
          (lintegral_iSup' (fun M ↦ hwStar_meas.mul (htrunc_meas m M))
            (ae_of_all _ fun x M₁ M₂ hle ↦ hmono_M m hle x))
    _ ≤ liminf (fun k ↦ ∫⁻ x, ENNReal.ofReal (w k x) * f k x ∂μ) atTop :=
        iSup₂_le fun m M ↦ htrunc_step m M

/-! ### Weighted quadratic weak-$L^1$ lower semicontinuity -/

private lemma ofReal_integral_le_lintegral_ofReal {μ : Measure ℝ} {h : ℝ → ℝ}
    (hh : Integrable h μ) :
    ENNReal.ofReal (∫ x, h x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (h x) ∂μ := by
  have hle : ∫ x, h x ∂μ ≤ ∫ x, max (h x) 0 ∂μ :=
    integral_mono hh hh.pos_part (fun x ↦ le_max_left _ _)
  refine (ENNReal.ofReal_le_ofReal hle).trans_eq ?_
  rw [ofReal_integral_eq_lintegral_ofReal hh.pos_part (ae_of_all _ fun x ↦ le_max_right _ _)]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : 0 ≤ h x
  · rw [max_eq_left hx]
  · rw [max_eq_right (le_of_not_ge hx), ENNReal.ofReal_zero,
      ENNReal.ofReal_eq_zero.2 (le_of_not_ge hx)]

private lemma clamp_quadratic_nonneg (M y : ℝ) (hM : 0 ≤ M) :
    0 ≤ 2 * max (-M) (min M y) * y - (max (-M) (min M y)) ^ 2 := by
  by_cases h1 : y ≤ -M
  · rw [min_eq_right (by linarith), max_eq_left h1]
    nlinarith
  · push Not at h1
    by_cases h2 : y ≤ M
    · rw [min_eq_right h2, max_eq_right h1.le]
      nlinarith
    · push Not at h2
      rw [min_eq_left h2.le, max_eq_right (by linarith)]
      nlinarith

private lemma clamp_quadratic_mono {M₁ M₂ y : ℝ} (hM₁ : 0 ≤ M₁) (hle : M₁ ≤ M₂) :
    2 * max (-M₁) (min M₁ y) * y - (max (-M₁) (min M₁ y)) ^ 2 ≤
      2 * max (-M₂) (min M₂ y) * y - (max (-M₂) (min M₂ y)) ^ 2 := by
  have hsq : ∀ t : ℝ, 2 * t * y - t ^ 2 = y ^ 2 - (y - t) ^ 2 := fun t ↦ by ring
  rw [hsq, hsq]
  have habs : |y - max (-M₂) (min M₂ y)| ≤ |y - max (-M₁) (min M₁ y)| := by
    have hM₂ : 0 ≤ M₂ := hM₁.trans hle
    have hformula : ∀ M : ℝ, 0 ≤ M → |y - max (-M) (min M y)| = max (|y| - M) 0 := fun M hM ↦ by
      by_cases hy1 : y ≤ -M
      · rw [min_eq_right (by linarith), max_eq_left hy1, abs_of_nonpos (by linarith),
          abs_of_nonpos (by linarith), max_eq_left (by linarith)]
        ring
      · push Not at hy1
        by_cases hy2 : y ≤ M
        · have habsM : |y| ≤ M := abs_le.2 ⟨by linarith, hy2⟩
          rw [min_eq_right hy2, max_eq_right hy1.le, sub_self, abs_zero,
            max_eq_right (by linarith)]
        · push Not at hy2
          rw [min_eq_left hy2.le, max_eq_right (by linarith), abs_of_pos (by linarith),
            abs_of_pos (by linarith), max_eq_left (by linarith)]
    rw [hformula M₂ hM₂, hformula M₁ hM₁]
    exact max_le_max_right 0 (by linarith)
  have hsq_le : (y - max (-M₂) (min M₂ y)) ^ 2 ≤ (y - max (-M₁) (min M₁ y)) ^ 2 := by
    nlinarith [sq_abs (y - max (-M₂) (min M₂ y)), sq_abs (y - max (-M₁) (min M₁ y)),
      abs_nonneg (y - max (-M₂) (min M₂ y)), abs_nonneg (y - max (-M₁) (min M₁ y))]
  linarith

private lemma ofReal_fenchel_le_liminf_lintegral_mul_sq
    {a_seq v : ℕ → ℝ → ℝ} {aStar A φ : ℝ → ℝ} {a b : ℝ}
    (ha_pos : ∀ k, ∀ᵐ x ∂volume.restrict (Icc a b), 0 < a_seq k x)
    (ha_weak : TendstoWeaklyL1On (fun k x ↦ (a_seq k x)⁻¹) (fun x ↦ (aStar x)⁻¹) a b)
    (hv_weak : TendstoWeaklyL1On v A a b)
    (hφ : AEStronglyMeasurable φ (volume.restrict (Icc a b)))
    (hφ_bdd : ∃ C : ℝ, ∀ᵐ x ∂volume.restrict (Icc a b), |φ x| ≤ C) :
    ENNReal.ofReal (∫ x in Icc a b, (2 * φ x * A x - (φ x) ^ 2 * (aStar x)⁻¹)) ≤
      liminf (fun k ↦ ∫⁻ x in Icc a b, ENNReal.ofReal (a_seq k x * (v k x) ^ 2)) atTop := by
  let μ : Measure ℝ := volume.restrict (Icc a b)
  obtain ⟨C, hC⟩ := hφ_bdd
  have hφ2 : AEStronglyMeasurable (fun x ↦ 2 * φ x) μ := hφ.const_mul 2
  have hφ2_bdd : ∃ C' : ℝ, ∀ᵐ x ∂μ, |2 * φ x| ≤ C' :=
    ⟨2 * max C 0, hC.mono fun x hx ↦ by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2)]
      linarith [le_max_left C 0]⟩
  have hφsq : AEStronglyMeasurable (fun x ↦ (φ x) ^ 2) μ := hφ.pow 2
  have hφsq_bdd : ∃ C' : ℝ, ∀ᵐ x ∂μ, |(φ x) ^ 2| ≤ C' :=
    ⟨(max C 0) ^ 2, hC.mono fun x hx ↦ by
      rw [abs_pow]
      have h1 : |φ x| ≤ max C 0 := hx.trans (le_max_left _ _)
      nlinarith [abs_nonneg (φ x), le_max_right C 0]⟩
  have hcomb (u₁ u₂ : ℝ → ℝ) (hu₁ : Integrable u₁ μ) (hu₂ : Integrable u₂ μ) :
      (∫ x, u₁ x * (2 * φ x) ∂μ) - (∫ x, u₂ x * (φ x) ^ 2 ∂μ) =
        ∫ x, (2 * φ x * u₁ x - (φ x) ^ 2 * u₂ x) ∂μ := by
    obtain ⟨C1, hC1⟩ := hφ2_bdd
    obtain ⟨C2, hC2⟩ := hφsq_bdd
    have hi1 : Integrable (fun x ↦ u₁ x * (2 * φ x)) μ :=
      (hu₁.bdd_mul hφ2 (hC1.mono fun x hx ↦ by simpa [Real.norm_eq_abs] using hx)).congr
        (ae_of_all _ fun x ↦ mul_comm _ _)
    have hi2 : Integrable (fun x ↦ u₂ x * (φ x) ^ 2) μ :=
      (hu₂.bdd_mul hφsq (hC2.mono fun x hx ↦ by simpa [Real.norm_eq_abs] using hx)).congr
        (ae_of_all _ fun x ↦ mul_comm _ _)
    rw [← integral_sub hi1 hi2]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
  have hlim_comb :
      Tendsto (fun k ↦ ∫ x, (2 * φ x * v k x - (φ x) ^ 2 * (a_seq k x)⁻¹) ∂μ) atTop
        (𝓝 (∫ x, (2 * φ x * A x - (φ x) ^ 2 * (aStar x)⁻¹) ∂μ)) := by
    have hsub := (hv_weak.2.2 _ hφ2 hφ2_bdd).sub (ha_weak.2.2 _ hφsq hφsq_bdd)
    refine (hsub.congr' (Eventually.of_forall fun k ↦
      hcomb (v k) (fun x ↦ (a_seq k x)⁻¹) (hv_weak.1 k) (ha_weak.1 k))).trans_eq ?_
    congr 1
    exact hcomb A (fun x ↦ (aStar x)⁻¹) hv_weak.2.1 ha_weak.2.1
  rw [← ((ENNReal.continuous_ofReal.tendsto _).comp hlim_comb).liminf_eq]
  refine liminf_le_liminf (Eventually.of_forall fun k ↦ ?_)
  obtain ⟨C1, hC1⟩ := hφ2_bdd
  obtain ⟨C2, hC2⟩ := hφsq_bdd
  have hi1 : Integrable (fun x ↦ 2 * φ x * v k x) μ :=
    (hv_weak.1 k).bdd_mul hφ2 (hC1.mono fun x hx ↦ by simpa [Real.norm_eq_abs] using hx)
  have hi2 : Integrable (fun x ↦ (φ x) ^ 2 * (a_seq k x)⁻¹) μ :=
    (ha_weak.1 k).bdd_mul hφsq (hC2.mono fun x hx ↦ by simpa [Real.norm_eq_abs] using hx)
  refine (ofReal_integral_le_lintegral_ofReal (hi1.sub hi2)).trans ?_
  refine lintegral_mono_ae ((ha_pos k).mono fun x hax ↦ ENNReal.ofReal_le_ofReal ?_)
  change 2 * φ x * v k x - (φ x) ^ 2 * (a_seq k x)⁻¹ ≤ a_seq k x * (v k x) ^ 2
  have hsq : 0 ≤ (a_seq k x)⁻¹ * (a_seq k x * v k x - φ x) ^ 2 :=
    mul_nonneg (inv_nonneg.2 hax.le) (sq_nonneg _)
  have hid : a_seq k x * (v k x) ^ 2 - (2 * φ x * v k x - (φ x) ^ 2 * (a_seq k x)⁻¹) =
      (a_seq k x)⁻¹ * (a_seq k x * v k x - φ x) ^ 2 := by
    field_simp [hax.ne']; ring
  linarith

/-- **Weighted quadratic weak-$L^1$ lower semicontinuity**: if `a_seq k > 0` a.e.,
`(a_seq k)⁻¹ ⇀ (aStar)⁻¹` weakly in `L¹(Icc a b)` with `aStar > 0` a.e., and `v k ⇀ A` weakly in
`L¹(Icc a b)`, then
`∫⁻ x in Icc a b, ofReal (aStar x * (A x) ^ 2) ≤
liminf (∫⁻ x in Icc a b, ofReal (a_seq k x * (v k x) ^ 2))`. -/
theorem lintegral_mul_sq_le_liminf_lintegral_mul_sq
    {a_seq v : ℕ → ℝ → ℝ} {aStar A : ℝ → ℝ} {a b : ℝ}
    (ha_pos : ∀ k, ∀ᵐ x ∂volume.restrict (Icc a b), 0 < a_seq k x)
    (ha_weak : TendstoWeaklyL1On (fun k x ↦ (a_seq k x)⁻¹) (fun x ↦ (aStar x)⁻¹) a b)
    (haStar_pos : ∀ᵐ x ∂volume.restrict (Icc a b), 0 < aStar x)
    (hv_weak : TendstoWeaklyL1On v A a b) :
    ∫⁻ x in Icc a b, ENNReal.ofReal (aStar x * (A x) ^ 2) ≤
      liminf (fun k ↦ ∫⁻ x in Icc a b, ENNReal.ofReal (a_seq k x * (v k x) ^ 2)) atTop := by
  let μ : Measure ℝ := volume.restrict (Icc a b)
  have haStar_meas : AEStronglyMeasurable aStar μ := by
    have hinv : AEMeasurable (fun x ↦ ((aStar x)⁻¹)⁻¹) μ :=
      ha_weak.2.1.aestronglyMeasurable.aemeasurable.inv
    have heq : (fun x ↦ ((aStar x)⁻¹)⁻¹) = aStar := funext fun x ↦ inv_inv _
    rw [heq] at hinv
    exact hinv.aestronglyMeasurable
  have hA_meas : AEStronglyMeasurable A μ := hv_weak.2.1.aestronglyMeasurable
  let φ : ℕ → ℝ → ℝ := fun M x ↦ max (-(M : ℝ)) (min (M : ℝ) (aStar x * A x))
  let h : ℕ → ℝ → ℝ := fun M x ↦ 2 * φ M x * A x - (φ M x) ^ 2 * (aStar x)⁻¹
  have hφ_meas : ∀ M, AEStronglyMeasurable (φ M) μ := fun M ↦
    aestronglyMeasurable_const.sup (aestronglyMeasurable_const.inf (haStar_meas.mul hA_meas))
  have hφ_bdd : ∀ M, ∃ C : ℝ, ∀ᵐ x ∂μ, |φ M x| ≤ C := fun M ↦
    ⟨(M : ℝ), ae_of_all _ fun x ↦ abs_le.2
      ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) M]) (min_le_left _ _)⟩⟩
  have hh_nn : ∀ M, ∀ᵐ x ∂μ, 0 ≤ h M x := fun M ↦
    haStar_pos.mono fun x hax ↦ by
      have heq : h M x = (aStar x)⁻¹ * (2 * φ M x * (aStar x * A x) - (φ M x) ^ 2) := by
        simp only [h]; field_simp [hax.ne']
      rw [heq]
      exact mul_nonneg (inv_nonneg.2 hax.le)
        (clamp_quadratic_nonneg (M : ℝ) (aStar x * A x) (Nat.cast_nonneg M))
  have hh_int : ∀ M, Integrable (h M) μ := fun M ↦ by
    obtain ⟨C, hC⟩ := hφ_bdd M
    have hi1 : Integrable (fun x ↦ 2 * φ M x * A x) μ :=
      hv_weak.2.1.bdd_mul (c := 2 * max C 0) ((hφ_meas M).const_mul 2)
        (hC.mono fun x hx ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2)]
          linarith [le_max_left C 0])
    have hi2 : Integrable (fun x ↦ (φ M x) ^ 2 * (aStar x)⁻¹) μ :=
      ha_weak.2.1.bdd_mul (c := (max C 0) ^ 2) ((hφ_meas M).pow 2)
        (hC.mono fun x hx ↦ by
          rw [Real.norm_eq_abs, abs_pow]
          have h1 : |φ M x| ≤ max C 0 := hx.trans (le_max_left _ _)
          nlinarith [abs_nonneg (φ M x), le_max_right C 0])
    exact hi1.sub hi2
  have hh_mono : ∀ᵐ x ∂μ, Monotone (fun M ↦ ENNReal.ofReal (h M x)) := by
    filter_upwards [haStar_pos] with x hax M₁ M₂ hle
    refine ENNReal.ofReal_le_ofReal ?_
    have heq (M : ℕ) : h M x = (aStar x)⁻¹ * (2 * φ M x * (aStar x * A x) - (φ M x) ^ 2) := by
      simp only [h]; field_simp [hax.ne']
    rw [heq M₁, heq M₂]
    exact mul_le_mul_of_nonneg_left
      (clamp_quadratic_mono (Nat.cast_nonneg M₁) (Nat.cast_le.2 hle))
      (inv_nonneg.2 hax.le)
  have hh_sup : ∀ᵐ x ∂μ,
      ENNReal.ofReal (aStar x * (A x) ^ 2) = ⨆ M : ℕ, ENNReal.ofReal (h M x) := by
    filter_upwards [haStar_pos] with x hax
    refine le_antisymm ?_ (iSup_le fun M ↦ ENNReal.ofReal_le_ofReal ?_)
    · let M₀ : ℕ := ⌈|aStar x * A x|⌉₊
      refine le_iSup_of_le M₀ (le_of_eq ?_)
      have habs : |aStar x * A x| ≤ (M₀ : ℝ) := Nat.le_ceil _
      have hφ_eq : φ M₀ x = aStar x * A x := by
        simp only [φ]
        rw [min_eq_right (abs_le.1 habs).2, max_eq_right (abs_le.1 habs).1]
      congr 1; simp only [h, hφ_eq]; field_simp [hax.ne']; ring
    · have hsq : 0 ≤ (aStar x)⁻¹ * (aStar x * A x - φ M x) ^ 2 :=
        mul_nonneg (inv_nonneg.2 hax.le) (sq_nonneg _)
      have hid : aStar x * (A x) ^ 2 - h M x = (aStar x)⁻¹ * (aStar x * A x - φ M x) ^ 2 := by
        simp only [h]; field_simp [hax.ne']; ring
      linarith
  calc ∫⁻ x, ENNReal.ofReal (aStar x * (A x) ^ 2) ∂μ
      = ∫⁻ x, ⨆ M : ℕ, ENNReal.ofReal (h M x) ∂μ := lintegral_congr_ae hh_sup
    _ = ⨆ M : ℕ, ∫⁻ x, ENNReal.ofReal (h M x) ∂μ :=
        lintegral_iSup'
          (fun M ↦ (hh_int M).aestronglyMeasurable.aemeasurable.ennreal_ofReal) hh_mono
    _ = ⨆ M : ℕ, ENNReal.ofReal (∫ x, h M x ∂μ) :=
        iSup_congr fun M ↦ (ofReal_integral_eq_lintegral_ofReal (hh_int M) (hh_nn M)).symm
    _ ≤ liminf (fun k ↦ ∫⁻ x, ENNReal.ofReal (a_seq k x * (v k x) ^ 2) ∂μ) atTop :=
        iSup_le fun M ↦ ofReal_fenchel_le_liminf_lintegral_mul_sq ha_pos ha_weak hv_weak
          (hφ_meas M) (hφ_bdd M)

/-! ### Non-vacuity and non-tautology witnesses -/

/-- A constant sequence converges weakly in `L¹(Icc a b)` to the same constant function. -/
theorem tendstoWeaklyL1On_const (c a b : ℝ) :
    TendstoWeaklyL1On (fun _ _ ↦ c) (fun _ ↦ c) a b :=
  ⟨fun _ ↦ integrableOn_const (hs := measure_Icc_lt_top.ne),
    integrableOn_const (hs := measure_Icc_lt_top.ne), fun _ _ _ ↦ tendsto_const_nhds⟩

/-- A constant sequence converges weakly in `L¹_loc(s)` to the same constant function. -/
theorem tendstoWeaklyL1LocOn_const (c : ℝ) (s : Set ℝ) :
    TendstoWeaklyL1LocOn (fun _ _ ↦ c) (fun _ ↦ c) s :=
  fun a b _ _ ↦ tendstoWeaklyL1On_const c a b

/-- The unbounded constant sequence `u k _ = k` fails to converge weakly in `L¹([0, 1])` to any
function `f`. -/
theorem not_tendstoWeaklyL1On_natCast (f : ℝ → ℝ) :
    ¬ TendstoWeaklyL1On (fun k _ ↦ (k : ℝ)) f 0 1 := by
  intro h
  have hlim := h.tendsto_integral_Icc
  have heval : ∀ k : ℕ, ∫ _ in Icc (0 : ℝ) 1, (k : ℝ) = (k : ℝ) := fun k ↦ by
    simp
  simp only [heval] at hlim
  have htop : Tendsto (fun k : ℕ ↦ (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  exact not_tendsto_atTop_of_tendsto_nhds hlim htop

/-- Positive witness for `TendstoWeaklyL1On` on the nontrivial interval `[0, 1]`. -/
theorem exists_tendstoWeaklyL1On_nontrivial :
    ∃ u : ℕ → ℝ → ℝ, ∃ f : ℝ → ℝ, TendstoWeaklyL1On u f 0 1 ∧ ∀ x, f x = 1 :=
  ⟨fun _ _ ↦ 1, fun _ ↦ 1, tendstoWeaklyL1On_const 1 0 1, fun _ ↦ rfl⟩

/-- Negative witness for `TendstoWeaklyL1On` on the nontrivial interval `[0, 1]`. -/
theorem exists_not_tendstoWeaklyL1On_nontrivial :
    ∃ u : ℕ → ℝ → ℝ, ∀ f : ℝ → ℝ, ¬ TendstoWeaklyL1On u f 0 1 :=
  ⟨fun k _ ↦ (k : ℝ), not_tendstoWeaklyL1On_natCast⟩

/-- Positive witness for `TendstoWeaklyL1LocOn` on `[0, ∞)`. -/
theorem exists_tendstoWeaklyL1LocOn_nontrivial :
    ∃ u : ℕ → ℝ → ℝ, ∃ f : ℝ → ℝ, TendstoWeaklyL1LocOn u f (Ici 0) ∧ ∀ x, f x = 1 :=
  ⟨fun _ _ ↦ 1, fun _ ↦ 1, tendstoWeaklyL1LocOn_const 1 (Ici 0), fun _ ↦ rfl⟩

/-- Negative witness for `TendstoWeaklyL1LocOn` on `[0, ∞)`. -/
theorem exists_not_tendstoWeaklyL1LocOn_nontrivial :
    ∃ u : ℕ → ℝ → ℝ, ∀ f : ℝ → ℝ, ¬ TendstoWeaklyL1LocOn u f (Ici 0) :=
  ⟨fun k _ ↦ (k : ℝ), fun f h ↦
    not_tendstoWeaklyL1On_natCast f (h 0 1 zero_le_one (fun _ hx ↦ hx.1))⟩

end MeasureTheory
