module

public import PaperLib.Analysis.Sobolev.OneDimensionalZero.Ladder
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Zero

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.IteratedGradient.Multilinear
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Sobolev.WeakDeriv.AbsolutelyContinuous
import TauCeti.Analysis.Sobolev.Wkp.Density
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Contraction
import TauCeti.Analysis.Sobolev.Wkp.MeyersSerrin
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Converse Constructor and Piecewise-`C¹` Gluing for `W^{n,p}_0(a, b)`

Constructs elements of `W^{n,p}(a, b)` and `W^{n,p}_0(a, b)` (`1 ≤ p < ∞`, `1 ≤ n`) from chains of
weak line derivatives, including a piecewise-`C¹` helper for functions with a single interior
derivative jump on `(a, b)`:

1. `TauCeti.HasWeakLineDerivOn.of_continuousOn_split_Ioo` and
   `TauCeti.HasWeakLineDerivOn.of_continuousOn_Ioo`: piecewise-`C¹` weak derivative criteria on
   `(a, b)`.
2. `TauCeti.Wkp.exists_of_hasWeakLineDerivOn`: assembling `u ∈ W^{n,p}(a, b)` from a chain of
   `L^p` weak derivatives `(F j, F (j + 1))` and `(F (n - 1), g)`.
3. `TauCeti.Wkp0.exists_of_hasWeakLineDerivOn`: converse constructor for `W^{n,p}_0(a, b)` when
   `1 ≤ p < ∞`, `1 ≤ n`, and `F j ∈ C([a, b], ℝ)` vanish at both endpoints `a` and `b` for all
   `j < n`, proved by zero extension to `ℝ`, inward `(1 + ε)` dilation, compactly supported smooth
   cutoff, and `ε → 0⁺` convergence in `W^{n,p}(a, b)`.

## Main declarations

* `TauCeti.HasWeakLineDerivOn.of_continuousOn_split_Ioo`
* `TauCeti.HasWeakLineDerivOn.of_continuousOn_Ioo`
* `TauCeti.Wkp.exists_of_hasWeakLineDerivOn`
* `TauCeti.Wkp0.exists_of_hasWeakLineDerivOn`

## References

* T. A. Garmanova, I. A. Sheipak, *On Sharp Estimates of Derivatives of Even Order*,
  arXiv:2606.22646 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti TopologicalSpace intervalIntegral
open scoped ContDiff Distributions ENNReal Interval Topology

section Constructor

namespace TauCeti.HasWeakLineDerivOn

/-- **Piecewise-`C¹` weak derivative helper on `(a, b)`:** if `f` is continuous on `[a, b]`,
`HasDerivAt f (g x) x` holds on `(a, c)` and `(c, b)` (`a ≤ c ≤ b`), and `g` is integrable on
`(a, b)`, then `g` is the weak derivative of `f` on `(a, b)` in direction `1`. -/
theorem of_continuousOn_split_Ioo {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc a b))
    (hdL : ∀ x ∈ Ioo a c, HasDerivAt f (g x) x)
    (hdR : ∀ x ∈ Ioo c b, HasDerivAt f (g x) x)
    (hg : IntegrableOn g (Ioo a b) volume) :
    HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ f g 1 := by
  have hab : a ≤ b := hac.trans hcb
  have hfc : ContinuousOn f (uIcc a b) := by rwa [uIcc_of_le hab]
  have hd : ∀ t ∈ Ioo (min a b) (max a b) \ ({c} : Set ℝ), HasDerivAt f (g t) t := by
    rintro t ⟨htI, htc⟩
    rw [min_eq_left hab, max_eq_right hab] at htI
    rcases lt_or_gt_of_ne (mem_singleton_iff.not.mp htc) with hlt | hgt
    · exact hdL t ⟨htI.1, hlt⟩
    · exact hdR t ⟨hgt, htI.2⟩
  have hac_fun : AbsolutelyContinuousOnInterval f a b :=
    hfc.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable (countable_singleton c) hd
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab).2 hg)
  refine hac_fun.hasWeakLineDerivOn.congr_ae_deriv ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_restrict_of_ae (volume.ae_ne c)] with t ht hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (hdL t ⟨ht.1, hlt⟩).deriv
  · exact (hdR t ⟨hgt, ht.2⟩).deriv

/-- **Smooth-on-interior weak derivative helper on `(a, b)`.** -/
theorem of_continuousOn_Ioo {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hd : ∀ x ∈ Ioo a b, HasDerivAt f (g x) x)
    (hg : IntegrableOn g (Ioo a b) volume) :
    HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ f g 1 :=
  of_continuousOn_split_Ioo le_rfl hab hf
    (fun _ hx ↦ absurd (hx.1.trans hx.2) (lt_irrefl a)) hd hg

end TauCeti.HasWeakLineDerivOn

namespace TauCeti.Wkp

/-- **Chain constructor for `W^{n,p}(Ω)` on an open set `Ω ⊆ ℝ` (`1 ≤ n`):**
given `F j ∈ L^p(Ω)` (`j < n`), `g ∈ L^p(Ω)`, weak derivatives `(F j, F (j + 1))` for
`j + 1 < n`, and `(F (n - 1), g)`, there exists `u ∈ W^{n,p}(Ω)` with `Wkp.value n u = F 0`
almost everywhere on `Ω`. -/
theorem exists_of_hasWeakLineDerivOn {Ω : Opens ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    ∀ {n : ℕ} (_hn : 1 ≤ n) {F : ℕ → ℝ → ℝ} {g : ℝ → ℝ},
      (∀ j < n, MemLp (F j) p (volume.restrict Ω)) →
      MemLp g p (volume.restrict Ω) →
      (∀ j, j + 1 < n → HasWeakLineDerivOn volume Ω (F j) (F (j + 1)) 1) →
      HasWeakLineDerivOn volume Ω (F (n - 1)) g 1 →
      ∃ u : Wkp volume Ω p n, (Wkp.value n u : ℝ → ℝ) =ᵐ[volume.restrict Ω] F 0
  | 0, hn, _, _, _, _, _, _ => absurd hn (by omega)
  | 1, _, F, g, hFm, hgm, _, hgd =>
    Wkp.exists_value_one_ae_eq_of_forall_hasWeakLineDerivOn
      (hFm 0 zero_lt_one) (fun v ↦ v • g) (fun v ↦ hgm.const_smul v) fun v ↦ by
        simpa only [smul_eq_mul, mul_one] using hgd.smul_direction v
  | n + 2, _, F, g, hFm, hgm, hFd, hgd => by
    obtain ⟨d₁, hd₁⟩ := Wkp.exists_of_hasWeakLineDerivOn (n := n + 1) (Nat.succ_pos n)
      (F := fun j ↦ F (j + 1)) (g := g)
      (fun j hj ↦ hFm (j + 1) (Nat.succ_lt_succ hj))
      hgm
      (fun j hj ↦ hFd (j + 1) (Nat.succ_lt_succ hj))
      (by simpa using hgd)
    refine Wkp.exists_value_ae_eq_of_forall_hasWeakLineDerivOn (n + 1)
      (hFm 0 (Nat.succ_pos _)) (fun v : ℝ ↦ v • d₁) fun v ↦ ?_
    have h1 : HasWeakLineDerivOn volume Ω (F 0) (v • F 1) v := by
      simpa only [smul_eq_mul, mul_one] using (hFd 0 (by omega)).smul_direction v
    refine h1.congr_ae_deriv ?_
    rw [Wkp.value_smul]
    exact (hd₁.const_smul v).symm.trans (Lp.coeFn_smul v (Wkp.value (n + 1) d₁)).symm

private lemma hasWeakLineDerivOn_top_indicator_of_vanish {a b : ℝ} (hab : a < b) {f f' : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hfa : f a = 0) (hfb : f b = 0)
    (hf' : IntegrableOn f' (Ioo a b) volume)
    (hweak : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ f f' 1) :
    HasWeakLineDerivOn volume ⊤ ((Ioo a b).indicator f) ((Ioo a b).indicator f') 1 := by
  refine hasWeakLineDerivOn_iff_testFunction.2 ⟨inferInstance,
    ((hf.integrableOn_Icc.mono_set Ioo_subset_Icc_self).integrable_indicator
      measurableSet_Ioo).locallyIntegrable.locallyIntegrableOn _,
    (hf'.integrable_indicator measurableSet_Ioo).locallyIntegrable.locallyIntegrableOn _,
    fun φ ↦ ?_⟩
  have hderiv : ∀ x, lineDeriv ℝ (φ : ℝ → ℝ) x (1 : ℝ) = deriv (φ : ℝ → ℝ) x := fun x ↦ by
    rw [(φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv, fderiv_apply_one_eq_deriv]
  have hind : ∀ (w k : ℝ → ℝ), ∫ x, w x • (Ioo a b).indicator k x =
      ∫ t in a..b, w t • k t := fun w k ↦ by
    simp_rw [smul_eq_mul]
    rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo,
      ← MeasureTheory.integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Ioo a b <;> simp [hx]
  simp_rw [hderiv]
  rw [hind (deriv (φ : ℝ → ℝ)) f, hind (φ : ℝ → ℝ) f',
    hweak.integral_deriv_smul_eq_sub hf' hf EventuallyEq.rfl hab.le
      (φ.contDiff.of_le (by simp)), hfa, hfb]
  simp

private lemma memLp_top_affineShiftDilate {p : ℝ≥0∞} {f : ℝ → ℝ} (hf : MemLp f p volume)
    (m r : ℝ) (hr : 0 < r) :
    MemLp (fun x ↦ f (m + r * (x - m))) p volume := by
  have hfun : (fun x ↦ f (m + r * (x - m))) =
      (fun y ↦ (fun z ↦ f (z + m)) (r • y)) ∘ (· + (-m)) := by
    ext x; simp only [Function.comp_apply, smul_eq_mul]; ring_nf
  have hf1 : MemLp (fun z ↦ f (z + m)) p volume :=
    hf.comp_measurePreserving (measurePreserving_add_right volume m)
  let e : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.ofContinuousLinearMap
    (r • ContinuousLinearMap.id ℝ ℝ) (r⁻¹ • ContinuousLinearMap.id ℝ ℝ)
    (by ext; simp [inv_mul_cancel₀ hr.ne'])
    (by ext; simp [mul_inv_cancel₀ hr.ne'])
  have hf2 : MemLp (fun y ↦ (fun z ↦ f (z + m)) (r • y)) p volume :=
    hf1.comp_continuousLinearEquiv e
  rw [hfun]
  exact hf2.comp_measurePreserving (measurePreserving_add_right volume (-m))

private lemma integral_affineShiftDilate (f : ℝ → ℝ) (m r : ℝ) (hr : 0 < r) :
    ∫ x, f (m + r * (x - m)) = r⁻¹ * ∫ y, f y := by
  rw [← integral_add_right_eq_self (fun x ↦ f (m + r * (x - m))) m,
    show (fun x ↦ f (m + r * (x + m - m))) = fun x ↦ (fun z ↦ f (z + m)) (r * x) by
      ext x; ring_nf,
    ← integral_add_right_eq_self f m]
  simpa only [abs_inv, abs_of_pos hr, smul_eq_mul] using
    Measure.integral_comp_mul_left (fun z ↦ f (z + m)) r

private lemma hasWeakLineDerivOn_top_affineShiftDilate {p : ℝ≥0∞} [Fact (1 ≤ p)] {h1 h2 : ℝ → ℝ}
    (hh1 : MemLp h1 p volume) (hh2 : MemLp h2 p volume)
    (hweak : HasWeakLineDerivOn volume ⊤ h1 h2 1) (m r : ℝ) (hr : 0 < r) :
    HasWeakLineDerivOn volume ⊤ (fun x ↦ h1 (m + r * (x - m)))
      (fun x ↦ r * h2 (m + r * (x - m))) 1 := by
  refine hasWeakLineDerivOn_iff_testFunction.2 ⟨inferInstance,
    ((memLp_top_affineShiftDilate hh1 m r hr).locallyIntegrable Fact.out).locallyIntegrableOn _,
    (((memLp_top_affineShiftDilate hh2 m r hr).const_mul r).locallyIntegrable
      Fact.out).locallyIntegrableOn _,
    fun φ ↦ ?_⟩
  let e : ℝ ≃ₜ ℝ :=
    ((Homeomorph.subRight m).trans (Homeomorph.mulLeft₀ r⁻¹ (inv_ne_zero hr.ne'))).trans
      (Homeomorph.addLeft m)
  let ψ : 𝓓((⊤ : Opens ℝ), ℝ) :=
    { toFun := fun y ↦ φ (m + r⁻¹ * (y - m))
      contDiff' := φ.contDiff.comp
        (contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const)))
      hasCompactSupport' := HasCompactSupport.of_support_subset_isCompact
        (e.isClosedEmbedding.isCompact_preimage φ.hasCompactSupport.isCompact)
        (fun y hy ↦ subset_tsupport _ (by simpa [e] using hy))
      tsupport_subset' := subset_univ _ }
  have hψ_deriv : ∀ y, lineDeriv ℝ (ψ : ℝ → ℝ) y (1 : ℝ) =
      r⁻¹ * lineDeriv ℝ (φ : ℝ → ℝ) (m + r⁻¹ * (y - m)) (1 : ℝ) := fun y ↦ by
    rw [(ψ.contDiff.differentiable (by simp) y).lineDeriv_eq_fderiv, fderiv_apply_one_eq_deriv,
      (φ.contDiff.differentiable (by simp) _).lineDeriv_eq_fderiv, fderiv_apply_one_eq_deriv]
    have hlin : HasDerivAt (fun z : ℝ ↦ m + r⁻¹ * (z - m)) (r⁻¹ * 1) y := by
      simpa using (((hasDerivAt_id y).sub_const m).const_mul r⁻¹).const_add m
    have hd := (φ.contDiff.differentiable (by simp) _).hasDerivAt.comp y hlin
    exact hd.deriv.trans (by ring)
  have hinv_eq : ∀ x, m + r⁻¹ * (m + r * (x - m) - m) = x := fun x ↦ by
    field_simp [hr.ne']; ring
  have hL : ∫ x, lineDeriv ℝ (φ : ℝ → ℝ) x (1 : ℝ) • h1 (m + r * (x - m)) =
      ∫ y, lineDeriv ℝ (ψ : ℝ → ℝ) y (1 : ℝ) • h1 y := by
    have hL' : (fun x ↦ lineDeriv ℝ (φ : ℝ → ℝ) x (1 : ℝ) • h1 (m + r * (x - m))) =
        fun x ↦ (fun y ↦ lineDeriv ℝ (φ : ℝ → ℝ) (m + r⁻¹ * (y - m)) (1 : ℝ) • h1 y)
          (m + r * (x - m)) := by
      ext x
      change lineDeriv ℝ (φ : ℝ → ℝ) x 1 • h1 (m + r * (x - m)) =
        lineDeriv ℝ (φ : ℝ → ℝ) (m + r⁻¹ * (m + r * (x - m) - m)) 1 • h1 (m + r * (x - m))
      rw [hinv_eq]
    rw [hL', integral_affineShiftDilate
        (fun y ↦ lineDeriv ℝ (φ : ℝ → ℝ) (m + r⁻¹ * (y - m)) (1 : ℝ) • h1 y) m r hr,
      ← MeasureTheory.integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [hψ_deriv y, smul_eq_mul, smul_eq_mul, mul_assoc]
  have hR : ∫ x, (φ : ℝ → ℝ) x • (r * h2 (m + r * (x - m))) =
      ∫ y, (ψ : ℝ → ℝ) y • h2 y := by
    have hR' : (fun x ↦ (φ : ℝ → ℝ) x • (r * h2 (m + r * (x - m)))) =
        fun x ↦ (fun y ↦ r * ((φ : ℝ → ℝ) (m + r⁻¹ * (y - m)) • h2 y)) (m + r * (x - m)) := by
      ext x
      change (φ : ℝ → ℝ) x • (r * h2 (m + r * (x - m))) =
        r * ((φ : ℝ → ℝ) (m + r⁻¹ * (m + r * (x - m) - m)) • h2 (m + r * (x - m)))
      rw [hinv_eq, smul_eq_mul, smul_eq_mul]; ring
    rw [hR', integral_affineShiftDilate
        (fun y ↦ r * ((φ : ℝ → ℝ) (m + r⁻¹ * (y - m)) • h2 y)) m r hr,
      ← MeasureTheory.integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    change r⁻¹ * (r * _) = _
    rw [← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]; rfl
  rw [hL, hR]
  exact hweak.integral_lineDeriv_smul_eq_neg_integral_smul ψ

private lemma topRestrict_eq_volume :
    (volume.restrict ((⊤ : Opens ℝ) : Set ℝ) : Measure ℝ) = volume := by
  rw [Opens.coe_top, Measure.restrict_univ]

private lemma eLpNorm_top_eq (u : ℝ → ℝ) (p : ℝ≥0∞) :
    eLpNorm u p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)) = eLpNorm u p volume := by
  rw [topRestrict_eq_volume]

private lemma tendsto_dilateLp_nhds_one {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {s : ℕ → ℝ} (hs : ∀ k, 0 < s k) (hslim : Tendsto s atTop (𝓝 1))
    (f : Lp ℝ p (volume : Measure ℝ)) :
    Tendsto (fun k ↦ Measure.dilateLp volume ℝ p (s k) (hs k) f) atTop (𝓝 f) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  let castL : Lp ℝ p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)) →L[ℝ]
      Lp ℝ p (volume : Measure ℝ) :=
    Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp) (by rw [one_smul, topRestrict_eq_volume])
  let uncastL : Lp ℝ p (volume : Measure ℝ) →L[ℝ]
      Lp ℝ p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)) :=
    Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp) (by rw [one_smul, topRestrict_eq_volume])
  have hcast_norm : ∀ g, ‖castL g‖ = ‖g‖ := fun g ↦ by
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (Lp.coeFn_LpToLpOfMeasureLeSMul _ _ _),
      eLpNorm_top_eq]
  have hcast_uncast : castL (uncastL f) = f := by
    apply Lp.ext
    have h1 : (castL (uncastL f) : ℝ → ℝ) =ᵐ[volume] (uncastL f : ℝ → ℝ) :=
      Lp.coeFn_LpToLpOfMeasureLeSMul _ _ _
    have h2 : (uncastL f : ℝ → ℝ) =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] (f : ℝ → ℝ) :=
      Lp.coeFn_LpToLpOfMeasureLeSMul _ _ _
    have hle : (volume : Measure ℝ) ≤ volume.restrict ((⊤ : Opens ℝ) : Set ℝ) := by
      rw [topRestrict_eq_volume]
    exact h1.trans (h2.filter_mono (MeasureTheory.ae_mono hle))
  have htest : ∀ φ : 𝓓((⊤ : Opens ℝ), ℝ),
      Tendsto (fun k ↦ Measure.dilateLp volume ℝ p (s k) (hs k)
        (castL (Wkp.ofTestFunctionₗ (mu := (volume : Measure ℝ)) 0 φ))) atTop
        (𝓝 (castL (Wkp.ofTestFunctionₗ (mu := (volume : Measure ℝ)) 0 φ))) := by
    intro φ
    let fφ := castL (Wkp.ofTestFunctionₗ (mu := (volume : Measure ℝ)) 0 φ)
    have hfφ_ae : (fφ : ℝ → ℝ) =ᵐ[volume] (φ : ℝ → ℝ) := by
      have h1 : (fφ : ℝ → ℝ) =ᵐ[volume]
          (Wkp.ofTestFunctionₗ (mu := (volume : Measure ℝ)) 0 φ : ℝ → ℝ) :=
        Lp.coeFn_LpToLpOfMeasureLeSMul (c := 1) (by simp)
          (by rw [one_smul, topRestrict_eq_volume])
          (Wkp.ofTestFunctionₗ (mu := (volume : Measure ℝ)) 0 φ)
      have h2 : (Wkp.ofTestFunctionₗ (mu := (volume : Measure ℝ)) (p := p) 0 φ : ℝ → ℝ)
          =ᵐ[volume] (φ : ℝ → ℝ) := by
        rw [← Wkp.value_zero (Wkp.ofTestFunctionₗ (mu := (volume : Measure ℝ)) (p := p) 0 φ),
          Wkp.value_ofTestFunctionₗ]
        have h3 := testFunctionLp_apply_ae (mu := (volume : Measure ℝ)) p φ (Omega := (⊤ : Opens ℝ))
        have hle : (volume : Measure ℝ) ≤ volume.restrict ((⊤ : Opens ℝ) : Set ℝ) := by
          rw [topRestrict_eq_volume]
        exact h3.filter_mono (MeasureTheory.ae_mono hle)
      exact h1.trans h2
    obtain ⟨R, hR⟩ := (isBounded_iff_forall_norm_le.mp φ.hasCompactSupport.isBounded)
    let R₀ : ℝ := max R 1
    let K : Set ℝ := Icc (-(2 * R₀)) (2 * R₀)
    have hK : IsCompact K := isCompact_Icc
    obtain ⟨M, hM⟩ := φ.hasCompactSupport.isCompact.exists_bound_of_continuousOn
      φ.continuous.continuousOn
    let M₀ : ℝ := max M 0
    have hφ_bdd : ∀ x, |φ x| ≤ M₀ := fun x ↦ by
      by_cases hx : x ∈ tsupport (φ : ℝ → ℝ)
      · exact (hM x hx).trans (le_max_left _ _)
      · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]; exact le_max_right _ _
    have hc_lim : Tendsto (fun k ↦ (s k) ^ (-((1 : ℝ) / p.toReal))) atTop (𝓝 1) := by
      simpa [Function.comp_def] using
        ((continuousAt_id.rpow_const (Or.inl one_ne_zero)).tendsto.comp hslim :
          Tendsto (fun k ↦ (s k) ^ (-(1 / p.toReal))) atTop (𝓝 ((1 : ℝ) ^ (-(1 / p.toReal)))))
    have hinv_lim : Tendsto (fun k ↦ (s k)⁻¹) atTop (𝓝 1) := by
      simpa using hslim.inv₀ one_ne_zero
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm', ENNReal.tendsto_nhds_zero]
    intro ε hε
    let Ck : ℝ≥0∞ := volume K ^ (1 / p.toReal)
    have hCk_top : Ck ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hK.measure_lt_top.ne
    obtain ⟨η, hη_pos, hη_le⟩ : ∃ η : ℝ, 0 < η ∧ ENNReal.ofReal η * Ck ≤ ε := by
      rcases eq_or_ne Ck 0 with hCk0 | hCk_pos
      · exact ⟨1, zero_lt_one, by rw [hCk0, mul_zero]; exact bot_le⟩
      · obtain ⟨η, _, hηlt⟩ := ENNReal.lt_iff_exists_real_btwn.mp (ENNReal.div_pos hε.ne' hCk_top)
        exact ⟨η, ENNReal.ofReal_pos.mp hηlt.1,
          (ENNReal.le_div_iff_mul_le (Or.inl hCk_pos) (Or.inl hCk_top)).mp hηlt.2.le⟩
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp
      (φ.hasCompactSupport.uniformContinuous_of_continuous φ.continuous) (η / 2) (half_pos hη_pos)
    have hC_bd : ∀ᶠ k in atTop, |(s k) ^ (-((1 : ℝ) / p.toReal)) - 1| * (M₀ + 1) ≤ η / 2 :=
      ((hc_lim.sub_const 1).abs.mul_const (M₀ + 1)).eventually
        (Iic_mem_nhds (by simpa using half_pos hη_pos))
    have hS_bd : ∀ᶠ k in atTop, |(s k)⁻¹ - 1| * (2 * R₀) < δ :=
      ((hinv_lim.sub_const 1).abs.mul_const (2 * R₀)).eventually
        (Iio_mem_nhds (by simpa using hδ_pos))
    filter_upwards [hinv_lim (Icc_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)
      (by norm_num : (1 : ℝ) < 2)), hC_bd, hS_bd] with k hk_int hkC hkS
    have hae_diff : (⇑(Measure.dilateLp volume ℝ p (s k) (hs k) fφ) - ⇑fφ) =ᵐ[volume]
        fun x ↦ (s k) ^ (-((1 : ℝ) / p.toReal)) * φ ((s k)⁻¹ * x) - φ x := by
      filter_upwards
        [Measure.coeFn_dilateLp (𝕜 := ℝ) (μ := (volume : Measure ℝ)) (p := p) (hs k) fφ,
        (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ)
          (inv_ne_zero (hs k).ne')).ae_eq_comp hfφ_ae, hfφ_ae] with x hx2 hx3 hx4
      simp only [Pi.sub_apply, Function.comp_apply, smul_eq_mul, Module.finrank_self,
        Nat.cast_one] at hx2 hx3 ⊢
      rw [hx2, hx3, hx4]
    have hpt : ∀ x, ‖(s k) ^ (-((1 : ℝ) / p.toReal)) * φ ((s k)⁻¹ * x) - φ x‖ ≤
        K.indicator (fun _ ↦ η) x := fun x ↦ by
      by_cases hxK : x ∈ K
      · rw [indicator_of_mem hxK, Real.norm_eq_abs]
        have h1 : |(s k) ^ (-((1 : ℝ) / p.toReal)) - 1| * |φ ((s k)⁻¹ * x)| ≤ η / 2 :=
          (mul_le_mul_of_nonneg_left ((hφ_bdd _).trans (by linarith)) (abs_nonneg _)).trans hkC
        have h2 : |φ ((s k)⁻¹ * x) - φ x| ≤ η / 2 := by
          refine (hδ ?_).le
          rw [Real.dist_eq, show (s k)⁻¹ * x - x = ((s k)⁻¹ - 1) * x by ring, abs_mul]
          exact (mul_le_mul_of_nonneg_left (abs_le.mpr hxK) (abs_nonneg _)).trans_lt hkS
        have htri : (s k) ^ (-((1 : ℝ) / p.toReal)) * φ ((s k)⁻¹ * x) - φ x =
            ((s k) ^ (-((1 : ℝ) / p.toReal)) - 1) * φ ((s k)⁻¹ * x) +
              (φ ((s k)⁻¹ * x) - φ x) := by ring
        rw [htri]; exact (abs_add_le _ _).trans (by rw [abs_mul]; linarith)
      · rw [indicator_of_notMem hxK]
        have hxgt : 2 * R₀ < |x| := by
          by_contra hle; exact hxK (abs_le.mp (not_lt.mp hle))
        have hR_pos : 0 < R₀ := by positivity
        have hx0 : x ∉ tsupport (φ : ℝ → ℝ) := fun hm ↦ by
          have := (hR x hm).trans (le_max_left R 1); rw [Real.norm_eq_abs] at this; linarith
        have hsx0 : (s k)⁻¹ * x ∉ tsupport (φ : ℝ → ℝ) := fun hm ↦ by
          have h1 : |(s k)⁻¹ * x| ≤ R₀ := (hR _ hm).trans (le_max_left R 1)
          rw [abs_mul, abs_of_pos (lt_of_lt_of_le (by norm_num) hk_int.1)] at h1
          have h2 : (1 / 2 : ℝ) * |x| ≤ (s k)⁻¹ * |x| :=
            mul_le_mul_of_nonneg_right hk_int.1 (abs_nonneg x)
          linarith
        rw [image_eq_zero_of_notMem_tsupport hx0, image_eq_zero_of_notMem_tsupport hsx0,
          mul_zero, sub_zero, norm_zero]
    change eLpNorm (⇑(Measure.dilateLp volume ℝ p (s k) (hs k) fφ) - ⇑fφ) p volume ≤ ε
    rw [eLpNorm_congr_ae hae_diff]
    calc eLpNorm (fun x ↦ (s k) ^ (-((1 : ℝ) / p.toReal)) * φ ((s k)⁻¹ * x) - φ x) p volume
        ≤ eLpNorm (K.indicator fun _ : ℝ ↦ η) p volume :=
          eLpNorm_mono_ae_real
            (((continuous_const.mul (φ.continuous.comp (continuous_const.mul continuous_id))).sub
              φ.continuous).aestronglyMeasurable) (.of_forall hpt)
      _ = ENNReal.ofReal η * Ck := by
          rw [eLpNorm_indicator_const hK.measurableSet.nullMeasurableSet hp0 hp,
            Real.eNorm_eq_ofReal hη_pos.le, mul_comm]
      _ ≤ ε := hη_le
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨_, ⟨φ, rfl⟩, hφ⟩ := Metric.mem_closure_iff.mp
    (Wkp.denseRange_ofTestFunctionₗ_top (mu := (volume : Measure ℝ)) hp 0 (uncastL f))
    (ε / 3) (by positivity)
  let g₀ := castL (Wkp.ofTestFunctionₗ (mu := (volume : Measure ℝ)) 0 φ)
  have hgf : ‖g₀ - f‖ < ε / 3 := by
    rw [← hcast_uncast, ← map_sub, hcast_norm]
    rw [dist_eq_norm, norm_sub_rev] at hφ
    exact hφ
  filter_upwards [Metric.tendsto_nhds.mp (htest φ) (ε / 3) (by positivity)] with k hk
  rw [dist_eq_norm] at hk ⊢
  change ‖Measure.dilateLp volume ℝ p (s k) (hs k) g₀ - g₀‖ < ε / 3 at hk
  have hdecomp : Measure.dilateLp volume ℝ p (s k) (hs k) f - f =
      Measure.dilateLp volume ℝ p (s k) (hs k) (f - g₀) +
        (Measure.dilateLp volume ℝ p (s k) (hs k) g₀ - g₀) + (g₀ - f) := by
    rw [map_sub]; abel
  rw [hdecomp]
  have h1 : ‖Measure.dilateLp volume ℝ p (s k) (hs k) (f - g₀)‖ = ‖g₀ - f‖ := by
    rw [LinearIsometryEquiv.norm_map, norm_sub_rev]
  have htri : ‖Measure.dilateLp volume ℝ p (s k) (hs k) (f - g₀) +
        (Measure.dilateLp volume ℝ p (s k) (hs k) g₀ - g₀) + (g₀ - f)‖ ≤
      ‖Measure.dilateLp volume ℝ p (s k) (hs k) (f - g₀)‖ +
        ‖Measure.dilateLp volume ℝ p (s k) (hs k) g₀ - g₀‖ + ‖g₀ - f‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  linarith

private lemma tendsto_affineShiftDilate_Lp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (a b : ℝ) {f : ℝ → ℝ} (hf : MemLp f p volume) (m : ℝ) {r : ℕ → ℝ} (hr : ∀ k, 0 < r k)
    (hrlim : Tendsto r atTop (𝓝 1)) (j : ℕ)
    {fk : ℕ → Lp ℝ p (volume.restrict (Ioo a b))} {f0 : Lp ℝ p (volume.restrict (Ioo a b))}
    (hfk : ∀ k, (fk k : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      fun x ↦ (r k) ^ j * f (m + r k * (x - m)))
    (hf0 : (f0 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] f) :
    Tendsto fk atTop (𝓝 f0) := by
  let restL : Lp ℝ p (volume : Measure ℝ) →L[ℝ] Lp ℝ p (volume.restrict (Ioo a b)) :=
    Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp)
      (by simpa only [one_smul] using Measure.restrict_le_self)
  let fLp : Lp ℝ p (volume : Measure ℝ) := hf.toLp f
  let s : ℕ → ℝ := fun k ↦ (r k)⁻¹
  have hs : ∀ k, 0 < s k := fun k ↦ inv_pos.mpr (hr k)
  have hdil : Tendsto (fun k ↦ Measure.dilateLp volume ℝ p (s k) (hs k)
      (volume.translateLp p m fLp)) atTop (𝓝 (volume.translateLp p m fLp)) :=
    tendsto_dilateLp_nhds_one hp hs (by simpa using hrlim.inv₀ one_ne_zero)
      (volume.translateLp p m fLp)
  have htr' : Tendsto (fun k ↦ volume.translateLp p (-m)
      (Measure.dilateLp volume ℝ p (s k) (hs k) (volume.translateLp p m fLp))) atTop (𝓝 fLp) := by
    have hcont := ((volume.translateLp (F := ℝ) p (-m)).continuous.tendsto _).comp hdil
    have hinv : (volume.translateLp (F := ℝ) p (-m)) (volume.translateLp p m fLp) = fLp := by
      rw [← volume.translateLp_symm m, LinearIsometryEquiv.symm_apply_apply]
    rwa [hinv] at hcont
  have hpows' : Tendsto (fun k ↦ (r k) ^ (-((1 : ℝ) / p.toReal))) atTop (𝓝 1) := by
    simpa [Function.comp_def] using
      ((continuousAt_id.rpow_const (Or.inl one_ne_zero)).tendsto.comp hrlim :
        Tendsto (fun k ↦ (r k) ^ (-(1 / p.toReal))) atTop (𝓝 ((1 : ℝ) ^ (-(1 / p.toReal)))))
  have hfull := (((by simpa using hrlim.pow j : Tendsto (fun k ↦ (r k) ^ j) atTop (𝓝 1)).mul
    hpows').smul htr')
  rw [one_mul, one_smul] at hfull
  have hrest := (restL.continuous.tendsto fLp).comp hfull
  have hrest_f0 : restL fLp = f0 := Lp.ext <|
    ((Lp.coeFn_LpToLpOfMeasureLeSMul _ _ _).trans (ae_restrict_of_ae hf.coeFn_toLp)).trans
      hf0.symm
  rw [hrest_f0] at hrest
  refine hrest.congr fun k ↦ Lp.ext ?_
  have hk_ae : (⇑(((r k) ^ j * (r k) ^ (-((1 : ℝ) / p.toReal))) •
      volume.translateLp p (-m)
        (Measure.dilateLp volume ℝ p (s k) (hs k) (volume.translateLp p m fLp))) : ℝ → ℝ)
      =ᵐ[volume] fun x ↦ (r k) ^ j * f (m + r k * (x - m)) := by
    have htr1 := Measure.coeFn_translateLp (mu := (volume : Measure ℝ)) (p := p) m fLp
    have hdil1 := Measure.coeFn_dilateLp (𝕜 := ℝ) (μ := (volume : Measure ℝ)) (p := p) (hs k)
      (volume.translateLp p m fLp)
    have htr2 := Measure.coeFn_translateLp (mu := (volume : Measure ℝ)) (p := p) (-m)
      (Measure.dilateLp volume ℝ p (s k) (hs k) (volume.translateLp p m fLp))
    have hqmp_tr : QuasiMeasurePreserving (· + (-m)) volume volume :=
      (measurePreserving_add_right volume (-m)).quasiMeasurePreserving
    have hqmp_sm : QuasiMeasurePreserving ((s k)⁻¹ • ·) volume volume :=
      Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (inv_ne_zero (hs k).ne')
    have hqmp_trm : QuasiMeasurePreserving (· + m) volume volume :=
      (measurePreserving_add_right volume m).quasiMeasurePreserving
    have h1 := hqmp_tr.ae_eq_comp hdil1
    have h2 := hqmp_tr.ae_eq_comp (hqmp_sm.ae_eq_comp htr1)
    have h3 := hqmp_tr.ae_eq_comp (hqmp_sm.ae_eq_comp (hqmp_trm.ae_eq_comp hf.coeFn_toLp))
    filter_upwards [Lp.coeFn_smul ((r k) ^ j * (r k) ^ (-((1 : ℝ) / p.toReal)))
        (volume.translateLp p (-m)
          (Measure.dilateLp volume ℝ p (s k) (hs k) (volume.translateLp p m fLp))),
      htr2, h1, h2, h3] with x hsm h2x h1x h2x' h3x
    simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, Module.finrank_self,
      Nat.cast_one] at hsm h2x h1x h2x' h3x ⊢
    rw [hsm, h2x, h1x, h2x', h3x]
    have hs_pow : (s k) ^ (-((1 : ℝ) / p.toReal)) = (r k) ^ ((1 : ℝ) / p.toReal) := by
      rw [show s k = (r k)⁻¹ from rfl, Real.inv_rpow (hr k).le, Real.rpow_neg (hr k).le, inv_inv]
    have hpow_mul : (r k) ^ (-((1 : ℝ) / p.toReal)) * (s k) ^ (-((1 : ℝ) / p.toReal)) = 1 := by
      rw [hs_pow, ← Real.rpow_add (hr k), neg_add_cancel, Real.rpow_zero]
    rw [show (s k)⁻¹ * (x + -m) + m = m + r k * (x - m) by rw [inv_inv]; ring]
    calc (r k) ^ j * (r k) ^ (-((1 : ℝ) / p.toReal)) *
          ((s k) ^ (-((1 : ℝ) / p.toReal)) * f (m + r k * (x - m)))
        = (r k) ^ j * ((r k) ^ (-((1 : ℝ) / p.toReal)) * (s k) ^ (-((1 : ℝ) / p.toReal))) *
            f (m + r k * (x - m)) := by ring
      _ = (r k) ^ j * f (m + r k * (x - m)) := by rw [hpow_mul, mul_one]
  exact ((Lp.coeFn_LpToLpOfMeasureLeSMul _ _ _).trans (ae_restrict_of_ae hk_ae)).trans
    (hfk k).symm

private lemma tendsto_wkp_of_tendsto_iteratedLineDerivZeroL {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    ∀ {n : ℕ} {u_seq : ℕ → Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p n}
      {u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p n},
      (∀ (j : ℕ) (hj : j ≤ n),
        Tendsto (fun k ↦ Wkp.iteratedLineDerivZeroL j (fun _ ↦ (1 : ℝ)) (Wkp.toOrderL hj (u_seq k)))
          atTop
          (𝓝 (Wkp.iteratedLineDerivZeroL j (fun _ ↦ (1 : ℝ)) (Wkp.toOrderL hj u)))) →
      Tendsto u_seq atTop (𝓝 u)
  | 0, u_seq, u, h => by
    have h_eq : ∀ w : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 0,
        Wkp.iteratedLineDerivZeroL 0 (fun _ ↦ (1 : ℝ))
          (Wkp.toOrderL (Nat.le_refl 0) w) = w := fun w ↦ by
      rw [Wkp.iteratedLineDerivZeroL_zero, ContinuousLinearMap.id_apply, Wkp.toOrderL_self,
        ContinuousLinearMap.id_apply]
    have h0 := h 0 le_rfl
    rw [h_eq u] at h0
    exact h0.congr fun k ↦ h_eq (u_seq k)
  | n + 1, u_seq, u, h => by
    rw [Wkp.tendsto_iff_lowerOrder_iteratedGradient]
    refine ⟨tendsto_wkp_of_tendsto_iteratedLineDerivZeroL fun j hj ↦ ?_, ?_⟩
    · simpa only [Wkp.toOrderL_lowerOrder] using h j (hj.trans (Nat.le_succ n))
    · let e : IteratedGradient ℝ n ≃ₗᵢ[ℝ] ℝ :=
        (IteratedGradient.toContinuousMultilinearMapₗᵢ ℝ n).trans
          (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin (n + 1)) ℝ).symm
      have he : IteratedGradient.evalTupleL n ((fun _ : Fin (n + 1) ↦ (1 : ℝ)) ∘ Fin.rev) =
          (e : IteratedGradient ℝ n →L[ℝ] ℝ) := by
        ext G
        change IteratedGradient.evalTupleL n (fun _ ↦ (1 : ℝ)) G =
          (IteratedGradient.toContinuousMultilinearMapₗᵢ ℝ n G) (fun _ ↦ (1 : ℝ))
        rw [IteratedGradient.toContinuousMultilinearMapₗᵢ_apply]
        rfl
      have h_eq : ∀ w : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p (n + 1),
          Wkp.iteratedLineDerivZeroL (n + 1) (fun _ ↦ (1 : ℝ))
              (Wkp.toOrderL (Nat.le_refl (n + 1)) w) =
            (e : IteratedGradient ℝ n →L[ℝ] ℝ).compLp (Wkp.iteratedGradient n w) := fun w ↦ by
        rw [Wkp.toOrderL_self, ContinuousLinearMap.id_apply,
          Wkp.iteratedLineDerivZeroL_succ_eq_evalTupleL_compLp, he]
      have hn := h (n + 1) le_rfl
      rw [h_eq u] at hn
      have hn' := hn.congr fun k ↦ h_eq (u_seq k)
      let eInv := (e.symm : ℝ →L[ℝ] IteratedGradient ℝ n).compLpL p (volume.restrict (Ioo a b))
      have heq : ∀ w : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p (n + 1),
          eInv ((e : IteratedGradient ℝ n →L[ℝ] ℝ).compLp (Wkp.iteratedGradient n w)) =
            Wkp.iteratedGradient n w := fun w ↦ by
        apply Lp.ext
        filter_upwards [(e.symm : ℝ →L[ℝ] IteratedGradient ℝ n).coeFn_compLpL
            (p := p) (μ := volume.restrict (Ioo a b)) _,
          (e : IteratedGradient ℝ n →L[ℝ] ℝ).coeFn_compLp
            (Wkp.iteratedGradient n w)] with x h1 h2
        refine h1.trans ?_
        change e.symm (((e : IteratedGradient ℝ n →L[ℝ] ℝ).compLp
          (Wkp.iteratedGradient n w)) x) = Wkp.iteratedGradient n w x
        rw [h2]
        exact e.symm_apply_apply (Wkp.iteratedGradient n w x)
      simpa only [Function.comp_def, heq] using (eInv.continuous.tendsto _).comp hn'

private lemma iteratedLineDerivZeroL_ae_eq_of_chain {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {n : ℕ}
    (hn : 1 ≤ n) (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p n) {F : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (h0 : (Wkp.value n u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] F 0)
    (hFd : ∀ j, j + 1 < n → HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (F j) (F (j + 1)) 1)
    (hgd : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (F (n - 1)) g 1) :
    (∀ (j : ℕ) (hj : j < n),
      (Wkp.iteratedLineDerivZeroL j (fun _ ↦ (1 : ℝ)) (Wkp.toOrderL hj.le u) : ℝ → ℝ)
        =ᵐ[volume.restrict (Ioo a b)] F j) ∧
    ((Wkp.iteratedLineDerivZeroL n (fun _ ↦ (1 : ℝ)) u : ℝ → ℝ)
        =ᵐ[volume.restrict (Ioo a b)] g) := by
  have hcons : ∀ k : ℕ,
      Fin.cons (1 : ℝ) (fun _ : Fin k ↦ (1 : ℝ)) = fun _ : Fin (k + 1) ↦ (1 : ℝ) := fun k ↦ by
    ext i; cases i using Fin.cases <;> rfl
  have hchain : ∀ (j : ℕ) (hj : j < n),
      (Wkp.iteratedLineDerivZeroL j (fun _ ↦ (1 : ℝ)) (Wkp.toOrderL hj.le u) : ℝ → ℝ)
        =ᵐ[volume.restrict (Ioo a b)] F j := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [Wkp.iteratedLineDerivZeroL_zero, ContinuousLinearMap.id_apply,
        Wkp.toOrderL_zero_left_apply]
      exact h0
    | succ j ih =>
      intro hj
      have hj0 : j < n := Nat.lt_of_succ_lt hj
      have hw := Wkp.hasWeakLineDerivOn_iteratedLineDerivZeroL hj0 (1 : ℝ) (fun _ ↦ (1 : ℝ)) u
      rw [hcons j] at hw
      exact (hw.congr_ae (ih hj0)).ae_eq (hFd j hj)
  refine ⟨hchain, ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  have hw := Wkp.hasWeakLineDerivOn_iteratedLineDerivZeroL (Nat.lt_succ_self m)
    (1 : ℝ) (fun _ ↦ (1 : ℝ)) u
  rw [hcons m, Wkp.toOrderL_self, ContinuousLinearMap.id_apply] at hw
  exact (hw.congr_ae (hchain m (Nat.lt_succ_self m))).ae_eq (by simpa using hgd)

private lemma mem_wkp0Submodule_of_inwardSupport {a b : ℝ} (hab : a < b) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ ⊤) {n : ℕ} {f : ℝ → ℝ} {r : ℝ} (hr1 : 1 < r)
    (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p n)
    (hu : (Wkp.value n u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      fun x ↦ (Ioo a b).indicator f ((a + b) / 2 + r * (x - (a + b) / 2))) :
    u ∈ wkp0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ p n := by
  let m : ℝ := (a + b) / 2
  let L : ℝ := (b - a) / 2
  have hL : 0 < L := by dsimp only [L]; linarith
  have hr : 0 < r := zero_lt_one.trans hr1
  let K : Set ℝ := Icc (m - L / r) (m + L / r)
  have hK_sub : K ⊆ Ioo a b := fun x hx ↦ by
    have hdiv : L / r < L := div_lt_self hL hr1
    have ha_eq : m - L = a := by dsimp only [m, L]; ring
    have hb_eq : m + L = b := by dsimp only [m, L]; ring
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨ζ, hζ, -, hζone, hζcpt, hζts⟩ := isCompact_Icc.exists_contDiff_cutoff isOpen_Ioo hK_sub
  obtain ⟨v, hv, hvu⟩ := Wkp.exists_mem_wkp0Submodule_value_ae_eq_mul hp hζ hζcpt hζts n u
  have heq : v = u := by
    apply Wkp.ext n; apply Lp.ext
    filter_upwards [hvu, hu] with x h1 h2
    by_cases hxK : x ∈ K
    · rw [h1, interior_subset (hζone hxK), one_mul]
    · have hnot : m + r * (x - m) ∉ Ioo a b := fun hmem ↦ by
        have ha_eq : m - L = a := by dsimp only [m, L]; ring
        have hb_eq : m + L = b := by dsimp only [m, L]; ring
        have h_lo : m - L / r ≤ x := by
          have hlt : -L / r < x - m := (div_lt_iff₀ hr).2 (by linarith [hmem.1])
          linarith [show -(L / r) = -L / r from by ring]
        have h_hi : x ≤ m + L / r := by
          have hlt : x - m < L / r := (lt_div_iff₀ hr).2 (by linarith [hmem.2])
          linarith
        exact hxK ⟨h_lo, h_hi⟩
      rw [h1, h2, indicator_of_notMem hnot, mul_zero]
  rwa [← heq]

private lemma exists_inward_wkp0_approx {a b : ℝ} (hab : a < b) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) {n : ℕ} (hn : 1 ≤ n) {F : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hF₀m : ∀ j < n, MemLp ((Ioo a b).indicator (F j)) p volume)
    (hg₀m : MemLp ((Ioo a b).indicator g) p volume)
    (hF₀d : ∀ j, j + 1 < n →
      HasWeakLineDerivOn volume ⊤ ((Ioo a b).indicator (F j)) ((Ioo a b).indicator (F (j + 1))) 1)
    (hg₀d : HasWeakLineDerivOn volume ⊤ ((Ioo a b).indicator (F (n - 1)))
      ((Ioo a b).indicator g) 1)
    {r : ℝ} (hr1 : 1 < r) :
    ∃ uk : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p n,
      uk ∈ wkp0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ p n ∧
      (∀ (j : ℕ) (hj : j < n),
        (Wkp.iteratedLineDerivZeroL j (fun _ ↦ (1 : ℝ)) (Wkp.toOrderL hj.le uk) : ℝ → ℝ)
          =ᵐ[volume.restrict (Ioo a b)]
            fun x ↦ r ^ j * (Ioo a b).indicator (F j) ((a + b) / 2 + r * (x - (a + b) / 2))) ∧
      ((Wkp.iteratedLineDerivZeroL n (fun _ ↦ (1 : ℝ)) uk : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
        fun x ↦ r ^ n * (Ioo a b).indicator g ((a + b) / 2 + r * (x - (a + b) / 2))) := by
  let m : ℝ := (a + b) / 2
  have hr : 0 < r := zero_lt_one.trans hr1
  let Fk : ℕ → ℝ → ℝ := fun j x ↦ r ^ j * (Ioo a b).indicator (F j) (m + r * (x - m))
  let gk : ℝ → ℝ := fun x ↦ r ^ n * (Ioo a b).indicator g (m + r * (x - m))
  have hFkm : ∀ j < n, MemLp (Fk j) p (volume.restrict (Ioo a b)) := fun j hj ↦
    ((memLp_top_affineShiftDilate (hF₀m j hj) m r hr).const_mul _).restrict _
  have hgkm : MemLp gk p (volume.restrict (Ioo a b)) :=
    ((memLp_top_affineShiftDilate hg₀m m r hr).const_mul _).restrict _
  have hFkd : ∀ j, j + 1 < n →
      HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (Fk j) (Fk (j + 1)) 1 := fun j hj ↦ by
    have h1 := ((hasWeakLineDerivOn_top_affineShiftDilate (hF₀m j (by omega))
      (hF₀m (j + 1) hj) (hF₀d j hj) m r hr).const_smul (r ^ j)).mono
      (le_top : (⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) ≤ ⊤)
    refine h1.congr_ae_deriv (Eventually.of_forall fun x ↦ ?_)
    simp only [Pi.smul_apply, smul_eq_mul, Fk, pow_succ]; ring
  have hgkd : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (Fk (n - 1)) gk 1 := by
    have h1 := ((hasWeakLineDerivOn_top_affineShiftDilate (hF₀m (n - 1) (by omega))
      hg₀m hg₀d m r hr).const_smul (r ^ (n - 1))).mono
      (le_top : (⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) ≤ ⊤)
    refine h1.congr_ae_deriv (Eventually.of_forall fun x ↦ ?_)
    simp only [Pi.smul_apply, smul_eq_mul, gk]
    rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hn]
  obtain ⟨uk, huk0⟩ := Wkp.exists_of_hasWeakLineDerivOn hn hFkm hgkm hFkd hgkd
  obtain ⟨huk_c, huk_top⟩ := iteratedLineDerivZeroL_ae_eq_of_chain hn uk huk0 hFkd hgkd
  refine ⟨uk, mem_wkp0Submodule_of_inwardSupport (f := F 0) hab hp hr1 uk ?_, huk_c, huk_top⟩
  exact huk0.trans (Eventually.of_forall fun x ↦ by simp [Fk, m])

end TauCeti.Wkp

namespace TauCeti.Wkp0

/-- **Converse constructor for `W^{n,p}_0(a, b)` (`1 ≤ p < ∞`, `1 ≤ n`):**
given `F j ∈ C([a, b], ℝ)` vanishing at `a` and `b` for `j < n`, weak derivatives
`(F j, F (j + 1))` for `j + 1 < n`, and `(F (n - 1), g)` with `g ∈ L^p(a, b)`, there exists
`u ∈ W^{n,p}_0(a, b)` whose continuous `j`-th derivative representative equals `F j` on `[a, b]`
for all `j < n` and whose top `n`-th weak derivative agrees a.e. with `g`. -/
theorem exists_of_hasWeakLineDerivOn {a b : ℝ} (hab : a < b) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) {n : ℕ} (hn : 1 ≤ n) {F : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hFc : ∀ j < n, ContinuousOn (F j) (Icc a b))
    (hFa : ∀ j < n, F j a = 0) (hFb : ∀ j < n, F j b = 0)
    (hFd : ∀ j, j + 1 < n → HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (F j) (F (j + 1)) 1)
    (hgd : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (F (n - 1)) g 1)
    (hgm : MemLp g p (volume.restrict (Ioo a b))) :
    ∃ u : Wkp0 volume ⟨Ioo a b, isOpen_Ioo⟩ p n,
      (∀ (j : ℕ) (hj : j < n) (t : Icc a b),
        Wkp.intervalDerivRepL hab j hj (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p n) t = F j t) ∧
      (Wkp0.iteratedLineDerivZeroL n (fun _ ↦ (1 : ℝ)) u : ℝ → ℝ)
        =ᵐ[volume.restrict (Ioo a b)] g := by
  have hFm : ∀ j < n, MemLp (F j) p (volume.restrict (Ioo a b)) := fun j hj ↦
    (hFc j hj).memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self p
  obtain ⟨u, hu0⟩ := Wkp.exists_of_hasWeakLineDerivOn hn hFm hgm hFd hgd
  obtain ⟨hchain, htop⟩ := Wkp.iteratedLineDerivZeroL_ae_eq_of_chain hn u hu0 hFd hgd
  have hF₀m : ∀ j < n, MemLp ((Ioo a b).indicator (F j)) p volume := fun j hj ↦
    (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).2 (hFm j hj)
  have hg₀m : MemLp ((Ioo a b).indicator g) p volume :=
    (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).2 hgm
  have hF₀d : ∀ j, j + 1 < n →
      HasWeakLineDerivOn volume ⊤ ((Ioo a b).indicator (F j)) ((Ioo a b).indicator (F (j + 1))) 1 :=
    fun j hj ↦ Wkp.hasWeakLineDerivOn_top_indicator_of_vanish hab (hFc j (by omega))
      (hFa j (by omega)) (hFb j (by omega))
      ((hFm (j + 1) hj).integrable Fact.out) (hFd j hj)
  have hg₀d : HasWeakLineDerivOn volume ⊤ ((Ioo a b).indicator (F (n - 1)))
      ((Ioo a b).indicator g) 1 :=
    Wkp.hasWeakLineDerivOn_top_indicator_of_vanish hab (hFc (n - 1) (by omega))
      (hFa (n - 1) (by omega)) (hFb (n - 1) (by omega)) (hgm.integrable Fact.out) hgd
  let r : ℕ → ℝ := fun k ↦ 1 + 1 / ((k : ℝ) + 1)
  have hr1 : ∀ k, 1 < r k := fun k ↦ by
    dsimp only [r]; linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
  have hr : ∀ k, 0 < r k := fun k ↦ zero_lt_one.trans (hr1 k)
  have hrlim : Tendsto r atTop (𝓝 1) := by
    have ht : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [add_zero] using tendsto_const_nhds.add ht
  choose uk huk_mem huk_chain huk_top using fun k ↦
    Wkp.exists_inward_wkp0_approx hab hp hn hF₀m hg₀m hF₀d hg₀d (hr1 k)
  have hu_tend : Tendsto uk atTop (𝓝 u) := by
    refine Wkp.tendsto_wkp_of_tendsto_iteratedLineDerivZeroL fun j hj ↦ ?_
    rcases lt_or_eq_of_le hj with hjlt | rfl
    · refine Wkp.tendsto_affineShiftDilate_Lp hp a b (hF₀m j hjlt) ((a + b) / 2) hr hrlim j
        (fun k ↦ huk_chain k j hjlt) ?_
      filter_upwards [hchain j hjlt, ae_restrict_mem measurableSet_Ioo] with x hx hxI
      rw [hx]; exact (indicator_of_mem hxI (F j)).symm
    · refine Wkp.tendsto_affineShiftDilate_Lp hp a b hg₀m ((a + b) / 2) hr hrlim j
        (fun k ↦ by
          simpa only [Wkp.toOrderL_self, ContinuousLinearMap.id_apply] using huk_top k) ?_
      filter_upwards [htop, ae_restrict_mem measurableSet_Ioo] with x hx hxI
      rw [Wkp.toOrderL_self, ContinuousLinearMap.id_apply, hx]
      exact (indicator_of_mem hxI g).symm
  have hu_mem : u ∈ wkp0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ p n :=
    (wkp0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ p n).isClosed.mem_of_tendsto hu_tend
      (Eventually.of_forall huk_mem)
  refine ⟨⟨u, hu_mem⟩, fun j hj t ↦ ?_,
    by simpa only [Wkp0.iteratedLineDerivZeroL_apply] using htop⟩
  have heq_rep : Wkp.intervalDerivRepL hab j hj u =
      ⟨_, continuousOn_iff_continuous_domRestrict.mp (hFc j hj)⟩ := by
    refine (Wkp.intervalDerivRepL_eq_iff hab j hj u _).2 ?_
    filter_upwards [hchain j hj, ae_restrict_mem measurableSet_Ioo] with x hx hxI
    rw [hx]; simp only [ContinuousMap.coe_mk, projIcc_of_mem hab.le (Ioo_subset_Icc_self hxI)]
    rfl
  exact congrArg (fun q : C(Icc a b, ℝ) ↦ q t) heq_rep

end TauCeti.Wkp0

end Constructor

end
