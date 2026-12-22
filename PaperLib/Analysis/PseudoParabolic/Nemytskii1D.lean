module

public import PaperLib.Analysis.PseudoParabolic.Sobolev1D
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import PaperLib.Analysis.PseudoParabolic.FluxIdentity1D
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Nemytskii Composition Operators on `W^{1,2}(ℝ)` and `W^{2,2}(ℝ)`

This module develops the nonlinear Nemytskii superposition operators `φ ↦ f(φ + U) - f(U)` on the
one-dimensional whole-line Sobolev spaces `TauCeti.Wkp (volume : Measure ℝ) ⊤ 2 k` (`k = 1, 2`)
using ONLY `ContDiff ℝ 2 f` (never `C³` regularity):

1. **First-order Nemytskii operator on `W^{1,2}(ℝ)`**:
   - `TauCeti.nemytskiiH1`: maps `φ ∈ W^{1,2}(ℝ)` to `f(φ + U) - f(U) ∈ W^{1,2}(ℝ)` for `f ∈ C²`
     and `U ∈ C¹` with bounded `U, U'`.
   - `TauCeti.wkpValue1D_nemytskiiH1_ae`, `TauCeti.wkpEval1D_nemytskiiH1`,
     `TauCeti.wkpIterDeriv1D_one_nemytskiiH1_ae`, `TauCeti.nemytskiiH1_zero`.
   - `TauCeti.norm_nemytskiiH1_sub_le`, `TauCeti.norm_nemytskiiH1_le`: explicit local Lipschitz
     and ball bounds using ONLY `ContDiff ℝ 2 f`.
   - `TauCeti.exists_lipschitz_nemytskiiH1_uniform`: uniform-in-time local Lipschitz constant for
     uniformly bounded families of backgrounds `U(t, ·)`.
   - `TauCeti.nemytskiiH1Const`: specialization to a constant background `U = fun _ ↦ ũ`.

2. **Second-order Nemytskii operator on `W^{2,2}(ℝ)`**:
   - `TauCeti.nemytskiiH2`: maps `φ ∈ W^{2,2}(ℝ)` to `f(φ + U) - f(U) ∈ W^{2,2}(ℝ)` for `f ∈ C²`
     and `U ∈ C²` with bounded `U, U', U''` and `U' ∈ L²(ℝ)`.
   - `TauCeti.lowerOrder_nemytskiiH2`, `TauCeti.wkpValue1D_nemytskiiH2_ae`,
     `TauCeti.wkpIterDeriv1D_two_nemytskiiH2_ae`, `TauCeti.nemytskiiH2_zero`.
   - `TauCeti.norm_nemytskiiH2_le`: explicit norm bound on bounded subsets of `W^{2,2}(ℝ)`.
   - `TauCeti.continuous_nemytskiiH2` and `TauCeti.continuous_nemytskiiH2_uncurry`: continuity and
     joint continuity in `(t, φ)` using ONLY `ContDiff ℝ 2 f`.
   - `TauCeti.nemytskiiH2Const`: specialization to a constant background `U = fun _ ↦ ũ`.

## Main declarations

* `TauCeti.nemytskiiH1`, `TauCeti.wkpValue1D_nemytskiiH1_ae`, `TauCeti.wkpEval1D_nemytskiiH1`,
  `TauCeti.wkpIterDeriv1D_one_nemytskiiH1_ae`, `TauCeti.norm_nemytskiiH1_sub_le`,
  `TauCeti.norm_nemytskiiH1_le`, `TauCeti.exists_lipschitz_nemytskiiH1_uniform`,
  `TauCeti.nemytskiiH1Const`
* `TauCeti.nemytskiiH2`, `TauCeti.lowerOrder_nemytskiiH2`, `TauCeti.wkpValue1D_nemytskiiH2_ae`,
  `TauCeti.wkpIterDeriv1D_two_nemytskiiH2_ae`, `TauCeti.norm_nemytskiiH2_le`,
  `TauCeti.continuous_nemytskiiH2`, `TauCeti.continuous_nemytskiiH2_uncurry`,
  `TauCeti.nemytskiiH2Const`
-/

public section

noncomputable section

namespace TauCeti

open Filter MeasureTheory TopologicalSpace
open scoped ContDiff ENNReal NNReal Topology ZeroAtInfty

/-! ### Auxiliary `C⁰`, `C¹`, and `L²` Helpers -/

private lemma abs_c0_le_norm (g : C₀(ℝ, ℝ)) (x : ℝ) : |g x| ≤ ‖g‖ := by
  simpa [Real.norm_eq_abs, ZeroAtInftyContinuousMap.norm_toBCF_eq_norm] using
    g.toBCF.norm_coe_le_norm x

private lemma abs_wkpEval1D_le_norm_wkp1 (φ : Wkp (volume : Measure ℝ) ⊤ 2 1) (x : ℝ) :
    |wkpEval1D 1 le_rfl φ x| ≤ ‖φ‖ :=
  (abs_c0_le_norm _ x).trans (norm_wkpEval1D_le_norm φ)

private lemma abs_wkpEval1D_le_norm_wkp2 (φ : Wkp (volume : Measure ℝ) ⊤ 2 2) (x : ℝ) :
    |wkpEval1D 2 (by omega) φ x| ≤ ‖φ‖ := by
  rw [← wkpEval1D_lowerOrder 1 le_rfl φ]
  exact (abs_wkpEval1D_le_norm_wkp1 _ x).trans (Wkp.norm_lowerOrder_le 1 φ)

private lemma abs_wkpEval1D_deriv_le_norm_wkp2 (φ : Wkp (volume : Measure ℝ) ⊤ 2 2) (x : ℝ) :
    |wkpEval1D 1 le_rfl (wkpDeriv1D 1 φ) x| ≤ ‖φ‖ :=
  (abs_wkpEval1D_le_norm_wkp1 _ x).trans (norm_wkpDeriv1D_le 1 φ)

private lemma exists_nonneg_bound_on_Icc {g : ℝ → ℝ} (hg : Continuous g) (R : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s ∈ Set.Icc (-R) R, |g s| ≤ K := by
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (-R) R) hg.continuousOn
  exact ⟨max K 0, le_max_right _ _, fun s hs ↦
    ((Real.norm_eq_abs (g s)) ▸ hK s hs).trans (le_max_left _ _)⟩

private lemma abs_sub_le_of_bound_deriv {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) {R K : ℝ}
    (hK : ∀ s ∈ Set.Icc (-R) R, |deriv g s| ≤ K) {a b : ℝ}
    (ha : a ∈ Set.Icc (-R) R) (hb : b ∈ Set.Icc (-R) R) :
    |g b - g a| ≤ K * |b - a| := by
  simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.Icc (-R) R)
    (f := g) (C := K) (fun s _ ↦ hg.differentiable one_ne_zero s)
    (fun s hs ↦ by simpa [Real.norm_eq_abs] using hK s hs) (convex_Icc (-R) R) ha hb

private lemma mem_Icc_of_abs_le {x R : ℝ} (h : |x| ≤ R) : x ∈ Set.Icc (-R) R := abs_le.mp h

private lemma mem_Icc_add_of_abs_le {a b Ma Mb R : ℝ} (ha : |a| ≤ Ma) (hb : |b| ≤ Mb)
    (hR : Ma + Mb ≤ R) : a + b ∈ Set.Icc (-R) R :=
  mem_Icc_of_abs_le ((abs_add_le a b).trans (by linarith))

private lemma norm_Lp_le_of_ae_le_linear_comb2 {u a b : Lp ℝ 2 (volume : Measure ℝ)}
    {ca cb : ℝ} (hca : 0 ≤ ca) (hcb : 0 ≤ cb)
    (h : ∀ᵐ x ∂volume, |u x| ≤ ca * |a x| + cb * |b x|) : ‖u‖ ≤ ca * ‖a‖ + cb * ‖b‖ :=
  Lp.norm_le_add_of_ae_norm_le hca hcb (h.mono fun _ hx ↦ by simpa [Real.norm_eq_abs] using hx)

private lemma norm_Lp_le_of_ae_le_linear_comb3 {u a b c : Lp ℝ 2 (volume : Measure ℝ)}
    {ca cb cc : ℝ} (hca : 0 ≤ ca) (hcb : 0 ≤ cb) (hcc : 0 ≤ cc)
    (h : ∀ᵐ x ∂volume, |u x| ≤ ca * |a x| + cb * |b x| + cc * |c x|) :
    ‖u‖ ≤ ca * ‖a‖ + cb * ‖b‖ + cc * ‖c‖ := by
  have hab : MemLp (fun x ↦ ca * |a x| + cb * |b x|) 2 volume :=
    ((Lp.memLp a).abs.const_mul ca).add ((Lp.memLp b).abs.const_mul cb)
  have h1 := norm_Lp_le_of_ae_le_linear_comb2 hca hcb (u := hab.toLp _) (a := a) (b := b)
    (hab.coeFn_toLp.mono fun x hx ↦ by rw [hx, abs_of_nonneg (by positivity)])
  have h2 := norm_Lp_le_of_ae_le_linear_comb2 zero_le_one hcc (u := u) (a := hab.toLp _) (b := c)
    ((h.and hab.coeFn_toLp).mono fun x ⟨hx, hto⟩ ↦ by
      rw [one_mul, hto, abs_of_nonneg (by positivity : 0 ≤ ca * |a x| + cb * |b x|)]; exact hx)
  linarith

private lemma norm_Lp_le_of_ae_le_linear_comb4 {u a b c d : Lp ℝ 2 (volume : Measure ℝ)}
    {ca cb cc cd : ℝ} (hca : 0 ≤ ca) (hcb : 0 ≤ cb) (hcc : 0 ≤ cc) (hcd : 0 ≤ cd)
    (h : ∀ᵐ x ∂volume, |u x| ≤ ca * |a x| + cb * |b x| + cc * |c x| + cd * |d x|) :
    ‖u‖ ≤ ca * ‖a‖ + cb * ‖b‖ + cc * ‖c‖ + cd * ‖d‖ := by
  have habc : MemLp (fun x ↦ ca * |a x| + cb * |b x| + cc * |c x|) 2 volume :=
    (((Lp.memLp a).abs.const_mul ca).add ((Lp.memLp b).abs.const_mul cb)).add
      ((Lp.memLp c).abs.const_mul cc)
  have h1 := norm_Lp_le_of_ae_le_linear_comb3 hca hcb hcc (u := habc.toLp _) (a := a) (b := b)
    (c := c) (habc.coeFn_toLp.mono fun x hx ↦ by rw [hx, abs_of_nonneg (by positivity)])
  have h2 := norm_Lp_le_of_ae_le_linear_comb2 zero_le_one hcd (u := u) (a := habc.toLp _) (b := d)
    ((h.and habc.coeFn_toLp).mono fun x ⟨hx, hto⟩ ↦ by
      rw [one_mul, hto,
        abs_of_nonneg (by positivity : 0 ≤ ca * |a x| + cb * |b x| + cc * |c x|)]; exact hx)
  linarith

private lemma abs_add3_le {a b c sa sb sc : ℝ} (ha : |a| ≤ sa) (hb : |b| ≤ sb) (hc : |c| ≤ sc) :
    |a + b + c| ≤ sa + sb + sc :=
  (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ha hb)) hc)

private lemma abs_add4_le {a b c d sa sb sc sd : ℝ} (ha : |a| ≤ sa) (hb : |b| ≤ sb)
    (hc : |c| ≤ sc) (hd : |d| ≤ sd) : |a + b + c + d| ≤ sa + sb + sc + sd :=
  (abs_add_le _ _).trans (add_le_add (abs_add3_le ha hb hc) hd)

private lemma hasWeakFDerivOn_of_lineDeriv {G G' : ℝ → ℝ} {L : ℝ → (ℝ →L[ℝ] ℝ)}
    (hweak : HasWeakLineDerivOn (volume : Measure ℝ) ⊤ G G' 1)
    (hL : ∀ x v, v * G' x = L x v) : HasWeakFDerivOn (volume : Measure ℝ) ⊤ G L := by
  rw [hasWeakFDerivOn_iff]; intro v
  simpa only [smul_eq_mul, mul_one] using
    (hweak.smul_direction v).congr_ae_deriv (w := fun x ↦ L x v) (.of_forall fun x ↦ hL x v)

/-! ### 1. Nemytskii Composition Operator on `W^{1,2}(ℝ)` -/

private theorem existsUnique_nemytskiiH1 {f U : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hU : ContDiff ℝ 1 U)
    {M_U M_U' : ℝ} (hMU : ∀ x, |U x| ≤ M_U) (hMU' : ∀ x, |deriv U x| ≤ M_U')
    (φ : Wkp (volume : Measure ℝ) ⊤ 2 1) :
    ∃! w : Wkp (volume : Measure ℝ) ⊤ 2 1,
      (wkpValue1D 1 w : ℝ → ℝ) =ᵐ[volume]
        (fun x ↦ f (wkpEval1D 1 le_rfl φ x + U x) - f (U x)) ∧
      (wkpIterDeriv1D 1 1 le_rfl w : ℝ → ℝ) =ᵐ[volume]
        (fun x ↦ deriv f (wkpEval1D 1 le_rfl φ x + U x) * wkpIterDeriv1D 1 1 le_rfl φ x +
          (deriv f (wkpEval1D 1 le_rfl φ x + U x) - deriv f (U x)) * deriv U x) := by
  set φc := wkpEval1D 1 le_rfl φ
  set φ' : ℝ → ℝ := fun x ↦ wkpIterDeriv1D 1 1 le_rfl φ x
  set G : ℝ → ℝ := fun x ↦ f (φc x + U x) - f (U x)
  set G' : ℝ → ℝ := fun x ↦ deriv f (φc x + U x) * φ' x +
    (deriv f (φc x + U x) - deriv f (U x)) * deriv U x
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hf'1 : ContDiff ℝ 1 (deriv f) := hf.deriv'
  set R : ℝ := ‖φc‖ + max M_U 0 + 1
  have hU_mem (x : ℝ) : U x ∈ Set.Icc (-R) R :=
    mem_Icc_of_abs_le ((hMU x).trans (by linarith [le_max_left M_U 0, norm_nonneg φc]))
  have hsum_mem (x : ℝ) : φc x + U x ∈ Set.Icc (-R) R :=
    mem_Icc_add_of_abs_le (abs_c0_le_norm φc x) (hMU x) (by linarith [le_max_left M_U 0])
  obtain ⟨K1', hK1'_nn, hK1'_b⟩ := exists_nonneg_bound_on_Icc hf'1.continuous R
  obtain ⟨K2', hK2'_nn, hK2'_b⟩ := exists_nonneg_bound_on_Icc (hf'1.continuous_deriv le_rfl) R
  have hMU'_nn : 0 ≤ M_U' := (abs_nonneg _).trans (hMU' 0)
  have hφc_L2 : MemLp (fun x ↦ φc x) 2 volume :=
    (Lp.memLp (wkpValue1D 1 φ)).ae_eq (wkpValue1D_ae_eq_wkpEval1D 1 le_rfl φ)
  have hG_L2 : MemLp G 2 volume := by
    refine (hφc_L2.abs.const_mul K1').mono'
      ((hf.continuous.comp (φc.continuous.add hU.continuous)).sub
        (hf.continuous.comp hU.continuous)).aestronglyMeasurable (.of_forall fun x ↦ ?_)
    have hm := abs_sub_le_of_bound_deriv hf1 hK1'_b (hU_mem x) (hsum_mem x)
    rw [add_sub_cancel_right] at hm; simpa [G, Real.norm_eq_abs] using hm
  have hG'_L2 : MemLp G' 2 volume := by
    have h1 : MemLp (fun x ↦ deriv f (φc x + U x) * φ' x) 2 volume :=
      ((Lp.memLp (wkpIterDeriv1D 1 1 le_rfl φ)).abs.const_mul K1').mono'
        ((hf'1.continuous.comp (φc.continuous.add hU.continuous)).aestronglyMeasurable.mul
          (Lp.aestronglyMeasurable _)) (.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul_of_nonneg_right (hK1'_b _ (hsum_mem x)) (abs_nonneg _))
    have h2 : MemLp (fun x ↦ (deriv f (φc x + U x) - deriv f (U x)) * deriv U x) 2 volume := by
      refine (hφc_L2.abs.const_mul (K2' * M_U')).mono'
        (((hf'1.continuous.comp (φc.continuous.add hU.continuous)).sub
          (hf'1.continuous.comp hU.continuous)).mul (hU.continuous_deriv le_rfl)
          ).aestronglyMeasurable (.of_forall fun x ↦ ?_)
      have hm := abs_sub_le_of_bound_deriv hf'1 hK2'_b (hU_mem x) (hsum_mem x)
      rw [add_sub_cancel_right] at hm; rw [Real.norm_eq_abs, abs_mul]
      calc _ ≤ (K2' * |φc x|) * M_U' := by gcongr; exact hMU' x
        _ = K2' * M_U' * |φc x| := by ring
    exact h1.add h2
  have hweak : HasWeakLineDerivOn (volume : Measure ℝ) ⊤ G G' 1 := by
    refine hasWeakLineDerivOn_of_ac_ae_deriv hG_L2 hG'_L2 fun T hT ↦ ?_
    have hφ_ac := wkpEval1D_ac_and_ae_deriv φ (by linarith : -T ≤ T)
    have hcomp : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ f (p.1 + p.2) - f p.2) :=
      (hf1.comp (contDiff_fst.add contDiff_snd)).sub (hf1.comp contDiff_snd)
    refine ⟨(hφ_ac.1.prodMk (absolutelyContinuousOnInterval_of_contDiff_one hU (-T) T)
      ).comp_of_contDiffAt (φ := fun p : ℝ × ℝ ↦ f (p.1 + p.2) - f p.2)
      (fun _ _ ↦ hcomp.contDiffAt), ?_⟩
    filter_upwards [hφ_ac.2] with x hx hmem
    have hsub := (((hf1.differentiable one_ne_zero (φc x + U x)).hasDerivAt).comp x
      ((hx hmem).add (hU.differentiable one_ne_zero x).hasDerivAt)).sub
      (((hf1.differentiable one_ne_zero (U x)).hasDerivAt).comp x
        (hU.differentiable one_ne_zero x).hasDerivAt)
    have hfun : (f ∘ ((φc : ℝ → ℝ) + U) - f ∘ U) = G := by ext y; simp [G]
    have hval : deriv f (φc x + U x) * (φ' x + deriv U x) - deriv f (U x) * deriv U x = G' x := by
      dsimp only [G']; ring
    rwa [hfun, hval] at hsub
  have hG_res : MemLp G 2 ((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)) := by
    simpa using hG_L2
  have hG'_res : MemLp G' 2 ((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)) := by
    simpa using hG'_L2
  have hwF : HasWeakFDerivOn (volume : Measure ℝ) ⊤ (hG_res.toLp G)
      (fun x ↦ innerSL ℝ (hG'_res.toLp G' x)) := by
    have hF1 := hasWeakFDerivOn_of_lineDeriv hweak (L := fun x ↦ innerSL ℝ (G' x)) fun x v ↦ by
      change v * G' x = inner ℝ (G' x) v; rw [RCLike.inner_apply, conj_trivial]
    refine (hF1.congr_ae (EventuallyEq.symm hG_res.coeFn_toLp)).congr_ae_deriv ?_
    filter_upwards [hG'_res.coeFn_toLp] with x hx; rw [hx]
  let w : Wkp (volume : Measure ℝ) ⊤ 2 1 := W1p.mk (hG_res.toLp G) (hG'_res.toLp G') hwF
  have hw_val : (wkpValue1D 1 w : ℝ → ℝ) =ᵐ[volume] G := by
    have hcoe : (hG_res.toLp G : ℝ → ℝ) =ᵐ[volume] G := by simpa using hG_res.coeFn_toLp
    filter_upwards [hcoe] with x hx; rw [coeFn_wkpValue1D, Wkp.value_one, W1p.value_mk, hx]
  have hw_der : (wkpIterDeriv1D 1 1 le_rfl w : ℝ → ℝ) =ᵐ[volume] G' := by
    have hcoe : (hG'_res.toLp G' : ℝ → ℝ) =ᵐ[volume] G' := by simpa using hG'_res.coeFn_toLp
    filter_upwards [hcoe] with x hx
    rw [wkpIterDeriv1D_succ_apply, wkpIterDeriv1D_zero, coeFn_wkpValue1D, value_wkpDeriv1D,
      Wkp.firstOrder_zero, W1p.gradient_mk, hx]
  exact ⟨w, ⟨hw_val, hw_der⟩, fun w' hw' ↦
    wkpValue1D_injective 1 (Lp.ext (hw'.1.trans hw_val.symm))⟩

/-- **Nemytskii composition operator on `W^{1,2}(ℝ)`**: sends `φ ∈ W^{1,2}(ℝ)` to
`x ↦ f(φ(x) + U(x)) - f(U(x))` in `W^{1,2}(ℝ)` for `f ∈ C²` and `U ∈ C¹` with bounded `U, U'`. -/
def nemytskiiH1 {f U : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hU : ContDiff ℝ 1 U)
    {M_U M_U' : ℝ} (hMU : ∀ x, |U x| ≤ M_U) (hMU' : ∀ x, |deriv U x| ≤ M_U')
    (φ : Wkp (volume : Measure ℝ) ⊤ 2 1) : Wkp (volume : Measure ℝ) ⊤ 2 1 :=
  (existsUnique_nemytskiiH1 hf hU hMU hMU' φ).exists.choose

theorem wkpValue1D_nemytskiiH1_ae {f U : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hU : ContDiff ℝ 1 U)
    {M_U M_U' : ℝ} (hMU : ∀ x, |U x| ≤ M_U) (hMU' : ∀ x, |deriv U x| ≤ M_U')
    (φ : Wkp (volume : Measure ℝ) ⊤ 2 1) :
    (wkpValue1D 1 (nemytskiiH1 hf hU hMU hMU' φ) : ℝ → ℝ) =ᵐ[volume]
      fun x ↦ f (wkpEval1D 1 le_rfl φ x + U x) - f (U x) :=
  (existsUnique_nemytskiiH1 hf hU hMU hMU' φ).exists.choose_spec.1

theorem wkpEval1D_nemytskiiH1 {f U : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hU : ContDiff ℝ 1 U)
    {M_U M_U' : ℝ} (hMU : ∀ x, |U x| ≤ M_U) (hMU' : ∀ x, |deriv U x| ≤ M_U')
    (φ : Wkp (volume : Measure ℝ) ⊤ 2 1) (x : ℝ) :
    wkpEval1D 1 le_rfl (nemytskiiH1 hf hU hMU hMU' φ) x =
      f (wkpEval1D 1 le_rfl φ x + U x) - f (U x) := by
  have hcont : Continuous (fun y ↦ f (wkpEval1D 1 le_rfl φ y + U y) - f (U y)) :=
    (hf.continuous.comp ((wkpEval1D 1 le_rfl φ).continuous.add hU.continuous)).sub
      (hf.continuous.comp hU.continuous)
  have hae := (wkpValue1D_ae_eq_wkpEval1D 1 le_rfl _).symm.trans
    (wkpValue1D_nemytskiiH1_ae hf hU hMU hMU' φ)
  exact congrFun ((Continuous.ae_eq_iff_eq volume (wkpEval1D 1 le_rfl _).continuous hcont).mp hae) x

theorem wkpIterDeriv1D_one_nemytskiiH1_ae {f U : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hU : ContDiff ℝ 1 U)
    {M_U M_U' : ℝ} (hMU : ∀ x, |U x| ≤ M_U) (hMU' : ∀ x, |deriv U x| ≤ M_U')
    (φ : Wkp (volume : Measure ℝ) ⊤ 2 1) :
    (wkpIterDeriv1D 1 1 le_rfl (nemytskiiH1 hf hU hMU hMU' φ) : ℝ → ℝ) =ᵐ[volume]
      fun x ↦ deriv f (wkpEval1D 1 le_rfl φ x + U x) * wkpIterDeriv1D 1 1 le_rfl φ x +
        (deriv f (wkpEval1D 1 le_rfl φ x + U x) - deriv f (U x)) * deriv U x :=
  (existsUnique_nemytskiiH1 hf hU hMU hMU' φ).exists.choose_spec.2

@[simp]
theorem nemytskiiH1_zero {f U : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hU : ContDiff ℝ 1 U)
    {M_U M_U' : ℝ} (hMU : ∀ x, |U x| ≤ M_U) (hMU' : ∀ x, |deriv U x| ≤ M_U') :
    nemytskiiH1 hf hU hMU hMU' 0 = 0 := by
  apply wkpValue1D_injective 1; apply Lp.ext
  filter_upwards [wkpValue1D_nemytskiiH1_ae hf hU hMU hMU' 0, Lp.coeFn_zero ℝ 2 volume]
    with x hx h0
  rw [map_zero, h0, hx, map_zero]; simp

/-- **Explicit local Lipschitz bound for `TauCeti.nemytskiiH1`** using ONLY `ContDiff ℝ 2 f`:
for `‖φ‖, ‖ψ‖ ≤ M` and bounds `K₁, K₂` on `|f'|, |f''|` over `[-(M + M_U), M + M_U]`,
`‖N(φ) - N(ψ)‖ ≤ (2 * K₁ + K₂ * (M + M_U')) * ‖φ - ψ‖`. -/
theorem norm_nemytskiiH1_sub_le {f U : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hU : ContDiff ℝ 1 U)
    {M_U M_U' M K1 K2 : ℝ} (hMU : ∀ x, |U x| ≤ M_U) (hMU' : ∀ x, |deriv U x| ≤ M_U')
    (hK1 : ∀ s ∈ Set.Icc (-(M + M_U)) (M + M_U), |deriv f s| ≤ K1)
    (hK2 : ∀ s ∈ Set.Icc (-(M + M_U)) (M + M_U), |deriv (deriv f) s| ≤ K2)
    {φ ψ : Wkp (volume : Measure ℝ) ⊤ 2 1} (hφ : ‖φ‖ ≤ M) (hψ : ‖ψ‖ ≤ M) :
    ‖nemytskiiH1 hf hU hMU hMU' φ - nemytskiiH1 hf hU hMU hMU' ψ‖ ≤
      (2 * K1 + K2 * (M + M_U')) * ‖φ - ψ‖ := by
  set Nφ := nemytskiiH1 hf hU hMU hMU' φ
  set Nψ := nemytskiiH1 hf hU hMU hMU' ψ
  set φc := wkpEval1D 1 le_rfl φ
  set ψc := wkpEval1D 1 le_rfl ψ
  have hM_nn : 0 ≤ M := (norm_nonneg φ).trans hφ
  have hMU_nn : 0 ≤ M_U := (abs_nonneg _).trans (hMU 0)
  have hMU'_nn : 0 ≤ M_U' := (abs_nonneg _).trans (hMU' 0)
  have hK1_nn : 0 ≤ K1 := (abs_nonneg _).trans (hK1 0 ⟨by linarith, by linarith⟩)
  have hK2_nn : 0 ≤ K2 := (abs_nonneg _).trans (hK2 0 ⟨by linarith, by linarith⟩)
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hf'1 : ContDiff ℝ 1 (deriv f) := hf.deriv'
  have hmem (u : Wkp (volume : Measure ℝ) ⊤ 2 1) (hu : ‖u‖ ≤ M) (x : ℝ) :
      wkpEval1D 1 le_rfl u x + U x ∈ Set.Icc (-(M + M_U)) (M + M_U) := by
    have h1 := (abs_wkpEval1D_le_norm_wkp1 u x).trans hu
    exact ⟨by linarith [(abs_le.mp h1).1, (abs_le.mp (hMU x)).1],
      by linarith [(abs_le.mp h1).2, (abs_le.mp (hMU x)).2]⟩
  have hval_le : ‖wkpValue1D 1 (Nφ - Nψ)‖ ≤
      K1 * ‖wkpValue1D 1 (φ - ψ)‖ + 0 * ‖wkpValue1D 1 (φ - ψ)‖ := by
    refine norm_Lp_le_of_ae_le_linear_comb2 hK1_nn le_rfl ?_
    rw [map_sub, map_sub]
    filter_upwards [Lp.coeFn_sub (wkpValue1D 1 Nφ) (wkpValue1D 1 Nψ),
      Lp.coeFn_sub (wkpValue1D 1 φ) (wkpValue1D 1 ψ),
      wkpValue1D_nemytskiiH1_ae hf hU hMU hMU' φ, wkpValue1D_nemytskiiH1_ae hf hU hMU hMU' ψ,
      wkpValue1D_ae_eq_wkpEval1D 1 le_rfl φ, wkpValue1D_ae_eq_wkpEval1D 1 le_rfl ψ]
      with x hs1 hs2 h1 h2 h3 h4
    rw [hs1, Pi.sub_apply, h1, h2, hs2, Pi.sub_apply, h3, h4, zero_mul, add_zero]
    have hm := abs_sub_le_of_bound_deriv hf1 hK1 (hmem ψ hψ x) (hmem φ hφ x)
    rw [show φc x + U x - (ψc x + U x) = φc x - ψc x by ring] at hm
    simpa [sub_sub_sub_cancel_right] using hm
  have hder_le : ‖wkpIterDeriv1D 1 1 le_rfl (Nφ - Nψ)‖ ≤
      K1 * ‖wkpIterDeriv1D 1 1 le_rfl (φ - ψ)‖ +
        K2 * ‖φ - ψ‖ * ‖wkpIterDeriv1D 1 1 le_rfl φ‖ + K2 * M_U' * ‖wkpValue1D 1 (φ - ψ)‖ := by
    have hinf (x : ℝ) : |φc x - ψc x| ≤ ‖φ - ψ‖ := by
      have hsub : φc x - ψc x = wkpEval1D 1 le_rfl (φ - ψ) x := by simp [φc, ψc]
      rw [hsub]; exact abs_wkpEval1D_le_norm_wkp1 (φ - ψ) x
    refine norm_Lp_le_of_ae_le_linear_comb3 hK1_nn (mul_nonneg hK2_nn (norm_nonneg _))
      (mul_nonneg hK2_nn hMU'_nn) ?_
    rw [map_sub, map_sub, map_sub]
    filter_upwards [Lp.coeFn_sub (wkpIterDeriv1D 1 1 le_rfl Nφ) (wkpIterDeriv1D 1 1 le_rfl Nψ),
      Lp.coeFn_sub (wkpIterDeriv1D 1 1 le_rfl φ) (wkpIterDeriv1D 1 1 le_rfl ψ),
      Lp.coeFn_sub (wkpValue1D 1 φ) (wkpValue1D 1 ψ),
      wkpIterDeriv1D_one_nemytskiiH1_ae hf hU hMU hMU' φ,
      wkpIterDeriv1D_one_nemytskiiH1_ae hf hU hMU hMU' ψ,
      wkpValue1D_ae_eq_wkpEval1D 1 le_rfl φ, wkpValue1D_ae_eq_wkpEval1D 1 le_rfl ψ]
      with x hs1 hs2 hs3 h1 h2 h3 h4
    rw [hs1, Pi.sub_apply, h1, h2, hs2, Pi.sub_apply, hs3, Pi.sub_apply, h3, h4]
    have hdecomp :
        (deriv f (φc x + U x) * wkpIterDeriv1D 1 1 le_rfl φ x +
          (deriv f (φc x + U x) - deriv f (U x)) * deriv U x) -
        (deriv f (ψc x + U x) * wkpIterDeriv1D 1 1 le_rfl ψ x +
          (deriv f (ψc x + U x) - deriv f (U x)) * deriv U x) =
        deriv f (ψc x + U x) * (wkpIterDeriv1D 1 1 le_rfl φ x - wkpIterDeriv1D 1 1 le_rfl ψ x) +
        (deriv f (φc x + U x) - deriv f (ψc x + U x)) * wkpIterDeriv1D 1 1 le_rfl φ x +
        (deriv f (φc x + U x) - deriv f (ψc x + U x)) * deriv U x := by ring
    rw [hdecomp]
    have hm2 := abs_sub_le_of_bound_deriv hf'1 hK2 (hmem ψ hψ x) (hmem φ hφ x)
    rw [show φc x + U x - (ψc x + U x) = φc x - ψc x by ring] at hm2
    refine abs_add3_le ?_ ?_ ?_
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hK1 _ (hmem ψ hψ x)) (abs_nonneg _)
    · rw [abs_mul]
      calc _ ≤ (K2 * |φc x - ψc x|) * |wkpIterDeriv1D 1 1 le_rfl φ x| := by gcongr
        _ ≤ (K2 * ‖φ - ψ‖) * |wkpIterDeriv1D 1 1 le_rfl φ x| := by gcongr; exact hinf x
    · rw [abs_mul]
      calc _ ≤ (K2 * |φc x - ψc x|) * M_U' := by gcongr; exact hMU' x
        _ = _ := by ring
  have hcomb : ‖Nφ - Nψ‖ ≤ ‖wkpValue1D 1 (Nφ - Nψ)‖ + ‖wkpIterDeriv1D 1 1 le_rfl (Nφ - Nψ)‖ := by
    nlinarith [norm_sq_wkp1_eq (Nφ - Nψ), norm_nonneg (Nφ - Nψ),
      norm_nonneg (wkpValue1D 1 (Nφ - Nψ)), norm_nonneg (wkpIterDeriv1D 1 1 le_rfl (Nφ - Nψ))]
  have hv0 : ‖wkpValue1D 1 (φ - ψ)‖ ≤ ‖φ - ψ‖ := by
    simpa [wkpIterDeriv1D_zero] using norm_wkpIterDeriv1D_le 0 1 (Nat.zero_le 1) (φ - ψ)
  have hv1 := norm_wkpIterDeriv1D_le 1 1 le_rfl (φ - ψ)
  have hφ' : ‖wkpIterDeriv1D 1 1 le_rfl φ‖ ≤ M := (norm_wkpIterDeriv1D_le 1 1 le_rfl φ).trans hφ
  linarith [mul_le_mul_of_nonneg_left hv0 hK1_nn, mul_le_mul_of_nonneg_left hv1 hK1_nn,
    mul_le_mul_of_nonneg_left hφ' (mul_nonneg hK2_nn (norm_nonneg (φ - ψ))),
    mul_le_mul_of_nonneg_left hv0 (mul_nonneg hK2_nn hMU'_nn)]

/-- Norm bound for `TauCeti.nemytskiiH1` on balls of radius `M`. -/
theorem norm_nemytskiiH1_le {f U : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hU : ContDiff ℝ 1 U)
    {M_U M_U' M K1 K2 : ℝ} (hMU : ∀ x, |U x| ≤ M_U) (hMU' : ∀ x, |deriv U x| ≤ M_U')
    (hK1 : ∀ s ∈ Set.Icc (-(M + M_U)) (M + M_U), |deriv f s| ≤ K1)
    (hK2 : ∀ s ∈ Set.Icc (-(M + M_U)) (M + M_U), |deriv (deriv f) s| ≤ K2)
    {φ : Wkp (volume : Measure ℝ) ⊤ 2 1} (hφ : ‖φ‖ ≤ M) :
    ‖nemytskiiH1 hf hU hMU hMU' φ‖ ≤ (2 * K1 + K2 * (M + M_U')) * ‖φ‖ := by
  have h := norm_nemytskiiH1_sub_le hf hU hMU hMU' hK1 hK2 hφ
    (by rw [norm_zero]; exact (norm_nonneg φ).trans hφ)
  rwa [nemytskiiH1_zero, sub_zero, sub_zero] at h

/-- **Uniform-in-time Lipschitz bound** for `TauCeti.nemytskiiH1` when the background `U(t, x)`
satisfies uniform bounds `|U t x| + |∂_x U t x| ≤ B` for `t ∈ S`. -/
theorem exists_lipschitz_nemytskiiH1_uniform {ι : Type*} {S : Set ι} {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) {U : ι → ℝ → ℝ} (hU : ∀ t ∈ S, ContDiff ℝ 1 (U t))
    {B : ℝ} (hB : ∀ t ∈ S, ∀ x, |U t x| + |deriv (U t) x| ≤ B) (M : ℝ) :
    ∃ L ≥ 0, ∀ t (ht : t ∈ S) (φ ψ : Wkp (volume : Measure ℝ) ⊤ 2 1),
      ‖φ‖ ≤ M → ‖ψ‖ ≤ M →
      ‖nemytskiiH1 hf (hU t ht)
          (fun x ↦ (le_add_of_nonneg_right (abs_nonneg _)).trans (hB t ht x))
          (fun x ↦ (le_add_of_nonneg_left (abs_nonneg _)).trans (hB t ht x)) φ -
        nemytskiiH1 hf (hU t ht)
          (fun x ↦ (le_add_of_nonneg_right (abs_nonneg _)).trans (hB t ht x))
          (fun x ↦ (le_add_of_nonneg_left (abs_nonneg _)).trans (hB t ht x)) ψ‖ ≤
        L * ‖φ - ψ‖ := by
  have hf'1 : ContDiff ℝ 1 (deriv f) := hf.deriv'
  set R : ℝ := max M 0 + max B 0
  obtain ⟨K1, hK1_nn, hK1⟩ := exists_nonneg_bound_on_Icc hf'1.continuous R
  obtain ⟨K2, hK2_nn, hK2⟩ := exists_nonneg_bound_on_Icc (hf'1.continuous_deriv le_rfl) R
  refine ⟨2 * K1 + K2 * (max M 0 + max B 0), by positivity, fun t ht φ ψ hφ hψ ↦ ?_⟩
  have hM_nn : 0 ≤ M := (norm_nonneg φ).trans hφ
  have hB_nn : 0 ≤ B := (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans (hB t ht 0)
  have hR_eq : M + B = R := by dsimp only [R]; rw [max_eq_left hM_nn, max_eq_left hB_nn]
  have h := norm_nemytskiiH1_sub_le hf (hU t ht)
    (M_U := B) (M_U' := B) (M := M) (K1 := K1) (K2 := K2)
    (fun x ↦ (le_add_of_nonneg_right (abs_nonneg _)).trans (hB t ht x))
    (fun x ↦ (le_add_of_nonneg_left (abs_nonneg _)).trans (hB t ht x))
    (fun s hs ↦ hK1 s (hR_eq ▸ hs)) (fun s hs ↦ hK2 s (hR_eq ▸ hs)) hφ hψ
  rwa [max_eq_left hM_nn, max_eq_left hB_nn]

/-- Specialization of `TauCeti.nemytskiiH1` to a constant background `U = fun _ ↦ u₀`. -/
def nemytskiiH1Const {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (u₀ : ℝ)
    (φ : Wkp (volume : Measure ℝ) ⊤ 2 1) : Wkp (volume : Measure ℝ) ⊤ 2 1 :=
  nemytskiiH1 hf contDiff_const (M_U := |u₀|) (M_U' := 0) (fun _ ↦ le_rfl)
    (fun _ ↦ by simp) φ

theorem nemytskiiH1Const_def {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (u₀ : ℝ)
    (φ : Wkp (volume : Measure ℝ) ⊤ 2 1) :
    nemytskiiH1Const hf u₀ φ =
      nemytskiiH1 hf contDiff_const (M_U := |u₀|) (M_U' := 0) (fun _ ↦ le_rfl)
        (fun _ ↦ by simp) φ := by
  simp only [nemytskiiH1Const]

theorem wkpValue1D_nemytskiiH1Const_ae {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (u₀ : ℝ)
    (φ : Wkp (volume : Measure ℝ) ⊤ 2 1) :
    (wkpValue1D 1 (nemytskiiH1Const hf u₀ φ) : ℝ → ℝ) =ᵐ[volume]
      fun x ↦ f (wkpEval1D 1 le_rfl φ x + u₀) - f u₀ :=
  wkpValue1D_nemytskiiH1_ae hf contDiff_const _ _ φ

theorem wkpIterDeriv1D_one_nemytskiiH1Const_ae {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (u₀ : ℝ)
    (φ : Wkp (volume : Measure ℝ) ⊤ 2 1) :
    (wkpIterDeriv1D 1 1 le_rfl (nemytskiiH1Const hf u₀ φ) : ℝ → ℝ) =ᵐ[volume]
      fun x ↦ deriv f (wkpEval1D 1 le_rfl φ x + u₀) * wkpIterDeriv1D 1 1 le_rfl φ x := by
  filter_upwards [wkpIterDeriv1D_one_nemytskiiH1_ae hf contDiff_const
    (M_U := |u₀|) (M_U' := 0) (fun _ ↦ le_rfl) (fun _ ↦ by simp) φ] with x hx
  simpa [nemytskiiH1Const_def] using hx

@[simp]
theorem nemytskiiH1Const_zero {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (u₀ : ℝ) :
    nemytskiiH1Const hf u₀ 0 = 0 :=
  nemytskiiH1_zero hf contDiff_const _ _

/-! ### 2. Nemytskii Composition Operator on `W^{2,2}(ℝ)` -/

private theorem existsUnique_nemytskiiH2 {f U : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hU : ContDiff ℝ 2 U)
    {M_U M_U' M_U'' : ℝ} (hMU : ∀ x, |U x| ≤ M_U) (hMU' : ∀ x, |deriv U x| ≤ M_U')
    (hMU'' : ∀ x, |deriv (deriv U) x| ≤ M_U'') (hU'2 : MemLp (deriv U) 2 volume)
    (φ : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    ∃! w : Wkp (volume : Measure ℝ) ⊤ 2 2,
      Wkp.lowerOrder 1 w =
        nemytskiiH1 hf (hU.of_le (by norm_num)) hMU hMU' (Wkp.lowerOrder 1 φ) ∧
      (wkpIterDeriv1D 2 2 le_rfl w : ℝ → ℝ) =ᵐ[volume] fun x ↦
        deriv (deriv f) (wkpEval1D 2 (by omega) φ x + U x) *
            (wkpEval1D 1 le_rfl (wkpDeriv1D 1 φ) x + deriv U x) ^ 2 -
          deriv (deriv f) (U x) * (deriv U x) ^ 2 +
          deriv f (wkpEval1D 2 (by omega) φ x + U x) * wkpIterDeriv1D 2 2 le_rfl φ x +
          (deriv f (wkpEval1D 2 (by omega) φ x + U x) - deriv f (U x)) * deriv (deriv U) x := by
  set φc := wkpEval1D 2 (by omega) φ
  set φ1c := wkpEval1D 1 le_rfl (wkpDeriv1D 1 φ)
  set φ'' : ℝ → ℝ := fun x ↦ wkpIterDeriv1D 2 2 le_rfl φ x
  set w1 := nemytskiiH1 hf (hU.of_le (by norm_num)) hMU hMU' (Wkp.lowerOrder 1 φ)
  set G1 : ℝ → ℝ := fun x ↦ deriv f (φc x + U x) * φ1c x +
    (deriv f (φc x + U x) - deriv f (U x)) * deriv U x
  set G2 : ℝ → ℝ := fun x ↦
    deriv (deriv f) (φc x + U x) * (φ1c x + deriv U x) ^ 2 -
      deriv (deriv f) (U x) * (deriv U x) ^ 2 + deriv f (φc x + U x) * φ'' x +
      (deriv f (φc x + U x) - deriv f (U x)) * deriv (deriv U) x
  have hf'1 : ContDiff ℝ 1 (deriv f) := hf.deriv'
  have hf''c : Continuous (deriv (deriv f)) := hf'1.continuous_deriv le_rfl
  have hU1 : ContDiff ℝ 1 U := hU.of_le (by norm_num)
  have hU'1 : ContDiff ℝ 1 (deriv U) := hU.deriv'
  have hG1_ae : (wkpIterDeriv1D 1 1 le_rfl w1 : ℝ → ℝ) =ᵐ[volume] G1 := by
    filter_upwards [wkpIterDeriv1D_one_nemytskiiH1_ae hf hU1 hMU hMU' (Wkp.lowerOrder 1 φ),
      wkpValue1D_ae_eq_wkpEval1D 1 le_rfl (wkpDeriv1D 1 φ)] with x hx h1c
    rw [hx, wkpEval1D_lowerOrder, wkpIterDeriv1D_lowerOrder 1 1 le_rfl φ,
      wkpIterDeriv1D_succ_apply, wkpIterDeriv1D_zero, h1c]
  set R : ℝ := ‖φc‖ + max M_U 0 + 1
  have hU_mem (x : ℝ) : U x ∈ Set.Icc (-R) R :=
    mem_Icc_of_abs_le ((hMU x).trans (by linarith [le_max_left M_U 0, norm_nonneg φc]))
  have hsum_mem (x : ℝ) : φc x + U x ∈ Set.Icc (-R) R :=
    mem_Icc_add_of_abs_le (abs_c0_le_norm φc x) (hMU x) (by linarith [le_max_left M_U 0])
  obtain ⟨K1', hK1'_nn, hK1'_b⟩ := exists_nonneg_bound_on_Icc hf'1.continuous R
  obtain ⟨K2', hK2'_nn, hK2'_b⟩ := exists_nonneg_bound_on_Icc hf''c R
  have hMU'_nn : 0 ≤ M_U' := (abs_nonneg _).trans (hMU' 0)
  have hMU''_nn : 0 ≤ M_U'' := (abs_nonneg _).trans (hMU'' 0)
  have hφc_L2 : MemLp (fun x ↦ φc x) 2 volume :=
    (Lp.memLp (wkpValue1D 2 φ)).ae_eq (wkpValue1D_ae_eq_wkpEval1D 2 (by omega) φ)
  have hφ1c_L2 : MemLp (fun x ↦ φ1c x) 2 volume :=
    (Lp.memLp (wkpValue1D 1 (wkpDeriv1D 1 φ))).ae_eq (wkpValue1D_ae_eq_wkpEval1D 1 le_rfl _)
  have hG2_L2 : MemLp G2 2 volume := by
    have ht1 : MemLp (fun x ↦ deriv (deriv f) (φc x + U x) *
        (φ1c x ^ 2 + 2 * φ1c x * deriv U x)) 2 volume := by
      refine (hφ1c_L2.abs.const_mul (K2' * (‖φ1c‖ + 2 * M_U'))).mono'
        ((hf''c.comp (φc.continuous.add hU.continuous)).mul
          ((φ1c.continuous.pow 2).add ((continuous_const.mul φ1c.continuous).mul hU'1.continuous))
          ).aestronglyMeasurable (.of_forall fun x ↦ ?_)
      have hfac : |φ1c x ^ 2 + 2 * φ1c x * deriv U x| ≤ (‖φ1c‖ + 2 * M_U') * |φ1c x| := by
        rw [show φ1c x ^ 2 + 2 * φ1c x * deriv U x = φ1c x * (φ1c x + 2 * deriv U x) by ring,
          abs_mul, mul_comm |φ1c x|]
        refine mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans ?_) (abs_nonneg _)
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith [abs_c0_le_norm φ1c x, hMU' x]
      rw [Real.norm_eq_abs, abs_mul]
      calc _ ≤ K2' * ((‖φ1c‖ + 2 * M_U') * |φ1c x|) := by gcongr; exact hK2'_b _ (hsum_mem x)
        _ = _ := by dsimp only [Pi.abs_apply]; ring
    have ht2 : MemLp (fun x ↦ (deriv (deriv f) (φc x + U x) - deriv (deriv f) (U x)) *
        (deriv U x) ^ 2) 2 volume := by
      refine (hU'2.abs.const_mul (2 * K2' * M_U')).mono'
        (((hf''c.comp (φc.continuous.add hU.continuous)).sub (hf''c.comp hU.continuous)).mul
          (hU'1.continuous.pow 2)).aestronglyMeasurable (.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_pow, sq]
      calc _ ≤ (2 * K2') * (M_U' * |deriv U x|) := by
            gcongr
            · exact (abs_sub _ _).trans (by linarith [hK2'_b _ (hsum_mem x), hK2'_b _ (hU_mem x)])
            · exact hMU' x
        _ = _ := by dsimp only [Pi.abs_apply]; ring
    have ht3 : MemLp (fun x ↦ deriv f (φc x + U x) * φ'' x) 2 volume :=
      ((Lp.memLp (wkpIterDeriv1D 2 2 le_rfl φ)).abs.const_mul K1').mono'
        ((hf'1.continuous.comp (φc.continuous.add hU.continuous)).aestronglyMeasurable.mul
          (Lp.aestronglyMeasurable _)) (.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul_of_nonneg_right (hK1'_b _ (hsum_mem x)) (abs_nonneg _))
    have ht4 : MemLp (fun x ↦ (deriv f (φc x + U x) - deriv f (U x)) * deriv (deriv U) x)
        2 volume := by
      refine (hφc_L2.abs.const_mul (K2' * M_U'')).mono'
        (((hf'1.continuous.comp (φc.continuous.add hU.continuous)).sub
          (hf'1.continuous.comp hU.continuous)).mul (hU'1.continuous_deriv le_rfl)
          ).aestronglyMeasurable (.of_forall fun x ↦ ?_)
      have hm := abs_sub_le_of_bound_deriv hf'1 hK2'_b (hU_mem x) (hsum_mem x)
      rw [add_sub_cancel_right] at hm; rw [Real.norm_eq_abs, abs_mul]
      calc _ ≤ (K2' * |φc x|) * M_U'' := by gcongr; exact hMU'' x
        _ = _ := by dsimp only [Pi.abs_apply]; ring
    exact (((ht1.add ht2).add ht3).add ht4).ae_eq
      (.of_forall fun x ↦ by simp only [Pi.add_apply, G2]; ring)
  have hweak : HasWeakLineDerivOn (volume : Measure ℝ) ⊤ G1 G2 1 := by
    refine hasWeakLineDerivOn_of_ac_ae_deriv
      ((Lp.memLp (wkpIterDeriv1D 1 1 le_rfl w1)).ae_eq hG1_ae) hG2_L2 fun T hT ↦ ?_
    have hφ1_ac := wkpEval1D_ac_and_ae_deriv (wkpDeriv1D 1 φ) (by linarith : -T ≤ T)
    have hφU_ac := (absolutelyContinuousOnInterval_of_contDiff_one (contDiff_one_wkpEval1D φ) (-T) T
      ).prodMk (absolutelyContinuousOnInterval_of_contDiff_one hU1 (-T) T)
    have hc1 : ContDiff ℝ 1 (fun p : (ℝ × ℝ) × ℝ ↦ deriv f (p.1.1 + p.1.2) * p.2) :=
      (hf'1.comp ((contDiff_fst.comp contDiff_fst).add (contDiff_snd.comp contDiff_fst))).mul
        contDiff_snd
    have hc2 : ContDiff ℝ 1 (fun p : (ℝ × ℝ) × ℝ ↦
        (deriv f (p.1.1 + p.1.2) - deriv f p.1.2) * p.2) :=
      ((hf'1.comp ((contDiff_fst.comp contDiff_fst).add (contDiff_snd.comp contDiff_fst))).sub
        (hf'1.comp (contDiff_snd.comp contDiff_fst))).mul contDiff_snd
    refine ⟨((hφU_ac.prodMk hφ1_ac.1).comp_of_contDiffAt
        (φ := fun p : (ℝ × ℝ) × ℝ ↦ deriv f (p.1.1 + p.1.2) * p.2) (fun _ _ ↦ hc1.contDiffAt)).add
      ((hφU_ac.prodMk (absolutelyContinuousOnInterval_of_contDiff_one hU'1 (-T) T)
        ).comp_of_contDiffAt
        (φ := fun p : (ℝ × ℝ) × ℝ ↦ (deriv f (p.1.1 + p.1.2) - deriv f p.1.2) * p.2)
        (fun _ _ ↦ hc2.contDiffAt)), ?_⟩
    filter_upwards [hφ1_ac.2] with x hx hmem
    have hφ_d : HasDerivAt (fun y ↦ φc y) (φ1c x) x := hasDerivAt_wkpEval1D 1 le_rfl φ x
    have hU_d : HasDerivAt U (deriv U x) x := (hU1.differentiable one_ne_zero x).hasDerivAt
    have hf's := ((hf'1.differentiable one_ne_zero (φc x + U x)).hasDerivAt).comp x (hφ_d.add hU_d)
    have hf'u := ((hf'1.differentiable one_ne_zero (U x)).hasDerivAt).comp x hU_d
    have hφ1_d : HasDerivAt (fun y ↦ φ1c y) (φ'' x) x := by
      dsimp only [φ1c, φ'']; rw [wkpIterDeriv1D_succ_apply 1 1 le_rfl φ]; exact hx hmem
    have hcomb := (hf's.mul hφ1_d).add
      ((hf's.sub hf'u).mul (hU'1.differentiable one_ne_zero x).hasDerivAt)
    have hfun : (deriv f ∘ ((fun y ↦ φc y) + U) * (fun y ↦ φ1c y) +
        (deriv f ∘ ((fun y ↦ φc y) + U) - deriv f ∘ U) * deriv U) = G1 := by ext y; simp [G1]
    have hval : deriv (deriv f) (φc x + U x) * (φ1c x + deriv U x) * φ1c x +
        (deriv f ∘ ((fun y ↦ φc y) + U)) x * φ'' x +
        ((deriv (deriv f) (φc x + U x) * (φ1c x + deriv U x) -
            deriv (deriv f) (U x) * deriv U x) * deriv U x +
          (deriv f ∘ ((fun y ↦ φc y) + U) - deriv f ∘ U) x * deriv (deriv U) x) = G2 x := by
      simp only [Function.comp_apply, Pi.add_apply, Pi.sub_apply, G2]; ring
    rwa [hfun, hval] at hcomb
  let G2clm : ℝ → (ℝ →L[ℝ] ℝ) := fun x ↦
    ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (G2 x)
  have hG2clm_res : MemLp G2clm 2 ((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)) := by
    have hL : MemLp G2clm 2 volume := hG2_L2.norm.mono'
      ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℝ ℝ (ContinuousLinearMap.id ℝ ℝ)
        ).continuous.comp_aestronglyMeasurable hG2_L2.aestronglyMeasurable)
      (.of_forall fun x ↦ ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (G2 x)) fun y ↦ by
        change ‖y • G2 x‖ ≤ ‖G2 x‖ * ‖y‖; rw [norm_smul, mul_comm])
    simpa using hL
  have hwF : HasWeakFDerivOn (volume : Measure ℝ) ⊤ (Wkp.iteratedGradient 0 w1)
      (hG2clm_res.toLp G2clm) := by
    have hF1 := hasWeakFDerivOn_of_lineDeriv hweak (L := G2clm) fun x v ↦ by simp [G2clm]
    have h1v : G1 =ᵐ[volume] (Wkp.iteratedGradient 0 w1 : ℝ → ℝ) := hG1_ae.symm.mono fun x hx ↦ by
      rw [hx, wkpIterDeriv1D_succ_apply, wkpIterDeriv1D_zero, coeFn_wkpValue1D,
        value_wkpDeriv1D, Wkp.firstOrder_zero, ← Wkp.iteratedGradient_zero]
    exact (hF1.congr_ae (by simpa using h1v)).congr_ae_deriv
      (EventuallyEq.symm hG2clm_res.coeFn_toLp)
  let w : Wkp (volume : Measure ℝ) ⊤ 2 2 := Wkp.mk 0 w1 (hG2clm_res.toLp G2clm) hwF
  have hw_low : Wkp.lowerOrder 1 w = w1 := Wkp.lowerOrder_mk 0 w1 (hG2clm_res.toLp G2clm) hwF
  have hw_der2 : (wkpIterDeriv1D 2 2 le_rfl w : ℝ → ℝ) =ᵐ[volume] G2 := by
    have hline2 : HasWeakLineDerivOn (volume : Measure ℝ) ⊤ (wkpIterDeriv1D 1 2 (by omega) w)
        (wkpIterDeriv1D 2 2 le_rfl w) 1 := by
      rw [show wkpIterDeriv1D 1 2 (by omega) w = wkpValue1D 1 (wkpDeriv1D 1 w) by
            rw [wkpIterDeriv1D_succ_apply, wkpIterDeriv1D_zero],
          show wkpIterDeriv1D 2 2 le_rfl w = wkpValue1D 0 (wkpDeriv1D 0 (wkpDeriv1D 1 w)) by
            rw [wkpIterDeriv1D_succ_apply, wkpIterDeriv1D_succ_apply, wkpIterDeriv1D_zero]]
      exact hasWeakLineDerivOn_wkpValue1D_wkpDeriv1D 0 (wkpDeriv1D 1 w)
    have h1w : (wkpIterDeriv1D 1 2 (by omega) w : ℝ → ℝ) =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)]
        G1 := by
      simpa using (by rw [← wkpIterDeriv1D_lowerOrder 1 1 le_rfl w, hw_low]; exact hG1_ae)
    simpa using (hline2.congr_ae h1w).ae_eq hweak
  exact ⟨w, ⟨hw_low, hw_der2⟩, fun w' hw' ↦ wkpValue1D_injective 2 (by
    rw [← wkpValue1D_lowerOrder 1 w', ← wkpValue1D_lowerOrder 1 w, hw'.1, hw_low])⟩

/-- **Nemytskii composition operator on `W^{2,2}(ℝ)`**: sends `φ ∈ W^{2,2}(ℝ)` to
`x ↦ f(φ(x) + U(x)) - f(U(x))` in `W^{2,2}(ℝ)` for `f ∈ C²` and `U ∈ C²` with bounded
`U, U', U''` and `U' ∈ L²(ℝ)`. -/
def nemytskiiH2 {f U : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hU : ContDiff ℝ 2 U)
    {M_U M_U' M_U'' : ℝ} (hMU : ∀ x, |U x| ≤ M_U) (hMU' : ∀ x, |deriv U x| ≤ M_U')
    (hMU'' : ∀ x, |deriv (deriv U) x| ≤ M_U'') (hU'2 : MemLp (deriv U) 2 volume)
    (φ : Wkp (volume : Measure ℝ) ⊤ 2 2) : Wkp (volume : Measure ℝ) ⊤ 2 2 :=
  (existsUnique_nemytskiiH2 hf hU hMU hMU' hMU'' hU'2 φ).exists.choose

theorem lowerOrder_nemytskiiH2 {f U : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hU : ContDiff ℝ 2 U)
    {M_U M_U' M_U'' : ℝ} (hMU : ∀ x, |U x| ≤ M_U) (hMU' : ∀ x, |deriv U x| ≤ M_U')
    (hMU'' : ∀ x, |deriv (deriv U) x| ≤ M_U'') (hU'2 : MemLp (deriv U) 2 volume)
    (φ : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    Wkp.lowerOrder 1 (nemytskiiH2 hf hU hMU hMU' hMU'' hU'2 φ) =
      nemytskiiH1 hf (hU.of_le (by norm_num)) hMU hMU' (Wkp.lowerOrder 1 φ) :=
  (existsUnique_nemytskiiH2 hf hU hMU hMU' hMU'' hU'2 φ).exists.choose_spec.1

theorem wkpValue1D_nemytskiiH2_ae {f U : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hU : ContDiff ℝ 2 U)
    {M_U M_U' M_U'' : ℝ} (hMU : ∀ x, |U x| ≤ M_U) (hMU' : ∀ x, |deriv U x| ≤ M_U')
    (hMU'' : ∀ x, |deriv (deriv U) x| ≤ M_U'') (hU'2 : MemLp (deriv U) 2 volume)
    (φ : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    (wkpValue1D 2 (nemytskiiH2 hf hU hMU hMU' hMU'' hU'2 φ) : ℝ → ℝ) =ᵐ[volume]
      fun x ↦ f (wkpEval1D 2 (by omega) φ x + U x) - f (U x) := by
  rw [← wkpValue1D_lowerOrder 1, lowerOrder_nemytskiiH2]
  filter_upwards [wkpValue1D_nemytskiiH1_ae hf (hU.of_le (by norm_num)) hMU hMU'
    (Wkp.lowerOrder 1 φ)] with x hx
  rw [hx, wkpEval1D_lowerOrder 1 le_rfl φ]

theorem wkpIterDeriv1D_two_nemytskiiH2_ae {f U : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hU : ContDiff ℝ 2 U)
    {M_U M_U' M_U'' : ℝ} (hMU : ∀ x, |U x| ≤ M_U) (hMU' : ∀ x, |deriv U x| ≤ M_U')
    (hMU'' : ∀ x, |deriv (deriv U) x| ≤ M_U'') (hU'2 : MemLp (deriv U) 2 volume)
    (φ : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    (wkpIterDeriv1D 2 2 le_rfl (nemytskiiH2 hf hU hMU hMU' hMU'' hU'2 φ) : ℝ → ℝ) =ᵐ[volume]
      fun x ↦
        deriv (deriv f) (wkpEval1D 2 (by omega) φ x + U x) *
            (wkpEval1D 1 le_rfl (wkpDeriv1D 1 φ) x + deriv U x) ^ 2 -
          deriv (deriv f) (U x) * (deriv U x) ^ 2 +
          deriv f (wkpEval1D 2 (by omega) φ x + U x) * wkpIterDeriv1D 2 2 le_rfl φ x +
          (deriv f (wkpEval1D 2 (by omega) φ x + U x) - deriv f (U x)) * deriv (deriv U) x :=
  (existsUnique_nemytskiiH2 hf hU hMU hMU' hMU'' hU'2 φ).exists.choose_spec.2

@[simp]
theorem nemytskiiH2_zero {f U : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hU : ContDiff ℝ 2 U)
    {M_U M_U' M_U'' : ℝ} (hMU : ∀ x, |U x| ≤ M_U) (hMU' : ∀ x, |deriv U x| ≤ M_U')
    (hMU'' : ∀ x, |deriv (deriv U) x| ≤ M_U'') (hU'2 : MemLp (deriv U) 2 volume) :
    nemytskiiH2 hf hU hMU hMU' hMU'' hU'2 0 = 0 := by
  apply wkpValue1D_injective 2
  have hlow0 : Wkp.lowerOrder 1 (0 : Wkp (volume : Measure ℝ) ⊤ 2 2) = 0 := by
    rw [← Wkp.lowerOrderL_apply, map_zero]
  rw [← wkpValue1D_lowerOrder 1, lowerOrder_nemytskiiH2, hlow0, nemytskiiH1_zero, map_zero,
    map_zero]

private lemma norm_sq_wkp2_eq_lowerOrder_add_der2 (u : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    ‖u‖ ^ 2 = ‖Wkp.lowerOrder 1 u‖ ^ 2 + ‖wkpIterDeriv1D 2 2 le_rfl u‖ ^ 2 := by
  rw [norm_sq_wkp2_eq, norm_sq_wkp1_eq, wkpValue1D_lowerOrder, wkpIterDeriv1D_lowerOrder]

/-- Explicit `W^{2,2}(ℝ)` norm bound for `TauCeti.nemytskiiH2` on bounded sets `‖φ‖ ≤ M`. -/
theorem norm_nemytskiiH2_le {f U : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hU : ContDiff ℝ 2 U)
    {M_U M_U' M_U'' M K1 K2 : ℝ} (hMU : ∀ x, |U x| ≤ M_U) (hMU' : ∀ x, |deriv U x| ≤ M_U')
    (hMU'' : ∀ x, |deriv (deriv U) x| ≤ M_U'') (hU'2 : MemLp (deriv U) 2 volume)
    (hK1 : ∀ s ∈ Set.Icc (-(M + M_U)) (M + M_U), |deriv f s| ≤ K1)
    (hK2 : ∀ s ∈ Set.Icc (-(M + M_U)) (M + M_U), |deriv (deriv f) s| ≤ K2)
    {φ : Wkp (volume : Measure ℝ) ⊤ 2 2} (hφ : ‖φ‖ ≤ M) :
    ‖nemytskiiH2 hf hU hMU hMU' hMU'' hU'2 φ‖ ≤
      (3 * K1 + K2 * (2 * M + 3 * M_U' + M_U'')) * ‖φ‖ + 2 * K2 * M_U' * ‖hU'2.toLp (deriv U)‖ := by
  set Nφ := nemytskiiH2 hf hU hMU hMU' hMU'' hU'2 φ
  set φc := wkpEval1D 2 (by omega) φ
  set φ1c := wkpEval1D 1 le_rfl (wkpDeriv1D 1 φ)
  have hM_nn : 0 ≤ M := (norm_nonneg φ).trans hφ
  have hMU_nn : 0 ≤ M_U := (abs_nonneg _).trans (hMU 0)
  have hMU'_nn : 0 ≤ M_U' := (abs_nonneg _).trans (hMU' 0)
  have hMU''_nn : 0 ≤ M_U'' := (abs_nonneg _).trans (hMU'' 0)
  have hK1_nn : 0 ≤ K1 := (abs_nonneg _).trans (hK1 0 ⟨by linarith, by linarith⟩)
  have hK2_nn : 0 ≤ K2 := (abs_nonneg _).trans (hK2 0 ⟨by linarith, by linarith⟩)
  have hf'1 : ContDiff ℝ 1 (deriv f) := hf.deriv'
  have hlow_n : ‖Wkp.lowerOrder 1 Nφ‖ ≤ (2 * K1 + K2 * (M + M_U')) * ‖φ‖ := by
    rw [lowerOrder_nemytskiiH2]
    exact (norm_nemytskiiH1_le hf (hU.of_le (by norm_num)) hMU hMU' hK1 hK2
      ((Wkp.norm_lowerOrder_le 1 φ).trans hφ)).trans
      (mul_le_mul_of_nonneg_left (Wkp.norm_lowerOrder_le 1 φ) (by positivity))
  have hφ_mem (x : ℝ) : φc x + U x ∈ Set.Icc (-(M + M_U)) (M + M_U) := by
    have h1 := (abs_wkpEval1D_le_norm_wkp2 φ x).trans hφ
    exact ⟨by linarith [(abs_le.mp h1).1, (abs_le.mp (hMU x)).1],
      by linarith [(abs_le.mp h1).2, (abs_le.mp (hMU x)).2]⟩
  have hU_mem (x : ℝ) : U x ∈ Set.Icc (-(M + M_U)) (M + M_U) :=
    ⟨by linarith [(abs_le.mp (hMU x)).1], by linarith [(abs_le.mp (hMU x)).2]⟩
  have hder2_le : ‖wkpIterDeriv1D 2 2 le_rfl Nφ‖ ≤
      K2 * (M + 2 * M_U') * ‖wkpIterDeriv1D 1 2 (by omega) φ‖ +
        2 * K2 * M_U' * ‖hU'2.toLp (deriv U)‖ +
        K1 * ‖wkpIterDeriv1D 2 2 le_rfl φ‖ + K2 * M_U'' * ‖wkpValue1D 2 φ‖ := by
    refine norm_Lp_le_of_ae_le_linear_comb4
      (by positivity) (by positivity) hK1_nn (by positivity) ?_
    filter_upwards [wkpIterDeriv1D_two_nemytskiiH2_ae hf hU hMU hMU' hMU'' hU'2 φ,
      wkpValue1D_ae_eq_wkpEval1D 2 (by omega) φ,
      wkpValue1D_ae_eq_wkpEval1D 1 le_rfl (wkpDeriv1D 1 φ), hU'2.coeFn_toLp]
      with x h2 hv0 hv1 hu'
    have h1eq : (wkpIterDeriv1D 1 2 (by omega) φ : ℝ → ℝ) x = φ1c x := by
      rw [wkpIterDeriv1D_succ_apply, wkpIterDeriv1D_zero, hv1]
    rw [h2, hv0, hu', h1eq]
    have hdecomp :
        deriv (deriv f) (φc x + U x) * (φ1c x + deriv U x) ^ 2 -
          deriv (deriv f) (U x) * (deriv U x) ^ 2 +
          deriv f (φc x + U x) * wkpIterDeriv1D 2 2 le_rfl φ x +
          (deriv f (φc x + U x) - deriv f (U x)) * deriv (deriv U) x =
        deriv (deriv f) (φc x + U x) * (φ1c x * (φ1c x + 2 * deriv U x)) +
          (deriv (deriv f) (φc x + U x) - deriv (deriv f) (U x)) * (deriv U x) ^ 2 +
          deriv f (φc x + U x) * wkpIterDeriv1D 2 2 le_rfl φ x +
          (deriv f (φc x + U x) - deriv f (U x)) * deriv (deriv U) x := by ring
    rw [hdecomp]
    refine abs_add4_le ?_ ?_ ?_ ?_
    · rw [abs_mul, abs_mul]
      have hsum : |φ1c x + 2 * deriv U x| ≤ M + 2 * M_U' := (abs_add_le _ _).trans (by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith [(abs_wkpEval1D_deriv_le_norm_wkp2 φ x).trans hφ, hMU' x])
      calc _ ≤ K2 * (|φ1c x| * (M + 2 * M_U')) := by gcongr; exact hK2 _ (hφ_mem x)
        _ = _ := by ring
    · rw [abs_mul, abs_pow, sq]
      calc _ ≤ (2 * K2) * (M_U' * |deriv U x|) := by
            gcongr
            · exact (abs_sub _ _).trans (by linarith [hK2 _ (hφ_mem x), hK2 _ (hU_mem x)])
            · exact hMU' x
        _ = _ := by ring
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hK1 _ (hφ_mem x)) (abs_nonneg _)
    · rw [abs_mul]
      have hm := abs_sub_le_of_bound_deriv hf'1 hK2 (hU_mem x) (hφ_mem x)
      rw [show φc x + U x - U x = φc x by ring] at hm
      calc _ ≤ (K2 * |φc x|) * M_U'' := by gcongr; exact hMU'' x
        _ = _ := by ring
  have hcomb : ‖Nφ‖ ≤ ‖Wkp.lowerOrder 1 Nφ‖ + ‖wkpIterDeriv1D 2 2 le_rfl Nφ‖ := by
    have hsq := norm_sq_wkp2_eq_lowerOrder_add_der2 Nφ
    nlinarith [norm_nonneg Nφ, norm_nonneg (Wkp.lowerOrder 1 Nφ),
      norm_nonneg (wkpIterDeriv1D 2 2 le_rfl Nφ)]
  have hd0 : ‖wkpValue1D 2 φ‖ ≤ ‖φ‖ := by
    simpa [wkpIterDeriv1D_zero] using norm_wkpIterDeriv1D_le 0 2 (Nat.zero_le 2) φ
  have hd1 := norm_wkpIterDeriv1D_le 1 2 (by omega) φ
  have hd2 := norm_wkpIterDeriv1D_le 2 2 le_rfl φ
  have hp0 : K2 * M_U'' * ‖wkpValue1D 2 φ‖ ≤ K2 * M_U'' * ‖φ‖ := by gcongr
  have hp1 : K2 * (M + 2 * M_U') * ‖wkpIterDeriv1D 1 2 (by omega) φ‖ ≤
      K2 * (M + 2 * M_U') * ‖φ‖ := by gcongr
  have hp2 : K1 * ‖wkpIterDeriv1D 2 2 le_rfl φ‖ ≤ K1 * ‖φ‖ := by gcongr
  linarith

private lemma tendsto_Lp_of_eLpNorm_sub {v : ℕ → Lp ℝ 2 (volume : Measure ℝ)}
    {v₀ : Lp ℝ 2 (volume : Measure ℝ)} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ}
    (hF : ∀ n, (v n : ℝ → ℝ) =ᵐ[volume] F n) (hG : (v₀ : ℝ → ℝ) =ᵐ[volume] G)
    (hlim : Tendsto (fun n ↦ eLpNorm (F n - G) 2 volume) atTop (𝓝 0)) :
    Tendsto v atTop (𝓝 v₀) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have heq : ∀ n, ‖v n - v₀‖ = (eLpNorm (F n - G) 2 volume).toReal := fun n ↦ by
    rw [Lp.norm_def]; congr 1
    refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (v n) v₀, hF n, hG] with x hs h1 h2
    rw [hs, Pi.sub_apply, Pi.sub_apply, h1, h2]
  simp_rw [heq]
  simpa [Function.comp_def] using
    (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hlim

private lemma enorm_sub_le_mul_enorm {a b d : ℝ} {c : ℝ≥0} (hd : 0 ≤ d)
    (hab : |a - b| ≤ (c : ℝ) * d) : ‖a - b‖ₑ ≤ (c : ℝ≥0∞) * ‖d‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, Real.norm_eq_abs, Real.norm_of_nonneg hd,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul c.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal hab

private lemma tendsto_of_norm_sq_eq {E A B : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup A] [SeminormedAddCommGroup B] {v : ℕ → E} {v₀ : E}
    {f : ℕ → A} {f₀ : A} {g : ℕ → B} {g₀ : B}
    (hf : Tendsto f atTop (𝓝 f₀)) (hg : Tendsto g atTop (𝓝 g₀))
    (hsq : ∀ n, ‖v n - v₀‖ ^ 2 = ‖f n - f₀‖ ^ 2 + ‖g n - g₀‖ ^ 2) :
    Tendsto v atTop (𝓝 v₀) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsum : Tendsto (fun n ↦ ‖f n - f₀‖ ^ 2 + ‖g n - g₀‖ ^ 2) atTop (𝓝 0) := by
    simpa using ((tendsto_iff_norm_sub_tendsto_zero.mp hf).pow 2).add
      ((tendsto_iff_norm_sub_tendsto_zero.mp hg).pow 2)
  have hv2 : Tendsto (fun n ↦ ‖v n - v₀‖ ^ 2) atTop (𝓝 0) :=
    hsum.congr fun n ↦ (hsq n).symm
  simpa [Function.comp_def] using
    ((Real.continuous_sqrt.tendsto 0).comp hv2).congr fun n ↦ Real.sqrt_sq (norm_nonneg _)

/-- Helper showing that a `C²` background `U` whose derivative is dominated by `gU ∈ L²(ℝ)`
satisfies `MemLp (deriv U) 2 volume`. -/
theorem memLp_deriv_of_dom {U gU : ℝ → ℝ} (hU : ContDiff ℝ 2 U) (hgU : MemLp gU 2 volume)
    (hdom : ∀ x, |deriv U x| ≤ gU x) : MemLp (deriv U) 2 volume :=
  hgU.mono' (hU.continuous_deriv (by norm_num)).aestronglyMeasurable
    (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hdom x)

private lemma nemytskiiH2_B_pt_bound {X : Type*} {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {U : X → ℝ → ℝ} {M_U M_U' M_U'' M K1' K2' : ℝ}
    (hMU : ∀ t x, |U t x| ≤ M_U) (hMU' : ∀ t x, |deriv (U t) x| ≤ M_U')
    (hMU'' : ∀ t x, |deriv (deriv (U t)) x| ≤ M_U'')
    {gU : ℝ → ℝ} (hU'_dom : ∀ t x, |deriv (U t) x| ≤ gU x)
    (hK1'_b : ∀ s ∈ Set.Icc (-(M + M_U + 1)) (M + M_U + 1), |deriv f s| ≤ K1')
    (hK2'_b : ∀ s ∈ Set.Icc (-(M + M_U + 1)) (M + M_U + 1), |deriv (deriv f) s| ≤ K2')
    {φ₀ : Wkp (volume : Measure ℝ) ⊤ 2 2} (hφ0_le : ‖φ₀‖ ≤ M)
    (t : X) (ψ : Wkp (volume : Measure ℝ) ⊤ 2 2) (hψ : ‖ψ‖ ≤ M) (x : ℝ) :
    |deriv (deriv f) (wkpEval1D 2 (by omega) ψ x + U t x) *
        (wkpEval1D 1 le_rfl (wkpDeriv1D 1 φ₀) x ^ 2 +
          2 * wkpEval1D 1 le_rfl (wkpDeriv1D 1 φ₀) x * deriv (U t) x) +
      (deriv (deriv f) (wkpEval1D 2 (by omega) ψ x + U t x) -
        deriv (deriv f) (U t x)) * (deriv (U t) x) ^ 2 +
      deriv f (wkpEval1D 2 (by omega) ψ x + U t x) * wkpIterDeriv1D 2 2 le_rfl φ₀ x +
      (deriv f (wkpEval1D 2 (by omega) φ₀ x + U t x) - deriv f (U t x)) *
        deriv (deriv (U t)) x| ≤
      max (K2' * (M + 2 * M_U')) (max (2 * K2' * M_U') (max K1' (K2' * M_U''))) *
        (|wkpEval1D 1 le_rfl (wkpDeriv1D 1 φ₀) x| + |gU x| +
          |wkpIterDeriv1D 2 2 le_rfl φ₀ x| + |wkpEval1D 2 (by omega) φ₀ x|) := by
  set R : ℝ := M + M_U + 1
  set C0 : ℝ := max (K2' * (M + 2 * M_U')) (max (2 * K2' * M_U') (max K1' (K2' * M_U'')))
  set φ₀c := wkpEval1D 2 (by omega) φ₀
  set φ₀1c := wkpEval1D 1 le_rfl (wkpDeriv1D 1 φ₀)
  set φ₀'' := wkpIterDeriv1D 2 2 le_rfl φ₀
  have hM_nn : 0 ≤ M := (norm_nonneg φ₀).trans hφ0_le
  have hMU'_nn : 0 ≤ M_U' := (abs_nonneg _).trans (hMU' t 0)
  have hMU''_nn : 0 ≤ M_U'' := (abs_nonneg _).trans (hMU'' t 0)
  have hK2'_nn : 0 ≤ K2' := (abs_nonneg _).trans (hK2'_b 0
    ⟨by linarith [abs_nonneg (U t 0), hMU t 0], by linarith [abs_nonneg (U t 0), hMU t 0]⟩)
  have hmem_s (w : Wkp (volume : Measure ℝ) ⊤ 2 2) (hw : ‖w‖ ≤ M) :
      wkpEval1D 2 (by omega) w x + U t x ∈ Set.Icc (-R) R :=
    mem_Icc_add_of_abs_le ((abs_wkpEval1D_le_norm_wkp2 w x).trans hw) (hMU t x) (by linarith)
  have hmem_u : U t x ∈ Set.Icc (-R) R := mem_Icc_of_abs_le ((hMU t x).trans (by linarith))
  rw [show C0 * (|φ₀1c x| + |gU x| + |φ₀'' x| + |φ₀c x|) =
      C0 * |φ₀1c x| + C0 * |gU x| + C0 * |φ₀'' x| + C0 * |φ₀c x| by ring]
  refine abs_add4_le ?_ ?_ ?_ ?_
  · rw [show φ₀1c x ^ 2 + 2 * φ₀1c x * deriv (U t) x =
        φ₀1c x * (φ₀1c x + 2 * deriv (U t) x) by ring, abs_mul, abs_mul]
    have hsum : |φ₀1c x + 2 * deriv (U t) x| ≤ M + 2 * M_U' := (abs_add_le _ _).trans (by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [(abs_wkpEval1D_deriv_le_norm_wkp2 φ₀ x).trans hφ0_le, hMU' t x])
    calc _ ≤ K2' * (|φ₀1c x| * (M + 2 * M_U')) := by gcongr; exact hK2'_b _ (hmem_s ψ hψ)
      _ = (K2' * (M + 2 * M_U')) * |φ₀1c x| := by ring
      _ ≤ C0 * |φ₀1c x| := mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
  · rw [abs_mul, abs_pow, sq]
    have h1 : |deriv (deriv f) (wkpEval1D 2 (by omega) ψ x + U t x) -
        deriv (deriv f) (U t x)| ≤ 2 * K2' :=
      (abs_sub _ _).trans (by linarith [hK2'_b _ (hmem_s ψ hψ), hK2'_b _ hmem_u])
    have h2 : |deriv (U t) x| * |deriv (U t) x| ≤ M_U' * |gU x| :=
      mul_le_mul (hMU' t x) ((hU'_dom t x).trans (le_abs_self _)) (abs_nonneg _) hMU'_nn
    calc _ ≤ (2 * K2') * (M_U' * |gU x|) := mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = (2 * K2' * M_U') * |gU x| := by ring
      _ ≤ C0 * |gU x| := mul_le_mul_of_nonneg_right
          ((le_max_left _ _).trans (le_max_right _ _)) (abs_nonneg _)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_right ((hK1'_b _ (hmem_s ψ hψ)).trans
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))) (abs_nonneg _)
  · rw [abs_mul]
    have hm : |deriv f (φ₀c x + U t x) - deriv f (U t x)| ≤ K2' * |φ₀c x| := by
      simpa [add_sub_cancel_right] using
        abs_sub_le_of_bound_deriv hf.deriv' hK2'_b hmem_u (hmem_s φ₀ hφ0_le)
    calc _ ≤ (K2' * |φ₀c x|) * M_U'' := by gcongr; exact hMU'' t x
      _ = (K2' * M_U'') * |φ₀c x| := by ring
      _ ≤ C0 * |φ₀c x| := mul_le_mul_of_nonneg_right
          ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) (abs_nonneg _)

/-- **Joint continuity of `TauCeti.nemytskiiH2`** in `(t, φ)` for a continuously varying family of
`C²` backgrounds `U(t, x)` with uniform bounds `|U|, |U'|, |U''|` and dominated `U' ∈ L²(ℝ)`,
requiring ONLY `ContDiff ℝ 2 f`. -/
theorem continuous_nemytskiiH2_uncurry {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {U : X → ℝ → ℝ} (hU : ∀ t, ContDiff ℝ 2 (U t))
    {M_U M_U' M_U'' : ℝ} (hMU : ∀ t x, |U t x| ≤ M_U) (hMU' : ∀ t x, |deriv (U t) x| ≤ M_U')
    (hMU'' : ∀ t x, |deriv (deriv (U t)) x| ≤ M_U'')
    {gU : ℝ → ℝ} (hgU : MemLp gU 2 volume) (hU'_dom : ∀ t x, |deriv (U t) x| ≤ gU x)
    (hU_cont : ∀ x, Continuous fun t ↦ U t x)
    (hU'_cont : ∀ x, Continuous fun t ↦ deriv (U t) x)
    (hU''_cont : ∀ x, Continuous fun t ↦ deriv (deriv (U t)) x) :
    Continuous fun p : X × Wkp (volume : Measure ℝ) ⊤ 2 2 ↦
      nemytskiiH2 hf (hU p.1) (hMU p.1) (hMU' p.1) (hMU'' p.1)
        (memLp_deriv_of_dom (hU p.1) hgU (hU'_dom p.1)) p.2 := by
  have hU'2 : ∀ t, MemLp (deriv (U t)) 2 volume := fun t ↦
    memLp_deriv_of_dom (hU t) hgU (hU'_dom t)
  rw [continuous_iff_continuousAt]; rintro ⟨t₀, φ₀⟩
  refine tendsto_of_seq_tendsto fun u hu ↦ ?_
  have ht : Tendsto (fun n ↦ (u n).1) atTop (𝓝 t₀) := (continuous_fst.tendsto _).comp hu
  have hφ : Tendsto (fun n ↦ (u n).2) atTop (𝓝 φ₀) := (continuous_snd.tendsto _).comp hu
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hf'1 : ContDiff ℝ 1 (deriv f) := hf.deriv'
  have hf''c : Continuous (deriv (deriv f)) := hf'1.continuous_deriv le_rfl
  have hMU_nn : 0 ≤ M_U := (abs_nonneg _).trans (hMU t₀ 0)
  have hMU'_nn : 0 ≤ M_U' := (abs_nonneg _).trans (hMU' t₀ 0)
  have hMU''_nn : 0 ≤ M_U'' := (abs_nonneg _).trans (hMU'' t₀ 0)
  set M : ℝ := ‖φ₀‖ + 1
  set R : ℝ := M + M_U + 1
  set φ₀c := wkpEval1D 2 (by omega) φ₀
  set φ₀1c := wkpEval1D 1 le_rfl (wkpDeriv1D 1 φ₀)
  set φ₀'' := wkpIterDeriv1D 2 2 le_rfl φ₀
  have hφ0_le : ‖φ₀‖ ≤ M := by linarith
  have hbd_ev : ∀ᶠ n in atTop, ‖(u n).2‖ ≤ M := by
    filter_upwards [Metric.tendsto_nhds.mp hφ 1 zero_lt_one] with n hn
    rw [dist_eq_norm] at hn; linarith [norm_sub_norm_le (u n).2 φ₀]
  obtain ⟨K1', hK1'_nn, hK1'_b⟩ := exists_nonneg_bound_on_Icc hf'1.continuous R
  obtain ⟨K2', hK2'_nn, hK2'_b⟩ := exists_nonneg_bound_on_Icc hf''c R
  have hmem_s (t : X) (ψ : Wkp (volume : Measure ℝ) ⊤ 2 2) (hψ : ‖ψ‖ ≤ M) (x : ℝ) :
      wkpEval1D 2 (by omega) ψ x + U t x ∈ Set.Icc (-R) R :=
    mem_Icc_add_of_abs_le ((abs_wkpEval1D_le_norm_wkp2 ψ x).trans hψ) (hMU t x) (by linarith)
  have hmem_u (t : X) (x : ℝ) : U t x ∈ Set.Icc (-R) R :=
    mem_Icc_of_abs_le ((hMU t x).trans (by linarith [norm_nonneg φ₀]))
  have hφ₀c_L2 : MemLp (fun x ↦ |φ₀c x|) 2 volume :=
    ((Lp.memLp (wkpValue1D 2 φ₀)).ae_eq (wkpValue1D_ae_eq_wkpEval1D 2 (by omega) φ₀)).abs
  have hφ₀1c_L2 : MemLp (fun x ↦ |φ₀1c x|) 2 volume :=
    ((Lp.memLp (wkpValue1D 1 (wkpDeriv1D 1 φ₀))).ae_eq
      (wkpValue1D_ae_eq_wkpEval1D 1 le_rfl _)).abs
  let N : X → Wkp (volume : Measure ℝ) ⊤ 2 2 → Wkp (volume : Measure ℝ) ⊤ 2 2 :=
    fun t φ ↦ nemytskiiH2 hf (hU t) (hMU t) (hMU' t) (hMU'' t) (hU'2 t) φ
  have hlow : Tendsto (fun n ↦ Wkp.lowerOrder 1 (N (u n).1 (u n).2)) atTop
      (𝓝 (Wkp.lowerOrder 1 (N t₀ φ₀))) := by
    have h1 : Tendsto (fun n ↦ Wkp.lowerOrder 1 (N (u n).1 (u n).2) -
        Wkp.lowerOrder 1 (N (u n).1 φ₀)) atTop (𝓝 0) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero_norm' ?_ (by simpa using
        (tendsto_iff_norm_sub_tendsto_zero.mp hφ).const_mul (2 * K1' + K2' * (M + M_U')))
      filter_upwards [hbd_ev] with n hn
      rw [sub_zero, Real.norm_of_nonneg (norm_nonneg _), lowerOrder_nemytskiiH2,
        lowerOrder_nemytskiiH2]
      refine (norm_nemytskiiH1_sub_le hf ((hU (u n).1).of_le (by norm_num)) (hMU (u n).1)
        (hMU' (u n).1) (fun s hs ↦ hK1'_b s ⟨by linarith [hs.1], by linarith [hs.2]⟩)
        (fun s hs ↦ hK2'_b s ⟨by linarith [hs.1], by linarith [hs.2]⟩)
        ((Wkp.norm_lowerOrder_le 1 _).trans hn) ((Wkp.norm_lowerOrder_le 1 _).trans hφ0_le)).trans
        ?_
      rw [show Wkp.lowerOrder 1 (u n).2 - Wkp.lowerOrder 1 φ₀ = Wkp.lowerOrder 1 ((u n).2 - φ₀) by
        simp only [← Wkp.lowerOrderL_apply, map_sub]]
      exact mul_le_mul_of_nonneg_left (Wkp.norm_lowerOrder_le 1 _) (by positivity)
    have h2_0 : Tendsto (fun n ↦ wkpValue1D 1 (Wkp.lowerOrder 1 (N (u n).1 φ₀))) atTop
        (𝓝 (wkpValue1D 1 (Wkp.lowerOrder 1 (N t₀ φ₀)))) := by
      refine tendsto_Lp_of_eLpNorm_sub
        (F := fun n x ↦ f (φ₀c x + U (u n).1 x) - f (U (u n).1 x))
        (G := fun x ↦ f (φ₀c x + U t₀ x) - f (U t₀ x))
        (fun n ↦ by rw [wkpValue1D_lowerOrder 1]; exact wkpValue1D_nemytskiiH2_ae ..)
        (by rw [wkpValue1D_lowerOrder 1]; exact wkpValue1D_nemytskiiH2_ae ..) ?_
      refine tendsto_eLpNorm_sub_of_ae_tendsto ENNReal.ofNat_ne_top
        (.of_forall fun n ↦ ((hf.continuous.comp (φ₀c.continuous.add (hU (u n).1).continuous)).sub
          (hf.continuous.comp (hU (u n).1).continuous)).aestronglyMeasurable)
        hφ₀c_L2 (C := (⟨2 * K1', by positivity⟩ : ℝ≥0)) (.of_forall fun n ↦ .of_forall fun x ↦ ?_)
        (.of_forall fun x ↦ ((hf.continuous.tendsto _).comp
          (tendsto_const_nhds.add ((hU_cont x).tendsto t₀ |>.comp ht))).sub
          ((hf.continuous.tendsto _).comp ((hU_cont x).tendsto t₀ |>.comp ht)))
      refine enorm_sub_le_mul_enorm (abs_nonneg _) ?_
      have hm (t : X) : |f (φ₀c x + U t x) - f (U t x)| ≤ K1' * |φ₀c x| := by
        simpa [add_sub_cancel_right] using
          abs_sub_le_of_bound_deriv hf1 hK1'_b (hmem_u t x) (hmem_s t φ₀ hφ0_le x)
      exact (abs_sub _ _).trans (by change _ ≤ (2 * K1') * |φ₀c x|; linarith [hm (u n).1, hm t₀])
    have h2_1 : Tendsto (fun n ↦ wkpIterDeriv1D 1 1 le_rfl (Wkp.lowerOrder 1 (N (u n).1 φ₀))) atTop
        (𝓝 (wkpIterDeriv1D 1 1 le_rfl (Wkp.lowerOrder 1 (N t₀ φ₀)))) := by
      have hae (t : X) : (wkpIterDeriv1D 1 1 le_rfl (Wkp.lowerOrder 1 (N t φ₀)) : ℝ → ℝ) =ᵐ[volume]
          fun x ↦ deriv f (φ₀c x + U t x) * φ₀1c x +
            (deriv f (φ₀c x + U t x) - deriv f (U t x)) * deriv (U t) x := by
        rw [lowerOrder_nemytskiiH2]
        filter_upwards [wkpIterDeriv1D_one_nemytskiiH1_ae hf ((hU t).of_le (by norm_num)) (hMU t)
          (hMU' t) (Wkp.lowerOrder 1 φ₀),
          wkpValue1D_ae_eq_wkpEval1D 1 le_rfl (wkpDeriv1D 1 φ₀)] with x hx h1c
        rw [hx, wkpEval1D_lowerOrder, wkpIterDeriv1D_lowerOrder 1 1 le_rfl φ₀,
          wkpIterDeriv1D_succ_apply, wkpIterDeriv1D_zero, h1c]
      refine tendsto_Lp_of_eLpNorm_sub (fun n ↦ hae (u n).1) (hae t₀) ?_
      refine tendsto_eLpNorm_sub_of_ae_tendsto ENNReal.ofNat_ne_top
        (.of_forall fun n ↦
          (((hf'1.continuous.comp (φ₀c.continuous.add (hU (u n).1).continuous)).mul
            φ₀1c.continuous).add
          (((hf'1.continuous.comp (φ₀c.continuous.add (hU (u n).1).continuous)).sub
            (hf'1.continuous.comp (hU (u n).1).continuous)).mul
            ((hU (u n).1).continuous_deriv (by norm_num)))).aestronglyMeasurable)
        (hφ₀1c_L2.add hφ₀c_L2) (C := (⟨2 * max K1' (K2' * M_U'), by positivity⟩ : ℝ≥0))
        (.of_forall fun n ↦ .of_forall fun x ↦ ?_)
        (.of_forall fun x ↦
          (((hf'1.continuous.tendsto _).comp
            (tendsto_const_nhds.add ((hU_cont x).tendsto t₀ |>.comp ht))).mul tendsto_const_nhds
          ).add ((((hf'1.continuous.tendsto _).comp
            (tendsto_const_nhds.add ((hU_cont x).tendsto t₀ |>.comp ht))).sub
            ((hf'1.continuous.tendsto _).comp ((hU_cont x).tendsto t₀ |>.comp ht))).mul
            ((hU'_cont x).tendsto t₀ |>.comp ht)))
      refine enorm_sub_le_mul_enorm (add_nonneg (abs_nonneg _) (abs_nonneg _)) ?_
      have hbd (t : X) : |deriv f (φ₀c x + U t x) * φ₀1c x +
            (deriv f (φ₀c x + U t x) - deriv f (U t x)) * deriv (U t) x| ≤
          max K1' (K2' * M_U') * (|φ₀1c x| + |φ₀c x|) := by
        have hm : |deriv f (φ₀c x + U t x) - deriv f (U t x)| ≤ K2' * |φ₀c x| := by
          simpa [add_sub_cancel_right] using
            abs_sub_le_of_bound_deriv hf'1 hK2'_b (hmem_u t x) (hmem_s t φ₀ hφ0_le x)
        have ha : |deriv f (φ₀c x + U t x) * φ₀1c x| ≤ max K1' (K2' * M_U') * |φ₀1c x| := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right
            ((hK1'_b _ (hmem_s t φ₀ hφ0_le x)).trans (le_max_left _ _)) (abs_nonneg _)
        have hb : |(deriv f (φ₀c x + U t x) - deriv f (U t x)) * deriv (U t) x| ≤
            max K1' (K2' * M_U') * |φ₀c x| := by
          rw [abs_mul]
          calc _ ≤ (K2' * |φ₀c x|) * M_U' := by gcongr; exact hMU' t x
            _ = (K2' * M_U') * |φ₀c x| := by ring
            _ ≤ max K1' (K2' * M_U') * |φ₀c x| :=
                mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)
        exact (abs_add_le _ _).trans (by linarith)
      exact (abs_sub _ _).trans (by
        change _ ≤ (2 * max K1' (K2' * M_U')) * (|φ₀1c x| + |φ₀c x|)
        linarith [hbd (u n).1, hbd t₀])
    have h2 : Tendsto (fun n ↦ Wkp.lowerOrder 1 (N (u n).1 φ₀)) atTop
        (𝓝 (Wkp.lowerOrder 1 (N t₀ φ₀))) :=
      tendsto_of_norm_sq_eq h2_0 h2_1 fun n ↦ by rw [← map_sub, ← map_sub, norm_sq_wkp1_eq]
    simpa using h1.add h2
  have hder2 : Tendsto (fun n ↦ wkpIterDeriv1D 2 2 le_rfl (N (u n).1 (u n).2)) atTop
      (𝓝 (wkpIterDeriv1D 2 2 le_rfl (N t₀ φ₀))) := by
    let B : ℕ → ℝ → ℝ := fun n x ↦
      deriv (deriv f) (wkpEval1D 2 (by omega) (u n).2 x + U (u n).1 x) *
          (φ₀1c x ^ 2 + 2 * φ₀1c x * deriv (U (u n).1) x) +
        (deriv (deriv f) (wkpEval1D 2 (by omega) (u n).2 x + U (u n).1 x) -
          deriv (deriv f) (U (u n).1 x)) * (deriv (U (u n).1) x) ^ 2 +
        deriv f (wkpEval1D 2 (by omega) (u n).2 x + U (u n).1 x) * φ₀'' x +
        (deriv f (φ₀c x + U (u n).1 x) - deriv f (U (u n).1 x)) * deriv (deriv (U (u n).1)) x
    let B₀ : ℝ → ℝ := fun x ↦
      deriv (deriv f) (φ₀c x + U t₀ x) * (φ₀1c x ^ 2 + 2 * φ₀1c x * deriv (U t₀) x) +
        (deriv (deriv f) (φ₀c x + U t₀ x) - deriv (deriv f) (U t₀ x)) * (deriv (U t₀) x) ^ 2 +
        deriv f (φ₀c x + U t₀ x) * φ₀'' x +
        (deriv f (φ₀c x + U t₀ x) - deriv f (U t₀ x)) * deriv (deriv (U t₀)) x
    have hB₀_ae : (wkpIterDeriv1D 2 2 le_rfl (N t₀ φ₀) : ℝ → ℝ) =ᵐ[volume] B₀ := by
      filter_upwards [wkpIterDeriv1D_two_nemytskiiH2_ae hf (hU t₀) (hMU t₀) (hMU' t₀) (hMU'' t₀)
        (hU'2 t₀) φ₀] with x hx; rw [hx]; dsimp only [B₀, φ₀c, φ₀1c, φ₀'']; ring
    have hB_meas (n : ℕ) : AEStronglyMeasurable (B n) volume :=
      ((((hf''c.comp ((wkpEval1D 2 (by omega) (u n).2).continuous.add (hU (u n).1).continuous)).mul
          ((φ₀1c.continuous.pow 2).add ((continuous_const.mul φ₀1c.continuous).mul
            ((hU (u n).1).continuous_deriv (by norm_num))))).add
        (((hf''c.comp ((wkpEval1D 2 (by omega) (u n).2).continuous.add (hU (u n).1).continuous)).sub
          (hf''c.comp (hU (u n).1).continuous)).mul
            (((hU (u n).1).continuous_deriv (by norm_num)).pow 2))).aestronglyMeasurable.add
        ((hf'1.continuous.comp ((wkpEval1D 2 (by omega) (u n).2).continuous.add
          (hU (u n).1).continuous)).aestronglyMeasurable.mul (Lp.aestronglyMeasurable _))).add
      (((hf'1.continuous.comp (φ₀c.continuous.add (hU (u n).1).continuous)).sub
          (hf'1.continuous.comp (hU (u n).1).continuous)).mul
        (((hU (u n).1).deriv').continuous_deriv le_rfl)).aestronglyMeasurable
    have hdom_B : MemLp (fun x ↦ |φ₀1c x| + |gU x| + |φ₀'' x| + |φ₀c x|) 2 volume :=
      ((hφ₀1c_L2.add hgU.abs).add (Lp.memLp φ₀'').abs).add hφ₀c_L2
    set C0 : ℝ := max (K2' * (M + 2 * M_U')) (max (2 * K2' * M_U') (max K1' (K2' * M_U'')))
    have hC0_nn : 0 ≤ C0 := le_trans (by positivity) (le_max_left _ _)
    have hB_pt := nemytskiiH2_B_pt_bound hf hMU hMU' hMU'' hU'_dom hK1'_b hK2'_b hφ0_le
    have hB_lim : Tendsto (fun n ↦ eLpNorm (B n - B₀) 2 volume) atTop (𝓝 0) := by
      refine tendsto_eLpNorm_sub_of_ae_tendsto ENNReal.ofNat_ne_top (.of_forall hB_meas)
        hdom_B (C := (⟨2 * C0, by positivity⟩ : ℝ≥0)) ?_ (.of_forall fun x ↦ ?_)
      · filter_upwards [hbd_ev] with n hn; filter_upwards with x
        refine enorm_sub_le_mul_enorm (by positivity) ((abs_sub _ _).trans ?_)
        change _ ≤ (2 * C0) * (|φ₀1c x| + |gU x| + |φ₀'' x| + |φ₀c x|)
        dsimp only [B, B₀]; linarith [hB_pt (u n).1 (u n).2 hn x, hB_pt t₀ φ₀ hφ0_le x]
      · have heval : Tendsto (fun n ↦ wkpEval1D 2 (by omega) (u n).2 x) atTop (𝓝 (φ₀c x)) :=
          ((((BoundedContinuousFunction.evalCLM ℝ x).continuous.comp
            ZeroAtInftyContinuousMap.isometry_toBCF.continuous).comp
              (wkpEval1D 2 (by omega)).continuous).tendsto φ₀).comp hφ
        have hu0 := (hU_cont x).tendsto t₀ |>.comp ht
        have hs := heval.add hu0
        have hu' := (hU'_cont x).tendsto t₀ |>.comp ht
        have hu'' := (hU''_cont x).tendsto t₀ |>.comp ht
        exact (((((hf''c.tendsto _).comp hs).mul (tendsto_const_nhds.add
            (tendsto_const_nhds.mul hu'))).add
          ((((hf''c.tendsto _).comp hs).sub ((hf''c.tendsto _).comp hu0)).mul (hu'.pow 2))).add
          (((hf'1.continuous.tendsto _).comp hs).mul tendsto_const_nhds)).add
          ((((hf'1.continuous.tendsto _).comp (tendsto_const_nhds.add hu0)).sub
            ((hf'1.continuous.tendsto _).comp hu0)).mul hu'')
    rw [tendsto_iff_norm_sub_tendsto_zero]
    set C1 : ℝ := K2' * (2 * M + 2 * M_U') + K1' + K2' * M_U''
    refine squeeze_zero_norm' ?_ (by
      have h1 : Tendsto (fun n ↦ (eLpNorm (B n - B₀) 2 volume).toReal) atTop (𝓝 0) := by
        simpa [Function.comp_def] using
          (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hB_lim
      simpa using h1.add ((tendsto_iff_norm_sub_tendsto_zero.mp hφ).const_mul C1))
    filter_upwards [hbd_ev] with n hn
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have hB_mem : MemLp (B n - B₀) 2 volume :=
      (hdom_B.const_mul (2 * C0)).mono' ((hB_meas n).sub ((Lp.aestronglyMeasurable _).congr hB₀_ae))
        (.of_forall fun x ↦ by
          rw [Pi.sub_apply, Real.norm_eq_abs]; exact (abs_sub _ _).trans (by
            dsimp only [B, B₀]; linarith [hB_pt (u n).1 (u n).2 hn x, hB_pt t₀ φ₀ hφ0_le x]))
    set φnc := wkpEval1D 2 (by omega) (u n).2
    set φn1c := wkpEval1D 1 le_rfl (wkpDeriv1D 1 (u n).2)
    have hA_lp : ‖(wkpIterDeriv1D 2 2 le_rfl (N (u n).1 (u n).2) -
        wkpIterDeriv1D 2 2 le_rfl (N t₀ φ₀)) - hB_mem.toLp _‖ ≤
        K2' * (2 * M + 2 * M_U') * ‖wkpIterDeriv1D 1 2 (by omega) ((u n).2 - φ₀)‖ +
          K1' * ‖wkpIterDeriv1D 2 2 le_rfl ((u n).2 - φ₀)‖ +
          K2' * M_U'' * ‖wkpValue1D 2 ((u n).2 - φ₀)‖ := by
      refine norm_Lp_le_of_ae_le_linear_comb3 (by positivity) hK1'_nn (by positivity) ?_
      filter_upwards [Lp.coeFn_sub
          (wkpIterDeriv1D 2 2 le_rfl (N (u n).1 (u n).2) - wkpIterDeriv1D 2 2 le_rfl (N t₀ φ₀))
          (hB_mem.toLp _),
        Lp.coeFn_sub (wkpIterDeriv1D 2 2 le_rfl (N (u n).1 (u n).2))
          (wkpIterDeriv1D 2 2 le_rfl (N t₀ φ₀)), hB_mem.coeFn_toLp,
        wkpIterDeriv1D_two_nemytskiiH2_ae hf (hU (u n).1) (hMU (u n).1) (hMU' (u n).1)
          (hMU'' (u n).1) (hU'2 (u n).1) (u n).2, hB₀_ae,
        Lp.coeFn_sub (wkpValue1D 2 (u n).2) (wkpValue1D 2 φ₀),
        Lp.coeFn_sub (wkpIterDeriv1D 1 2 (by omega) (u n).2) (wkpIterDeriv1D 1 2 (by omega) φ₀),
        Lp.coeFn_sub (wkpIterDeriv1D 2 2 le_rfl (u n).2) (wkpIterDeriv1D 2 2 le_rfl φ₀),
        wkpValue1D_ae_eq_wkpEval1D 2 (by omega) (u n).2, wkpValue1D_ae_eq_wkpEval1D 2 (by omega) φ₀,
        wkpValue1D_ae_eq_wkpEval1D 1 le_rfl (wkpDeriv1D 1 (u n).2),
        wkpValue1D_ae_eq_wkpEval1D 1 le_rfl (wkpDeriv1D 1 φ₀)]
        with x hsub1 hsub2 hBto h2n h20 hs0 hs1 hs2 hv0n hv00 hv1n hv10
      have h1n : (wkpIterDeriv1D 1 2 (by omega) (u n).2 : ℝ → ℝ) x = φn1c x := by
        rw [wkpIterDeriv1D_succ_apply, wkpIterDeriv1D_zero, hv1n]
      have h10 : (wkpIterDeriv1D 1 2 (by omega) φ₀ : ℝ → ℝ) x = φ₀1c x := by
        rw [wkpIterDeriv1D_succ_apply, wkpIterDeriv1D_zero, hv10]
      rw [hsub1, Pi.sub_apply, hsub2, Pi.sub_apply, hBto, Pi.sub_apply, h2n, h20, map_sub, map_sub,
        map_sub, hs0, hs1, hs2, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, hv0n, hv00, h1n, h10]
      have hrew :
          (deriv (deriv f) (φnc x + U (u n).1 x) * (φn1c x + deriv (U (u n).1) x) ^ 2 -
            deriv (deriv f) (U (u n).1 x) * (deriv (U (u n).1) x) ^ 2 +
            deriv f (φnc x + U (u n).1 x) * wkpIterDeriv1D 2 2 le_rfl (u n).2 x +
            (deriv f (φnc x + U (u n).1 x) - deriv f (U (u n).1 x)) * deriv (deriv (U (u n).1)) x) -
            B₀ x - (B n x - B₀ x) =
          deriv (deriv f) (φnc x + U (u n).1 x) *
              ((φn1c x - φ₀1c x) * (φn1c x + φ₀1c x + 2 * deriv (U (u n).1) x)) +
            deriv f (φnc x + U (u n).1 x) * (wkpIterDeriv1D 2 2 le_rfl (u n).2 x - φ₀'' x) +
            (deriv f (φnc x + U (u n).1 x) - deriv f (φ₀c x + U (u n).1 x)) *
              deriv (deriv (U (u n).1)) x := by dsimp only [B, B₀, φnc, φn1c, φ₀c, φ₀1c, φ₀'']; ring
      rw [hrew]
      refine abs_add3_le ?_ ?_ ?_
      · have hsum : |φn1c x + φ₀1c x + 2 * deriv (U (u n).1) x| ≤ 2 * M + 2 * M_U' :=
          (abs_add_le _ _).trans (by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            linarith [abs_add_le (φn1c x) (φ₀1c x),
              (abs_wkpEval1D_deriv_le_norm_wkp2 (u n).2 x).trans hn,
              (abs_wkpEval1D_deriv_le_norm_wkp2 φ₀ x).trans hφ0_le, hMU' (u n).1 x])
        rw [abs_mul, abs_mul]
        calc _ ≤ K2' * (|φn1c x - φ₀1c x| * (2 * M + 2 * M_U')) := by
              gcongr; exact hK2'_b _ (hmem_s (u n).1 (u n).2 hn x)
          _ = _ := by ring
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hK1'_b _ (hmem_s (u n).1 (u n).2 hn x)) (abs_nonneg _)
      · rw [abs_mul]
        have hm := abs_sub_le_of_bound_deriv hf'1 hK2'_b (hmem_s (u n).1 φ₀ hφ0_le x)
          (hmem_s (u n).1 (u n).2 hn x)
        rw [show φnc x + U (u n).1 x - (φ₀c x + U (u n).1 x) = φnc x - φ₀c x by ring] at hm
        calc _ ≤ (K2' * |φnc x - φ₀c x|) * M_U'' := by gcongr; exact hMU'' (u n).1 x
          _ = _ := by ring
    have htri := norm_le_insert' (wkpIterDeriv1D 2 2 le_rfl (N (u n).1 (u n).2) -
      wkpIterDeriv1D 2 2 le_rfl (N t₀ φ₀)) (hB_mem.toLp _)
    have hBn_eq : ‖hB_mem.toLp _‖ = (eLpNorm (B n - B₀) 2 volume).toReal := by
      rw [Lp.norm_def, eLpNorm_congr_ae hB_mem.coeFn_toLp]
    have hp0 : K2' * M_U'' * ‖wkpValue1D 2 ((u n).2 - φ₀)‖ ≤ K2' * M_U'' * ‖(u n).2 - φ₀‖ :=
      mul_le_mul_of_nonneg_left
        (by simpa [wkpIterDeriv1D_zero] using
          norm_wkpIterDeriv1D_le 0 2 (Nat.zero_le 2) ((u n).2 - φ₀))
        (by positivity)
    have hp1 : K2' * (2 * M + 2 * M_U') * ‖wkpIterDeriv1D 1 2 (by omega) ((u n).2 - φ₀)‖ ≤
        K2' * (2 * M + 2 * M_U') * ‖(u n).2 - φ₀‖ :=
      mul_le_mul_of_nonneg_left (norm_wkpIterDeriv1D_le 1 2 (by omega) _) (by positivity)
    have hp2 : K1' * ‖wkpIterDeriv1D 2 2 le_rfl ((u n).2 - φ₀)‖ ≤ K1' * ‖(u n).2 - φ₀‖ :=
      mul_le_mul_of_nonneg_left (norm_wkpIterDeriv1D_le 2 2 le_rfl _) hK1'_nn
    dsimp only [C1]; linarith
  change Tendsto (fun n ↦ N (u n).1 (u n).2) atTop (𝓝 (N t₀ φ₀))
  exact tendsto_of_norm_sq_eq hlow hder2 fun n ↦ by
    rw [show Wkp.lowerOrder 1 (N (u n).1 (u n).2) - Wkp.lowerOrder 1 (N t₀ φ₀) =
        Wkp.lowerOrder 1 (N (u n).1 (u n).2 - N t₀ φ₀) by
          simp only [← Wkp.lowerOrderL_apply, map_sub],
      ← map_sub, norm_sq_wkp2_eq_lowerOrder_add_der2]

/-- **Continuity of `TauCeti.nemytskiiH2`** on `W^{2,2}(ℝ)` for fixed `f ∈ C²` and `U ∈ C²` with
bounded `U, U', U''` and `U' ∈ L²(ℝ)`, requiring ONLY `ContDiff ℝ 2 f`. -/
theorem continuous_nemytskiiH2 {f U : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hU : ContDiff ℝ 2 U)
    {M_U M_U' M_U'' : ℝ} (hMU : ∀ x, |U x| ≤ M_U) (hMU' : ∀ x, |deriv U x| ≤ M_U')
    (hMU'' : ∀ x, |deriv (deriv U) x| ≤ M_U'') (hU'2 : MemLp (deriv U) 2 volume) :
    Continuous (nemytskiiH2 hf hU hMU hMU' hMU'' hU'2) := by
  let g : ℝ → ℝ := fun x ↦ |deriv U x|
  have hc := continuous_nemytskiiH2_uncurry (X := Unit) hf (U := fun _ ↦ U) (fun _ ↦ hU)
    (fun _ ↦ hMU) (fun _ ↦ hMU') (fun _ ↦ hMU'') (gU := g) hU'2.abs
    (fun _ _ ↦ le_rfl) (fun _ ↦ continuous_const) (fun _ ↦ continuous_const)
    (fun _ ↦ continuous_const)
  exact (hc.comp ((continuous_const (y := ())).prodMk continuous_id)).congr fun _ ↦ rfl

/-- Constant functions have `L²(ℝ)` derivative (identically zero). -/
theorem memLp_deriv_const (u₀ : ℝ) : MemLp (deriv (fun _ : ℝ ↦ u₀)) 2 volume := by
  have h0 : deriv (fun _ : ℝ ↦ u₀) = 0 := by ext x; exact deriv_const x u₀
  rw [h0]; exact MemLp.zero

/-- Specialization of `TauCeti.nemytskiiH2` to a constant background `U = fun _ ↦ u₀`. -/
def nemytskiiH2Const {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (u₀ : ℝ)
    (φ : Wkp (volume : Measure ℝ) ⊤ 2 2) : Wkp (volume : Measure ℝ) ⊤ 2 2 :=
  nemytskiiH2 hf contDiff_const (M_U := |u₀|) (M_U' := 0) (M_U'' := 0)
    (fun _ ↦ le_rfl) (fun _ ↦ by simp) (fun _ ↦ by simp) (memLp_deriv_const u₀) φ

theorem nemytskiiH2Const_def {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (u₀ : ℝ)
    (φ : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    nemytskiiH2Const hf u₀ φ =
      nemytskiiH2 hf contDiff_const (M_U := |u₀|) (M_U' := 0) (M_U'' := 0)
        (fun _ ↦ le_rfl) (fun _ ↦ by simp) (fun _ ↦ by simp) (memLp_deriv_const u₀) φ := by
  simp only [nemytskiiH2Const]

theorem lowerOrder_nemytskiiH2Const {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (u₀ : ℝ)
    (φ : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    Wkp.lowerOrder 1 (nemytskiiH2Const hf u₀ φ) = nemytskiiH1Const hf u₀ (Wkp.lowerOrder 1 φ) :=
  lowerOrder_nemytskiiH2 hf contDiff_const _ _ _ _ φ

theorem wkpValue1D_nemytskiiH2Const_ae {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (u₀ : ℝ)
    (φ : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    (wkpValue1D 2 (nemytskiiH2Const hf u₀ φ) : ℝ → ℝ) =ᵐ[volume]
      fun x ↦ f (wkpEval1D 2 (by omega) φ x + u₀) - f u₀ :=
  wkpValue1D_nemytskiiH2_ae hf contDiff_const _ _ _ _ φ

theorem wkpIterDeriv1D_two_nemytskiiH2Const_ae {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (u₀ : ℝ)
    (φ : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    (wkpIterDeriv1D 2 2 le_rfl (nemytskiiH2Const hf u₀ φ) : ℝ → ℝ) =ᵐ[volume]
      fun x ↦ deriv (deriv f) (wkpEval1D 2 (by omega) φ x + u₀) *
          wkpEval1D 1 le_rfl (wkpDeriv1D 1 φ) x ^ 2 +
        deriv f (wkpEval1D 2 (by omega) φ x + u₀) * wkpIterDeriv1D 2 2 le_rfl φ x := by
  filter_upwards [wkpIterDeriv1D_two_nemytskiiH2_ae hf contDiff_const
    (M_U := |u₀|) (M_U' := 0) (M_U'' := 0) (fun _ ↦ le_rfl) (fun _ ↦ by simp) (fun _ ↦ by simp)
    (memLp_deriv_const u₀) φ] with x hx
  simpa [nemytskiiH2Const_def] using hx

@[simp]
theorem nemytskiiH2Const_zero {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (u₀ : ℝ) :
    nemytskiiH2Const hf u₀ 0 = 0 :=
  nemytskiiH2_zero hf contDiff_const _ _ _ _

/-- Continuity of `TauCeti.nemytskiiH2Const` on `W^{2,2}(ℝ)` using ONLY `ContDiff ℝ 2 f`. -/
theorem continuous_nemytskiiH2Const {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (u₀ : ℝ) :
    Continuous (nemytskiiH2Const hf u₀) :=
  continuous_nemytskiiH2 hf contDiff_const (M_U := |u₀|) (M_U' := 0) (M_U'' := 0)
    (fun _ ↦ le_rfl) (fun _ ↦ by simp) (fun _ ↦ by simp) (memLp_deriv_const u₀)

end TauCeti
