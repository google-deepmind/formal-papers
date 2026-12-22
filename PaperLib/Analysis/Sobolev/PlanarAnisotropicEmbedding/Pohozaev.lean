module

public import PaperLib.Analysis.Sobolev.PlanarAnisotropicEmbedding.ResolventRegularity
public import PaperLib.Analysis.Sobolev.PlanarAnisotropicEmbedding.Scaling

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Bilinear

/-!
# Pohozaev Identities for Weak Stationary KP-II Solutions

Anisotropic Pohozaev action identity and reduced Pohozaev identity for weak solutions
$u \in \mathrm{PlanarKPEnergy}$ of $-u_{xx} + D_x^{-2} u_{yy} - \lambda u = f(u)$ on $\mathbb{R}^2$
under continuous subcritical growth bounds $|f(t)| \le C_f (|t|^{q-1} + |t|^{p-1})$
($2 < q \le p < 6$; cf. Willem, *Minimax Theorems*, Ch. 7; de Bouard--Saut).

1. **Primitives and integrability**: FTC for $s \mapsto \int_0^s f(t)\,dt$ and
   $F \circ u \in L^1(\mathbb{R}^2)$.
2. **Mollification, cutoff IBP, and Pohozaev identities**: using
   $W^{(2,1)}_2 \cap C_0 \cap L^\infty$ regularity and the a.e. PDE, test against
   $(x\partial_x u + 2y\partial_y u)\psi_R$ and pass $n \to \infty$, $R \to \infty$ to get
   `pohozaev_action_identity_of_weak` and `pohozaev_identity_of_weak`:
   $\frac{2}{3}\,\mathrm{homoNormSq}(u) = \int_{\mathbb{R}^2} (f(u)u - 2F(u))\,dz$.
3. **Power nonlinearities, nonexistence, and witnesses**: specializations to $c|t|^{p-2}t$
   ($2 < p < 6$), nonexistence for $\lambda \ge 0$ or $c \le 0$, and non-vacuity/sharpness
   witnesses.

## Main declarations

* `PlanarKP.integrable_primitive_comp_val`,
  `PlanarKP.integrable_intervalIntegral_primitive_comp_val`
* `PlanarKP.pohozaev_action_identity_of_weak`, `PlanarKP.pohozaev_identity_of_weak`,
  `PlanarKP.pohozaev_identity_intervalIntegral_of_weak`
* `PlanarKP.pohozaev_identity_power_of_weak`, `PlanarKP.pohozaev_lambda_relation_power_of_weak`,
  `PlanarKP.eq_zero_of_weak_power_of_nonneg`, `PlanarKP.eq_zero_of_weak_power_nonpos`,
  `PlanarKP.pohozaev_zero_witness`, `PlanarKP.pohozaev_not_hold_without_weak_eq`

## References

* Claudianor O. Alves, Rui Ding, Chao Ji, *Existence and multiplicity of normalized solutions
  for the generalized Kadomtsev-Petviashvili equation in $\mathbb{R}^2$*, arXiv:2506.04967
  (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PlanarKP

open Filter MeasureTheory Metric Set TauCeti TauCeti.PlanarKPEnergy Topology
open scoped ContDiff Convolution ENNReal InnerProductSpace LineDeriv NNReal Real SchwartzMap
  ZeroAtInfty

local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "e₀" => EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
local notation "e₁" => EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

/-! ### Section 1: Nonlinearity Primitives and Integrability -/

section PrimitiveIntegrability

private lemma hasDerivAt_intervalIntegral_primitive {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ ∫ s in (0 : ℝ)..x, f s) (f t) t :=
  (hf.integral_hasStrictDerivAt 0 t).hasDerivAt

private lemma intervalIntegral_primitive_zero (f : ℝ → ℝ) :
    (∫ s in (0 : ℝ)..(0 : ℝ), f s) = 0 :=
  intervalIntegral.integral_same

private lemma abs_rpow_sub_one_mul_le {c t r : ℝ} (hr : 1 ≤ r) (hct : |c| ≤ |t|) (ht : t ≠ 0) :
    |c| ^ (r - 1) * |t| ≤ |t| ^ r := by
  calc |c| ^ (r - 1) * |t| ≤ |t| ^ (r - 1) * |t| := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (abs_nonneg c) hct (by linarith)) (abs_nonneg t)
    _ = |t| ^ r := by
        conv_lhs => rhs; rw [← Real.rpow_one |t|]
        rw [← Real.rpow_add (abs_pos.mpr ht)]; congr 1; ring

private lemma abs_primitive_le {f F : ℝ → ℝ} (hF : ∀ t : ℝ, HasDerivAt F (f t) t) (hF0 : F 0 = 0)
    {q p C_f : ℝ} (hq : 2 < q) (hqp : q ≤ p) (hC : 0 ≤ C_f)
    (hfb : ∀ t : ℝ, |f t| ≤ C_f * (|t| ^ (q - 1) + |t| ^ (p - 1))) (t : ℝ) :
    |F t| ≤ C_f * (|t| ^ q + |t| ^ p) := by
  have hcont : Continuous F := continuous_iff_continuousAt.mpr fun x ↦ (hF x).continuousAt
  rcases eq_or_ne t 0 with rfl | ht
  · rw [hF0, abs_zero, Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]; ring_nf; simp
  have h_mvt : ∃ c : ℝ, |c| ≤ |t| ∧ F t = f c * t := by
    rcases lt_or_gt_of_ne ht with hneg | hpos
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F f hneg hcont.continuousOn
        (fun x _ ↦ hF x)
      have hm := congrArg (· * (0 - t)) hslope.symm
      rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hneg.ne'), hF0] at hm
      exact ⟨c, by rw [abs_of_neg hneg]; exact abs_le.2 ⟨by linarith [hc.1], by linarith [hc.2]⟩,
        by linarith⟩
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F f hpos hcont.continuousOn
        (fun x _ ↦ hF x)
      have hm := congrArg (· * (t - 0)) hslope.symm
      rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hpos.ne'), hF0] at hm
      exact ⟨c, by rw [abs_of_pos hpos, abs_of_pos hc.1]; exact hc.2.le, by linarith⟩
  obtain ⟨c, hc_le, hF_eq⟩ := h_mvt; rw [hF_eq, abs_mul]
  calc |f c| * |t| ≤ C_f * (|c| ^ (q - 1) + |c| ^ (p - 1)) * |t| :=
        mul_le_mul_of_nonneg_right (hfb c) (abs_nonneg t)
    _ = C_f * (|c| ^ (q - 1) * |t| + |c| ^ (p - 1) * |t|) := by ring
    _ ≤ C_f * (|t| ^ q + |t| ^ p) := mul_le_mul_of_nonneg_left (add_le_add
        (abs_rpow_sub_one_mul_le (by linarith) hc_le ht)
        (abs_rpow_sub_one_mul_le (by linarith) hc_le ht)) hC

/-- For any `u : PlanarKPEnergy` and primitive `F` of a subcritical nonlinearity (`2 < q ≤ p < 6`)
with `F 0 = 0`, the composition `z ↦ F (u.val z)` is integrable on $\mathbb{R}^2$. -/
theorem integrable_primitive_comp_val (u : PlanarKPEnergy) {f F : ℝ → ℝ}
    (hF : ∀ t : ℝ, HasDerivAt F (f t) t) (hF0 : F 0 = 0) {q p C_f : ℝ} (hq : 2 < q) (hqp : q ≤ p)
    (hp : p < 6) (hC : 0 ≤ C_f) (hfb : ∀ t : ℝ, |f t| ≤ C_f * (|t| ^ (q - 1) + |t| ^ (p - 1))) :
    Integrable (fun z : E₂ ↦ F (u.val z)) (volume : Measure E₂) :=
  ((((exists_integral_abs_rpow_le_of_two_le_le_six hq.le
    (hqp.trans_lt hp).le).choose_spec.2 u).1.add ((exists_integral_abs_rpow_le_of_two_le_le_six
      (hq.trans_le hqp).le hp.le).choose_spec.2 u).1).const_mul C_f).mono'
    ((continuous_iff_continuousAt.mpr fun x ↦ (hF x).continuousAt).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable u.val)) (.of_forall fun z ↦ by
      simpa only [Pi.add_apply, Real.norm_eq_abs] using abs_primitive_le hF hF0 hq hqp hC hfb _)

/-- Integrability of `z ↦ ∫ s in (0 : ℝ)..u.val z, f s` for any `u : PlanarKPEnergy` under
continuous subcritical growth assumptions (`2 < q ≤ p < 6`). -/
theorem integrable_intervalIntegral_primitive_comp_val (u : PlanarKPEnergy) {f : ℝ → ℝ}
    (hf : Continuous f) {q p C_f : ℝ} (hq : 2 < q) (hqp : q ≤ p) (hp : p < 6) (hC : 0 ≤ C_f)
    (hfb : ∀ t : ℝ, |f t| ≤ C_f * (|t| ^ (q - 1) + |t| ^ (p - 1))) :
    Integrable (fun z : E₂ ↦ ∫ s in (0 : ℝ)..u.val z, f s) (volume : Measure E₂) :=
  integrable_primitive_comp_val u (hasDerivAt_intervalIntegral_primitive hf)
    (intervalIntegral_primitive_zero f) hq hqp hp hC hfb

end PrimitiveIntegrability
/-! ### Section 2: Mollification Derivatives and Cutoff Integration by Parts -/
section MollificationAndIBP

private noncomputable abbrev kpBump (n : ℕ) : ContDiffBump (0 : E₂) :=
  ContDiffBump.shrinking one_pos n

private abbrev kpMoll (n : ℕ) (g : E₂ → ℝ) : E₂ → ℝ :=
  (kpBump n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g

private lemma lsmul_flip_eq :
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip =
      ContinuousLinearMap.lsmul ℝ ℝ := by ext; simp

private lemma convolution_normedBump_contDiff (ρ : ContDiffBump (0 : E₂)) {g : E₂ → ℝ}
    (hg : MemLp g 2 (volume : Measure E₂)) :
    ContDiff ℝ ∞ (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) :=
  ρ.hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
    (contDiff_infty.2 fun n ↦ ρ.contDiff_normed (n := n)) (hg.locallyIntegrable one_le_two)

private lemma fderiv_convolution_normedBump_of_weak (ρ : ContDiffBump (0 : E₂)) {a b : E₂ → ℝ}
    (ha : LocallyIntegrable a (volume : Measure E₂)) (v : E₂)
    (hab : ∀ (φ : E₂ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ w : E₂, a w * fderiv ℝ φ w v = -∫ w : E₂, b w * φ w) (z : E₂) :
    fderiv ℝ (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] a) z v =
      (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] b) z := by
  let g := ρ.normed volume
  have hga : (g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] a) =
      a ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g := by rw [← convolution_flip, lsmul_flip_eq]
  have hgb : (g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] b) =
      b ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g := by rw [← convolution_flip, lsmul_flip_eq]
  rw [hga, ρ.hasCompactSupport_normed.fderiv_convolution_right_apply _ ha
      (ρ.contDiff_normed (n := (1 : ℕ∞))) z v, hgb, convolution_def, convolution_def]
  let φ : E₂ → ℝ := fun w ↦ g (z - w)
  have hg_inf : ContDiff ℝ ∞ g := contDiff_infty.2 fun n ↦ ρ.contDiff_normed (n := n)
  have hφ : ContDiff ℝ ∞ φ := hg_inf.comp (contDiff_const.sub contDiff_id)
  have hφc : HasCompactSupport φ :=
    ρ.hasCompactSupport_normed.comp_homeomorph (Homeomorph.subLeft z)
  have hd (w : E₂) : fderiv ℝ φ w v = -fderiv ℝ g (z - w) v := by
    have hc := (hg_inf.differentiable (by simp) (z - w)).hasFDerivAt.comp w
      ((hasFDerivAt_const z w).sub (hasFDerivAt_id w))
    simpa [φ, Function.comp_def] using congrArg (fun L : E₂ →L[ℝ] ℝ ↦ L v) hc.fderiv
  calc ∫ w : E₂, a w * fderiv ℝ g (z - w) v = -∫ w : E₂, a w * fderiv ℝ φ w v := by
          rw [← integral_neg]; exact integral_congr_ae (.of_forall fun w ↦ by
            dsimp only; rw [hd w]; ring)
    _ = ∫ w : E₂, b w * φ w := by rw [hab φ hφ hφc, neg_neg]
    _ = ∫ w : E₂, (ContinuousLinearMap.lsmul ℝ ℝ (b w)) (g (z - w)) := by simp [φ]

private lemma fderiv_convolution_normedBump_dx_val (ρ : ContDiffBump (0 : E₂))
    (u : PlanarKPEnergy) (z : E₂) :
    fderiv ℝ (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u.val) z e₀ =
      (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u.dx) z :=
  fderiv_convolution_normedBump_of_weak ρ ((Lp.memLp u.val).locallyIntegrable one_le_two) e₀
    (fun φ hφ hφc ↦ by
      let φs : 𝓢(E₂, ℝ) := hφc.toSchwartzMap hφ
      have hφ_coe : (φs : E₂ → ℝ) = φ := funext (hφc.toSchwartzMap_toFun hφ)
      have hd : ∀ w : E₂, fderiv ℝ φ w e₀ = ∂_{e₀} φs w := fun w ↦ by
        rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, hφ_coe]
      simp_rw [hd, ← hφ_coe]; linarith [integral_dx_mul_schwartz u φs]) z

private lemma fderiv_convolution_normedBump_dx_dx (ρ : ContDiffBump (0 : E₂))
    (u : PlanarKPEnergy) {uxx uy : Lp ℝ 2 (volume : Measure E₂)}
    (hMem : TauCeti.MemAnisoW21 2 u.val uxx uy) (z : E₂) :
    fderiv ℝ (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u.dx) z e₀ =
      (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] uxx) z :=
  fderiv_convolution_normedBump_of_weak ρ ((Lp.memLp u.dx).locallyIntegrable one_le_two) e₀
    (fun φ hφ hφc ↦ by
      let φs : 𝓢(E₂, ℝ) := hφc.toSchwartzMap hφ
      have hφ_coe : (φs : E₂ → ℝ) = φ := funext (hφc.toSchwartzMap_toFun hφ)
      have hd : ∀ w : E₂, fderiv ℝ φ w e₀ = ∂_{e₀} φs w := fun w ↦ by
        rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, hφ_coe]
      have hlhs : (fun w : E₂ ↦ u.dx w * fderiv ℝ φ w e₀) = fun w ↦ u.dx w * ∂_{e₀} φs w :=
        funext fun w ↦ by rw [hd w]
      have hrhs : (fun w : E₂ ↦ u.val w * fderiv ℝ (fun t ↦ fderiv ℝ φ t e₀) w e₀) =
          fun w ↦ u.val w * ∂_{e₀} (∂_{e₀} φs) w := funext fun w ↦ by
        rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]; simp_rw [hd]
      rw [show ∫ w : E₂, u.dx w * fderiv ℝ φ w e₀ =
          -∫ w : E₂, u.val w * fderiv ℝ (fun t ↦ fderiv ℝ φ t e₀) w e₀ by
        rw [hlhs, hrhs, integral_dx_mul_schwartz u (∂_{e₀} φs)], hMem.integral_mul_xx hφ hφc]) z

private lemma fderiv_convolution_normedBump_wzz_eq (ρ : ContDiffBump (0 : E₂)) {wzz w₀ : E₂ → ℝ}
    (hwzz : LocallyIntegrable wzz (volume : Measure E₂))
    (hw₀ : LocallyIntegrable w₀ (volume : Measure E₂))
    (hpair : ∀ φ : 𝓢(E₂, ℝ), ∫ z : E₂, wzz z * ∂_{e₀} φ z = ∫ z : E₂, w₀ z * ∂_{e₁} φ z)
    (z : E₂) :
    fderiv ℝ (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] wzz) z e₀ =
      fderiv ℝ (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w₀) z e₁ := by
  let g := ρ.normed volume
  have hgz : (g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] wzz) =
      wzz ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g := by rw [← convolution_flip, lsmul_flip_eq]
  have hgw : (g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w₀) =
      w₀ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g := by rw [← convolution_flip, lsmul_flip_eq]
  rw [hgz, hgw, ρ.hasCompactSupport_normed.fderiv_convolution_right_apply _ hwzz
      (ρ.contDiff_normed (n := (1 : ℕ∞))) z e₀,
    ρ.hasCompactSupport_normed.fderiv_convolution_right_apply _ hw₀
      (ρ.contDiff_normed (n := (1 : ℕ∞))) z e₁, convolution_def, convolution_def]
  let φ : E₂ → ℝ := fun w ↦ g (z - w)
  have hg_inf : ContDiff ℝ ∞ g := contDiff_infty.2 fun n ↦ ρ.contDiff_normed (n := n)
  let φs : 𝓢(E₂, ℝ) := (ρ.hasCompactSupport_normed.comp_homeomorph
    (Homeomorph.subLeft z)).toSchwartzMap (hg_inf.comp (contDiff_const.sub contDiff_id))
  have hφ_coe : (φs : E₂ → ℝ) = φ := funext
    ((ρ.hasCompactSupport_normed.comp_homeomorph (Homeomorph.subLeft z)).toSchwartzMap_toFun _)
  have hd (v w : E₂) : fderiv ℝ g (z - w) v = -∂_{v} φs w := by
    have hc := (hg_inf.differentiable (by simp) (z - w)).hasFDerivAt.comp w
      ((hasFDerivAt_const z w).sub (hasFDerivAt_id w))
    have hfd : fderiv ℝ φ w v = -fderiv ℝ g (z - w) v := by
      simpa [φ, Function.comp_def] using congrArg (fun L : E₂ →L[ℝ] ℝ ↦ L v) hc.fderiv
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, hφ_coe]; linarith
  calc ∫ w : E₂, (ContinuousLinearMap.lsmul ℝ ℝ (wzz w)) (fderiv ℝ g (z - w) e₀)
      = -∫ w : E₂, wzz w * ∂_{e₀} φs w := by
          rw [← integral_neg]; exact integral_congr_ae (.of_forall fun w ↦ by
            simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, hd]; ring)
    _ = -∫ w : E₂, w₀ w * ∂_{e₁} φs w := by rw [hpair φs]
    _ = ∫ w : E₂, (ContinuousLinearMap.lsmul ℝ ℝ (w₀ w)) (fderiv ℝ g (z - w) e₁) := by
          rw [← integral_neg]; exact integral_congr_ae (.of_forall fun w ↦ by
            simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, hd]; ring)

private lemma fderiv_mul_apply {a b : E₂ → ℝ} (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b)
    (z v : E₂) :
    fderiv ℝ (fun w ↦ a w * b w) z v = a z * fderiv ℝ b z v + fderiv ℝ a z v * b z := by
  rw [fderiv_fun_mul (ha.differentiable one_ne_zero z) (hb.differentiable one_ne_zero z)]
  simp only [add_apply, smul_apply, smul_eq_mul]; ring

private lemma fderiv_const_mul_apply (c : ℝ) {a : E₂ → ℝ} (ha : ContDiff ℝ 1 a) (z v : E₂) :
    fderiv ℝ (fun w ↦ c * a w) z v = c * fderiv ℝ a z v := by
  simpa [smul_eq_mul] using congrArg (fun L : E₂ →L[ℝ] ℝ ↦ L v)
    ((ha.differentiable one_ne_zero z).hasFDerivAt.const_mul c).fderiv

private lemma fderiv_coord_apply (i : Fin 2) (z v : E₂) :
    fderiv ℝ (fun w : E₂ ↦ w i) z v = v i := by
  simpa using congrArg (fun L : E₂ →L[ℝ] ℝ ↦ L v)
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).hasFDerivAt.fderiv

private lemma hasCompactSupport_dir {a : E₂ → ℝ} (ha : HasCompactSupport a) (v : E₂) :
    HasCompactSupport (fun w ↦ fderiv ℝ a w v) :=
  (ha.fderiv ℝ).comp_left (g := fun A : E₂ →L[ℝ] ℝ ↦ A v) (by simp)

private lemma integral_mul_fderiv_eq_neg_of_hasCompactSupport {a b : E₂ → ℝ}
    (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b) (hc : HasCompactSupport a ∨ HasCompactSupport b)
    (v : E₂) : ∫ z : E₂, a z * fderiv ℝ b z v = -∫ z : E₂, fderiv ℝ a z v * b z :=
  integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((((ha.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
      hb.continuous).integrable_of_hasCompactSupport
      (hc.elim (fun h ↦ (hasCompactSupport_dir h v).mul_right) fun h ↦ h.mul_left))
    ((ha.continuous.mul ((hb.continuous_fderiv one_ne_zero).clm_apply
      continuous_const)).integrable_of_hasCompactSupport
      (hc.elim (fun h ↦ h.mul_right) fun h ↦ (hasCompactSupport_dir h v).mul_left))
    ((ha.continuous.mul hb.continuous).integrable_of_hasCompactSupport
      (hc.elim (fun h ↦ h.mul_right) fun h ↦ h.mul_left))
    (fun z _ ↦ ha.differentiable one_ne_zero z) (fun z _ ↦ hb.differentiable one_ne_zero z)

private lemma integral_mul_mul_fderiv_eq_neg_half {a u : E₂ → ℝ}
    (ha : ContDiff ℝ 1 a) (hu : ContDiff ℝ 1 u) (hca : HasCompactSupport a) (v : E₂) :
    ∫ z : E₂, (a z * u z) * fderiv ℝ u z v = -(1 / 2 : ℝ) * ∫ z : E₂, fderiv ℝ a z v * u z ^ 2 := by
  have hac := ha.continuous; have huc := hu.continuous
  have hud : Continuous (fun z : E₂ ↦ fderiv ℝ u z v) :=
    (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have had : Continuous (fun z : E₂ ↦ fderiv ℝ a z v) :=
    (ha.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hibp := integral_mul_fderiv_eq_neg_of_hasCompactSupport
    (ha.mul hu) hu (Or.inl hca.mul_right) v
  rw [show (fun z : E₂ ↦ fderiv ℝ (fun w ↦ a w * u w) z v * u z) =
      fun z ↦ (a z * u z) * fderiv ℝ u z v + fderiv ℝ a z v * u z ^ 2 from
      funext fun z ↦ by rw [fderiv_mul_apply ha hu]; ring,
    integral_add ((by fun_prop : Continuous fun z ↦ (a z * u z) * fderiv ℝ u z v)
        |>.integrable_of_hasCompactSupport hca.mul_right.mul_right)
      ((by fun_prop : Continuous fun z ↦ fderiv ℝ a z v * u z ^ 2)
        |>.integrable_of_hasCompactSupport (hasCompactSupport_dir hca v).mul_right)] at hibp
  linarith

private noncomputable def kpCutoffBump : ContDiffBump (0 : E₂) := ⟨1, 2, one_pos, one_lt_two⟩

private def kpRadialCutoff (R : ℝ) (z : E₂) : ℝ := kpCutoffBump (R⁻¹ • z)

private lemma kpRadialCutoff_contDiff (R : ℝ) : ContDiff ℝ ∞ (kpRadialCutoff R) :=
  kpCutoffBump.contDiff.comp (contDiff_id.const_smul R⁻¹)

private lemma kpRadialCutoff_hasCompactSupport {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (kpRadialCutoff R) :=
  kpCutoffBump.hasCompactSupport.comp_smul (inv_ne_zero hR.ne')

private lemma kpRadialCutoff_nonneg (R : ℝ) (z : E₂) : 0 ≤ kpRadialCutoff R z := kpCutoffBump.nonneg

private lemma kpRadialCutoff_le_one (R : ℝ) (z : E₂) : kpRadialCutoff R z ≤ 1 := kpCutoffBump.le_one

private lemma kpRadialCutoff_eq_one {R : ℝ} (hR : 0 < R) {z : E₂} (hz : ‖z‖ ≤ R) :
    kpRadialCutoff R z = 1 := by
  refine kpCutoffBump.one_of_mem_closedBall ?_
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hR)]
  change R⁻¹ * ‖z‖ ≤ 1; rw [← div_eq_inv_mul, div_le_one hR]; exact hz

private lemma kpRadialCutoff_eq_zero {R : ℝ} (hR : 0 < R) {z : E₂} (hz : 2 * R ≤ ‖z‖) :
    kpRadialCutoff R z = 0 := by
  refine Function.notMem_support.mp ?_; change R⁻¹ • z ∉ Function.support kpCutoffBump
  rw [kpCutoffBump.support_eq, mem_ball_zero_iff, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.2 hR), not_lt]
  change (2 : ℝ) ≤ R⁻¹ * ‖z‖; rw [← div_eq_inv_mul, le_div_iff₀ hR]; linarith

private lemma fderiv_kpRadialCutoff_eq_zero_of_lt {R : ℝ} (hR : 0 < R) {z : E₂} (hz : ‖z‖ < R) :
    fderiv ℝ (kpRadialCutoff R) z = 0 :=
  (HasFDerivAt.congr_of_eventuallyEq (hasFDerivAt_const (1 : ℝ) z)
    (by filter_upwards [ball_mem_nhds z (sub_pos.mpr hz)] with w hw
        have h1 : ‖w‖ - ‖z‖ ≤ dist w z := by rw [dist_eq_norm]; exact norm_sub_norm_le w z
        exact kpRadialCutoff_eq_one hR (by linarith [mem_ball.mp hw]))).fderiv

private lemma fderiv_kpRadialCutoff_eq_zero_of_gt {R : ℝ} (hR : 0 < R) {z : E₂} (hz : 2 * R < ‖z‖) :
    fderiv ℝ (kpRadialCutoff R) z = 0 :=
  (HasFDerivAt.congr_of_eventuallyEq (hasFDerivAt_const (0 : ℝ) z)
    (by filter_upwards [ball_mem_nhds z (sub_pos.mpr hz)] with w hw
        have h1 : ‖z‖ - ‖w‖ ≤ dist w z := by
          rw [dist_eq_norm, norm_sub_rev]; exact norm_sub_norm_le z w
        exact kpRadialCutoff_eq_zero hR (by linarith [mem_ball.mp hw]))).fderiv

private lemma fderiv_kpRadialCutoff_apply (R : ℝ) (z v : E₂) :
    fderiv ℝ (kpRadialCutoff R) z v = R⁻¹ * fderiv ℝ kpCutoffBump (R⁻¹ • z) v := by
  change fderiv ℝ (fun w : E₂ ↦ kpCutoffBump (R⁻¹ • w)) z v = _
  have h2 := ((kpCutoffBump.contDiff (n := 1)).differentiable one_ne_zero
    (R⁻¹ • z)).hasFDerivAt.comp z ((hasFDerivAt_id z).const_smul R⁻¹)
  simpa [Function.comp_def, map_smul, smul_eq_mul] using
    congrArg (fun L : E₂ →L[ℝ] ℝ ↦ L v) h2.fderiv

private lemma exists_bound_fderiv_kpCutoffBump :
    ∃ M > 0, ∀ w : E₂, ‖fderiv ℝ kpCutoffBump w‖ ≤ M := by
  obtain ⟨M₀, hM₀⟩ := ((kpCutoffBump.contDiff (n := 1)).continuous_fderiv
    one_ne_zero).norm.bddAbove_range_of_hasCompactSupport
    (kpCutoffBump.hasCompactSupport.fderiv ℝ).norm
  exact ⟨max M₀ 1, lt_of_lt_of_le one_pos (le_max_right _ _),
    fun w ↦ (hM₀ (mem_range_self w)).trans (le_max_left _ _)⟩

private lemma tendsto_kpRadialCutoff_one (z : E₂) :
    Tendsto (fun R : ℝ ↦ kpRadialCutoff R z) atTop (𝓝 1) :=
  tendsto_const_nhds.congr' (eventually_atTop.2 ⟨max 1 ‖z‖, fun R hR ↦
    (kpRadialCutoff_eq_one (R := R) (lt_of_lt_of_le one_pos ((le_max_left _ _).trans hR))
      ((le_max_right _ _).trans hR)).symm⟩)

private lemma tendsto_fderiv_kpRadialCutoff_zero (z v : E₂) :
    Tendsto (fun R : ℝ ↦ fderiv ℝ (kpRadialCutoff R) z v) atTop (𝓝 0) :=
  tendsto_const_nhds.congr' (eventually_atTop.2 ⟨‖z‖ + 1, fun R hR ↦ by
    dsimp only; rw [fderiv_kpRadialCutoff_eq_zero_of_lt (by linarith [norm_nonneg z])
      (by linarith), zero_apply]⟩)

private lemma smooth_cutoff_pohozaev_eq
    {u ux w uxx uy wzz h ψ : E₂ → ℝ} (lambda_ : ℝ)
    (hu : ContDiff ℝ ∞ u) (hux : ContDiff ℝ ∞ ux) (hw : ContDiff ℝ ∞ w)
    (huxx : ContDiff ℝ ∞ uxx) (huy : ContDiff ℝ ∞ uy) (hwzz : ContDiff ℝ ∞ wzz)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hdu_x : ∀ z, fderiv ℝ u z e₀ = ux z) (hdu_y : ∀ z, fderiv ℝ u z e₁ = uy z)
    (hdux_x : ∀ z, fderiv ℝ ux z e₀ = uxx z) (hdw_x : ∀ z, fderiv ℝ w z e₀ = uy z)
    (hdwzz_x : ∀ z, fderiv ℝ wzz z e₀ = fderiv ℝ w z e₁)
    (hpde : ∀ z, -uxx z + wzz z - lambda_ * u z = h z) :
    -(1 / 2 : ℝ) * (∫ z : E₂, ux z ^ 2 * ψ z) + (1 / 2 : ℝ) * (∫ z : E₂, w z ^ 2 * ψ z) -
        (∫ z : E₂, wzz z * u z * ψ z) + (3 * lambda_ / 2) * (∫ z : E₂, u z ^ 2 * ψ z) +
        (1 / 2 : ℝ) * (∫ z : E₂, ux z ^ 2 * (z 0 * fderiv ℝ ψ z e₀)) -
        (∫ z : E₂, ux z ^ 2 * (z 1 * fderiv ℝ ψ z e₁)) +
        2 * (∫ z : E₂, ux z * uy z * (z 1 * fderiv ℝ ψ z e₀)) -
        (1 / 2 : ℝ) * (∫ z : E₂, w z ^ 2 * (z 0 * fderiv ℝ ψ z e₀)) +
        (∫ z : E₂, w z * u z * (z 0 * fderiv ℝ ψ z e₁)) -
        (∫ z : E₂, wzz z * u z * (z 0 * fderiv ℝ ψ z e₀)) +
        (∫ z : E₂, w z ^ 2 * (z 1 * fderiv ℝ ψ z e₁)) -
        2 * (∫ z : E₂, wzz z * w z * (z 1 * fderiv ℝ ψ z e₀)) +
        (lambda_ / 2) * (∫ z : E₂, u z ^ 2 * (z 0 * fderiv ℝ ψ z e₀)) +
        lambda_ * (∫ z : E₂, u z ^ 2 * (z 1 * fderiv ℝ ψ z e₁)) =
      ∫ z : E₂, h z * (z 0 * ux z + 2 * z 1 * uy z) * ψ z := by
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by simp)
  have hux1 : ContDiff ℝ 1 ux := hux.of_le (by simp)
  have hw1 : ContDiff ℝ 1 w := hw.of_le (by simp)
  have huy1 : ContDiff ℝ 1 uy := huy.of_le (by simp)
  have hwzz1 : ContDiff ℝ 1 wzz := hwzz.of_le (by simp)
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
  have huc := hu1.continuous; have huxc := hux1.continuous; have hwc := hw1.continuous
  have huxxc := huxx.continuous; have huyc := huy1.continuous; have hwzzc := hwzz1.continuous
  have hψc0 := hψ1.continuous
  have hc0 : ContDiff ℝ 1 (fun z : E₂ ↦ z 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff
  have hc1 : ContDiff ℝ 1 (fun z : E₂ ↦ z 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff
  have hz0ψ := hc0.mul hψ1; have hz1ψ := (contDiff_const (c := (2 : ℝ)).mul hc1).mul hψ1
  have hcz0ψ : HasCompactSupport (fun z : E₂ ↦ z 0 * ψ z) := hψc.mul_left
  have hcz1ψ : HasCompactSupport (fun z : E₂ ↦ 2 * z 1 * ψ z) := hψc.mul_left
  have hψdx : Continuous (fun z : E₂ ↦ fderiv ℝ ψ z e₀) :=
    (hψ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hψdy : Continuous (fun z : E₂ ↦ fderiv ℝ ψ z e₁) :=
    (hψ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hwdy : Continuous (fun z : E₂ ↦ fderiv ℝ w z e₁) :=
    (hw1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have huxdy : Continuous (fun z : E₂ ↦ fderiv ℝ ux z e₁) :=
    (hux1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hd_z0ψ (z : E₂) : fderiv ℝ (fun t : E₂ ↦ t 0 * ψ t) z e₀ = ψ z + z 0 * fderiv ℝ ψ z e₀ := by
    rw [fderiv_mul_apply hc0 hψ1 z e₀, fderiv_coord_apply]; simp; ring
  have hd_z0ψ_y (z : E₂) : fderiv ℝ (fun t : E₂ ↦ t 0 * ψ t) z e₁ = z 0 * fderiv ℝ ψ z e₁ := by
    rw [fderiv_mul_apply hc0 hψ1 z e₁, fderiv_coord_apply]; simp
  have hd_z1ψ_x (z : E₂) : fderiv ℝ (fun t : E₂ ↦ 2 * t 1 * ψ t) z e₀ =
      2 * z 1 * fderiv ℝ ψ z e₀ := by
    rw [fderiv_mul_apply (contDiff_const.mul hc1) hψ1 z e₀, fderiv_const_mul_apply 2 hc1,
      fderiv_coord_apply]; simp
  have hd_z1ψ_y (z : E₂) : fderiv ℝ (fun t : E₂ ↦ 2 * t 1 * ψ t) z e₁ =
      2 * ψ z + 2 * z 1 * fderiv ℝ ψ z e₁ := by
    rw [fderiv_mul_apply (contDiff_const.mul hc1) hψ1 z e₁, fderiv_const_mul_apply 2 hc1,
      fderiv_coord_apply]; simp; ring
  have hi_cs {g : E₂ → ℝ} (hc : Continuous g) (hs : HasCompactSupport g) : Integrable g volume :=
    hc.integrable_of_hasCompactSupport hs
  have hhalf_x (a : E₂ → ℝ) (ha : ContDiff ℝ 1 a) :
      ∫ z : E₂, (z 0 * ψ z * a z) * fderiv ℝ a z e₀ = -(1 / 2 : ℝ) * (∫ z : E₂, a z ^ 2 * ψ z) -
        (1 / 2 : ℝ) * (∫ z : E₂, a z ^ 2 * (z 0 * fderiv ℝ ψ z e₀)) := by
    have hac := ha.continuous
    rw [integral_mul_mul_fderiv_eq_neg_half hz0ψ ha hcz0ψ e₀]; simp_rw [hd_z0ψ, add_mul]
    rw [integral_add (hi_cs (by fun_prop : Continuous fun z ↦ ψ z * a z ^ 2) hψc.mul_right)
        (hi_cs (by fun_prop : Continuous fun z ↦ z 0 * fderiv ℝ ψ z e₀ * a z ^ 2)
          (hasCompactSupport_dir hψc e₀).mul_left.mul_right),
      show ∫ z : E₂, ψ z * a z ^ 2 = ∫ z : E₂, a z ^ 2 * ψ z from
        integral_congr_ae (.of_forall fun z ↦ by ring),
      show ∫ z : E₂, z 0 * fderiv ℝ ψ z e₀ * a z ^ 2 = ∫ z : E₂, a z ^ 2 * (z 0 * fderiv ℝ ψ z e₀)
        from integral_congr_ae (.of_forall fun z ↦ by ring)]; ring
  have hhalf_y (a : E₂ → ℝ) (ha : ContDiff ℝ 1 a) :
      ∫ z : E₂, (2 * z 1 * ψ z * a z) * fderiv ℝ a z e₁ = -(∫ z : E₂, a z ^ 2 * ψ z) -
        (∫ z : E₂, a z ^ 2 * (z 1 * fderiv ℝ ψ z e₁)) := by
    have hac := ha.continuous
    rw [integral_mul_mul_fderiv_eq_neg_half hz1ψ ha hcz1ψ e₁]; simp_rw [hd_z1ψ_y, add_mul]
    rw [integral_add (hi_cs (by fun_prop : Continuous fun z ↦ 2 * ψ z * a z ^ 2)
        hψc.mul_left.mul_right) (hi_cs (by fun_prop : Continuous fun z ↦
        2 * z 1 * fderiv ℝ ψ z e₁ * a z ^ 2) (hasCompactSupport_dir hψc e₁).mul_left.mul_right),
      show ∫ z : E₂, 2 * ψ z * a z ^ 2 = 2 * ∫ z : E₂, a z ^ 2 * ψ z by
        rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun z ↦ by ring),
      show ∫ z : E₂, 2 * z 1 * fderiv ℝ ψ z e₁ * a z ^ 2 = 2 * ∫ z : E₂, a z ^ 2 *
        (z 1 * fderiv ℝ ψ z e₁) by
        rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun z ↦ by ring)]; ring
  have hduy_x (z : E₂) : fderiv ℝ uy z e₀ = fderiv ℝ ux z e₁ := by
    rw [show uy = fun t ↦ fderiv ℝ u t e₁ from funext fun t ↦ (hdu_y t).symm,
      show ux = fun t ↦ fderiv ℝ u t e₀ from funext fun t ↦ (hdu_x t).symm,
      fderiv_clm_apply ((hu.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero z)
        (differentiableAt_const e₁),
      fderiv_clm_apply ((hu.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero z)
        (differentiableAt_const e₀)]
    simpa using (hu.contDiffAt.isSymmSndFDerivAt (by simp)).eq e₀ e₁
  have hA1 : ∫ z : E₂, uxx z * (z 0 * ux z * ψ z) = -(1 / 2 : ℝ) * (∫ z : E₂, ux z ^ 2 * ψ z) -
      (1 / 2 : ℝ) * (∫ z : E₂, ux z ^ 2 * (z 0 * fderiv ℝ ψ z e₀)) := by
    rw [show (fun z : E₂ ↦ uxx z * (z 0 * ux z * ψ z)) = fun z ↦ (z 0 * ψ z * ux z) *
      fderiv ℝ ux z e₀ from funext fun z ↦ by rw [hdux_x z]; ring, hhalf_x ux hux1]
  have hA2 : ∫ z : E₂, uxx z * (2 * z 1 * uy z * ψ z) = (∫ z : E₂, ux z ^ 2 * ψ z) +
      (∫ z : E₂, ux z ^ 2 * (z 1 * fderiv ℝ ψ z e₁)) -
      2 * (∫ z : E₂, ux z * uy z * (z 1 * fderiv ℝ ψ z e₀)) := by
    have hibp1 := integral_mul_fderiv_eq_neg_of_hasCompactSupport
      (hz1ψ.mul huy1) hux1 (Or.inl hcz1ψ.mul_right) e₀
    rw [show (fun z : E₂ ↦ (2 * z 1 * ψ z * uy z) * fderiv ℝ ux z e₀) =
        fun z ↦ uxx z * (2 * z 1 * uy z * ψ z) from funext fun z ↦ by rw [hdux_x z]; ring,
      show (fun z : E₂ ↦ fderiv ℝ (fun t ↦ 2 * t 1 * ψ t * uy t) z e₀ * ux z) = fun z ↦
        (2 * z 1 * ψ z * ux z) * fderiv ℝ ux z e₁ + 2 * (ux z * uy z * (z 1 * fderiv ℝ ψ z e₀))
        from funext fun z ↦ by rw [fderiv_mul_apply hz1ψ huy1 z e₀, hd_z1ψ_x z, hduy_x z]; ring,
      integral_add (hi_cs (by fun_prop : Continuous fun z ↦ (2 * z 1 * ψ z * ux z) *
        fderiv ℝ ux z e₁) hcz1ψ.mul_right.mul_right) (hi_cs (by fun_prop : Continuous fun z ↦
        2 * (ux z * uy z * (z 1 * fderiv ℝ ψ z e₀)))
        (hasCompactSupport_dir hψc e₀).mul_left.mul_left.mul_left), hhalf_y ux hux1,
      integral_const_mul] at hibp1; linarith
  have hA : ∫ z : E₂, (-uxx z) * (z 0 * ux z + 2 * z 1 * uy z) * ψ z =
      -(1 / 2 : ℝ) * (∫ z : E₂, ux z ^ 2 * ψ z) +
        (1 / 2 : ℝ) * (∫ z : E₂, ux z ^ 2 * (z 0 * fderiv ℝ ψ z e₀)) -
        (∫ z : E₂, ux z ^ 2 * (z 1 * fderiv ℝ ψ z e₁)) +
        2 * (∫ z : E₂, ux z * uy z * (z 1 * fderiv ℝ ψ z e₀)) := by
    rw [show (fun z : E₂ ↦ (-uxx z) * (z 0 * ux z + 2 * z 1 * uy z) * ψ z) =
        fun z ↦ -(uxx z * (z 0 * ux z * ψ z) + uxx z * (2 * z 1 * uy z * ψ z)) from
        funext fun z ↦ by ring, integral_neg,
      integral_add (hi_cs (by fun_prop : Continuous fun z ↦ uxx z * (z 0 * ux z * ψ z))
        hψc.mul_left.mul_left) (hi_cs (by fun_prop : Continuous fun z ↦
        uxx z * (2 * z 1 * uy z * ψ z)) hψc.mul_left.mul_left), hA1, hA2]; ring
  have hB1 : ∫ z : E₂, wzz z * (z 0 * ux z * ψ z) = -(1 / 2 : ℝ) * (∫ z : E₂, w z ^ 2 * ψ z) -
      (∫ z : E₂, wzz z * u z * ψ z) - (1 / 2 : ℝ) * (∫ z : E₂, w z ^ 2 * (z 0 * fderiv ℝ ψ z e₀))
      + (∫ z : E₂, w z * u z * (z 0 * fderiv ℝ ψ z e₁)) -
      (∫ z : E₂, wzz z * u z * (z 0 * fderiv ℝ ψ z e₀)) := by
    have hibp1 := integral_mul_fderiv_eq_neg_of_hasCompactSupport
      (hwzz1.mul hz0ψ) hu1 (Or.inl hcz0ψ.mul_left) e₀
    have hibp2 := integral_mul_fderiv_eq_neg_of_hasCompactSupport
      (hz0ψ.mul hu1) hw1 (Or.inl hcz0ψ.mul_right) e₁
    have hi_c1 := hi_cs (by fun_prop : Continuous fun z ↦ (z 0 * ψ z * u z) * fderiv ℝ w z e₁)
      hcz0ψ.mul_right.mul_right
    have hi_c2 := hi_cs (by fun_prop : Continuous fun z ↦ wzz z * u z * ψ z) hψc.mul_left
    have hi_c12 : Integrable (fun z : E₂ ↦ (z 0 * ψ z * u z) * fderiv ℝ w z e₁ +
        wzz z * u z * ψ z) volume := by convert hi_c1.add hi_c2 using 1
    have hi_c3 := hi_cs (by fun_prop : Continuous fun z ↦ wzz z * u z * (z 0 * fderiv ℝ ψ z e₀))
      (hasCompactSupport_dir hψc e₀).mul_left.mul_left
    rw [show (fun z : E₂ ↦ fderiv ℝ (fun t ↦ t 0 * ψ t * u t) z e₁ * w z) =
        fun z ↦ (z 0 * ψ z * w z) * fderiv ℝ w z e₀ + w z * u z * (z 0 * fderiv ℝ ψ z e₁) from
        funext fun z ↦ by rw [fderiv_mul_apply hz0ψ hu1 z e₁, hd_z0ψ_y z, hdu_y z, ← hdw_x z]; ring,
      integral_add (hi_cs (by fun_prop : Continuous fun z ↦ (z 0 * ψ z * w z) * fderiv ℝ w z e₀)
          hcz0ψ.mul_right.mul_right) (hi_cs (by fun_prop : Continuous fun z ↦
          w z * u z * (z 0 * fderiv ℝ ψ z e₁)) (hasCompactSupport_dir hψc e₁).mul_left.mul_left),
      hhalf_x w hw1] at hibp2
    rw [show (fun z : E₂ ↦ (wzz z * (z 0 * ψ z)) * fderiv ℝ u z e₀) =
        fun z ↦ wzz z * (z 0 * ux z * ψ z) from funext fun z ↦ by rw [hdu_x z]; ring,
      show (fun z : E₂ ↦ fderiv ℝ (fun t ↦ wzz t * (t 0 * ψ t)) z e₀ * u z) =
        fun z ↦ (z 0 * ψ z * u z) * fderiv ℝ w z e₁ + wzz z * u z * ψ z +
          wzz z * u z * (z 0 * fderiv ℝ ψ z e₀) from funext fun z ↦ by
        rw [fderiv_mul_apply hwzz1 hz0ψ z e₀, hd_z0ψ z, hdwzz_x z]; ring,
      integral_add hi_c12 hi_c3, integral_add hi_c1 hi_c2] at hibp1; linarith
  have hB2 : ∫ z : E₂, wzz z * (2 * z 1 * uy z * ψ z) =
      (∫ z : E₂, w z ^ 2 * ψ z) + (∫ z : E₂, w z ^ 2 * (z 1 * fderiv ℝ ψ z e₁)) -
        2 * (∫ z : E₂, wzz z * w z * (z 1 * fderiv ℝ ψ z e₀)) := by
    have hibp1 := integral_mul_fderiv_eq_neg_of_hasCompactSupport
      (hwzz1.mul hz1ψ) hw1 (Or.inl hcz1ψ.mul_left) e₀
    rw [show (fun z : E₂ ↦ (wzz z * (2 * z 1 * ψ z)) * fderiv ℝ w z e₀) =
        fun z ↦ wzz z * (2 * z 1 * uy z * ψ z) from funext fun z ↦ by rw [hdw_x z]; ring,
      show (fun z : E₂ ↦ fderiv ℝ (fun t ↦ wzz t * (2 * t 1 * ψ t)) z e₀ * w z) =
        fun z ↦ (2 * z 1 * ψ z * w z) * fderiv ℝ w z e₁ +
          2 * (wzz z * w z * (z 1 * fderiv ℝ ψ z e₀)) from funext fun z ↦ by
        rw [fderiv_mul_apply hwzz1 hz1ψ z e₀, hd_z1ψ_x z, hdwzz_x z]; ring,
      integral_add (hi_cs (by fun_prop : Continuous fun z ↦ (2 * z 1 * ψ z * w z) *
        fderiv ℝ w z e₁) hcz1ψ.mul_right.mul_right) (hi_cs (by fun_prop : Continuous fun z ↦
        2 * (wzz z * w z * (z 1 * fderiv ℝ ψ z e₀)))
        (hasCompactSupport_dir hψc e₀).mul_left.mul_left.mul_left), hhalf_y w hw1,
      integral_const_mul] at hibp1; linarith
  have hB : ∫ z : E₂, wzz z * (z 0 * ux z + 2 * z 1 * uy z) * ψ z =
      (1 / 2 : ℝ) * (∫ z : E₂, w z ^ 2 * ψ z) - (∫ z : E₂, wzz z * u z * ψ z) -
        (1 / 2 : ℝ) * (∫ z : E₂, w z ^ 2 * (z 0 * fderiv ℝ ψ z e₀)) +
        (∫ z : E₂, w z * u z * (z 0 * fderiv ℝ ψ z e₁)) -
        (∫ z : E₂, wzz z * u z * (z 0 * fderiv ℝ ψ z e₀)) +
        (∫ z : E₂, w z ^ 2 * (z 1 * fderiv ℝ ψ z e₁)) -
        2 * (∫ z : E₂, wzz z * w z * (z 1 * fderiv ℝ ψ z e₀)) := by
    rw [show (fun z : E₂ ↦ wzz z * (z 0 * ux z + 2 * z 1 * uy z) * ψ z) =
        fun z ↦ wzz z * (z 0 * ux z * ψ z) + wzz z * (2 * z 1 * uy z * ψ z) from
        funext fun z ↦ by ring,
      integral_add (hi_cs (by fun_prop : Continuous fun z ↦ wzz z * (z 0 * ux z * ψ z))
        hψc.mul_left.mul_left) (hi_cs (by fun_prop : Continuous fun z ↦
        wzz z * (2 * z 1 * uy z * ψ z)) hψc.mul_left.mul_left), hB1, hB2]; ring
  have hC : ∫ z : E₂, (-lambda_ * u z) * (z 0 * ux z + 2 * z 1 * uy z) * ψ z =
      (3 * lambda_ / 2) * (∫ z : E₂, u z ^ 2 * ψ z) +
        (lambda_ / 2) * (∫ z : E₂, u z ^ 2 * (z 0 * fderiv ℝ ψ z e₀)) +
        lambda_ * (∫ z : E₂, u z ^ 2 * (z 1 * fderiv ℝ ψ z e₁)) := by
    have hC1 : ∫ z : E₂, u z * (z 0 * ux z * ψ z) = -(1 / 2 : ℝ) * (∫ z : E₂, u z ^ 2 * ψ z) -
        (1 / 2 : ℝ) * (∫ z : E₂, u z ^ 2 * (z 0 * fderiv ℝ ψ z e₀)) := by
      rw [show (fun z : E₂ ↦ u z * (z 0 * ux z * ψ z)) = fun z ↦ (z 0 * ψ z * u z) *
        fderiv ℝ u z e₀ from funext fun z ↦ by rw [hdu_x z]; ring, hhalf_x u hu1]
    have hC2 : ∫ z : E₂, u z * (2 * z 1 * uy z * ψ z) = -(∫ z : E₂, u z ^ 2 * ψ z) -
        (∫ z : E₂, u z ^ 2 * (z 1 * fderiv ℝ ψ z e₁)) := by
      rw [show (fun z : E₂ ↦ u z * (2 * z 1 * uy z * ψ z)) = fun z ↦ (2 * z 1 * ψ z * u z) *
        fderiv ℝ u z e₁ from funext fun z ↦ by rw [hdu_y z]; ring, hhalf_y u hu1]
    rw [show (fun z : E₂ ↦ (-lambda_ * u z) * (z 0 * ux z + 2 * z 1 * uy z) * ψ z) =
        fun z ↦ (-lambda_) * (u z * (z 0 * ux z * ψ z) + u z * (2 * z 1 * uy z * ψ z)) from
        funext fun z ↦ by ring, integral_const_mul,
      integral_add (hi_cs (by fun_prop : Continuous fun z ↦ u z * (z 0 * ux z * ψ z))
        hψc.mul_left.mul_left) (hi_cs (by fun_prop : Continuous fun z ↦
        u z * (2 * z 1 * uy z * ψ z)) hψc.mul_left.mul_left), hC1, hC2]; ring
  have hi_A := hi_cs (by fun_prop : Continuous fun z ↦
    (-uxx z) * (z 0 * ux z + 2 * z 1 * uy z) * ψ z) hψc.mul_left
  have hi_B := hi_cs (by fun_prop : Continuous fun z ↦
    wzz z * (z 0 * ux z + 2 * z 1 * uy z) * ψ z) hψc.mul_left
  have hi_AB : Integrable (fun z : E₂ ↦ (-uxx z) * (z 0 * ux z + 2 * z 1 * uy z) * ψ z +
      wzz z * (z 0 * ux z + 2 * z 1 * uy z) * ψ z) volume := by convert hi_A.add hi_B using 1
  have hi_C := hi_cs (by fun_prop : Continuous fun z ↦
    (-lambda_ * u z) * (z 0 * ux z + 2 * z 1 * uy z) * ψ z) hψc.mul_left
  rw [show (fun z : E₂ ↦ h z * (z 0 * ux z + 2 * z 1 * uy z) * ψ z) =
      fun z ↦ (-uxx z) * (z 0 * ux z + 2 * z 1 * uy z) * ψ z + wzz z * (z 0 * ux z +
        2 * z 1 * uy z) * ψ z + (-lambda_ * u z) * (z 0 * ux z + 2 * z 1 * uy z) * ψ z from
      funext fun z ↦ by rw [← hpde z]; ring,
    integral_add hi_AB hi_C, integral_add hi_A hi_B, hA, hB, hC]; ring

private lemma smooth_cutoff_primitive_rhs_eq {u ux uy ψ : E₂ → ℝ} (f_real : ℝ → ℝ)
    (F_real : ℝ → ℝ) (hf : Continuous f_real) (hF : ∀ t : ℝ, HasDerivAt F_real (f_real t) t)
    (hu : ContDiff ℝ ∞ u) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hdu_x : ∀ z, fderiv ℝ u z e₀ = ux z) (hdu_y : ∀ z, fderiv ℝ u z e₁ = uy z) :
    ∫ z : E₂, f_real (u z) * (z 0 * ux z + 2 * z 1 * uy z) * ψ z =
      -3 * (∫ z : E₂, F_real (u z) * ψ z) -
        (∫ z : E₂, F_real (u z) * (z 0 * fderiv ℝ ψ z e₀)) -
        2 * (∫ z : E₂, F_real (u z) * (z 1 * fderiv ℝ ψ z e₁)) := by
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by simp); have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
  have huc := hu1.continuous; have hψc0 := hψ1.continuous
  have hψdx : Continuous (fun z : E₂ ↦ fderiv ℝ ψ z e₀) :=
    (hψ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hψdy : Continuous (fun z : E₂ ↦ fderiv ℝ ψ z e₁) :=
    (hψ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hF_cont : Continuous F_real := continuous_iff_continuousAt.mpr fun x ↦ (hF x).continuousAt
  have hFu_diff (z : E₂) : HasFDerivAt (fun w ↦ F_real (u w)) (f_real (u z) • fderiv ℝ u z) z :=
    (hF (u z)).comp_hasFDerivAt z (hu1.differentiable one_ne_zero z).hasFDerivAt
  have hFu_contdiff : ContDiff ℝ 1 (fun w : E₂ ↦ F_real (u w)) := by
    rw [contDiff_one_iff_fderiv]; refine ⟨fun z ↦ (hFu_diff z).differentiableAt, ?_⟩
    rw [show fderiv ℝ (fun w ↦ F_real (u w)) = fun z ↦ f_real (u z) • fderiv ℝ u z from
      funext fun z ↦ (hFu_diff z).fderiv]
    exact (hf.comp huc).smul (hu1.continuous_fderiv one_ne_zero)
  have hFu_dir (z v : E₂) :
      fderiv ℝ (fun w ↦ F_real (u w)) z v = f_real (u z) * fderiv ℝ u z v := by
    rw [(hFu_diff z).fderiv]; simp [smul_eq_mul]
  have hc0 : ContDiff ℝ 1 (fun z : E₂ ↦ z 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff
  have hc1 : ContDiff ℝ 1 (fun z : E₂ ↦ z 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff
  have hibp0 := integral_mul_fderiv_eq_neg_of_hasCompactSupport
    (hc0.mul hψ1) hFu_contdiff (Or.inl hψc.mul_left) e₀
  have hibp1 := integral_mul_fderiv_eq_neg_of_hasCompactSupport
    ((contDiff_const (c := (2 : ℝ)).mul hc1).mul hψ1) hFu_contdiff (Or.inl hψc.mul_left) e₁
  have hi_cs {g : E₂ → ℝ} (hc : Continuous g) (hs : HasCompactSupport g) : Integrable g volume :=
    hc.integrable_of_hasCompactSupport hs
  have hi_Fψ := hi_cs (by fun_prop : Continuous fun z ↦ F_real (u z) * ψ z) hψc.mul_left
  have hi_F0 := hi_cs (by fun_prop : Continuous fun z ↦ F_real (u z) * (z 0 * fderiv ℝ ψ z e₀))
    (hasCompactSupport_dir hψc e₀).mul_left.mul_left
  have hi_F1 := hi_cs (by fun_prop : Continuous fun z ↦ F_real (u z) * (z 1 * fderiv ℝ ψ z e₁))
    (hasCompactSupport_dir hψc e₁).mul_left.mul_left
  have hi_Fψ2 : Integrable (fun z : E₂ ↦ 2 * (F_real (u z) * ψ z)) volume := by
    convert hi_Fψ.const_mul 2 using 1
  have hi_F12 : Integrable (fun z : E₂ ↦ 2 * (F_real (u z) * (z 1 * fderiv ℝ ψ z e₁))) volume := by
    convert hi_F1.const_mul 2 using 1
  rw [show (fun z : E₂ ↦ (z 0 * ψ z) * fderiv ℝ (fun w ↦ F_real (u w)) z e₀) = fun z ↦
      f_real (u z) * (z 0 * ux z) * ψ z from funext fun z ↦ by rw [hFu_dir z e₀, hdu_x z]; ring,
    show (fun z : E₂ ↦ fderiv ℝ (fun w ↦ w 0 * ψ w) z e₀ * F_real (u z)) = fun z ↦ F_real (u z) *
      ψ z + F_real (u z) * (z 0 * fderiv ℝ ψ z e₀) from funext fun z ↦ by
      rw [fderiv_mul_apply hc0 hψ1 z e₀, fderiv_coord_apply]; simp; ring,
    integral_add hi_Fψ hi_F0] at hibp0
  rw [show (fun z : E₂ ↦ (2 * z 1 * ψ z) * fderiv ℝ (fun w ↦ F_real (u w)) z e₁) = fun z ↦
      f_real (u z) * (2 * z 1 * uy z) * ψ z from funext fun z ↦ by rw [hFu_dir z e₁, hdu_y z]; ring,
    show (fun z : E₂ ↦ fderiv ℝ (fun w ↦ 2 * w 1 * ψ w) z e₁ * F_real (u z)) = fun z ↦
      2 * (F_real (u z) * ψ z) + 2 * (F_real (u z) * (z 1 * fderiv ℝ ψ z e₁)) from funext fun z ↦
      by rw [fderiv_mul_apply (contDiff_const.mul hc1) hψ1 z e₁, fderiv_const_mul_apply 2 hc1,
        fderiv_coord_apply]; simp; ring,
    integral_add hi_Fψ2 hi_F12, integral_const_mul, integral_const_mul] at hibp1
  have huxc : Continuous ux := by
    rw [show ux = fun z ↦ fderiv ℝ u z e₀ from funext fun z ↦ (hdu_x z).symm]
    exact (hu1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have huyc : Continuous uy := by
    rw [show uy = fun z ↦ fderiv ℝ u z e₁ from funext fun z ↦ (hdu_y z).symm]
    exact (hu1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  rw [show (fun z : E₂ ↦ f_real (u z) * (z 0 * ux z + 2 * z 1 * uy z) * ψ z) = fun z ↦
      f_real (u z) * (z 0 * ux z) * ψ z + f_real (u z) * (2 * z 1 * uy z) * ψ z from
      funext fun z ↦ by ring,
    integral_add (hi_cs (by fun_prop : Continuous fun z ↦ f_real (u z) * (z 0 * ux z) * ψ z)
      hψc.mul_left) (hi_cs (by fun_prop : Continuous fun z ↦
      f_real (u z) * (2 * z 1 * uy z) * ψ z) hψc.mul_left), hibp0, hibp1]; ring

private lemma smooth_cutoff_uxx_mul_u_eq {u ux uxx ψ : E₂ → ℝ} (hu : ContDiff ℝ 1 u)
    (hux : ContDiff ℝ 1 ux) (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ)
    (hdu_x : ∀ z, fderiv ℝ u z e₀ = ux z) (hdux_x : ∀ z, fderiv ℝ ux z e₀ = uxx z) :
    ∫ z : E₂, uxx z * u z * ψ z =
      -(∫ z : E₂, ux z ^ 2 * ψ z) - (∫ z : E₂, ux z * u z * fderiv ℝ ψ z e₀) := by
  have huc := hu.continuous; have huxc := hux.continuous; have hψc0 := hψ.continuous
  have hψdx : Continuous (fun z : E₂ ↦ fderiv ℝ ψ z e₀) :=
    (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hibp := integral_mul_fderiv_eq_neg_of_hasCompactSupport
    (hu.mul hψ) hux (Or.inl hψc.mul_left) e₀
  rw [show (fun z : E₂ ↦ (u z * ψ z) * fderiv ℝ ux z e₀) = fun z ↦ uxx z * u z * ψ z from
      funext fun z ↦ by rw [hdux_x z]; ring,
    show (fun z : E₂ ↦ fderiv ℝ (fun w ↦ u w * ψ w) z e₀ * ux z) =
      fun z ↦ ux z ^ 2 * ψ z + ux z * u z * fderiv ℝ ψ z e₀ from
      funext fun z ↦ by rw [fderiv_mul_apply hu hψ z e₀, hdu_x z]; ring,
    integral_add ((by fun_prop : Continuous fun z ↦ ux z ^ 2 * ψ z).integrable_of_hasCompactSupport
      hψc.mul_left) ((by fun_prop : Continuous fun z ↦ ux z * u z * fderiv ℝ ψ z e₀)
      |>.integrable_of_hasCompactSupport (hasCompactSupport_dir hψc e₀).mul_left)] at hibp
  linarith

end MollificationAndIBP
/-! ### Section 3: Limit Arguments and Main Pohozaev Identities -/
section PohozaevProof

private lemma abs_integral_mul_le_lpNorm {f g : E₂ → ℝ}
    (hf : MemLp f 2 (volume : Measure E₂)) (hg : MemLp g 2 (volume : Measure E₂)) :
    |∫ z : E₂, f z * g z| ≤ lpNorm f 2 volume * lpNorm g 2 volume := by
  have heq : ∫ z : E₂, f z * g z = ⟪hf.toLp f, hg.toLp g⟫_ℝ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with z h1 h2
    simp [h1, h2, RCLike.inner_apply, mul_comm]
  rw [heq, ← show ‖hf.toLp f‖ = lpNorm f 2 volume by
      rw [Lp.norm_def, lpNorm, eLpNorm_congr_ae hf.coeFn_toLp],
    ← show ‖hg.toLp g‖ = lpNorm g 2 volume by
      rw [Lp.norm_def, lpNorm, eLpNorm_congr_ae hg.coeFn_toLp]]
  exact abs_real_inner_le_norm _ _

private lemma memLp_mul_bounded {f η : E₂ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hf : MemLp f 2 (volume : Measure E₂)) (hηm : AEStronglyMeasurable η volume)
    (hηb : ∀ z : E₂, |η z| ≤ M) : MemLp (fun z ↦ f z * η z) 2 volume :=
  (hf.const_mul M).mono (hf.aestronglyMeasurable.mul hηm) (.of_forall fun z ↦ by
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hM, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hηb z) (abs_nonneg _))

private lemma lpNorm_mul_bounded_le {f η : E₂ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hf : MemLp f 2 (volume : Measure E₂)) (hηm : AEStronglyMeasurable η volume)
    (hηb : ∀ z : E₂, |η z| ≤ M) : lpNorm (fun z ↦ f z * η z) 2 volume ≤ M * lpNorm f 2 volume := by
  have hel : eLpNorm (fun z ↦ f z * η z) 2 volume ≤ ENNReal.ofReal M * eLpNorm f 2 volume := by
    rw [← show eLpNorm (M • f) 2 volume = ENNReal.ofReal M * eLpNorm f 2 volume by
      rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hM]]
    refine eLpNorm_mono (hf.aestronglyMeasurable.mul hηm) fun z ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg hM, mul_comm M]; exact mul_le_mul_of_nonneg_left (hηb z) (abs_nonneg _)
  simpa [lpNorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal hM] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.eLpNorm_ne_top) hel

private lemma tendsto_lpNorm_normed_convolution_sub {f : E₂ → ℝ}
    (hf : MemLp f 2 (volume : Measure E₂)) :
    Tendsto (fun n : ℕ ↦ lpNorm (kpMoll n f - f) 2 volume) atTop (𝓝 0) := by
  simpa only [kpMoll, kpBump, lpNorm, Function.comp_def, ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (TauCeti.tendsto_eLpNorm_normed_convolution_sub (mu := volume) (p := 2) ENNReal.ofNat_ne_top
        (ContDiffBump.tendsto_rOut_shrinking one_pos) hf)

private lemma convolution_normedBump_memLp2 (ρ : ContDiffBump (0 : E₂)) {f : E₂ → ℝ}
    (hf : MemLp f 2 (volume : Measure E₂)) :
    MemLp (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) 2 volume :=
  (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 <|
    (TauCeti.eLpNorm_normed_convolution_le ENNReal.ofNat_ne_top ρ hf).trans_lt hf.eLpNorm_lt_top

private lemma lpNorm_convolution_normedBump_le (ρ : ContDiffBump (0 : E₂)) {f : E₂ → ℝ}
    (hf : MemLp f 2 (volume : Measure E₂)) :
    lpNorm (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) 2 volume ≤
      lpNorm f 2 volume :=
  ENNReal.toReal_mono hf.eLpNorm_ne_top
    (TauCeti.eLpNorm_normed_convolution_le ENNReal.ofNat_ne_top ρ hf)

private lemma tendsto_integral_kpMoll_mul_kpMoll {a b η : E₂ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (ha : MemLp a 2 volume) (hb : MemLp b 2 volume)
    (hηm : AEStronglyMeasurable η volume) (hηb : ∀ z : E₂, |η z| ≤ M) :
    Tendsto (fun n ↦ ∫ z : E₂, kpMoll n a z * kpMoll n b z * η z) atTop
      (𝓝 (∫ z : E₂, a z * b z * η z)) := by
  let a_n (n : ℕ) := kpMoll n a; let b_n (n : ℕ) := kpMoll n b
  have han (n : ℕ) := convolution_normedBump_memLp2 (kpBump n) ha
  have hbn (n : ℕ) := convolution_normedBump_memLp2 (kpBump n) hb
  have hmem_η : ∀ {f : E₂ → ℝ}, MemLp f 2 volume → MemLp (fun z ↦ f z * η z) 2 volume :=
    fun hf ↦ memLp_mul_bounded hM hf hηm hηb
  have hdiff_le (n : ℕ) : |(∫ z : E₂, a_n n z * b_n n z * η z) - (∫ z : E₂, a z * b z * η z)| ≤
      M * lpNorm b 2 volume * lpNorm (a_n n - a) 2 volume +
        M * lpNorm a 2 volume * lpNorm (b_n n - b) 2 volume := by
    have hi1 : Integrable (fun z ↦ a_n n z * b_n n z * η z) volume := by
      convert (han n).integrable_mul (hmem_η (hbn n)) using 1; ext z; simp only [Pi.mul_apply]; ring
    have hi2 : Integrable (fun z ↦ a z * b z * η z) volume := by
      convert ha.integrable_mul (hmem_η hb) using 1; ext z; simp only [Pi.mul_apply]; ring
    have hid1 : Integrable (fun z ↦ (a_n n z - a z) * (b_n n z * η z)) volume := by
      convert ((han n).sub ha).integrable_mul (hmem_η (hbn n)) using 1
    have hid2 : Integrable (fun z ↦ (b_n n z - b z) * (a z * η z)) volume := by
      convert ((hbn n).sub hb).integrable_mul (hmem_η ha) using 1
    rw [← integral_sub hi1 hi2, show (fun z : E₂ ↦ a_n n z * b_n n z * η z - a z * b z * η z) =
        fun z ↦ (a_n n z - a z) * (b_n n z * η z) + (b_n n z - b z) * (a z * η z) from
        funext fun z ↦ by ring, integral_add hid1 hid2]
    exact (abs_add_le _ _).trans (add_le_add
      (((abs_integral_mul_le_lpNorm ((han n).sub ha) (hmem_η (hbn n))).trans
        (mul_le_mul_of_nonneg_left ((lpNorm_mul_bounded_le hM (hbn n) hηm hηb).trans
          (mul_le_mul_of_nonneg_left (lpNorm_convolution_normedBump_le (kpBump n) hb) hM))
          lpNorm_nonneg)).trans_eq (by ring))
      (((abs_integral_mul_le_lpNorm ((hbn n).sub hb) (hmem_η ha)).trans (mul_le_mul_of_nonneg_left
        (lpNorm_mul_bounded_le hM ha hηm hηb) lpNorm_nonneg)).trans_eq (by ring)))
  have hzero : Tendsto (fun n ↦ M * lpNorm b 2 volume * lpNorm (a_n n - a) 2 volume +
      M * lpNorm a 2 volume * lpNorm (b_n n - b) 2 volume) atTop (𝓝 0) := by
    simpa using ((tendsto_lpNorm_normed_convolution_sub ha).const_mul (M * lpNorm b 2 volume)).add
      ((tendsto_lpNorm_normed_convolution_sub hb).const_mul (M * lpNorm a 2 volume))
  rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hzero ε hε
  refine ⟨N, fun n hn ↦ ?_⟩; have hNn := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (add_nonneg (mul_nonneg (mul_nonneg hM lpNorm_nonneg)
    lpNorm_nonneg) (mul_nonneg (mul_nonneg hM lpNorm_nonneg) lpNorm_nonneg))] at hNn
  rw [Real.dist_eq]; exact (hdiff_le n).trans_lt hNn

private lemma tendsto_integral_uniform_mul_integrable
    {g_n : ℕ → E₂ → ℝ} {g η : E₂ → ℝ} (hg_n : ∀ n, Continuous (g_n n)) (hg : Continuous g)
    (hgn_bdd : ∃ M : ℝ, ∀ n z, |g_n n z| ≤ M) (hg_bdd : ∃ M : ℝ, ∀ z, |g z| ≤ M)
    (hη : Integrable η (volume : Measure E₂)) (hunif : TendstoUniformly g_n g atTop) :
    Tendsto (fun n ↦ ∫ z : E₂, g_n n z * η z) atTop (𝓝 (∫ z : E₂, g z * η z)) := by
  obtain ⟨M₁, hM₁⟩ := hgn_bdd; obtain ⟨M₂, hM₂⟩ := hg_bdd
  have hint_n (n : ℕ) : Integrable (fun z ↦ g_n n z * η z) volume := (hη.norm.const_mul M₁).mono'
    ((hg_n n).aestronglyMeasurable.mul hη.aestronglyMeasurable) (.of_forall fun z ↦ by
      simpa [Real.norm_eq_abs, abs_mul] using mul_le_mul_of_nonneg_right (hM₁ n z) (abs_nonneg _))
  have hint_g : Integrable (fun z ↦ g z * η z) volume := (hη.norm.const_mul M₂).mono'
    (hg.aestronglyMeasurable.mul hη.aestronglyMeasurable) (.of_forall fun z ↦ by
      simpa [Real.norm_eq_abs, abs_mul] using mul_le_mul_of_nonneg_right (hM₂ z) (abs_nonneg _))
  rw [Metric.tendsto_atTop]; intro ε hε
  let A : ℝ := ∫ z : E₂, ‖η z‖; have hA : 0 ≤ A := integral_nonneg fun _ ↦ norm_nonneg _
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendstoUniformly_iff.1 hunif
    (ε / (2 * (A + 1))) (by positivity))
  refine ⟨N, fun n hn ↦ ?_⟩; rw [Real.dist_eq, ← integral_sub (hint_n n) hint_g]
  have hle : |∫ z : E₂, (g_n n z * η z - g z * η z)| ≤ (ε / (2 * (A + 1))) * A := by
    rw [← integral_const_mul]; refine abs_integral_le_integral_abs.trans (integral_mono
      ((hint_n n).sub hint_g).abs (hη.norm.const_mul _) fun z ↦ ?_)
    have hdz : |g_n n z - g z| < ε / (2 * (A + 1)) := by
      simpa [dist_comm, Real.dist_eq] using hN n hn z
    simpa [← sub_mul, abs_mul, Real.norm_eq_abs] using mul_le_mul_of_nonneg_right hdz.le
      (norm_nonneg (η z))
  calc |∫ z : E₂, (g_n n z * η z - g z * η z)| ≤ (ε / (2 * (A + 1))) * A := hle
    _ ≤ (ε / (2 * (A + 1))) * (A + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = ε / 2 := by field_simp [show A + 1 ≠ 0 by linarith]
    _ < ε := half_lt_self hε

private lemma tendsto_integral_dominated_cutoff_one {g : E₂ → ℝ}
    (hg : Integrable g (volume : Measure E₂)) :
    Tendsto (fun R : ℝ ↦ ∫ z : E₂, g z * kpRadialCutoff R z) atTop (𝓝 (∫ z : E₂, g z)) :=
  tendsto_integral_filter_of_dominated_convergence (fun z ↦ ‖g z‖) (.of_forall fun R ↦
    hg.aestronglyMeasurable.mul ((kpRadialCutoff_contDiff R).continuous.aestronglyMeasurable))
    (.of_forall fun R ↦ .of_forall fun z ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (kpRadialCutoff_nonneg R z), Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (kpRadialCutoff_le_one R z))
    hg.norm (.of_forall fun z ↦ by simpa using (tendsto_kpRadialCutoff_one z).const_mul (g z))

private lemma bound_fderiv_kpRadialCutoff {R : ℝ} (hR : 0 < R) (v : E₂) (hv : ‖v‖ = 1)
    {M_χ : ℝ} (hMχ : 0 < M_χ) (hMχb : ∀ w : E₂, ‖fderiv ℝ kpCutoffBump w‖ ≤ M_χ) (z : E₂) :
    |fderiv ℝ (kpRadialCutoff R) z v| ≤ R⁻¹ * M_χ := by
  rw [fderiv_kpRadialCutoff_apply, abs_mul, abs_of_pos (inv_pos.2 hR)]
  exact mul_le_mul_of_nonneg_left (((fderiv ℝ kpCutoffBump (R⁻¹ • z)).le_opNorm v).trans
    (by simpa [hv] using mul_le_mul (hMχb _) hv.le (norm_nonneg _) hMχ.le)) (inv_nonneg.2 hR.le)

private lemma bound_coord_mul_fderiv_kpRadialCutoff {R : ℝ} (hR : 0 < R) (i : Fin 2)
    (v : E₂) (hv : ‖v‖ = 1) {M_χ : ℝ} (hMχ : 0 < M_χ)
    (hMχb : ∀ w : E₂, ‖fderiv ℝ kpCutoffBump w‖ ≤ M_χ) (z : E₂) :
    |z i * fderiv ℝ (kpRadialCutoff R) z v| ≤ 2 * M_χ := by
  by_cases hz : 2 * R < ‖z‖
  · rw [fderiv_kpRadialCutoff_eq_zero_of_gt hR hz, zero_apply, mul_zero, abs_zero]; positivity
  · push Not at hz; rw [abs_mul]
    calc |z i| * |fderiv ℝ (kpRadialCutoff R) z v| ≤ (2 * R) * (R⁻¹ * M_χ) := mul_le_mul
          ((PiLp.norm_apply_le z i).trans hz) (bound_fderiv_kpRadialCutoff hR v hv hMχ hMχb z)
          (abs_nonneg _) (by positivity)
      _ = 2 * M_χ := by field_simp [hR.ne']

private lemma tendsto_integral_dominated_cutoff_mul_zero {g : E₂ → ℝ}
    (hg : Integrable g (volume : Measure E₂)) {w_R : ℝ → E₂ → ℝ} {C : ℝ}
    (hm : ∀ R : ℝ, AEStronglyMeasurable (w_R R) volume)
    (hb : ∀ R : ℝ, 1 ≤ R → ∀ z : E₂, |w_R R z| ≤ C)
    (ht : ∀ z : E₂, Tendsto (fun R : ℝ ↦ w_R R z) atTop (𝓝 0)) :
    Tendsto (fun R : ℝ ↦ ∫ z : E₂, g z * w_R R z) atTop (𝓝 0) := by
  rw [show (0 : ℝ) = ∫ _ : E₂, (0 : ℝ) by simp]
  exact tendsto_integral_filter_of_dominated_convergence (fun z ↦ C * ‖g z‖)
    (.of_forall fun R ↦ hg.aestronglyMeasurable.mul (hm R)) (eventually_atTop.2 ⟨1, fun R hR ↦
      .of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm C]
        exact mul_le_mul_of_nonneg_left (hb R hR z) (abs_nonneg _)⟩)
    (hg.norm.const_mul C) (.of_forall fun z ↦ by simpa using (ht z).const_mul (g z))

private lemma tendsto_integral_dominated_cutoff_coord_deriv_zero {g : E₂ → ℝ}
    (hg : Integrable g (volume : Measure E₂)) (i : Fin 2) (v : E₂) (hv : ‖v‖ = 1) :
    Tendsto (fun R : ℝ ↦ ∫ z : E₂, g z * (z i * fderiv ℝ (kpRadialCutoff R) z v)) atTop (𝓝 0) := by
  obtain ⟨M, hM, hMb⟩ := exists_bound_fderiv_kpCutoffBump
  exact tendsto_integral_dominated_cutoff_mul_zero hg (fun R ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).continuous.mul
      (((kpRadialCutoff_contDiff R).continuous_fderiv (by simp)).clm_apply
        continuous_const)).aestronglyMeasurable)
    (fun R hR z ↦ bound_coord_mul_fderiv_kpRadialCutoff (lt_of_lt_of_le one_pos hR) i v hv hM hMb z)
    fun z ↦ by simpa using (tendsto_fderiv_kpRadialCutoff_zero z v).const_mul (z i)

private lemma tendsto_integral_dominated_cutoff_deriv_zero {g : E₂ → ℝ}
    (hg : Integrable g (volume : Measure E₂)) (v : E₂) (hv : ‖v‖ = 1) :
    Tendsto (fun R : ℝ ↦ ∫ z : E₂, g z * fderiv ℝ (kpRadialCutoff R) z v) atTop (𝓝 0) := by
  obtain ⟨M, hM, hMb⟩ := exists_bound_fderiv_kpCutoffBump
  exact tendsto_integral_dominated_cutoff_mul_zero hg
    (fun R ↦ (((kpRadialCutoff_contDiff R).continuous_fderiv (by simp)).clm_apply
      continuous_const).aestronglyMeasurable)
    (fun R hR z ↦ (bound_fderiv_kpRadialCutoff (lt_of_lt_of_le one_pos hR) v hv hM hMb z).trans
      (by simpa using mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hR) hM.le))
    fun z ↦ tendsto_fderiv_kpRadialCutoff_zero z v

private lemma norm_sq_lp_eq_integral_sq (a : Lp ℝ 2 (volume : Measure E₂)) :
    ‖a‖ ^ 2 = ∫ z : E₂, a z ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (.of_forall fun z ↦ by
    dsimp only; rw [RCLike.inner_apply, conj_trivial, sq])

private lemma norm_basis_single (i : Fin 2) : ‖(EuclideanSpace.single i (1 : ℝ) : E₂)‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 i

private lemma integral_uxx_mul_val_eq_neg_norm_dx_sq (u : PlanarKPEnergy)
    {uxx uy : Lp ℝ 2 (volume : Measure E₂)} (hMem : TauCeti.MemAnisoW21 2 u.val uxx uy) :
    ∫ z : E₂, uxx z * u.val z = -‖u.dx‖ ^ 2 := by
  have hR_eq (R : ℝ) (hR : 1 ≤ R) : ∫ z : E₂, uxx z * u.val z * kpRadialCutoff R z =
      -(∫ z : E₂, u.dx z ^ 2 * kpRadialCutoff R z) -
        (∫ z : E₂, u.dx z * u.val z * fderiv ℝ (kpRadialCutoff R) z e₀) := by
    have hRpos : 0 < R := lt_of_lt_of_le one_pos hR
    have hψ_bdd : ∀ z : E₂, |kpRadialCutoff R z| ≤ 1 := fun z ↦ by
      rw [abs_of_nonneg (kpRadialCutoff_nonneg R z)]; exact kpRadialCutoff_le_one R z
    obtain ⟨M, hM, hMb⟩ := exists_bound_fderiv_kpCutoffBump
    exact tendsto_nhds_unique ((tendsto_integral_kpMoll_mul_kpMoll zero_le_one (Lp.memLp uxx)
        (Lp.memLp u.val) (kpRadialCutoff_contDiff R).continuous.aestronglyMeasurable
        hψ_bdd).congr fun n ↦ smooth_cutoff_uxx_mul_u_eq
      ((convolution_normedBump_contDiff (kpBump n) (Lp.memLp u.val)).of_le (by simp))
      ((convolution_normedBump_contDiff (kpBump n) (Lp.memLp u.dx)).of_le (by simp))
      ((kpRadialCutoff_contDiff R).of_le (by simp)) (kpRadialCutoff_hasCompactSupport hRpos)
      (fderiv_convolution_normedBump_dx_val (kpBump n) u)
      (fderiv_convolution_normedBump_dx_dx (kpBump n) u hMem))
      ((show Tendsto (fun n ↦ -(∫ z : E₂, kpMoll n u.dx z ^ 2 * kpRadialCutoff R z)) atTop
          (𝓝 (-(∫ z : E₂, u.dx z ^ 2 * kpRadialCutoff R z))) from by
        simpa only [sq] using (tendsto_integral_kpMoll_mul_kpMoll zero_le_one (Lp.memLp u.dx)
          (Lp.memLp u.dx) (kpRadialCutoff_contDiff R).continuous.aestronglyMeasurable
          hψ_bdd).neg).sub (tendsto_integral_kpMoll_mul_kpMoll (by positivity) (Lp.memLp u.dx)
        (Lp.memLp u.val) (((kpRadialCutoff_contDiff R).continuous_fderiv (by simp)).clm_apply
          continuous_const).aestronglyMeasurable
        (bound_fderiv_kpRadialCutoff hRpos e₀ (norm_basis_single 0) hM hMb)))
  simpa [norm_sq_lp_eq_integral_sq] using tendsto_nhds_unique
    ((tendsto_integral_dominated_cutoff_one
      (by convert (Lp.memLp uxx).integrable_mul (Lp.memLp u.val) using 1)).congr'
      (eventually_atTop.2 ⟨1, fun R hR ↦ hR_eq R hR⟩))
    ((tendsto_integral_dominated_cutoff_one (by simpa [Real.norm_eq_abs, sq_abs] using
      (Lp.memLp u.dx).integrable_sq)).neg.sub (tendsto_integral_dominated_cutoff_deriv_zero
        (by convert (Lp.memLp u.dx).integrable_mul (Lp.memLp u.val) using 1)
        e₀ (norm_basis_single 0)))

private lemma integral_wzz_mul_val_eq_norm_antiderivDy_sq {u : PlanarKPEnergy}
    {lambda_ : ℝ} {f : ℝ → ℝ}
    (hweak : ∀ v : PlanarKPEnergy, ⟪u.dx, v.dx⟫_ℝ + ⟪u.antiderivDy, v.antiderivDy⟫_ℝ -
      lambda_ * ⟪u.val, v.val⟫_ℝ - ∫ z : E₂, f (u.val z) * v.val z = 0)
    {uxx uy wzz : Lp ℝ 2 (volume : Measure E₂)} (hMem : TauCeti.MemAnisoW21 2 u.val uxx uy)
    (hpde : (fun z : E₂ ↦ -uxx z + wzz z - lambda_ * u.val z) =ᵐ[volume]
      fun z : E₂ ↦ f (u.val z)) : ∫ z : E₂, wzz z * u.val z = ‖u.antiderivDy‖ ^ 2 := by
  have hi_xx : Integrable (fun z : E₂ ↦ -uxx z * u.val z) volume := by
    convert ((Lp.memLp uxx).neg).integrable_mul (Lp.memLp u.val) using 1
  have hi_zz : Integrable (fun z : E₂ ↦ wzz z * u.val z) volume := by
    convert (Lp.memLp wzz).integrable_mul (Lp.memLp u.val) using 1
  have hi_add : Integrable (fun z : E₂ ↦ -uxx z * u.val z + wzz z * u.val z) volume := by
    convert hi_xx.add hi_zz using 1
  have hi_u2 : Integrable (fun z : E₂ ↦ lambda_ * u.val z ^ 2) volume :=
    (by simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp u.val).integrable_sq :
      Integrable (fun z : E₂ ↦ u.val z ^ 2) volume).const_mul lambda_
  have hint_lhs : ∫ z : E₂, (-uxx z * u.val z + wzz z * u.val z - lambda_ * u.val z ^ 2) =
      -(∫ z : E₂, uxx z * u.val z) + (∫ z : E₂, wzz z * u.val z) - lambda_ * ‖u.val‖ ^ 2 := by
    rw [integral_sub hi_add hi_u2, integral_add hi_xx hi_zz, integral_const_mul,
      ← norm_sq_lp_eq_integral_sq u.val, show ∫ z : E₂, -uxx z * u.val z =
        -∫ z : E₂, uxx z * u.val z by
        rw [← integral_neg]; exact integral_congr_ae (.of_forall fun z ↦ by ring)]
  have hpair : -(∫ z : E₂, uxx z * u.val z) + (∫ z : E₂, wzz z * u.val z) -
      lambda_ * ‖u.val‖ ^ 2 = ∫ z : E₂, f (u.val z) * u.val z :=
    hint_lhs.symm.trans (integral_congr_ae (hpde.mono fun z hz ↦ by
      dsimp only; linarith [congrArg (· * u.val z) hz]))
  have hw_u := hweak u
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hw_u
  linarith [integral_uxx_mul_val_eq_neg_norm_dx_sq u hMem]

private lemma cutoff_multiplier_memLp2 (R : ℝ) (hR : 0 < R) (ψ : E₂ → ℝ)
    (hψ_cont : Continuous ψ) (hψ_bdd : ∀ z : E₂, |ψ z| ≤ 1)
    (hψ_supp : ∀ z : E₂, z ∉ closedBall (0 : E₂) (2 * R) → ψ z = 0)
    {ax ay : E₂ → ℝ} (hax : MemLp ax 2 volume) (hay : MemLp ay 2 volume) :
    MemLp (fun z : E₂ ↦ (z 0 * ax z + 2 * z 1 * ay z) * ψ z) 2 volume ∧
      lpNorm (fun z : E₂ ↦ (z 0 * ax z + 2 * z 1 * ay z) * ψ z) 2 volume ≤
        2 * R * lpNorm ax 2 volume + 4 * R * lpNorm ay 2 volume := by
  have hB0 : ∀ z : E₂, |z 0 * ψ z| ≤ 2 * R := fun z ↦ by
    by_cases hz : z ∈ closedBall (0 : E₂) (2 * R)
    · rw [abs_mul]; exact (mul_le_mul ((PiLp.norm_apply_le z 0).trans
        (mem_closedBall_zero_iff.mp hz)) (hψ_bdd z) (abs_nonneg _) (by positivity)).trans_eq
        (mul_one _)
    · rw [hψ_supp z hz, mul_zero, abs_zero]; positivity
  have hB1 : ∀ z : E₂, |2 * z 1 * ψ z| ≤ 4 * R := fun z ↦ by
    by_cases hz : z ∈ closedBall (0 : E₂) (2 * R)
    · rw [abs_mul, abs_mul, abs_of_pos two_pos]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left ((PiLp.norm_apply_le z 1).trans
        (mem_closedBall_zero_iff.mp hz)) zero_le_two) (hψ_bdd z) (abs_nonneg _)
        (by positivity)).trans_eq (by ring)
    · rw [hψ_supp z hz, mul_zero, abs_zero]; positivity
  have hm0 : AEStronglyMeasurable (fun z : E₂ ↦ z 0 * ψ z) volume :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous.mul hψ_cont).aestronglyMeasurable
  have hm1 : AEStronglyMeasurable (fun z : E₂ ↦ 2 * z 1 * ψ z) volume :=
    ((continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous).mul
      hψ_cont).aestronglyMeasurable
  have hs1 := memLp_mul_bounded (by positivity) hax hm0 hB0
  have hs2 := memLp_mul_bounded (by positivity) hay hm1 hB1
  have hcongr_fn : (fun z : E₂ ↦ (z 0 * ax z + 2 * z 1 * ay z) * ψ z) =
      (fun z ↦ ax z * (z 0 * ψ z)) + fun z ↦ ay z * (2 * z 1 * ψ z) :=
    funext fun z ↦ by simp only [Pi.add_apply]; ring
  refine ⟨hcongr_fn ▸ hs1.add hs2, ?_⟩; rw [hcongr_fn]
  exact (lpNorm_add_le hs1 one_le_two).trans (add_le_add
    (lpNorm_mul_bounded_le (by positivity) hax hm0 hB0)
    (lpNorm_mul_bounded_le (by positivity) hay hm1 hB1))

private lemma tendsto_mollified_nl_cutoff_diff {u : PlanarKPEnergy}
    {f : ℝ → ℝ} (hf : Continuous f) {uy : Lp ℝ 2 (volume : Measure E₂)}
    {u_cont : C₀(E₂, ℝ)} (hu_ae : (u.val : E₂ → ℝ) =ᵐ[volume] u_cont)
    (hu_bdd : ∀ z : E₂, |u_cont z| ≤ ‖u_cont‖)
    (hfu_mem2 : MemLp (fun z : E₂ ↦ f (u.val z)) 2 volume)
    (hf_unif : TendstoUniformly (fun n z ↦ f (kpMoll n u.val z)) (fun z ↦ f (u_cont z)) atTop)
    (hu_n_bdd : ∀ n z, |kpMoll n u.val z| ≤ ‖u_cont‖) (R : ℝ) (hRpos : 0 < R) :
    Tendsto (fun n : ℕ ↦ (∫ z : E₂, kpMoll n (fun w ↦ f (u.val w)) z * (z 0 * kpMoll n u.dx z +
        2 * z 1 * kpMoll n uy z) * kpRadialCutoff R z) - (∫ z : E₂, f (kpMoll n u.val z) *
        (z 0 * kpMoll n u.dx z + 2 * z 1 * kpMoll n uy z) * kpRadialCutoff R z)) atTop (𝓝 0) := by
  let ψ := kpRadialCutoff R; let B_R : Set E₂ := closedBall (0 : E₂) (2 * R)
  let indBR : E₂ → ℝ := B_R.indicator (fun _ ↦ (1 : ℝ))
  have hψ := kpRadialCutoff_contDiff R; have hψc := kpRadialCutoff_hasCompactSupport hRpos
  have hψ_bdd : ∀ z : E₂, |ψ z| ≤ 1 := fun z ↦ by
    rw [abs_of_nonneg (kpRadialCutoff_nonneg R z)]; exact kpRadialCutoff_le_one R z
  have hind_mem2 : MemLp indBR 2 volume := memLp_indicator_const 2
    measurableSet_closedBall.nullMeasurableSet 1 (Or.inr measure_closedBall_lt_top.ne)
  have hψ_supp_R : ∀ z : E₂, z ∉ B_R → ψ z = 0 := fun z hz ↦ by
    simp only [B_R, mem_closedBall_zero_iff, not_le] at hz; exact kpRadialCutoff_eq_zero hRpos hz.le
  have hM_prop (n : ℕ) := cutoff_multiplier_memLp2 R hRpos ψ hψ.continuous hψ_bdd hψ_supp_R
    (convolution_normedBump_memLp2 (kpBump n) (Lp.memLp u.dx))
    (convolution_normedBump_memLp2 (kpBump n) (Lp.memLp uy))
  let C_M : ℝ := 2 * R * lpNorm u.dx 2 volume + 4 * R * lpNorm uy 2 volume
  have hC_M : 0 ≤ C_M := add_nonneg (mul_nonneg (by positivity) lpNorm_nonneg)
    (mul_nonneg (by positivity) lpNorm_nonneg)
  have hM_lp_le (n : ℕ) : lpNorm (fun z : E₂ ↦
      (z 0 * kpMoll n u.dx z + 2 * z 1 * kpMoll n uy z) * ψ z) 2 volume ≤ C_M :=
    (hM_prop n).2.trans (add_le_add (mul_le_mul_of_nonneg_left (lpNorm_convolution_normedBump_le
      (kpBump n) (Lp.memLp u.dx)) (by positivity)) (mul_le_mul_of_nonneg_left
      (lpNorm_convolution_normedBump_le (kpBump n) (Lp.memLp uy)) (by positivity)))
  have h_int_split (n : ℕ) : |(∫ z : E₂, kpMoll n (fun w ↦ f (u.val w)) z * (z 0 * kpMoll n u.dx z
        + 2 * z 1 * kpMoll n uy z) * ψ z) - (∫ z : E₂, f (kpMoll n u.val z) * (z 0 *
        kpMoll n u.dx z + 2 * z 1 * kpMoll n uy z) * ψ z)| ≤ C_M * lpNorm (kpMoll n (fun w ↦
        f (u.val w)) - fun z ↦ f (u.val z)) 2 volume + (⨆ z : E₂, |f (u_cont z) -
        f (kpMoll n u.val z)|) * C_M * lpNorm indBR 2 volume := by
    have hc1 := (convolution_normedBump_contDiff (kpBump n) (Lp.memLp u.dx)).continuous
    have hc2 := (convolution_normedBump_contDiff (kpBump n) (Lp.memLp uy)).continuous
    have hc0 := (convolution_normedBump_contDiff (kpBump n) (Lp.memLp u.val)).continuous
    have hψ0 := hψ.continuous
    have hi_h : Integrable (fun z : E₂ ↦ kpMoll n (fun w ↦ f (u.val w)) z * (z 0 * kpMoll n u.dx z
        + 2 * z 1 * kpMoll n uy z) * ψ z) volume := by
      convert (convolution_normedBump_memLp2 (kpBump n) hfu_mem2).integrable_mul
        (hM_prop n).1 using 1; ext z; simp only [Pi.mul_apply]; ring
    have hi_f : Integrable (fun z : E₂ ↦ f (kpMoll n u.val z) * (z 0 * kpMoll n u.dx z +
        2 * z 1 * kpMoll n uy z) * ψ z) volume := (by fun_prop : Continuous fun z ↦
      f (kpMoll n u.val z) * (z 0 * kpMoll n u.dx z + 2 * z 1 * kpMoll n uy z) *
      ψ z).integrable_of_hasCompactSupport hψc.mul_left
    have hi_1 : Integrable (fun z : E₂ ↦ (kpMoll n (fun w ↦ f (u.val w)) z - f (u.val z)) *
        ((z 0 * kpMoll n u.dx z + 2 * z 1 * kpMoll n uy z) * ψ z)) volume := by
      convert ((convolution_normedBump_memLp2 (kpBump n) hfu_mem2).sub hfu_mem2).integrable_mul
        (hM_prop n).1 using 1
    have hi_2 : Integrable (fun z : E₂ ↦ (f (u_cont z) - f (kpMoll n u.val z)) * ((z 0 *
        kpMoll n u.dx z + 2 * z 1 * kpMoll n uy z) * ψ z)) volume := (by fun_prop : Continuous fun
      z ↦ (f (u_cont z) - f (kpMoll n u.val z)) * ((z 0 * kpMoll n u.dx z + 2 * z 1 *
      kpMoll n uy z) * ψ z)).integrable_of_hasCompactSupport hψc.mul_left.mul_left
    have hae_diff : (fun z : E₂ ↦ kpMoll n (fun w ↦ f (u.val w)) z * (z 0 * kpMoll n u.dx z +
        2 * z 1 * kpMoll n uy z) * ψ z - f (kpMoll n u.val z) * (z 0 * kpMoll n u.dx z + 2 * z 1 *
        kpMoll n uy z) * ψ z) =ᵐ[volume] fun z ↦ (kpMoll n (fun w ↦ f (u.val w)) z - f (u.val z))
        * ((z 0 * kpMoll n u.dx z + 2 * z 1 * kpMoll n uy z) * ψ z) + (f (u_cont z) -
        f (kpMoll n u.val z)) * ((z 0 * kpMoll n u.dx z + 2 * z 1 * kpMoll n uy z) * ψ z) := by
      filter_upwards [hu_ae] with z hz; simp only [hz]; ring
    rw [← integral_sub hi_h hi_f, integral_congr_ae hae_diff, integral_add hi_1 hi_2]
    have ht1 : |∫ z : E₂, (kpMoll n (fun w ↦ f (u.val w)) z - f (u.val z)) * ((z 0 *
        kpMoll n u.dx z + 2 * z 1 * kpMoll n uy z) * ψ z)| ≤ C_M * lpNorm (kpMoll n (fun w ↦
        f (u.val w)) - fun z ↦ f (u.val z)) 2 volume := by
      rw [mul_comm C_M]; exact (abs_integral_mul_le_lpNorm ((convolution_normedBump_memLp2
        (kpBump n) hfu_mem2).sub hfu_mem2) (hM_prop n).1).trans (mul_le_mul_of_nonneg_left
        (hM_lp_le n) lpNorm_nonneg)
    obtain ⟨Mf, hMf⟩ := (isCompact_Icc (a := -‖u_cont‖) (b := ‖u_cont‖)).bddAbove_image
      hf.norm.continuousOn
    have hsup_bdd : BddAbove (range fun z : E₂ ↦ |f (u_cont z) - f (kpMoll n u.val z)|) :=
      ⟨Mf + Mf, by rintro _ ⟨z, rfl⟩; exact (abs_sub _ _).trans (add_le_add (hMf ⟨u_cont z,
        abs_le.1 (hu_bdd z), rfl⟩) (hMf ⟨kpMoll n u.val z, abs_le.1 (hu_n_bdd n z), rfl⟩))⟩
    let S_n := ⨆ z : E₂, |f (u_cont z) - f (kpMoll n u.val z)|
    have hmono : |∫ z : E₂, (f (u_cont z) - f (kpMoll n u.val z)) * ((z 0 * kpMoll n u.dx z +
        2 * z 1 * kpMoll n uy z) * ψ z)| ≤ S_n * ∫ z : E₂, indBR z * |(z 0 * kpMoll n u.dx z +
        2 * z 1 * kpMoll n uy z) * ψ z| := by
      rw [← integral_const_mul]; refine abs_integral_le_integral_abs.trans (integral_mono hi_2.abs
        ((hind_mem2.integrable_mul (hM_prop n).1.abs).const_mul S_n) fun z ↦ ?_)
      rw [abs_mul]; by_cases hz : z ∈ B_R
      · rw [show indBR z = 1 from indicator_of_mem hz _, one_mul]
        exact mul_le_mul_of_nonneg_right (le_ciSup hsup_bdd z) (abs_nonneg _)
      · rw [hψ_supp_R z hz]; simp
    have hnorm_abs : lpNorm (fun z ↦ |(z 0 * kpMoll n u.dx z + 2 * z 1 * kpMoll n uy z) * ψ z|) 2
        volume = lpNorm (fun z ↦ (z 0 * kpMoll n u.dx z + 2 * z 1 * kpMoll n uy z) * ψ z) 2
        volume := by
      simp only [lpNorm]; exact congrArg ENNReal.toReal (eLpNorm_congr_norm_ae
        (hM_prop n).1.abs.aestronglyMeasurable (hM_prop n).1.aestronglyMeasurable
        (.of_forall fun z ↦ by simp))
    have ht2 : |∫ z : E₂, (f (u_cont z) - f (kpMoll n u.val z)) * ((z 0 * kpMoll n u.dx z + 2 * z 1
        * kpMoll n uy z) * ψ z)| ≤ S_n * C_M * lpNorm indBR 2 volume :=
      (hmono.trans (mul_le_mul_of_nonneg_left ((hnorm_abs ▸ (le_abs_self _).trans
        (abs_integral_mul_le_lpNorm hind_mem2 (hM_prop n).1.abs)).trans (mul_le_mul_of_nonneg_left
        (hM_lp_le n) lpNorm_nonneg)) (Real.iSup_nonneg fun _ ↦ abs_nonneg _))).trans_eq (by ring)
    exact (abs_add_le _ _).trans (add_le_add ht1 ht2)
  have hsup_tend : Tendsto (fun n ↦ ⨆ z : E₂, |f (u_cont z) - f (kpMoll n u.val z)|)
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨N, hN⟩ := eventually_atTop.1
      (Metric.tendstoUniformly_iff.1 hf_unif (ε / 2) (half_pos hε))
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.iSup_nonneg fun _ ↦ abs_nonneg _)]
    exact (ciSup_le fun z ↦ (by simpa [Real.dist_eq, abs_sub_comm] using (hN n hn z).le :
      |f (u_cont z) - f (kpMoll n u.val z)| ≤ ε / 2)).trans_lt (half_lt_self hε)
  have hbound_tend : Tendsto (fun n ↦ C_M * lpNorm (kpMoll n (fun w ↦ f (u.val w)) -
      fun z ↦ f (u.val z)) 2 volume + (⨆ z : E₂, |f (u_cont z) - f (kpMoll n u.val z)|) * C_M *
      lpNorm indBR 2 volume) atTop (𝓝 0) := by
    simpa [kpMoll, kpBump] using ((tendsto_lpNorm_normed_convolution_sub hfu_mem2).const_mul
      C_M).add ((hsup_tend.mul_const C_M).mul_const (lpNorm indBR 2 volume))
  rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hbound_tend ε hε
  refine ⟨N, fun n hn ↦ ?_⟩; have hNn := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (add_nonneg (mul_nonneg hC_M lpNorm_nonneg)
    (mul_nonneg (mul_nonneg (Real.iSup_nonneg fun _ ↦ abs_nonneg _) hC_M) lpNorm_nonneg))] at hNn
  rw [Real.dist_eq, sub_zero]; exact (h_int_split n).trans_lt hNn

/-- **KP-II Pohozaev action identity**: every weak solution `u : PlanarKPEnergy` under continuous
subcritical growth bounds $2 < q \le p < 6$ and primitive `F` ($F' = f$, $F(0) = 0$) satisfies
$$\frac{1}{2}\,\mathrm{homoNormSq}(u) - \frac{3\lambda}{2}\,\|u\|_{L^2}^2
  - 3 \int_{\mathbb{R}^2} F(u(z))\,dz = 0.$$ -/
theorem pohozaev_action_identity_of_weak {u : PlanarKPEnergy} {lambda_ : ℝ} {f F : ℝ → ℝ}
    (hf : Continuous f) {q p C_f : ℝ} (hq : 2 < q) (hqp : q ≤ p) (hp : p < 6) (hC : 0 ≤ C_f)
    (hfb : ∀ t : ℝ, |f t| ≤ C_f * (|t| ^ (q - 1) + |t| ^ (p - 1)))
    (hF : ∀ t : ℝ, HasDerivAt F (f t) t) (hF0 : F 0 = 0)
    (hweak : ∀ v : PlanarKPEnergy,
      ⟪u.dx, v.dx⟫_ℝ + ⟪u.antiderivDy, v.antiderivDy⟫_ℝ - lambda_ * ⟪u.val, v.val⟫_ℝ -
        ∫ z : E₂, f (u.val z) * v.val z = 0) :
    (1 / 2 : ℝ) * homoNormSq u - (3 * lambda_ / 2) * ‖u.val‖ ^ 2 -
      3 * ∫ z : E₂, F (u.val z) = 0 := by
  obtain ⟨uxx, uy, wzz, u_cont, hMem, hu_ae, hu_bdd, huy_antideriv, hwzz_schwartz, hpde⟩ :=
    exists_anisoW21_and_pde_of_weak hf hq hqp hp hC hfb hweak
  have hfu_mem2 : MemLp (fun z : E₂ ↦ f (u.val z)) 2 volume :=
    (((Lp.memLp uxx).neg.add (Lp.memLp wzz)).sub ((Lp.memLp u.val).const_smul lambda_)).ae_eq hpde
  have hdu_y (n : ℕ) (z : E₂) : fderiv ℝ (kpMoll n u.val) z e₁ = kpMoll n uy z :=
    fderiv_convolution_normedBump_of_weak (kpBump n) ((Lp.memLp u.val).locallyIntegrable one_le_two)
      e₁ (fun φ hφ hφc ↦ hMem.integral_mul_y hφ hφc) z
  have hdw_x (n : ℕ) (z : E₂) : fderiv ℝ (kpMoll n u.antiderivDy) z e₀ = kpMoll n uy z :=
    fderiv_convolution_normedBump_of_weak (kpBump n)
      ((Lp.memLp u.antiderivDy).locallyIntegrable one_le_two) e₀ (fun φ hφ hφc ↦ by
        let φs : 𝓢(E₂, ℝ) := hφc.toSchwartzMap hφ
        have hφ_coe : (φs : E₂ → ℝ) = φ := funext (hφc.toSchwartzMap_toFun hφ)
        have hd : ∀ t : E₂, fderiv ℝ φ t e₀ = ∂_{e₀} φs t := fun t ↦ by
          rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, hφ_coe]
        simp_rw [hd, ← hφ_coe]; exact huy_antideriv φs) z
  have hdwzz_x (n : ℕ) (z : E₂) :
      fderiv ℝ (kpMoll n wzz) z e₀ = fderiv ℝ (kpMoll n u.antiderivDy) z e₁ :=
    fderiv_convolution_normedBump_wzz_eq (kpBump n) ((Lp.memLp wzz).locallyIntegrable one_le_two)
      ((Lp.memLp u.antiderivDy).locallyIntegrable one_le_two) hwzz_schwartz z
  have hpde_n (n : ℕ) (z : E₂) :
      -kpMoll n uxx z + kpMoll n wzz z - lambda_ * kpMoll n u.val z =
        kpMoll n (fun w ↦ f (u.val w)) z := by
    have hex {g : E₂ → ℝ} (hg : MemLp g 2 volume) :
        Integrable (fun t : E₂ ↦ (kpBump n).normed volume t * g (z - t)) volume := by
      simpa [ContinuousLinearMap.lsmul_apply] using
        ((kpBump n).hasCompactSupport_normed.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
          (kpBump n).continuous_normed (hg.locallyIntegrable one_le_two) z).integrable
    have h1 := hex (Lp.memLp uxx); have h2 := hex (Lp.memLp wzz); have h3 := hex (Lp.memLp u.val)
    have h1n : Integrable (fun t : E₂ ↦ -((kpBump n).normed volume t * uxx (z - t))) volume := by
      convert h1.neg using 1
    have h12 : Integrable (fun t : E₂ ↦ -((kpBump n).normed volume t * uxx (z - t)) +
        (kpBump n).normed volume t * wzz (z - t)) volume := by convert h1n.add h2 using 1
    have h3l : Integrable (fun t : E₂ ↦ lambda_ * ((kpBump n).normed volume t * u.val (z - t)))
        volume := by convert h3.const_mul lambda_ using 1
    calc -kpMoll n uxx z + kpMoll n wzz z - lambda_ * kpMoll n u.val z
        = (∫ t : E₂, -((kpBump n).normed volume t * uxx (z - t))) +
            (∫ t : E₂, (kpBump n).normed volume t * wzz (z - t)) -
            (∫ t : E₂, lambda_ * ((kpBump n).normed volume t * u.val (z - t))) := by
              simp only [kpMoll, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul,
                integral_neg, integral_const_mul]
      _ = ∫ t : E₂, (-((kpBump n).normed volume t * uxx (z - t)) +
            (kpBump n).normed volume t * wzz (z - t) -
            lambda_ * ((kpBump n).normed volume t * u.val (z - t))) := by
              rw [← integral_add h1n h2, ← integral_sub h12 h3l]
      _ = kpMoll n (fun w ↦ f (u.val w)) z := by
              simpa only [kpMoll, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
                using integral_congr_ae ((((volume : Measure E₂).measurePreserving_sub_left
                  z).quasiMeasurePreserving.ae_eq_comp hpde).mono fun t ht ↦ by
                  change -uxx (z - t) + wzz (z - t) - lambda_ * u.val (z - t) = f (u.val (z - t))
                    at ht
                  linarith [congrArg ((kpBump n).normed volume t * ·) ht])
  have hu_n_eq (n : ℕ) (z : E₂) : kpMoll n u.val z = kpMoll n u_cont z := by
    simp only [kpMoll, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    refine integral_congr_ae ?_
    filter_upwards [((volume : Measure E₂).measurePreserving_sub_left
      z).quasiMeasurePreserving.ae_eq_comp hu_ae] with t ht
    change u.val (z - t) = u_cont (z - t) at ht; rw [ht]
  have hu_n_unif : TendstoUniformly (fun n ↦ kpMoll n u.val) u_cont atTop := by
    rw [Metric.tendstoUniformly_iff]; intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.1 (ContDiffBump.tendstoUniformly_normed_convolution
      (μ := volume) (ContDiffBump.tendsto_rOut_shrinking one_pos)
      (ZeroAtInftyContinuousMap.uniformContinuous u_cont)) ε hε] with n hn z
    simpa [kpMoll, kpBump, hu_n_eq n z] using hn z
  have hu_n_bdd (n : ℕ) (z : E₂) : |kpMoll n u.val z| ≤ ‖u_cont‖ := by
    rw [hu_n_eq n z]; simpa [kpMoll, Real.norm_eq_abs] using ContDiffBump.norm_normed_convolution_le
      (μ := volume) (kpBump n) (g := (u_cont : E₂ → ℝ))
      (.of_forall fun w ↦ by simpa [Real.norm_eq_abs] using hu_bdd w) z
  have hcomp_unif {G : ℝ → ℝ} (hG : Continuous G) :
      TendstoUniformly (fun n z ↦ G (kpMoll n u.val z)) (fun z ↦ G (u_cont z)) atTop := by
    have huc := isCompact_Icc.uniformContinuousOn_of_continuous
      (hG.continuousOn (s := Icc (-‖u_cont‖) ‖u_cont‖))
    rw [Metric.tendstoUniformly_iff] at hu_n_unif ⊢; intro ε hε
    obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformContinuousOn_iff.1 huc ε hε
    filter_upwards [hu_n_unif δ hδpos] with n hn z
    exact hδ (u_cont z) (abs_le.1 (hu_bdd z)) (kpMoll n u.val z) (abs_le.1 (hu_n_bdd n z)) (hn z)
  have hF_cont : Continuous F := continuous_iff_continuousAt.mpr fun x ↦ (hF x).continuousAt
  obtain ⟨MF, hMF⟩ := (isCompact_Icc (a := -‖u_cont‖) (b := ‖u_cont‖)).bddAbove_image
    hF_cont.norm.continuousOn
  let ce (g : E₂ → ℝ) (i : Fin 2) (v : E₂) (R : ℝ) : ℝ :=
    ∫ z : E₂, g z * (z i * fderiv ℝ (kpRadialCutoff R) z v)
  let err_R (R : ℝ) : ℝ := (1 / 2 : ℝ) * ce (u.dx ^ 2) 0 e₀ R - ce (u.dx ^ 2) 1 e₁ R +
    2 * ce (u.dx * uy) 1 e₀ R - (1 / 2 : ℝ) * ce (u.antiderivDy ^ 2) 0 e₀ R +
    ce (u.antiderivDy * u.val) 0 e₁ R - ce (wzz * u.val) 0 e₀ R +
    ce (u.antiderivDy ^ 2) 1 e₁ R - 2 * ce (wzz * u.antiderivDy) 1 e₀ R +
    (lambda_ / 2) * ce (u.val ^ 2) 0 e₀ R + lambda_ * ce (u.val ^ 2) 1 e₁ R +
    ce (fun z ↦ F (u.val z)) 0 e₀ R + 2 * ce (fun z ↦ F (u.val z)) 1 e₁ R
  let main_R (R : ℝ) : ℝ := -(1 / 2 : ℝ) * (∫ z : E₂, u.dx z ^ 2 * kpRadialCutoff R z) +
    (1 / 2 : ℝ) * (∫ z : E₂, u.antiderivDy z ^ 2 * kpRadialCutoff R z) -
    (∫ z : E₂, wzz z * u.val z * kpRadialCutoff R z) +
    (3 * lambda_ / 2) * (∫ z : E₂, u.val z ^ 2 * kpRadialCutoff R z) +
    3 * (∫ z : E₂, F (u.val z) * kpRadialCutoff R z)
  have hR_eq (R : ℝ) (hR : 1 ≤ R) : main_R R + err_R R = 0 := by
    have hRpos : 0 < R := lt_of_lt_of_le one_pos hR
    let ψ := kpRadialCutoff R; have hψ := kpRadialCutoff_contDiff R
    have hψc := kpRadialCutoff_hasCompactSupport hRpos
    have hψ_bdd : ∀ z : E₂, |ψ z| ≤ 1 := fun z ↦ by
      rw [abs_of_nonneg (kpRadialCutoff_nonneg R z)]; exact kpRadialCutoff_le_one R z
    obtain ⟨M_χ, hMχ, hMχb⟩ := exists_bound_fderiv_kpCutoffBump
    have ht_ψ (a b : Lp ℝ 2 (volume : Measure E₂)) := tendsto_integral_kpMoll_mul_kpMoll
      zero_le_one (Lp.memLp a) (Lp.memLp b) hψ.continuous.aestronglyMeasurable hψ_bdd
    have ht_c (a b : Lp ℝ 2 (volume : Measure E₂)) (i : Fin 2) (v : E₂) (hv : ‖v‖ = 1) :
        Tendsto (fun n ↦ ∫ z : E₂, kpMoll n a z * kpMoll n b z * (z i * fderiv ℝ ψ z v))
          atTop (𝓝 (∫ z : E₂, a z * b z * (z i * fderiv ℝ ψ z v))) :=
      tendsto_integral_kpMoll_mul_kpMoll (by positivity) (Lp.memLp a) (Lp.memLp b)
        (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).continuous.mul
          ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const)).aestronglyMeasurable)
        (bound_coord_mul_fderiv_kpRadialCutoff hRpos i v hv hMχ hMχb)
    have ht_ψ2 (a : Lp ℝ 2 (volume : Measure E₂)) : Tendsto
        (fun n ↦ ∫ z : E₂, kpMoll n a z ^ 2 * ψ z) atTop (𝓝 (∫ z : E₂, a z ^ 2 * ψ z)) := by
      simpa only [sq] using ht_ψ a a
    have ht_c2 (a : Lp ℝ 2 (volume : Measure E₂)) (i : Fin 2) (v : E₂) (hv : ‖v‖ = 1) : Tendsto
        (fun n ↦ ∫ z : E₂, kpMoll n a z ^ 2 * (z i * fderiv ℝ ψ z v)) atTop
        (𝓝 (∫ z : E₂, a z ^ 2 * (z i * fderiv ℝ ψ z v))) := by simpa only [sq] using ht_c a a i v hv
    let n0 := norm_basis_single 0; let n1 := norm_basis_single 1
    let s1 := (((((ht_ψ2 u.dx).const_mul (-(1 / 2 : ℝ))).add
      ((ht_ψ2 u.antiderivDy).const_mul (1 / 2 : ℝ))).sub (ht_ψ wzz u.val)).add
      ((ht_ψ2 u.val).const_mul (3 * lambda_ / 2))).add
      ((ht_c2 u.dx 0 e₀ n0).const_mul (1 / 2 : ℝ))
    let s2 := (((s1.sub (ht_c2 u.dx 1 e₁ n1)).add ((ht_c u.dx uy 1 e₀ n0).const_mul 2)).sub
      ((ht_c2 u.antiderivDy 0 e₀ n0).const_mul (1 / 2 : ℝ))).add
      (ht_c u.antiderivDy u.val 0 e₁ n1)
    let hcomb := ((((s2.sub (ht_c wzz u.val 0 e₀ n0)).add (ht_c2 u.antiderivDy 1 e₁ n1)).sub
      ((ht_c wzz u.antiderivDy 1 e₀ n0).const_mul 2)).add
      ((ht_c2 u.val 0 e₀ n0).const_mul (lambda_ / 2))).add ((ht_c2 u.val 1 e₁ n1).const_mul lambda_)
    let cd (a : Lp ℝ 2 (volume : Measure E₂)) (n : ℕ) :=
      convolution_normedBump_contDiff (kpBump n) (Lp.memLp a)
    have h_lhs_lim := (hcomb.congr fun n ↦ smooth_cutoff_pohozaev_eq lambda_
      (cd u.val n) (cd u.dx n) (cd u.antiderivDy n) (cd uxx n) (cd uy n) (cd wzz n) hψ hψc
      (fderiv_convolution_normedBump_dx_val (kpBump n) u) (hdu_y n)
      (fderiv_convolution_normedBump_dx_dx (kpBump n) u hMem) (hdw_x n) (hdwzz_x n)
      (hpde_n n)).mono_right (le_of_eq (congrArg 𝓝 (by dsimp only [main_R, err_R, ce, ψ])))
    have h_diff_rhs := tendsto_mollified_nl_cutoff_diff hf (uy := uy) hu_ae hu_bdd hfu_mem2
      (hcomp_unif hf) hu_n_bdd R hRpos
    have hψdx : Continuous (fun z : E₂ ↦ fderiv ℝ ψ z e₀) :=
      (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hψdy : Continuous (fun z : E₂ ↦ fderiv ℝ ψ z e₁) :=
      (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hlim (η : E₂ → ℝ) (hη : Integrable η volume) : Tendsto (fun n ↦ ∫ z : E₂,
        F (kpMoll n u.val z) * η z) atTop (𝓝 (∫ z : E₂, F (u.val z) * η z)) := by
      rw [← integral_congr_ae (hu_ae.symm.mono fun z hz ↦ congrArg (fun t ↦ F t * η z) hz)]
      exact tendsto_integral_uniform_mul_integrable (fun n ↦ hF_cont.comp (cd u.val n).continuous)
        (hF_cont.comp u_cont.continuous) ⟨MF, fun n z ↦ hMF ⟨kpMoll n u.val z, abs_le.1
          (hu_n_bdd n z), rfl⟩⟩ ⟨MF, fun z ↦ hMF ⟨u_cont z, abs_le.1 (hu_bdd z), rfl⟩⟩
        hη (hcomp_unif hF_cont)
    have h_rhs_lim := ((((hlim ψ (hψ.continuous.integrable_of_hasCompactSupport hψc)).const_mul
        (-3 : ℝ)).sub (hlim _ ((by fun_prop : Continuous fun z ↦ z 0 * fderiv ℝ ψ z e₀)
          |>.integrable_of_hasCompactSupport (hasCompactSupport_dir hψc e₀).mul_left))).sub
        ((hlim _ ((by fun_prop : Continuous fun z ↦ z 1 * fderiv ℝ ψ z e₁)
          |>.integrable_of_hasCompactSupport
          (hasCompactSupport_dir hψc e₁).mul_left)).const_mul (2 : ℝ))).congr fun n ↦
      (smooth_cutoff_primitive_rhs_eq f F hf hF (cd u.val n) hψ hψc
        (fderiv_convolution_normedBump_dx_val (kpBump n) u) (hdu_y n)).symm
    have h_eq_lim := tendsto_nhds_unique ((h_lhs_lim.sub h_diff_rhs).congr fun n ↦
      sub_sub_cancel _ _) h_rhs_lim
    dsimp only [main_R, err_R, ce, ψ] at h_eq_lim ⊢
    simp only [Pi.pow_apply, Pi.mul_apply]; linarith
  have hint_F := integrable_primitive_comp_val u hF hF0 hq hqp hp hC hfb
  have hi_sq (a : Lp ℝ 2 (volume : Measure E₂)) : Integrable (fun z : E₂ ↦ a z ^ 2) volume := by
    simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp a).integrable_sq
  have hL_main : Tendsto main_R atTop (𝓝 (-(1 / 2 : ℝ) * ‖u.dx‖ ^ 2 +
      (1 / 2 : ℝ) * ‖u.antiderivDy‖ ^ 2 - (∫ z : E₂, wzz z * u.val z) +
      (3 * lambda_ / 2) * ‖u.val‖ ^ 2 + 3 * (∫ z : E₂, F (u.val z)))) := by
    have l1 := (tendsto_integral_dominated_cutoff_one (hi_sq u.dx)).const_mul (-(1 / 2 : ℝ))
    have l2 := (tendsto_integral_dominated_cutoff_one (hi_sq u.antiderivDy)).const_mul (1 / 2 : ℝ)
    have l3 := tendsto_integral_dominated_cutoff_one
      (by convert (Lp.memLp wzz).integrable_mul (Lp.memLp u.val) using 1)
    have l4 := (tendsto_integral_dominated_cutoff_one (hi_sq u.val)).const_mul (3 * lambda_ / 2)
    have l5 := (tendsto_integral_dominated_cutoff_one hint_F).const_mul (3 : ℝ)
    rw [← norm_sq_lp_eq_integral_sq u.dx] at l1
    rw [← norm_sq_lp_eq_integral_sq u.antiderivDy] at l2
    rw [← norm_sq_lp_eq_integral_sq u.val] at l4; exact (((l1.add l2).sub l3).add l4).add l5
  have hL_err : Tendsto err_R atTop (𝓝 0) := by
    let tc {g : E₂ → ℝ} (hg : Integrable g volume) :=
      tendsto_integral_dominated_cutoff_coord_deriv_zero hg
    have im (a b : Lp ℝ 2 (volume : Measure E₂)) : Integrable (fun z : E₂ ↦ a z * b z) volume := by
      convert (Lp.memLp a).integrable_mul (Lp.memLp b) using 1
    let n0 := norm_basis_single 0; let n1 := norm_basis_single 1
    simpa [err_R, ce, Pi.pow_apply, Pi.mul_apply] using ((((((((((((tc (hi_sq u.dx) 0 e₀
      n0).const_mul (1 / 2 : ℝ)).sub (tc (hi_sq u.dx) 1 e₁ n1)).add ((tc (im u.dx uy) 1 e₀
      n0).const_mul 2)).sub ((tc (hi_sq u.antiderivDy) 0 e₀ n0).const_mul (1 / 2 : ℝ))).add
      (tc (im u.antiderivDy u.val) 0 e₁ n1)).sub (tc (im wzz u.val) 0 e₀ n0)).add
      (tc (hi_sq u.antiderivDy) 1 e₁ n1)).sub ((tc (im wzz u.antiderivDy) 1 e₀ n0).const_mul
      2)).add ((tc (hi_sq u.val) 0 e₀ n0).const_mul (lambda_ / 2))).add ((tc (hi_sq u.val) 1 e₁
      n1).const_mul lambda_)).add (tc hint_F 0 e₀ n0)).add ((tc hint_F 1 e₁ n1).const_mul 2)
  have h0 := tendsto_nhds_unique ((hL_main.add hL_err).congr'
    (eventually_atTop.2 ⟨1, fun R hR ↦ hR_eq R hR⟩)) tendsto_const_nhds
  rw [integral_wzz_mul_val_eq_norm_antiderivDy_sq hweak hMem hpde] at h0
  rw [homoNormSq_def]; linarith

/-- **KP-II Pohozaev identity**: every weak solution `u : PlanarKPEnergy` under continuous
subcritical growth bounds $2 < q \le p < 6$ and primitive `F` ($F' = f$, $F(0) = 0$) satisfies
$\frac{2}{3}\,\mathrm{homoNormSq}(u) = \int_{\mathbb{R}^2} (f(u(z)) u(z) - 2 F(u(z)))\,dz$. -/
theorem pohozaev_identity_of_weak {u : PlanarKPEnergy} {lambda_ : ℝ} {f F : ℝ → ℝ}
    (hf : Continuous f) {q p C_f : ℝ} (hq : 2 < q) (hqp : q ≤ p) (hp : p < 6) (hC : 0 ≤ C_f)
    (hfb : ∀ t : ℝ, |f t| ≤ C_f * (|t| ^ (q - 1) + |t| ^ (p - 1)))
    (hF : ∀ t : ℝ, HasDerivAt F (f t) t) (hF0 : F 0 = 0)
    (hweak : ∀ v : PlanarKPEnergy, ⟪u.dx, v.dx⟫_ℝ + ⟪u.antiderivDy, v.antiderivDy⟫_ℝ -
      lambda_ * ⟪u.val, v.val⟫_ℝ - ∫ z : E₂, f (u.val z) * v.val z = 0) :
    (2 / 3 : ℝ) * homoNormSq u = ∫ z : E₂, (f (u.val z) * u.val z - 2 * F (u.val z)) := by
  have hact := pohozaev_action_identity_of_weak hf hq hqp hp hC hfb hF hF0 hweak
  have hw := hweak u
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    ← homoNormSq_def] at hw
  rw [integral_sub (integrable_nl_mul_val u u hf hq hqp hp hfb)
    ((integrable_primitive_comp_val u hF hF0 hq hqp hp hC hfb).const_mul 2), integral_const_mul]
  linarith

/-- Primitive-free form of the KP-II Pohozaev identity using $F(t) = \int_0^t f(s)\,ds$. -/
theorem pohozaev_identity_intervalIntegral_of_weak {u : PlanarKPEnergy} {lambda_ : ℝ} {f : ℝ → ℝ}
    (hf : Continuous f) {q p C_f : ℝ} (hq : 2 < q) (hqp : q ≤ p) (hp : p < 6) (hC : 0 ≤ C_f)
    (hfb : ∀ t : ℝ, |f t| ≤ C_f * (|t| ^ (q - 1) + |t| ^ (p - 1)))
    (hweak : ∀ v : PlanarKPEnergy, ⟪u.dx, v.dx⟫_ℝ + ⟪u.antiderivDy, v.antiderivDy⟫_ℝ -
      lambda_ * ⟪u.val, v.val⟫_ℝ - ∫ z : E₂, f (u.val z) * v.val z = 0) :
    (2 / 3 : ℝ) * homoNormSq u =
      ∫ z : E₂, (f (u.val z) * u.val z - 2 * ∫ s in (0 : ℝ)..u.val z, f s) :=
  pohozaev_identity_of_weak hf hq hqp hp hC hfb
    (hasDerivAt_intervalIntegral_primitive hf) (intervalIntegral_primitive_zero f) hweak

end PohozaevProof
/-! ### Section 4: Power Nonlinearities, Nonexistence, and Witnesses -/
section PowerCorollariesAndWitnesses

private lemma continuous_power_nonlinearity (c : ℝ) {p : ℝ} (hp : 2 < p) :
    Continuous (fun t : ℝ ↦ c * |t| ^ (p - 2) * t) :=
  (continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith))).mul continuous_id

private lemma hasDerivAt_power_primitive (c : ℝ) {p : ℝ} (hp : 2 < p) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (c / p) * |s| ^ p) (c * |t| ^ (p - 2) * t) t := by
  have hp0 : p ≠ 0 := by linarith
  have hrpow {u : ℝ} (hu : 0 < u) : u ^ (p - 1) = u ^ (p - 2) * u := by
    conv_rhs => rhs; rw [← Real.rpow_one u]
    rw [← Real.rpow_add hu]; congr 1; ring
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have h1 : HasDerivAt (fun s : ℝ ↦ (c / p) * (-s) ^ p)
        ((c / p) * (p * (-t) ^ (p - 1) * (-1))) t := by
      simpa [Function.comp_def, smul_eq_mul] using ((Real.hasDerivAt_rpow_const (p := p)
        (Or.inl (by linarith : -t ≠ 0))).comp t (hasDerivAt_id t).neg).const_mul (c / p)
    refine (h1.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Iio.mem_nhds ht)
      fun s (hs : s < 0) ↦ by dsimp only; rw [abs_of_neg hs])).congr_deriv
      (by rw [abs_of_neg ht, hrpow (by linarith)]; field_simp [hp0])
  · simp only [abs_zero, Real.zero_rpow (by linarith : p - 2 ≠ 0), mul_zero]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hev : (fun h : ℝ ↦ h⁻¹ • ((c / p) * |0 + h| ^ p - (c / p) * |0| ^ p)) =ᶠ[𝓝[≠] 0]
        fun h : ℝ ↦ (c / p) * (h⁻¹ * |h| ^ p) := by
      filter_upwards [self_mem_nhdsWithin] with h _; simp [Real.zero_rpow hp0, smul_eq_mul]; ring
    have hp1 : 0 < p - 1 := by linarith
    have htend : Tendsto (fun h : ℝ ↦ |h| ^ (p - 1)) (𝓝[≠] 0) (𝓝 0) := by
      simpa [Real.zero_rpow hp1.ne'] using ((continuous_abs.rpow_const fun _ ↦ Or.inr
        hp1.le).continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have h0 : Tendsto (fun h : ℝ ↦ |c / p| * |h| ^ (p - 1)) (𝓝[≠] 0) (𝓝 0) := by
      simpa using htend.const_mul |c / p|
    refine Tendsto.congr' hev.symm (tendsto_zero_iff_norm_tendsto_zero.mpr (h0.congr' ?_))
    filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    have hdiv : |h|⁻¹ * |h| ^ p = |h| ^ (p - 1) := by
      rw [← Real.rpow_neg_one |h|, ← Real.rpow_add (abs_pos.mpr hh)]; congr 1; ring
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_inv,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg h) _), hdiv]
  · have h1 : HasDerivAt (fun s : ℝ ↦ (c / p) * s ^ p) ((c / p) * (p * t ^ (p - 1))) t := by
      simpa [smul_eq_mul] using (Real.hasDerivAt_rpow_const (p := p) (Or.inl ht.ne')).const_mul
        (c / p)
    refine (h1.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds ht)
      fun s (hs : 0 < s) ↦ by dsimp only; rw [abs_of_pos hs])).congr_deriv
      (by rw [abs_of_pos ht, hrpow ht]; field_simp [hp0])

private lemma abs_rpow_sub_two_mul_sq (p : ℝ) (hp : p ≠ 0) (t : ℝ) :
    |t| ^ (p - 2) * (t * t) = |t| ^ p := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [Real.zero_rpow hp]
  · have hsq : t * t = |t| ^ (2 : ℝ) := by rw [← sq, ← sq_abs t]; norm_cast
    rw [hsq, ← Real.rpow_add (abs_pos.mpr ht)]; congr 1; ring

/-- **Power-nonlinearity KP-II Pohozaev identity**: for $f(t) = c\,|t|^{p-2}t$ ($2 < p < 6$),
$\frac{2}{3}\,\mathrm{homoNormSq}(u) = c\,\frac{p - 2}{p}\int_{\mathbb{R}^2} |u(z)|^p\,dz$. -/
theorem pohozaev_identity_power_of_weak {u : PlanarKPEnergy} {lambda_ c p : ℝ}
    (hp2 : 2 < p) (hp6 : p < 6)
    (hweak : ∀ v : PlanarKPEnergy, ⟪u.dx, v.dx⟫_ℝ + ⟪u.antiderivDy, v.antiderivDy⟫_ℝ -
      lambda_ * ⟪u.val, v.val⟫_ℝ - ∫ z : E₂, (c * |u.val z| ^ (p - 2) * u.val z) * v.val z = 0) :
    (2 / 3 : ℝ) * homoNormSq u = c * ((p - 2) / p) * ∫ z : E₂, |u.val z| ^ p := by
  have hfb (t : ℝ) : |c * |t| ^ (p - 2) * t| ≤ (|c| / 2 + 1) * (|t| ^ (p - 1) + |t| ^ (p - 1)) := by
    rcases eq_or_ne t 0 with rfl | ht
    · simp [Real.zero_rpow (by linarith : p - 1 ≠ 0)]
    · have htp : |t| ^ (p - 2) * |t| = |t| ^ (p - 1) := by
        conv_lhs => rhs; rw [← Real.rpow_one |t|]
        rw [← Real.rpow_add (abs_pos.mpr ht)]; congr 1; ring
      rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) _), mul_assoc, htp]
      nlinarith [Real.rpow_nonneg (abs_nonneg t) (p - 1), abs_nonneg c]
  have hpoh := pohozaev_identity_of_weak (continuous_power_nonlinearity c hp2) hp2 le_rfl hp6
    (by positivity) hfb (hasDerivAt_power_primitive c hp2)
    (by rw [abs_zero, Real.zero_rpow (by linarith), mul_zero]) hweak
  have hp0 : p ≠ 0 := by linarith
  rw [hpoh, show (fun z : E₂ ↦ (c * |u.val z| ^ (p - 2) * u.val z) * u.val z -
        2 * ((c / p) * |u.val z| ^ p)) = fun z : E₂ ↦ (c * ((p - 2) / p)) * |u.val z| ^ p from
      funext fun z ↦ by rw [show (c * |u.val z| ^ (p - 2) * u.val z) * u.val z - 2 * ((c / p) *
        |u.val z| ^ p) = c * (|u.val z| ^ (p - 2) * (u.val z * u.val z)) - 2 * (c / p) *
        |u.val z| ^ p by ring, abs_rpow_sub_two_mul_sq p hp0]; field_simp [hp0], integral_const_mul]

/-- Multiplier relation for pure-power weak KP-II solutions ($f(t) = c\,|t|^{p-2}t$, $2 < p < 6$):
$(p - 6)\,\mathrm{homoNormSq}(u) = 3(p - 2)\,\lambda\,\|u\|_{L^2}^2$. -/
theorem pohozaev_lambda_relation_power_of_weak {u : PlanarKPEnergy} {lambda_ c p : ℝ}
    (hp2 : 2 < p) (hp6 : p < 6)
    (hweak : ∀ v : PlanarKPEnergy, ⟪u.dx, v.dx⟫_ℝ + ⟪u.antiderivDy, v.antiderivDy⟫_ℝ -
      lambda_ * ⟪u.val, v.val⟫_ℝ - ∫ z : E₂, (c * |u.val z| ^ (p - 2) * u.val z) * v.val z = 0) :
    (p - 6) * homoNormSq u = 3 * (p - 2) * lambda_ * ‖u.val‖ ^ 2 := by
  have hpoh := pohozaev_identity_power_of_weak hp2 hp6 hweak; have hw := hweak u
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    ← homoNormSq_def] at hw
  have hp0 : p ≠ 0 := by linarith
  rw [show (fun z : E₂ ↦ (c * |u.val z| ^ (p - 2) * u.val z) * u.val z) =
      fun z ↦ c * |u.val z| ^ p from funext fun z ↦ by
      rw [mul_assoc, mul_assoc, abs_rpow_sub_two_mul_sq p hp0], integral_const_mul] at hw
  have h1 : p * ((2 / 3 : ℝ) * homoNormSq u) = (p - 2) * (c * ∫ z : E₂, |u.val z| ^ p) := by
    rw [hpoh]; field_simp [hp0]
  have h2 : c * ∫ z : E₂, |u.val z| ^ p = homoNormSq u - lambda_ * ‖u.val‖ ^ 2 := by linarith
  rw [h2] at h1; linarith

/-- Nonexistence of nontrivial weak KP-II solutions with $c\,|u|^{p-2}u$ ($2 < p < 6$) for
$\lambda \ge 0$. -/
theorem eq_zero_of_weak_power_of_nonneg {u : PlanarKPEnergy} {lambda_ c p : ℝ}
    (hp2 : 2 < p) (hp6 : p < 6) (hlam : 0 ≤ lambda_)
    (hweak : ∀ v : PlanarKPEnergy, ⟪u.dx, v.dx⟫_ℝ + ⟪u.antiderivDy, v.antiderivDy⟫_ℝ -
      lambda_ * ⟪u.val, v.val⟫_ℝ - ∫ z : E₂, (c * |u.val z| ^ (p - 2) * u.val z) * v.val z = 0) :
    u = 0 := by
  have hrel := pohozaev_lambda_relation_power_of_weak hp2 hp6 hweak
  have hzero : (p - 6) * homoNormSq u = 0 := le_antisymm
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) (homoNormSq_nonneg u)) (hrel ▸ by positivity)
  exact (homoNormSq_eq_zero_iff u).1 ((mul_eq_zero.mp hzero).resolve_left (by linarith))

/-- Nonexistence of nontrivial weak KP-II solutions in the defocusing regime $c \le 0$
($2 < p < 6$). -/
theorem eq_zero_of_weak_power_nonpos {u : PlanarKPEnergy} {lambda_ c p : ℝ}
    (hp2 : 2 < p) (hp6 : p < 6) (hc : c ≤ 0)
    (hweak : ∀ v : PlanarKPEnergy, ⟪u.dx, v.dx⟫_ℝ + ⟪u.antiderivDy, v.antiderivDy⟫_ℝ -
      lambda_ * ⟪u.val, v.val⟫_ℝ - ∫ z : E₂, (c * |u.val z| ^ (p - 2) * u.val z) * v.val z = 0) :
    u = 0 := by
  have hpoh := pohozaev_identity_power_of_weak hp2 hp6 hweak
  have hzero : (2 / 3 : ℝ) * homoNormSq u = 0 := le_antisymm (hpoh ▸ mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg hc (by positivity)) (integral_nonneg fun _ ↦ by positivity))
    (mul_nonneg (by positivity) (homoNormSq_nonneg u))
  exact (homoNormSq_eq_zero_iff u).1 ((mul_eq_zero.mp hzero).resolve_left (by norm_num))

/-- Zero-solution non-vacuity check: `u = 0` satisfies the weak KP-II equation when `f 0 = 0`,
together with both Pohozaev identities. -/
theorem pohozaev_zero_witness {lambda_ : ℝ} {f F : ℝ → ℝ} (hf : Continuous f)
    {q p C_f : ℝ} (hq : 2 < q) (hqp : q ≤ p) (hp : p < 6) (hC : 0 ≤ C_f)
    (hfb : ∀ t : ℝ, |f t| ≤ C_f * (|t| ^ (q - 1) + |t| ^ (p - 1))) (hf0 : f 0 = 0)
    (hF : ∀ t : ℝ, HasDerivAt F (f t) t) (hF0 : F 0 = 0) :
    (∀ v : PlanarKPEnergy, ⟪(0 : PlanarKPEnergy).dx, v.dx⟫_ℝ +
        ⟪(0 : PlanarKPEnergy).antiderivDy, v.antiderivDy⟫_ℝ - lambda_ *
        ⟪(0 : PlanarKPEnergy).val, v.val⟫_ℝ - ∫ z : E₂, f ((0 : PlanarKPEnergy).val z) * v.val z
        = 0) ∧ ((1 / 2 : ℝ) * homoNormSq (0 : PlanarKPEnergy) - (3 * lambda_ / 2) *
        ‖(0 : PlanarKPEnergy).val‖ ^ 2 - 3 * (∫ z : E₂, F ((0 : PlanarKPEnergy).val z)) = 0) ∧
      ((2 / 3 : ℝ) * homoNormSq (0 : PlanarKPEnergy) = ∫ z : E₂, (f ((0 : PlanarKPEnergy).val z) *
        (0 : PlanarKPEnergy).val z - 2 * F ((0 : PlanarKPEnergy).val z))) := by
  have hweak0 : ∀ v : PlanarKPEnergy, ⟪(0 : PlanarKPEnergy).dx, v.dx⟫_ℝ +
      ⟪(0 : PlanarKPEnergy).antiderivDy, v.antiderivDy⟫_ℝ - lambda_ *
      ⟪(0 : PlanarKPEnergy).val, v.val⟫_ℝ - ∫ z : E₂, f ((0 : PlanarKPEnergy).val z) * v.val z =
      0 := fun v ↦ by
    have hae : (fun z : E₂ ↦ f ((0 : PlanarKPEnergy).val z) * v.val z) =ᵐ[volume] 0 := by
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure E₂)] with z hz
      rw [val_zero, hz, Pi.zero_apply, hf0, zero_mul]
    rw [integral_congr_ae hae]; simp [dx_zero, antiderivDy_zero]
  exact ⟨hweak0, pohozaev_action_identity_of_weak hf hq hqp hp hC hfb hF hF0 hweak0,
    pohozaev_identity_of_weak hf hq hqp hp hC hfb hF hF0 hweak0⟩

/-- Sharpness witness: without the weak KP-II equation hypothesis, the Pohozaev identity and
action identity fail on a nonzero `u : PlanarKPEnergy` with `f = 0`, `F = 0`, and `lambda_ = 0`. -/
theorem pohozaev_not_hold_without_weak_eq :
    ∃ u : PlanarKPEnergy, u ≠ 0 ∧ 0 < (2 / 3 : ℝ) * homoNormSq u ∧
      (2 / 3 : ℝ) * homoNormSq u ≠
        (∫ z : E₂, ((0 : ℝ → ℝ) (u.val z) * u.val z - 2 * (0 : ℝ → ℝ) (u.val z))) ∧
      (1 / 2 : ℝ) * homoNormSq u - (3 * (0 : ℝ) / 2) * ‖u.val‖ ^ 2 -
        3 * (∫ z : E₂, (0 : ℝ → ℝ) (u.val z)) ≠ 0 := by
  obtain ⟨u, hu, _, _⟩ := exists_nonzero_ofCompactSupport
  have hpos : 0 < homoNormSq u := homoNormSq_pos_of_ne_zero hu
  refine ⟨u, hu, by positivity, ?_, ?_⟩
  · simp only [Pi.zero_apply, zero_mul, mul_zero, sub_self, integral_zero]; positivity
  · simp only [Pi.zero_apply, mul_zero, zero_div, zero_mul, sub_zero, integral_zero]; positivity

end PowerCorollariesAndWitnesses
end PlanarKP
end
