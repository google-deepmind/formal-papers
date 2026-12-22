module

public import PaperLib.Optimization.Bilevel.PartialHessian
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Normed.Lp.ProdLp

import PaperLib.Optimization.Convex.WeightedInverse
import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Implicit Hypergradients and Ghadimi–Wang Smoothness for Bilevel Optimization

Implicit differentiation and Lipschitz smoothness bounds for reduced unconstrained bilevel
objectives `Φ(x) = f(x, y*(x))` over complete real Hilbert spaces `E` and `F` when the lower-level
objective `g(x, ·)` is `C²` and `μ_g`-strongly convex (Ghadimi and Wang, *Approximation Methods for
Bilevel Programming*, 2018; Dempe, 2002), proved under standard Lean axioms:

1. **Bilevel Lipschitz constants**: `surrogateLipConst`, `argMinLipConst`, and `hypergradLipConst`.
2. **Minimizer stability and implicit hypergradient**: global Lipschitz continuity of `x ↦ y*(x)`
   (`norm_argMin_sub_le`) and Fréchet differentiability of `x ↦ f(x, y*(x))` with gradient
   `surrogateHypergrad f g x (yStar x)` (`hasGradientAt_bilevelReduced`,
   `gradient_bilevelReduced_eq`).
3. **Surrogate and reduced smoothness**: joint Lipschitz continuity of `surrogateHypergrad`
   (`norm_surrogateHypergrad_sub_le`, `norm_surrogateHypergrad_sub_le_add`), tracking-error bound
   (`norm_surrogateHypergrad_sub_gradient_le`), reduced-gradient Lipschitzness
   (`norm_gradient_bilevelReduced_sub_le`, `hasLipschitzGrad_bilevelReduced`), and a concrete
   quadratic sharpness witness on `ℝ` (`quadratic_bilevelReduced_sharpness_real`).

## Main declarations

* `Optimization.Bilevel.surrogateLipConst`, `Optimization.Bilevel.argMinLipConst`,
  `Optimization.Bilevel.hypergradLipConst`.
* `Optimization.Bilevel.norm_argMin_sub_le`,
  `Optimization.Bilevel.hasGradientAt_bilevelReduced`,
  `Optimization.Bilevel.gradient_bilevelReduced_eq`.
* `Optimization.Bilevel.norm_surrogateHypergrad_sub_le`,
  `Optimization.Bilevel.norm_surrogateHypergrad_sub_le_add`,
  `Optimization.Bilevel.norm_surrogateHypergrad_sub_gradient_le`,
  `Optimization.Bilevel.norm_gradient_bilevelReduced_sub_le`,
  `Optimization.Bilevel.hasLipschitzGrad_bilevelReduced`,
  `Optimization.Bilevel.quadratic_bilevelReduced_sharpness_real`.

## References

* Peiwen Qiu, Yining Li, Zhuqing Liu, Prashant Khanduri, Jia Liu, et al., *DIAMOND: Taming
  Sample and Communication Complexities in Decentralized Bilevel Optimization*, arXiv:2212.02376
  (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology
open PaperLib.Optimization.FirstOrder
open scoped InnerProductSpace

namespace Optimization.Bilevel

/-! ### 1. Bilevel Lipschitz Constants -/

/-- Joint Lipschitz constant of the surrogate hypergradient `∇̄f(x, y)` on `WithLp 2 (E × F)`
(Ghadimi and Wang 2018):
`L_fx + L_fy * C_gxy / μ_g + C_fy * (L_gxy / μ_g + L_gyy * C_gxy / μ_g ^ 2)`. -/
noncomputable def surrogateLipConst
    (L_fx L_fy C_fy μ_g L_gxy L_gyy C_gxy : ℝ) : ℝ :=
  L_fx + L_fy * C_gxy / μ_g + C_fy * (L_gxy / μ_g + L_gyy * C_gxy / μ_g ^ 2)

theorem surrogateLipConst_def (L_fx L_fy C_fy μ_g L_gxy L_gyy C_gxy : ℝ) :
    surrogateLipConst L_fx L_fy C_fy μ_g L_gxy L_gyy C_gxy =
      L_fx + L_fy * C_gxy / μ_g + C_fy * (L_gxy / μ_g + L_gyy * C_gxy / μ_g ^ 2) := by
  rfl

@[simp, grind =]
theorem surrogateLipConst_apply (L_fx L_fy C_fy μ_g L_gxy L_gyy C_gxy : ℝ) :
    surrogateLipConst L_fx L_fy C_fy μ_g L_gxy L_gyy C_gxy =
      L_fx + L_fy * C_gxy / μ_g + C_fy * (L_gxy / μ_g + L_gyy * C_gxy / μ_g ^ 2) := by
  rfl

/-- Lipschitz constant `C_gxy / μ_g` of the lower-level minimizer mapping `x ↦ y*(x)`. -/
noncomputable def argMinLipConst (C_gxy μ_g : ℝ) : ℝ :=
  C_gxy / μ_g

theorem argMinLipConst_def (C_gxy μ_g : ℝ) :
    argMinLipConst C_gxy μ_g = C_gxy / μ_g := by
  rfl

@[simp, grind =]
theorem argMinLipConst_apply (C_gxy μ_g : ℝ) :
    argMinLipConst C_gxy μ_g = C_gxy / μ_g := by
  rfl

/-- Smoothness (gradient-Lipschitz) constant of the reduced bilevel objective
`Φ(x) = f(x, y*(x))` (Ghadimi and Wang 2018): `L_f̄ + L_f̄ * C_gxy / μ_g`. -/
noncomputable def hypergradLipConst
    (L_fx L_fy C_fy μ_g L_gxy L_gyy C_gxy : ℝ) : ℝ :=
  let L_f := surrogateLipConst L_fx L_fy C_fy μ_g L_gxy L_gyy C_gxy
  L_f + L_f * C_gxy / μ_g

theorem hypergradLipConst_def (L_fx L_fy C_fy μ_g L_gxy L_gyy C_gxy : ℝ) :
    hypergradLipConst L_fx L_fy C_fy μ_g L_gxy L_gyy C_gxy =
      let L_f := surrogateLipConst L_fx L_fy C_fy μ_g L_gxy L_gyy C_gxy
      L_f + L_f * C_gxy / μ_g := by
  rfl

@[simp, grind =]
theorem hypergradLipConst_apply (L_fx L_fy C_fy μ_g L_gxy L_gyy C_gxy : ℝ) :
    hypergradLipConst L_fx L_fy C_fy μ_g L_gxy L_gyy C_gxy =
      surrogateLipConst L_fx L_fy C_fy μ_g L_gxy L_gyy C_gxy +
        surrogateLipConst L_fx L_fy C_fy μ_g L_gxy L_gyy C_gxy * C_gxy / μ_g := by
  rfl

/-! ### 2. Minimizer Stability, Implicit Hypergradient, and Smoothness Bounds -/

private lemma contDiff_uncurry_of_withLp {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : WithTop ℕ∞} {h : E → F → ℝ}
    (hh : ContDiff ℝ n (fun z : WithLp 2 (E × F) ↦ h z.fst z.snd)) :
    ContDiff ℝ n (Function.uncurry h) :=
  hh.comp (WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm.contDiff

private lemma contDiff_left_of_withLp {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : WithTop ℕ∞} {h : E → F → ℝ}
    (hh : ContDiff ℝ n (fun z : WithLp 2 (E × F) ↦ h z.fst z.snd)) (x : E) :
    ContDiff ℝ n (h x) :=
  (contDiff_uncurry_of_withLp hh).comp (contDiff_const.prodMk contDiff_id)

private lemma norm_withLp_two_le_add {E F : Type*}
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] (u : E) (v : F) :
    ‖WithLp.toLp 2 (u, v)‖ ≤ ‖u‖ + ‖v‖ := by
  have hsq : ‖WithLp.toLp 2 (u, v)‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖u‖ ^ 2 + ‖v‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2
    nlinarith [norm_nonneg u, norm_nonneg v]
  nlinarith [norm_nonneg (WithLp.toLp 2 (u, v)), norm_nonneg u, norm_nonneg v]

section ImplicitHypergrad

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

private lemma hasFDerivAt_uncurry_innerSL {h : E → F → ℝ}
    (hh : ContDiff ℝ 1 (fun z : WithLp 2 (E × F) ↦ h z.fst z.snd)) (x₀ : E) (y₀ : F) :
    HasFDerivAt (Function.uncurry h)
      ((innerSL ℝ (partialGradX h x₀ y₀)).comp (.fst ℝ E F) +
        (innerSL ℝ (partialGradY h x₀ y₀)).comp (.snd ℝ E F))
      (x₀, y₀) := by
  have hd : DifferentiableAt ℝ (Function.uncurry h) (x₀, y₀) :=
    ((contDiff_uncurry_of_withLp hh).differentiable one_ne_zero).differentiableAt
  have hfd := hd.hasFDerivAt
  have hx : HasFDerivAt (fun x' ↦ h x' y₀)
      ((fderiv ℝ (Function.uncurry h) (x₀, y₀)).comp (.inl ℝ E F)) x₀ := by
    have hinl : HasFDerivAt (fun x' : E ↦ (x', y₀)) (.inl ℝ E F) x₀ :=
      (hasFDerivAt_id x₀).prodMk (hasFDerivAt_const y₀ x₀)
    exact hfd.comp x₀ hinl
  have hy : HasFDerivAt (h x₀)
      ((fderiv ℝ (Function.uncurry h) (x₀, y₀)).comp (.inr ℝ E F)) y₀ := by
    have hinr : HasFDerivAt (fun y' : F ↦ (x₀, y')) (.inr ℝ E F) y₀ :=
      (hasFDerivAt_const x₀ y₀).prodMk (hasFDerivAt_id y₀)
    exact hfd.comp y₀ hinr
  have hx_grad : HasFDerivAt (fun x' ↦ h x' y₀) (innerSL ℝ (partialGradX h x₀ y₀)) x₀ := by
    rw [partialGradX_apply]
    exact hasGradientAt_iff_hasFDerivAt_innerSL.mp hx.differentiableAt.hasGradientAt
  have hy_grad : HasFDerivAt (h x₀) (innerSL ℝ (partialGradY h x₀ y₀)) y₀ := by
    rw [partialGradY_apply]
    exact hasGradientAt_iff_hasFDerivAt_innerSL.mp hy.differentiableAt.hasGradientAt
  have heqx := hx.unique hx_grad
  have heqy := hy.unique hy_grad
  refine hfd.congr_fderiv (ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_)
  have hsplit : ((u, v) : E × F) = ContinuousLinearMap.inl ℝ E F u +
      ContinuousLinearMap.inr ℝ E F v := by ext <;> simp
  conv_lhs => rw [hsplit, map_add]
  change (fderiv ℝ (Function.uncurry h) (x₀, y₀)).comp (.inl ℝ E F) u +
    (fderiv ℝ (Function.uncurry h) (x₀, y₀)).comp (.inr ℝ E F) v = _
  rw [heqx, heqy]
  simp

private lemma hasFDerivAt_partialGradY_prod {g : E → F → ℝ}
    (hg : ContDiff ℝ 2 (fun z : WithLp 2 (E × F) ↦ g z.fst z.snd)) (x₀ : E) (y₀ : F) :
    HasFDerivAt (fun p : E × F ↦ gradient (g p.1) p.2)
      ((fderiv ℝ (fun x' ↦ gradient (g x') y₀) x₀).comp (.fst ℝ E F) +
        (partialHessYY g x₀ y₀).comp (.snd ℝ E F))
      (x₀, y₀) := by
  have hg_unc := contDiff_uncurry_of_withLp hg
  have hg1 : ContDiff ℝ 1 (fun z : WithLp 2 (E × F) ↦ g z.fst z.snd) :=
    hg.of_le (by norm_num)
  have hfun_eq : (fun p : E × F ↦ gradient (g p.1) p.2) =
      fun p : E × F ↦ (InnerProductSpace.toDual ℝ F).symm
        ((fderiv ℝ (Function.uncurry g) p).comp (.inr ℝ E F)) := by
    ext ⟨x, y⟩
    apply ext_inner_right ℝ
    intro v
    rw [InnerProductSpace.toDual_symm_apply]
    have hfd := hasFDerivAt_uncurry_innerSL hg1 x y
    rw [hfd.fderiv]
    simp [partialGradY_apply]
  have hcd_comp : ContDiff ℝ 1
      (fun p : E × F ↦ (fderiv ℝ (Function.uncurry g) p).comp (.inr ℝ E F)) :=
    (hg_unc.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_comp contDiff_const
  have hcd_gy : ContDiff ℝ 1 (fun p : E × F ↦ gradient (g p.1) p.2) := by
    rw [hfun_eq]
    exact (InnerProductSpace.toDual ℝ F).symm.contDiff.comp hcd_comp
  have hd : DifferentiableAt ℝ (fun p : E × F ↦ gradient (g p.1) p.2) (x₀, y₀) :=
    (hcd_gy.differentiable one_ne_zero).differentiableAt
  have hfd := hd.hasFDerivAt
  have hinl : HasFDerivAt (fun x' : E ↦ (x', y₀)) (.inl ℝ E F) x₀ :=
    (hasFDerivAt_id x₀).prodMk (hasFDerivAt_const y₀ x₀)
  have hinr : HasFDerivAt (fun y' : F ↦ (x₀, y')) (.inr ℝ E F) y₀ :=
    (hasFDerivAt_const x₀ y₀).prodMk (hasFDerivAt_id y₀)
  have hx := hfd.comp x₀ hinl
  have hy := hfd.comp y₀ hinr
  refine hfd.congr_fderiv (ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_)
  have hsplit : ((u, v) : E × F) = ContinuousLinearMap.inl ℝ E F u +
      ContinuousLinearMap.inr ℝ E F v := by ext <;> simp
  conv_lhs => rw [hsplit, map_add]
  change (fderiv ℝ (fun p : E × F ↦ gradient (g p.1) p.2) (x₀, y₀)).comp (.inl ℝ E F) u +
    (fderiv ℝ (fun p : E × F ↦ gradient (g p.1) p.2) (x₀, y₀)).comp (.inr ℝ E F) v = _
  rw [← hx.fderiv, ← hy.fderiv]
  simp [partialHessYY_apply, Function.comp_def]

private lemma norm_partialGradY_sub_le_of_partialHessXY {g : E → F → ℝ} {C_gxy : ℝ}
    (hg : ContDiff ℝ 2 (fun z : WithLp 2 (E × F) ↦ g z.fst z.snd))
    (hC_gxy : ∀ x y, ‖partialHessXY g x y‖ ≤ C_gxy) (x₁ x₂ : E) (y : F) :
    ‖partialGradY g x₁ y - partialGradY g x₂ y‖ ≤ C_gxy * ‖x₁ - x₂‖ := by
  have hd : Differentiable ℝ (fun x' ↦ gradient (g x') y) := fun x' ↦ by
    have hinl : HasFDerivAt (fun z : E ↦ (z, y)) (.inl ℝ E F) x' :=
      (hasFDerivAt_id x').prodMk (hasFDerivAt_const y x')
    exact ((hasFDerivAt_partialGradY_prod hg x' y).comp x' hinl).differentiableAt
  have hbound : ∀ x' ∈ (univ : Set E), ‖fderiv ℝ (fun z ↦ gradient (g z) y) x'‖ ≤ C_gxy := by
    intro x' _
    rw [← ContinuousLinearMap.adjoint.norm_map, ← partialHessXY_apply]
    exact hC_gxy x' y
  simpa only [partialGradY_apply] using
    convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun x' _ ↦ hd x') hbound
      (mem_univ x₂) (mem_univ x₁)

/-- Global Lipschitz bound `‖y*(x₁) - y*(x₂)‖ ≤ (C_gxy / μ_g) ‖x₁ - x₂‖` for the lower-level
minimizer mapping `yStar : E → F`. -/
theorem norm_argMin_sub_le {g : E → F → ℝ} {yStar : E → F} {μ_g C_gxy : ℝ}
    (hμ_g : 0 < μ_g)
    (hg : ContDiff ℝ 2 (fun z : WithLp 2 (E × F) ↦ g z.fst z.snd))
    (hconv : ∀ x, StrongConvexOn univ μ_g (g x))
    (hC_gxy : ∀ x y, ‖partialHessXY g x y‖ ≤ C_gxy)
    (hmin : ∀ x, IsMinOn (g x) univ (yStar x))
    (x₁ x₂ : E) :
    ‖yStar x₁ - yStar x₂‖ ≤ argMinLipConst C_gxy μ_g * ‖x₁ - x₂‖ := by
  have hgy : ∀ x y, HasGradientAt (g x) (partialGradY g x y) y := fun x y ↦ by
    rw [partialGradY_apply]
    exact
      ((contDiff_left_of_withLp hg x).differentiable (by norm_num)).differentiableAt.hasGradientAt
  rw [argMinLipConst_apply]
  exact TauCeti.lipschitz_argMin_of_strongConvexOn hμ_g hconv hgy
    (norm_partialGradY_sub_le_of_partialHessXY hg hC_gxy) hmin x₁ x₂

/-- Implicit hypergradient theorem for smooth strongly-convex bilevel optimization: the reduced
objective `x ↦ f(x, y*(x))` is Fréchet differentiable at every `x` with gradient
`surrogateHypergrad f g x (yStar x)`. -/
theorem hasGradientAt_bilevelReduced {f g : E → F → ℝ} {yStar : E → F} {μ_g C_gxy : ℝ}
    (hμ_g : 0 < μ_g)
    (hf : ContDiff ℝ 1 (fun z : WithLp 2 (E × F) ↦ f z.fst z.snd))
    (hg : ContDiff ℝ 2 (fun z : WithLp 2 (E × F) ↦ g z.fst z.snd))
    (hconv : ∀ x, StrongConvexOn univ μ_g (g x))
    (hC_gxy : ∀ x y, ‖partialHessXY g x y‖ ≤ C_gxy)
    (hmin : ∀ x, IsMinOn (g x) univ (yStar x))
    (x : E) :
    HasGradientAt (fun x' ↦ f x' (yStar x')) (surrogateHypergrad f g x (yStar x)) x := by
  have hC0 : 0 ≤ C_gxy := (norm_nonneg _).trans (hC_gxy x (yStar x))
  have hg_x : ContDiff ℝ 2 (g x) := contDiff_left_of_withLp hg x
  have hcoer := mul_norm_sq_le_inner_partialHessYY (hconv x) hg_x (yStar x)
  have hsa := adjoint_partialHessYY hg_x (yStar x)
  have hzero : ∀ᶠ x' in 𝓝 x, gradient (g x') (yStar x') = 0 := by
    refine Eventually.of_forall fun x' ↦ ?_
    have hgy_x' : ∀ y, HasGradientAt (g x') (gradient (g x') y) y := fun y ↦
      ((contDiff_left_of_withLp hg x').differentiable (by norm_num)).differentiableAt.hasGradientAt
    have hconv_x' : ConvexOn ℝ univ (g x') :=
      (hconv x').convexOn fun r ↦ by positivity
    exact (isMinOn_iff_gradient_eq_zero_of_convexOn hconv_x' hgy_x' (yStar x')).mp (hmin x')
  have hlocLip : ∃ C ≥ 0, ∀ᶠ x' in 𝓝 x, ‖yStar x' - yStar x‖ ≤ C * ‖x' - x‖ :=
    ⟨argMinLipConst C_gxy μ_g, div_nonneg hC0 hμ_g.le,
      Eventually.of_forall fun x' ↦ norm_argMin_sub_le hμ_g hg hconv hC_gxy hmin x' x⟩
  have hgy_fd := hasFDerivAt_partialGradY_prod hg x (yStar x)
  have hf_fd := hasFDerivAt_uncurry_innerSL hf x (yStar x)
  simpa only [Function.uncurry, surrogateHypergrad_apply, partialHessXY_apply] using
    TauCeti.hasGradientAt_comp_implicit_of_coercive_selfAdjoint hμ_g hcoer hsa hzero hlocLip
      hgy_fd hf_fd

/-- Gradient identity `∇(x' ↦ f(x', y*(x')))(x) = surrogateHypergrad f g x (yStar x)`. -/
theorem gradient_bilevelReduced_eq {f g : E → F → ℝ} {yStar : E → F} {μ_g C_gxy : ℝ}
    (hμ_g : 0 < μ_g)
    (hf : ContDiff ℝ 1 (fun z : WithLp 2 (E × F) ↦ f z.fst z.snd))
    (hg : ContDiff ℝ 2 (fun z : WithLp 2 (E × F) ↦ g z.fst z.snd))
    (hconv : ∀ x, StrongConvexOn univ μ_g (g x))
    (hC_gxy : ∀ x y, ‖partialHessXY g x y‖ ≤ C_gxy)
    (hmin : ∀ x, IsMinOn (g x) univ (yStar x))
    (x : E) :
    gradient (fun x' ↦ f x' (yStar x')) x = surrogateHypergrad f g x (yStar x) :=
  (hasGradientAt_bilevelReduced hμ_g hf hg hconv hC_gxy hmin x).gradient

/-- Joint Lipschitz bound of `surrogateHypergrad f g` with respect to the `ℓ₂` product norm on
`WithLp 2 (E × F)` (Ghadimi and Wang 2018). -/
theorem norm_surrogateHypergrad_sub_le
    {f g : E → F → ℝ} {L_fx L_fy C_fy μ_g L_gxy L_gyy C_gxy : ℝ}
    (hμ_g : 0 < μ_g)
    (hg : ContDiff ℝ 2 (fun z : WithLp 2 (E × F) ↦ g z.fst z.snd))
    (hconv : ∀ x, StrongConvexOn univ μ_g (g x))
    (hL_fx : ∀ x₁ y₁ x₂ y₂,
      ‖partialGradX f x₁ y₁ - partialGradX f x₂ y₂‖ ≤
        L_fx * ‖WithLp.toLp 2 (x₁ - x₂, y₁ - y₂)‖)
    (hL_fy : ∀ x₁ y₁ x₂ y₂,
      ‖partialGradY f x₁ y₁ - partialGradY f x₂ y₂‖ ≤
        L_fy * ‖WithLp.toLp 2 (x₁ - x₂, y₁ - y₂)‖)
    (hC_fy : ∀ x y, ‖partialGradY f x y‖ ≤ C_fy)
    (hC_gxy : ∀ x y, ‖partialHessXY g x y‖ ≤ C_gxy)
    (hL_gxy : ∀ x₁ y₁ x₂ y₂,
      ‖partialHessXY g x₁ y₁ - partialHessXY g x₂ y₂‖ ≤
        L_gxy * ‖WithLp.toLp 2 (x₁ - x₂, y₁ - y₂)‖)
    (hL_gyy : ∀ x₁ y₁ x₂ y₂,
      ‖partialHessYY g x₁ y₁ - partialHessYY g x₂ y₂‖ ≤
        L_gyy * ‖WithLp.toLp 2 (x₁ - x₂, y₁ - y₂)‖)
    (x₁ : E) (y₁ : F) (x₂ : E) (y₂ : F) :
    ‖surrogateHypergrad f g x₁ y₁ - surrogateHypergrad f g x₂ y₂‖ ≤
      surrogateLipConst L_fx L_fy C_fy μ_g L_gxy L_gyy C_gxy *
        ‖WithLp.toLp 2 (x₁ - x₂, y₁ - y₂)‖ := by
  let d : ℝ := ‖WithLp.toLp 2 (x₁ - x₂, y₁ - y₂)‖
  have hC_fy0 : 0 ≤ C_fy := (norm_nonneg _).trans (hC_fy x₁ y₁)
  have hC_gxy0 : 0 ≤ C_gxy := (norm_nonneg _).trans (hC_gxy x₂ y₂)
  let A₁ := partialHessXY g x₁ y₁
  let A₂ := partialHessXY g x₂ y₂
  let H₁ := partialHessYY g x₁ y₁
  let H₂ := partialHessYY g x₂ y₂
  let I₁ := Ring.inverse H₁
  let I₂ := Ring.inverse H₂
  let b₁ := partialGradY f x₁ y₁
  let b₂ := partialGradY f x₂ y₂
  have hu₁ : IsUnit H₁ := isUnit_partialHessYY hμ_g (hconv x₁) (contDiff_left_of_withLp hg x₁) y₁
  have hu₂ : IsUnit H₂ := isUnit_partialHessYY hμ_g (hconv x₂) (contDiff_left_of_withLp hg x₂) y₂
  have hI₁ : ‖I₁‖ ≤ μ_g⁻¹ :=
    norm_ringInverse_partialHessYY_le hμ_g (hconv x₁) (contDiff_left_of_withLp hg x₁) y₁
  have hI₂ : ‖I₂‖ ≤ μ_g⁻¹ :=
    norm_ringInverse_partialHessYY_le hμ_g (hconv x₂) (contDiff_left_of_withLp hg x₂) y₂
  have hI_diff_eq : I₁ - I₂ = (I₁.comp (H₂ - H₁)).comp I₂ := by
    change I₁ - I₂ = I₁ * (H₂ - H₁) * I₂
    rw [mul_sub, sub_mul, mul_assoc, Ring.mul_inverse_cancel H₂ hu₂, mul_one,
      Ring.inverse_mul_cancel H₁ hu₁, one_mul]
  have hH_symm : ‖H₂ - H₁‖ ≤ L_gyy * d := by
    rw [norm_sub_rev]
    exact hL_gyy x₁ y₁ x₂ y₂
  have hI_diff : ‖I₁ - I₂‖ ≤ (L_gyy / μ_g ^ 2) * d := by
    rw [hI_diff_eq]
    have hL_gyy_d0 : 0 ≤ L_gyy * d := (norm_nonneg _).trans hH_symm
    calc ‖(I₁.comp (H₂ - H₁)).comp I₂‖
        ≤ ‖I₁.comp (H₂ - H₁)‖ * ‖I₂‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (‖I₁‖ * ‖H₂ - H₁‖) * ‖I₂‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ ≤ (μ_g⁻¹ * (L_gyy * d)) * μ_g⁻¹ := by
          refine mul_le_mul ?_ hI₂ (norm_nonneg _) (mul_nonneg (inv_nonneg.mpr hμ_g.le) hL_gyy_d0)
          exact mul_le_mul hI₁ hH_symm (norm_nonneg _) (inv_nonneg.mpr hμ_g.le)
      _ = (L_gyy / μ_g ^ 2) * d := by ring
  have hdecomp : surrogateHypergrad f g x₁ y₁ - surrogateHypergrad f g x₂ y₂ =
      (partialGradX f x₁ y₁ - partialGradX f x₂ y₂) -
        ((A₁ - A₂) (I₁ b₁) + A₂ ((I₁ - I₂) b₁) + A₂ (I₂ (b₁ - b₂))) := by
    simp only [surrogateHypergrad_apply, A₁, A₂, I₁, I₂, H₁, H₂, b₁, b₂,
      sub_apply, map_sub]
    abel
  have ht₁ : ‖(A₁ - A₂) (I₁ b₁)‖ ≤ (C_fy * L_gxy / μ_g) * d := by
    have hIb₁ : ‖I₁ b₁‖ ≤ μ_g⁻¹ * C_fy :=
      (I₁.le_opNorm b₁).trans
        (mul_le_mul hI₁ (hC_fy x₁ y₁) (norm_nonneg _) (inv_nonneg.mpr hμ_g.le))
    have hAd0 : 0 ≤ L_gxy * d := (norm_nonneg _).trans (hL_gxy x₁ y₁ x₂ y₂)
    calc ‖(A₁ - A₂) (I₁ b₁)‖
        ≤ ‖A₁ - A₂‖ * ‖I₁ b₁‖ := (A₁ - A₂).le_opNorm _
      _ ≤ (L_gxy * d) * (μ_g⁻¹ * C_fy) :=
          mul_le_mul (hL_gxy x₁ y₁ x₂ y₂) hIb₁ (norm_nonneg _) hAd0
      _ = (C_fy * L_gxy / μ_g) * d := by ring
  have ht₂ : ‖A₂ ((I₁ - I₂) b₁)‖ ≤ (C_fy * L_gyy * C_gxy / μ_g ^ 2) * d := by
    have hId0 : 0 ≤ (L_gyy / μ_g ^ 2) * d := (norm_nonneg _).trans hI_diff
    have hIdb₁ : ‖(I₁ - I₂) b₁‖ ≤ ((L_gyy / μ_g ^ 2) * d) * C_fy :=
      ((I₁ - I₂).le_opNorm b₁).trans (mul_le_mul hI_diff (hC_fy x₁ y₁) (norm_nonneg _) hId0)
    calc ‖A₂ ((I₁ - I₂) b₁)‖
        ≤ ‖A₂‖ * ‖(I₁ - I₂) b₁‖ := A₂.le_opNorm _
      _ ≤ C_gxy * (((L_gyy / μ_g ^ 2) * d) * C_fy) :=
          mul_le_mul (hC_gxy x₂ y₂) hIdb₁ (norm_nonneg _) hC_gxy0
      _ = (C_fy * L_gyy * C_gxy / μ_g ^ 2) * d := by ring
  have ht₃ : ‖A₂ (I₂ (b₁ - b₂))‖ ≤ (L_fy * C_gxy / μ_g) * d := by
    have hI₂b : ‖I₂ (b₁ - b₂)‖ ≤ μ_g⁻¹ * (L_fy * d) :=
      (I₂.le_opNorm _).trans
        (mul_le_mul hI₂ (hL_fy x₁ y₁ x₂ y₂) (norm_nonneg _) (inv_nonneg.mpr hμ_g.le))
    calc ‖A₂ (I₂ (b₁ - b₂))‖
        ≤ ‖A₂‖ * ‖I₂ (b₁ - b₂)‖ := A₂.le_opNorm _
      _ ≤ C_gxy * (μ_g⁻¹ * (L_fy * d)) :=
          mul_le_mul (hC_gxy x₂ y₂) hI₂b (norm_nonneg _) hC_gxy0
      _ = (L_fy * C_gxy / μ_g) * d := by ring
  rw [hdecomp]
  have hring : surrogateLipConst L_fx L_fy C_fy μ_g L_gxy L_gyy C_gxy * d =
      L_fx * d + (C_fy * L_gxy / μ_g) * d +
        (C_fy * L_gyy * C_gxy / μ_g ^ 2) * d + (L_fy * C_gxy / μ_g) * d := by
    rw [surrogateLipConst_apply]; ring
  change _ ≤ surrogateLipConst L_fx L_fy C_fy μ_g L_gxy L_gyy C_gxy * d
  rw [hring]
  have htri1 := norm_sub_le (partialGradX f x₁ y₁ - partialGradX f x₂ y₂)
    ((A₁ - A₂) (I₁ b₁) + A₂ ((I₁ - I₂) b₁) + A₂ (I₂ (b₁ - b₂)))
  have htri2 := norm_add_le ((A₁ - A₂) (I₁ b₁) + A₂ ((I₁ - I₂) b₁)) (A₂ (I₂ (b₁ - b₂)))
  have htri3 := norm_add_le ((A₁ - A₂) (I₁ b₁)) (A₂ ((I₁ - I₂) b₁))
  have hx_le : ‖partialGradX f x₁ y₁ - partialGradX f x₂ y₂‖ ≤ L_fx * d := hL_fx x₁ y₁ x₂ y₂
  linarith

/-- Additive-norm corollary `‖∇̄f(x₁, y₁) - ∇̄f(x₂, y₂)‖ ≤ L_f̄ (‖x₁ - x₂‖ + ‖y₁ - y₂‖)`. -/
theorem norm_surrogateHypergrad_sub_le_add
    {f g : E → F → ℝ} {L_fx L_fy C_fy μ_g L_gxy L_gyy C_gxy : ℝ}
    (hμ_g : 0 < μ_g) (hL_fx0 : 0 ≤ L_fx) (hL_fy0 : 0 ≤ L_fy)
    (hL_gxy0 : 0 ≤ L_gxy) (hL_gyy0 : 0 ≤ L_gyy)
    (hg : ContDiff ℝ 2 (fun z : WithLp 2 (E × F) ↦ g z.fst z.snd))
    (hconv : ∀ x, StrongConvexOn univ μ_g (g x))
    (hL_fx : ∀ x₁ y₁ x₂ y₂,
      ‖partialGradX f x₁ y₁ - partialGradX f x₂ y₂‖ ≤
        L_fx * ‖WithLp.toLp 2 (x₁ - x₂, y₁ - y₂)‖)
    (hL_fy : ∀ x₁ y₁ x₂ y₂,
      ‖partialGradY f x₁ y₁ - partialGradY f x₂ y₂‖ ≤
        L_fy * ‖WithLp.toLp 2 (x₁ - x₂, y₁ - y₂)‖)
    (hC_fy : ∀ x y, ‖partialGradY f x y‖ ≤ C_fy)
    (hC_gxy : ∀ x y, ‖partialHessXY g x y‖ ≤ C_gxy)
    (hL_gxy : ∀ x₁ y₁ x₂ y₂,
      ‖partialHessXY g x₁ y₁ - partialHessXY g x₂ y₂‖ ≤
        L_gxy * ‖WithLp.toLp 2 (x₁ - x₂, y₁ - y₂)‖)
    (hL_gyy : ∀ x₁ y₁ x₂ y₂,
      ‖partialHessYY g x₁ y₁ - partialHessYY g x₂ y₂‖ ≤
        L_gyy * ‖WithLp.toLp 2 (x₁ - x₂, y₁ - y₂)‖)
    (x₁ : E) (y₁ : F) (x₂ : E) (y₂ : F) :
    ‖surrogateHypergrad f g x₁ y₁ - surrogateHypergrad f g x₂ y₂‖ ≤
      surrogateLipConst L_fx L_fy C_fy μ_g L_gxy L_gyy C_gxy *
        (‖x₁ - x₂‖ + ‖y₁ - y₂‖) := by
  have hC_fy0 : 0 ≤ C_fy := (norm_nonneg _).trans (hC_fy x₁ y₁)
  have hC_gxy0 : 0 ≤ C_gxy := (norm_nonneg _).trans (hC_gxy x₁ y₁)
  have hLf_nonneg : 0 ≤ surrogateLipConst L_fx L_fy C_fy μ_g L_gxy L_gyy C_gxy := by
    rw [surrogateLipConst_apply]; positivity
  exact (norm_surrogateHypergrad_sub_le hμ_g hg hconv hL_fx hL_fy hC_fy hC_gxy hL_gxy hL_gyy
    x₁ y₁ x₂ y₂).trans (mul_le_mul_of_nonneg_left (norm_withLp_two_le_add _ _) hLf_nonneg)

/-- Surrogate hypergradient approximation error bound
`‖∇̄f(x, y) - ∇Φ(x)‖ ≤ L_f̄ ‖y*(x) - y‖` in terms of the lower-level tracking error. -/
theorem norm_surrogateHypergrad_sub_gradient_le
    {f g : E → F → ℝ} {yStar : E → F} {L_fx L_fy C_fy μ_g L_gxy L_gyy C_gxy : ℝ}
    (hμ_g : 0 < μ_g)
    (hf : ContDiff ℝ 1 (fun z : WithLp 2 (E × F) ↦ f z.fst z.snd))
    (hg : ContDiff ℝ 2 (fun z : WithLp 2 (E × F) ↦ g z.fst z.snd))
    (hconv : ∀ x, StrongConvexOn univ μ_g (g x))
    (hL_fx : ∀ x₁ y₁ x₂ y₂,
      ‖partialGradX f x₁ y₁ - partialGradX f x₂ y₂‖ ≤
        L_fx * ‖WithLp.toLp 2 (x₁ - x₂, y₁ - y₂)‖)
    (hL_fy : ∀ x₁ y₁ x₂ y₂,
      ‖partialGradY f x₁ y₁ - partialGradY f x₂ y₂‖ ≤
        L_fy * ‖WithLp.toLp 2 (x₁ - x₂, y₁ - y₂)‖)
    (hC_fy : ∀ x y, ‖partialGradY f x y‖ ≤ C_fy)
    (hC_gxy : ∀ x y, ‖partialHessXY g x y‖ ≤ C_gxy)
    (hL_gxy : ∀ x₁ y₁ x₂ y₂,
      ‖partialHessXY g x₁ y₁ - partialHessXY g x₂ y₂‖ ≤
        L_gxy * ‖WithLp.toLp 2 (x₁ - x₂, y₁ - y₂)‖)
    (hL_gyy : ∀ x₁ y₁ x₂ y₂,
      ‖partialHessYY g x₁ y₁ - partialHessYY g x₂ y₂‖ ≤
        L_gyy * ‖WithLp.toLp 2 (x₁ - x₂, y₁ - y₂)‖)
    (hmin : ∀ x, IsMinOn (g x) univ (yStar x))
    (x : E) (y : F) :
    ‖surrogateHypergrad f g x y - gradient (fun x' ↦ f x' (yStar x')) x‖ ≤
      surrogateLipConst L_fx L_fy C_fy μ_g L_gxy L_gyy C_gxy * ‖yStar x - y‖ := by
  rw [gradient_bilevelReduced_eq hμ_g hf hg hconv hC_gxy hmin x]
  have h := norm_surrogateHypergrad_sub_le hμ_g hg hconv hL_fx hL_fy hC_fy hC_gxy hL_gxy hL_gyy
    x y x (yStar x)
  have hnorm : ‖WithLp.toLp 2 (x - x, y - yStar x)‖ = ‖yStar x - y‖ := by
    have hsq : ‖WithLp.toLp 2 (x - x, y - yStar x)‖ ^ 2 = ‖yStar x - y‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      change ‖x - x‖ ^ 2 + ‖y - yStar x‖ ^ 2 = ‖yStar x - y‖ ^ 2
      rw [sub_self, norm_zero, zero_pow two_ne_zero, zero_add, norm_sub_rev]
    have ha := norm_nonneg (WithLp.toLp 2 (x - x, y - yStar x))
    have hb := norm_nonneg (yStar x - y)
    nlinarith
  rwa [hnorm] at h

/-- Smoothness of the reduced bilevel objective `Φ(x) = f(x, y*(x))` (Ghadimi and Wang 2018):
`‖∇Φ(x₁) - ∇Φ(x₂)‖ ≤ hypergradLipConst ... * ‖x₁ - x₂‖`. -/
theorem norm_gradient_bilevelReduced_sub_le
    {f g : E → F → ℝ} {yStar : E → F} {L_fx L_fy C_fy μ_g L_gxy L_gyy C_gxy : ℝ}
    (hμ_g : 0 < μ_g) (hL_fx0 : 0 ≤ L_fx) (hL_fy0 : 0 ≤ L_fy)
    (hL_gxy0 : 0 ≤ L_gxy) (hL_gyy0 : 0 ≤ L_gyy)
    (hf : ContDiff ℝ 1 (fun z : WithLp 2 (E × F) ↦ f z.fst z.snd))
    (hg : ContDiff ℝ 2 (fun z : WithLp 2 (E × F) ↦ g z.fst z.snd))
    (hconv : ∀ x, StrongConvexOn univ μ_g (g x))
    (hL_fx : ∀ x₁ y₁ x₂ y₂,
      ‖partialGradX f x₁ y₁ - partialGradX f x₂ y₂‖ ≤
        L_fx * ‖WithLp.toLp 2 (x₁ - x₂, y₁ - y₂)‖)
    (hL_fy : ∀ x₁ y₁ x₂ y₂,
      ‖partialGradY f x₁ y₁ - partialGradY f x₂ y₂‖ ≤
        L_fy * ‖WithLp.toLp 2 (x₁ - x₂, y₁ - y₂)‖)
    (hC_fy : ∀ x y, ‖partialGradY f x y‖ ≤ C_fy)
    (hC_gxy : ∀ x y, ‖partialHessXY g x y‖ ≤ C_gxy)
    (hL_gxy : ∀ x₁ y₁ x₂ y₂,
      ‖partialHessXY g x₁ y₁ - partialHessXY g x₂ y₂‖ ≤
        L_gxy * ‖WithLp.toLp 2 (x₁ - x₂, y₁ - y₂)‖)
    (hL_gyy : ∀ x₁ y₁ x₂ y₂,
      ‖partialHessYY g x₁ y₁ - partialHessYY g x₂ y₂‖ ≤
        L_gyy * ‖WithLp.toLp 2 (x₁ - x₂, y₁ - y₂)‖)
    (hmin : ∀ x, IsMinOn (g x) univ (yStar x))
    (x₁ x₂ : E) :
    ‖gradient (fun x' ↦ f x' (yStar x')) x₁ - gradient (fun x' ↦ f x' (yStar x')) x₂‖ ≤
      hypergradLipConst L_fx L_fy C_fy μ_g L_gxy L_gyy C_gxy * ‖x₁ - x₂‖ := by
  rw [gradient_bilevelReduced_eq hμ_g hf hg hconv hC_gxy hmin x₁,
    gradient_bilevelReduced_eq hμ_g hf hg hconv hC_gxy hmin x₂]
  have hC_fy0 : 0 ≤ C_fy := (norm_nonneg _).trans (hC_fy x₁ (yStar x₁))
  have hC_gxy0 : 0 ≤ C_gxy := (norm_nonneg _).trans (hC_gxy x₁ (yStar x₁))
  have hLf0 : 0 ≤ surrogateLipConst L_fx L_fy C_fy μ_g L_gxy L_gyy C_gxy := by
    rw [surrogateLipConst_apply]; positivity
  have hsur := norm_surrogateHypergrad_sub_le_add hμ_g hL_fx0 hL_fy0 hL_gxy0 hL_gyy0
    hg hconv hL_fx hL_fy hC_fy hC_gxy hL_gxy hL_gyy x₁ (yStar x₁) x₂ (yStar x₂)
  have hy := norm_argMin_sub_le hμ_g hg hconv hC_gxy hmin x₁ x₂
  rw [argMinLipConst_apply] at hy
  calc ‖surrogateHypergrad f g x₁ (yStar x₁) - surrogateHypergrad f g x₂ (yStar x₂)‖
      ≤ surrogateLipConst L_fx L_fy C_fy μ_g L_gxy L_gyy C_gxy *
          (‖x₁ - x₂‖ + ‖yStar x₁ - yStar x₂‖) := hsur
    _ ≤ surrogateLipConst L_fx L_fy C_fy μ_g L_gxy L_gyy C_gxy *
          (‖x₁ - x₂‖ + C_gxy / μ_g * ‖x₁ - x₂‖) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hy) hLf0
    _ = hypergradLipConst L_fx L_fy C_fy μ_g L_gxy L_gyy C_gxy * ‖x₁ - x₂‖ := by
        rw [hypergradLipConst_apply]; ring

/-- Bundled `TauCeti.HasLipschitzGrad` smoothness of the reduced bilevel objective
`x ↦ f(x, y*(x))` with gradient `x ↦ surrogateHypergrad f g x (yStar x)`. -/
theorem hasLipschitzGrad_bilevelReduced
    {f g : E → F → ℝ} {yStar : E → F} {L_fx L_fy C_fy μ_g L_gxy L_gyy C_gxy : ℝ}
    (hμ_g : 0 < μ_g) (hL_fx0 : 0 ≤ L_fx) (hL_fy0 : 0 ≤ L_fy)
    (hL_gxy0 : 0 ≤ L_gxy) (hL_gyy0 : 0 ≤ L_gyy)
    (hf : ContDiff ℝ 1 (fun z : WithLp 2 (E × F) ↦ f z.fst z.snd))
    (hg : ContDiff ℝ 2 (fun z : WithLp 2 (E × F) ↦ g z.fst z.snd))
    (hconv : ∀ x, StrongConvexOn univ μ_g (g x))
    (hL_fx : ∀ x₁ y₁ x₂ y₂,
      ‖partialGradX f x₁ y₁ - partialGradX f x₂ y₂‖ ≤
        L_fx * ‖WithLp.toLp 2 (x₁ - x₂, y₁ - y₂)‖)
    (hL_fy : ∀ x₁ y₁ x₂ y₂,
      ‖partialGradY f x₁ y₁ - partialGradY f x₂ y₂‖ ≤
        L_fy * ‖WithLp.toLp 2 (x₁ - x₂, y₁ - y₂)‖)
    (hC_fy : ∀ x y, ‖partialGradY f x y‖ ≤ C_fy)
    (hC_gxy : ∀ x y, ‖partialHessXY g x y‖ ≤ C_gxy)
    (hL_gxy : ∀ x₁ y₁ x₂ y₂,
      ‖partialHessXY g x₁ y₁ - partialHessXY g x₂ y₂‖ ≤
        L_gxy * ‖WithLp.toLp 2 (x₁ - x₂, y₁ - y₂)‖)
    (hL_gyy : ∀ x₁ y₁ x₂ y₂,
      ‖partialHessYY g x₁ y₁ - partialHessYY g x₂ y₂‖ ≤
        L_gyy * ‖WithLp.toLp 2 (x₁ - x₂, y₁ - y₂)‖)
    (hmin : ∀ x, IsMinOn (g x) univ (yStar x)) :
    TauCeti.HasLipschitzGrad
      (hypergradLipConst L_fx L_fy C_fy μ_g L_gxy L_gyy C_gxy)
      (fun x ↦ f x (yStar x))
      (fun x ↦ surrogateHypergrad f g x (yStar x)) := by
  have hC_fy0 : 0 ≤ C_fy := (norm_nonneg _).trans (hC_fy 0 0)
  have hC_gxy0 : 0 ≤ C_gxy := (norm_nonneg _).trans (hC_gxy 0 0)
  have hL0 : 0 ≤ hypergradLipConst L_fx L_fy C_fy μ_g L_gxy L_gyy C_gxy := by
    rw [hypergradLipConst_apply, surrogateLipConst_apply]; positivity
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨hL0, fun x ↦ hasGradientAt_iff_hasFDerivAt_innerSL.mp
    (hasGradientAt_bilevelReduced hμ_g hf hg hconv hC_gxy hmin x), fun x₁ x₂ ↦ ?_⟩
  have h := norm_gradient_bilevelReduced_sub_le hμ_g hL_fx0 hL_fy0 hL_gxy0 hL_gyy0
    hf hg hconv hL_fx hL_fy hC_fy hC_gxy hL_gxy hL_gyy hmin x₁ x₂
  rwa [gradient_bilevelReduced_eq hμ_g hf hg hconv hC_gxy hmin x₁,
    gradient_bilevelReduced_eq hμ_g hf hg hconv hC_gxy hmin x₂] at h

end ImplicitHypergrad

/-- Quadratic sharpness witness on `ℝ`: for `f(x, y) = x² / 2` (`L_fx = 1`, `L_fy = C_fy = 0`) and
`g(x, y) = μ_g (y² / 2) - c x y` (`0 < μ_g`, `0 ≤ c`), the lower-level minimizer `y*(x) =
(c / μ_g) x` achieves exact equality `‖y*(x₁) - y*(x₂)‖ = argMinLipConst c μ_g * ‖x₁ - x₂‖` and
`hasLipschitzGrad_bilevelReduced` applies to `Φ(x) = x² / 2` with `∇Φ(x) = x`. -/
theorem quadratic_bilevelReduced_sharpness_real {μ_g c : ℝ} (hμ : 0 < μ_g) (hc : 0 ≤ c)
    (x₁ x₂ : ℝ) :
    let f : ℝ → ℝ → ℝ := fun x _ ↦ x ^ 2 / 2
    let g : ℝ → ℝ → ℝ := fun x y ↦ μ_g * (y ^ 2 / 2) - c * x * y
    let yStar : ℝ → ℝ := fun x ↦ (c / μ_g) * x
    (∀ x, IsMinOn (g x) univ (yStar x)) ∧
    ‖yStar x₁ - yStar x₂‖ = argMinLipConst c μ_g * ‖x₁ - x₂‖ ∧
    TauCeti.HasLipschitzGrad (hypergradLipConst 1 0 0 μ_g 0 0 c)
      (fun x ↦ f x (yStar x)) (fun x ↦ surrogateHypergrad f g x (yStar x)) := by
  intro f g yStar
  have hmin : ∀ x, IsMinOn (g x) univ (yStar x) := fun x y _ ↦ by
    change g x (yStar x) ≤ g x y
    dsimp only [g, yStar]
    have hsq : 0 ≤ μ_g / 2 * (y - c / μ_g * x) ^ 2 := by positivity
    have hdiff : μ_g * (y ^ 2 / 2) - c * x * y -
        (μ_g * ((c / μ_g * x) ^ 2 / 2) - c * x * (c / μ_g * x)) =
        μ_g / 2 * (y - c / μ_g * x) ^ 2 := by
      field_simp [hμ.ne']
      ring
    linarith
  have hgrad_fx : ∀ x y, partialGradX f x y = x := fun x _ ↦ by
    rw [partialGradX_apply]
    have hd : HasDerivAt (fun x' : ℝ ↦ x' ^ 2 / 2) x x := by
      simpa using (((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by ring))
    exact hd.hasGradientAt'.gradient
  have hgrad_fy : ∀ x y, partialGradY f x y = 0 := fun x y ↦ by
    rw [partialGradY_apply]
    exact (hasDerivAt_const y (x ^ 2 / 2)).hasGradientAt'.gradient
  have hgrad_gy : ∀ x y, gradient (g x) y = μ_g * y - c * x := fun x y ↦ by
    have hd : HasDerivAt (g x) (μ_g * y - c * x) y := by
      have h1 : HasDerivAt (fun z : ℝ ↦ z ^ 2 / 2) y y := by
        simpa using (((hasDerivAt_pow 2 y).div_const 2).congr_deriv (by ring))
      have h2 : HasDerivAt (fun z : ℝ ↦ c * x * z) (c * x) y := by
        simpa only [mul_one] using (hasDerivAt_id' y).const_mul (c * x)
      exact (h1.const_mul μ_g).sub h2
    exact hd.hasGradientAt'.gradient
  have hhess_yy : ∀ x y, partialHessYY g x y = μ_g • ContinuousLinearMap.id ℝ ℝ := fun x y ↦ by
    rw [partialHessYY_apply, show gradient (g x) = fun z ↦ μ_g * z - c * x from funext (hgrad_gy x)]
    have hd : HasDerivAt (fun z : ℝ ↦ μ_g * z - c * x) μ_g y := by
      simpa only [mul_one, sub_zero] using ((hasDerivAt_id' y).const_mul μ_g).sub_const (c * x)
    rw [hd.hasFDerivAt.fderiv]
    ext
    simp
  have hhess_xy : ∀ x y, partialHessXY g x y = (-c) • ContinuousLinearMap.id ℝ ℝ := fun x y ↦ by
    rw [partialHessXY_apply,
      show (fun x' ↦ gradient (g x') y) = fun x' ↦ μ_g * y - c * x' from
        funext fun x' ↦ hgrad_gy x' y]
    have hd : HasDerivAt (fun x' : ℝ ↦ μ_g * y - c * x') (-c) x := by
      have hd0 : HasDerivAt (fun x' : ℝ ↦ μ_g * y - c * x') (0 - c * 1) x :=
        (hasDerivAt_const x (μ_g * y)).sub ((hasDerivAt_id' x).const_mul c)
      simpa only [zero_sub, mul_one] using hd0
    have hfd_eq : fderiv ℝ (fun x' : ℝ ↦ μ_g * y - c * x') x =
        (-c) • ContinuousLinearMap.id ℝ ℝ := by
      rw [hd.hasFDerivAt.fderiv]
      ext
      simp
    rw [hfd_eq, map_smul, ContinuousLinearMap.adjoint_id]
  have hconv : ∀ x, StrongConvexOn univ μ_g (g x) := fun x ↦ by
    refine strongConvexOn_of_deriv2_ge convex_univ
      (g := fun y ↦ μ_g * y - c * x) (g' := fun _ ↦ μ_g)
      (fun y _ ↦ ?_) (fun y _ ↦ ?_) (fun _ _ ↦ le_rfl)
    · exact HasGradientAt.hasDerivAt'
        (by rw [← hgrad_gy x y]; exact ((by fun_prop : DifferentiableAt ℝ (g x) y)).hasGradientAt)
    · simpa only [mul_one, sub_zero] using ((hasDerivAt_id' y).const_mul μ_g).sub_const (c * x)
  have hf_cd : ContDiff ℝ 1 (fun z : WithLp 2 (ℝ × ℝ) ↦ f z.fst z.snd) :=
    ((by dsimp [Function.uncurry, f]; fun_prop : ContDiff ℝ 1 (Function.uncurry f))).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).contDiff
  have hg_cd : ContDiff ℝ 2 (fun z : WithLp 2 (ℝ × ℝ) ↦ g z.fst z.snd) :=
    ((by dsimp [Function.uncurry, g]; fun_prop : ContDiff ℝ 2 (Function.uncurry g))).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).contDiff
  refine ⟨hmin, ?_, ?_⟩
  · dsimp only [yStar]
    rw [argMinLipConst_apply, ← mul_sub, norm_mul, Real.norm_of_nonneg (div_nonneg hc hμ.le)]
  · refine hasLipschitzGrad_bilevelReduced hμ zero_le_one le_rfl le_rfl le_rfl
      hf_cd hg_cd hconv
      (fun u₁ v₁ u₂ v₂ ↦ ?_)
      (fun u₁ v₁ u₂ v₂ ↦ by rw [hgrad_fy, hgrad_fy]; simp)
      (fun u v ↦ by rw [hgrad_fy]; simp)
      (fun u v ↦ ?_)
      (fun u₁ v₁ u₂ v₂ ↦ by rw [hhess_xy, hhess_xy]; simp)
      (fun u₁ v₁ u₂ v₂ ↦ by rw [hhess_yy, hhess_yy]; simp)
      hmin
    · rw [hgrad_fx, hgrad_fx, one_mul]
      have hsq : ‖u₁ - u₂‖ ^ 2 ≤ ‖WithLp.toLp 2 (u₁ - u₂, v₁ - v₂)‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        change ‖u₁ - u₂‖ ^ 2 ≤ ‖u₁ - u₂‖ ^ 2 + ‖v₁ - v₂‖ ^ 2
        linarith [sq_nonneg ‖v₁ - v₂‖]
      nlinarith [norm_nonneg (u₁ - u₂), norm_nonneg (WithLp.toLp 2 (u₁ - u₂, v₁ - v₂))]
    · rw [hhess_xy, norm_smul, ContinuousLinearMap.norm_id, mul_one, norm_neg,
        Real.norm_of_nonneg hc]

end Optimization.Bilevel
