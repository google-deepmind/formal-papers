module

public import Mathlib.Analysis.Calculus.Conformal.NormedSpace
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Conformal
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.Conformal.InnerProduct
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.InnerProductSpace.ConformalLinearMap
import TauCeti.Analysis.Sobolev.Mollification.Interior
import TauCeti.Analysis.Sobolev.WeakDeriv.Bilinear.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.ContinuousRepresentative
import TauCeti.Analysis.Sobolev.WeakDeriv.Coordinates
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import TauCeti.Analysis.Sobolev.WeakDeriv.Symmetry

/-!
# Higher Regularity of $C^{1,1}$ Conformal Maps on Real Inner Product Spaces

This module proves that every $C^1$ map $f : E \to E$ on an open subset $U$ of a
finite-dimensional real inner product space $E$ with $\dim_{\mathbb{R}} E \ge 2$ whose Fréchet
derivative `fderiv ℝ f` is locally Lipschitz on $U$ and which is conformal at every point of $U$
is automatically $C^3$-smooth on $U$:

- **Planar regime ($\dim_{\mathbb{R}} E = 2$)**: transporting a local Euclidean ball to $\mathbb{C}$
  via an $\mathbb{R}$-linear isometric equivalence reduces conformality to complex differentiability
  of either $f$ or $\overline{f}$ on each connected ball, yielding real-analyticity and hence $C^3$
  regularity.
- **Higher-dimensional regime ($\dim_{\mathbb{R}} E \ge 3$)**: following Hartman's regularity
  argument via Rademacher's theorem and weak Sobolev derivatives, the reciprocal conformal factor
  $\rho(x) = \|Df(x)e_0\|^{-1}$ and `fderiv ℝ f` are locally Lipschitz on $U$. Commutativity of
  second weak derivatives of $f$ yields almost-everywhere symmetry of $D(Df)$, hence the
  almost-everywhere Koszul formula expressing $\rho\, D(Df)$ through $\nabla\rho$. Pairing a smooth
  interior mollification of $Df(\cdot)v$ against $\rho^3 Df(\cdot)z$, integrating by parts, and
  passing to the limit identifies the weak derivative of $\nabla\rho$ on every interior ball as
  $\sigma \cdot \mathrm{id}$ where $\sigma = \|\nabla\rho\|^2 / (2\rho)$. The bilinear weak product
  rule shows that $\sigma$ has zero weak derivative, hence agrees almost everywhere with a constant;
  classical Sobolev representative theory then upgrades $\rho$ to $C^\infty$ and $f$ to $C^3$.

## Main declarations

- `InnerProductSpace.contDiffOn_three_of_conformalAt_locallyLipschitzOn`: every $C^1$ conformal map
  with locally Lipschitz Fréchet derivative on an open subset of a finite-dimensional real inner
  product space of dimension at least $2$ is $C^3$ on that open subset.

## References

* Abhishek Pandey, *A complete classification of isometries of quasihyperbolic domains*,
  arXiv:2611.24282 (2026) (source licensed under CC BY 4.0).
-/

namespace InnerProductSpace

public section

open Filter MeasureTheory Metric Set TauCeti TopologicalSpace Topology
open scoped ContDiff Convolution Distributions ENNReal Gradient NNReal RealInnerProductSpace

/-! ### Planar ($d = 2$) conformal regularity via Cauchy–Riemann dichotomy -/

section PlanarCase

private lemma complex_conformal_fderiv_dichotomy {L : ℂ →L[ℝ] ℂ} (hL : IsConformalMap L) :
    L Complex.I = Complex.I * L 1 ∨ L Complex.I = -Complex.I * L 1 := by
  rcases hL.is_complex_or_conj_linear with ⟨map, hmap⟩ | ⟨map, hmap⟩
  · left
    have h1 : map 1 = L 1 := by simpa using congrArg (fun T : ℂ →L[ℝ] ℂ ↦ T 1) hmap
    have hI : map Complex.I = L Complex.I := by
      simpa using congrArg (fun T : ℂ →L[ℝ] ℂ ↦ T Complex.I) hmap
    rw [← hI, ← h1]
    simpa [smul_eq_mul] using map.map_smul Complex.I (1 : ℂ)
  · right
    have h1 : map 1 = L 1 := by simpa using congrArg (fun T : ℂ →L[ℝ] ℂ ↦ T 1) hmap
    have hnegI : map (-Complex.I) = L Complex.I := by
      have := congrArg (fun T : ℂ →L[ℝ] ℂ ↦ T (-Complex.I)) hmap
      simpa [ContinuousLinearMap.comp_apply, Complex.conjCLE_apply] using this
    rw [← hnegI, ← h1]
    simpa [smul_eq_mul] using map.map_smul (-Complex.I) (1 : ℂ)

private lemma complex_differentiableAt_star_of_fderiv_I {g : ℂ → ℂ} {z : ℂ}
    (hg : DifferentiableAt ℝ g z)
    (hI : fderiv ℝ g z Complex.I = -Complex.I * fderiv ℝ g z 1) :
    DifferentiableAt ℂ (star ∘ g) z := by
  have hconj : (star : ℂ → ℂ) = Complex.conjCLE := funext fun w ↦ (Complex.conjCLE_apply w).symm
  have hcomp_diff : DifferentiableAt ℝ (star ∘ g) z :=
    hconj ▸ Complex.conjCLE.differentiableAt.comp z hg
  have hcomp_fderiv : fderiv ℝ (star ∘ g) z =
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ g z) := by
    rw [hconj]
    exact (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp z hg.hasFDerivAt).fderiv
  have hCR : fderiv ℝ (star ∘ g) z Complex.I = Complex.I • fderiv ℝ (star ∘ g) z 1 := by
    rw [hcomp_fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hI]
    simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_mul, map_neg,
      Complex.conj_I, neg_neg, smul_eq_mul]
  exact _root_.differentiableAt_complex_iff_differentiableAt_real.mpr ⟨hcomp_diff, hCR⟩

private lemma contDiffOn_three_complex_of_conformalAt {W : Set ℂ} (hWo : IsOpen W)
    (hWc : IsConnected W) {g : ℂ → ℂ} (hg_c1 : ContDiffOn ℝ 1 g W)
    (hconf : ∀ z ∈ W, ConformalAt g z) :
    ContDiffOn ℝ 3 g W := by
  have hg_cont : ContinuousOn (fderiv ℝ g) W :=
    hg_c1.continuousOn_fderiv_of_isOpen hWo le_rfl
  have h1_ne : ∀ z ∈ W, fderiv ℝ g z 1 ≠ 0 := fun z hz h0 ↦ by
    have hinj := (conformalAt_iff_isConformalMap_fderiv.mp (hconf z hz)).injective
    have : (1 : ℂ) = 0 := hinj (by simpa using h0)
    exact one_ne_zero this
  have hdich : ∀ z ∈ W,
      fderiv ℝ g z Complex.I = Complex.I * fderiv ℝ g z 1 ∨
        fderiv ℝ g z Complex.I = -Complex.I * fderiv ℝ g z 1 := fun z hz ↦
    complex_conformal_fderiv_dichotomy (conformalAt_iff_isConformalMap_fderiv.mp (hconf z hz))
  let q₁ : ℂ → ℂ := fun z ↦ fderiv ℝ g z Complex.I + Complex.I * fderiv ℝ g z 1
  let q₂ : ℂ → ℂ := fun z ↦ fderiv ℝ g z Complex.I - Complex.I * fderiv ℝ g z 1
  have hq₁_cont : ContinuousOn q₁ W :=
    (hg_cont.clm_apply continuousOn_const).add
      (continuousOn_const.mul (hg_cont.clm_apply continuousOn_const))
  have hq₂_cont : ContinuousOn q₂ W :=
    (hg_cont.clm_apply continuousOn_const).sub
      (continuousOn_const.mul (hg_cont.clm_apply continuousOn_const))
  let V₁ : Set ℂ := W ∩ q₁ ⁻¹' ({0}ᶜ : Set ℂ)
  let V₂ : Set ℂ := W ∩ q₂ ⁻¹' ({0}ᶜ : Set ℂ)
  have hV₁_open : IsOpen V₁ := hq₁_cont.isOpen_inter_preimage hWo isOpen_compl_singleton
  have hV₂_open : IsOpen V₂ := hq₂_cont.isOpen_inter_preimage hWo isOpen_compl_singleton
  have hdisj : Disjoint V₁ V₂ := Set.disjoint_left.mpr fun z ⟨hz, hz1⟩ ⟨_, hz2⟩ ↦
    (hdich z hz).elim (fun hpos ↦ hz2 (by simp [q₂, hpos])) (fun hneg ↦ hz1 (by simp [q₁, hneg]))
  have hcov : W ⊆ V₁ ∪ V₂ := fun z hz ↦ by
    have h2I : 2 * Complex.I * fderiv ℝ g z 1 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (h1_ne z hz)
    rcases hdich z hz with hpos | hneg
    · exact Or.inl ⟨hz, fun h0 ↦ h2I (by simpa [q₁, hpos, two_mul, mul_assoc] using h0)⟩
    · refine Or.inr ⟨hz, fun h0 ↦ h2I ?_⟩
      have heq : -Complex.I * fderiv ℝ g z 1 - Complex.I * fderiv ℝ g z 1 = 0 := by
        simpa [q₂, hneg] using h0
      linear_combination -heq
  rcases hWc.isPreconnected.subset_or_subset hV₁_open hV₂_open hdisj hcov with hsub1 | hsub2
  · have hdiff : DifferentiableOn ℂ g W := fun z hz ↦ by
      have hz1 : q₁ z ≠ 0 := (hsub1 hz).2
      have hCR : fderiv ℝ g z Complex.I = Complex.I * fderiv ℝ g z 1 :=
        (hdich z hz).resolve_right fun hneg ↦ hz1 (by simp [q₁, hneg])
      exact (_root_.differentiableAt_complex_iff_differentiableAt_real.mpr
        ⟨(hconf z hz).differentiableAt, by simpa [smul_eq_mul] using hCR⟩).differentiableWithinAt
    have hana : AnalyticOnNhd ℂ g W := (Complex.analyticOnNhd_iff_differentiableOn hWo).mpr hdiff
    exact (hana.contDiffOn hWo.uniqueDiffOn : ContDiffOn ℂ 3 g W).restrict_scalars ℝ
  · have hdiff : DifferentiableOn ℂ (star ∘ g) W := fun z hz ↦ by
      have hz2 : q₂ z ≠ 0 := (hsub2 hz).2
      have hCR : fderiv ℝ g z Complex.I = -Complex.I * fderiv ℝ g z 1 :=
        (hdich z hz).resolve_left fun hpos ↦ hz2 (by simp [q₂, hpos])
      exact (complex_differentiableAt_star_of_fderiv_I
        (hconf z hz).differentiableAt hCR).differentiableWithinAt
    have hana : AnalyticOnNhd ℂ (star ∘ g) W :=
      (Complex.analyticOnNhd_iff_differentiableOn hWo).mpr hdiff
    have hstar_c3 : ContDiffOn ℝ 3 (star ∘ g) W :=
      (hana.contDiffOn hWo.uniqueDiffOn : ContDiffOn ℂ 3 (star ∘ g) W).restrict_scalars ℝ
    have hinv : g = (Complex.conjCLE : ℂ → ℂ) ∘ (star ∘ g) := funext fun z ↦ by simp
    exact hinv ▸ Complex.conjCLE.contDiff.comp_contDiffOn hstar_c3

private lemma contDiffAt_three_of_finrank_eq_two
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim2 : Module.finrank ℝ E = 2) {U : Set E} (hUo : IsOpen U)
    {f : E → E} (hf_c1 : ContDiffOn ℝ 1 f U) (hconf : ∀ x ∈ U, ConformalAt f x)
    {x₀ : E} (hx₀ : x₀ ∈ U) :
    ContDiffAt ℝ 3 f x₀ := by
  obtain ⟨R, hR, hballU⟩ := Metric.isOpen_iff.mp hUo x₀ hx₀
  let Φ : ℂ ≃ₗᵢ[ℝ] E :=
    (stdOrthonormalBasis ℝ ℂ).equiv (stdOrthonormalBasis ℝ E)
      (finCongr (Complex.finrank_real_complex.trans hdim2.symm))
  let W : Set ℂ := ball (Φ.symm x₀) R
  have hWo : IsOpen W := isOpen_ball
  have hWc : IsConnected W := (convex_ball _ _).isConnected (nonempty_ball.mpr hR)
  have hmaps_W : MapsTo Φ W U := fun z hz ↦ hballU <| by
    have hd : dist (Φ z) x₀ = dist z (Φ.symm x₀) := by simpa using Φ.dist_map z (Φ.symm x₀)
    exact mem_ball.mpr (hd.trans_lt (mem_ball.mp hz))
  let g : ℂ → ℂ := fun z ↦ Φ.symm (f (Φ z))
  have hg_c1 : ContDiffOn ℝ 1 g W :=
    Φ.symm.contDiff.comp_contDiffOn (hf_c1.comp Φ.contDiff.contDiffOn hmaps_W)
  have hg_conf : ∀ z ∈ W, ConformalAt g z := fun z hz ↦ by
    have hfd1 : HasFDerivAt (Φ.symm : E → ℂ)
        Φ.symm.toContinuousLinearEquiv.toContinuousLinearMap (f (Φ z)) :=
      Φ.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
    have hc1 : ConformalAt (Φ.symm : E → ℂ) (f (Φ z)) := by
      rw [conformalAt_iff_isConformalMap_fderiv, hfd1.fderiv]
      exact ⟨1, one_ne_zero, Φ.symm.toLinearIsometry, by ext v; simp⟩
    have hc2 : ConformalAt f (Φ z) := hconf (Φ z) (hmaps_W hz)
    have hfd3 : HasFDerivAt (Φ : ℂ → E)
        Φ.toContinuousLinearEquiv.toContinuousLinearMap z :=
      Φ.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
    have hc3 : ConformalAt (Φ : ℂ → E) z := by
      rw [conformalAt_iff_isConformalMap_fderiv, hfd3.fderiv]
      exact ⟨1, one_ne_zero, Φ.toLinearIsometry, by ext v; simp⟩
    exact (hc1.comp (Φ z) hc2).comp z hc3
  have hg_c3 : ContDiffOn ℝ 3 g W := contDiffOn_three_complex_of_conformalAt hWo hWc hg_c1 hg_conf
  have hf_eq : f = fun x ↦ Φ (g (Φ.symm x)) := funext fun x ↦ by simp [g]
  rw [hf_eq]
  have hmemW : Φ.symm x₀ ∈ W := mem_ball_self hR
  exact Φ.contDiff.contDiffAt.comp x₀
    ((hg_c3.contDiffAt (hWo.mem_nhds hmemW)).comp x₀ Φ.symm.contDiff.contDiffAt)

end PlanarCase

/-! ### Pointwise Koszul and Christoffel algebra for $C^{1,1}$ conformal maps -/

section KoszulAlgebra

private def christoffelVec {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g a b : E) : E :=
  ⟪a, b⟫ • g - ⟪g, a⟫ • b - ⟪g, b⟫ • a

private lemma christoffelVec_antisymm_quad {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (g u v w z : E) :
    3 * ⟪g, w⟫ * ⟪christoffelVec g u v, z⟫ +
        ⟪christoffelVec g u v, christoffelVec g w z⟫ -
      3 * ⟪g, u⟫ * ⟪christoffelVec g w v, z⟫ -
        ⟪christoffelVec g w v, christoffelVec g u z⟫ =
      ‖g‖ ^ 2 * (⟪u, v⟫ * ⟪w, z⟫ - ⟪w, v⟫ * ⟪u, z⟫) := by
  simp only [christoffelVec, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, real_inner_self_eq_norm_sq]
  simp only [real_inner_comm]
  ring

private noncomputable def christoffelCLM (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    E →L[ℝ] E →L[ℝ] E →L[ℝ] E :=
  LinearMap.toContinuousLinearMap
    { toFun := fun g ↦ LinearMap.toContinuousLinearMap
        { toFun := fun a ↦ LinearMap.toContinuousLinearMap
            { toFun := fun b ↦ christoffelVec g a b
              map_add' := fun b₁ b₂ ↦ by
                simp only [christoffelVec, inner_add_right, add_smul, smul_add]
                abel
              map_smul' := fun c b ↦ by
                simp only [christoffelVec, real_inner_smul_right, RingHom.id_apply,
                  smul_sub, mul_smul]
                module }
          map_add' := fun a₁ a₂ ↦ by
            ext b
            simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
              add_apply, christoffelVec, inner_add_left, inner_add_right,
              add_smul, smul_add]
            abel
          map_smul' := fun c a ↦ by
            ext b
            simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
              RingHom.id_apply, smul_apply, christoffelVec,
              real_inner_smul_left, real_inner_smul_right, smul_sub, mul_smul]
            module }
      map_add' := fun g₁ g₂ ↦ by
        ext a b
        simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          add_apply, christoffelVec, inner_add_left, smul_add, add_smul]
        abel
      map_smul' := fun c g ↦ by
        ext a b
        simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          RingHom.id_apply, smul_apply, christoffelVec,
          real_inner_smul_left, smul_sub, mul_smul]
        module }

private lemma christoffelCLM_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (g a b : E) :
    christoffelCLM E g a b = christoffelVec g a b :=
  rfl

private lemma inner_fderiv_Df_add_eq_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Df : E → E →L[ℝ] E} {ρ : E → ℝ} {V : Set E} (hVo : IsOpen V)
    (hρ : ∀ y ∈ V, ∀ u v : E, ρ y ^ 2 * ⟪Df y u, Df y v⟫ = ⟪u, v⟫)
    {x : E} (hx : x ∈ V) (hρx : DifferentiableAt ℝ ρ x)
    (hDfx : DifferentiableAt ℝ Df x) (u v w : E) :
    2 * ρ x * ⟪∇ ρ x, w⟫ * ⟪Df x u, Df x v⟫ +
      ρ x ^ 2 * (⟪fderiv ℝ Df x w u, Df x v⟫ + ⟪fderiv ℝ Df x w v, Df x u⟫) = 0 := by
  have hρg : HasFDerivAt ρ (toDual ℝ E (∇ ρ x)) x :=
    hasGradientAt_iff_hasFDerivAt.1 hρx.hasGradientAt
  have hDu : HasFDerivAt (fun y ↦ Df y u)
      ((ContinuousLinearMap.apply ℝ E u).comp (fderiv ℝ Df x)) x :=
    (ContinuousLinearMap.apply ℝ E u).hasFDerivAt.comp x hDfx.hasFDerivAt
  have hDv : HasFDerivAt (fun y ↦ Df y v)
      ((ContinuousLinearMap.apply ℝ E v).comp (fderiv ℝ Df x)) x :=
    (ContinuousLinearMap.apply ℝ E v).hasFDerivAt.comp x hDfx.hasFDerivAt
  have hd := (hρg.pow 2).mul (hDu.inner ℝ hDv)
  have hc : HasFDerivAt (fun y ↦ ρ y ^ 2 * ⟪Df y u, Df y v⟫) (0 : E →L[ℝ] ℝ) x :=
    (hasFDerivAt_const ⟪u, v⟫ x).congr_of_eventuallyEq
      (eventually_of_mem (hVo.mem_nhds hx) fun y hy ↦ hρ y hy u v)
  have h0 := congrArg (fun L : E →L[ℝ] ℝ ↦ L w) (hd.unique hc)
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, fderivInnerCLM_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.apply_apply, toDual_apply_apply, smul_eq_mul, nsmul_eq_mul,
    zero_apply] at h0
  rw [real_inner_comm (fderiv ℝ Df x w v)] at h0
  linear_combination h0

private lemma pointwise_koszul_of_symm
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Df : E → E →L[ℝ] E} {ρ : E → ℝ} {V : Set E} (hVo : IsOpen V)
    (hρ : ∀ y ∈ V, ∀ u v : E, ρ y ^ 2 * ⟪Df y u, Df y v⟫ = ⟪u, v⟫)
    {x : E} (hx : x ∈ V) (hρ_pos : 0 < ρ x) (hρx : DifferentiableAt ℝ ρ x)
    (hDfx : DifferentiableAt ℝ Df x)
    (hsymm : ∀ a b : E, fderiv ℝ Df x a b = fderiv ℝ Df x b a) (u v : E) :
    ρ x • fderiv ℝ Df x u v = Df x (christoffelVec (∇ ρ x) u v) := by
  have hsurj : Function.Surjective (Df x) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl
      (f := (Df x : E →ₗ[ℝ] E))).1
      (TauCeti.isConformalMap_of_sq_mul_inner (hρ x hx) hρ_pos.ne').injective
  rw [← sub_eq_zero]
  set X := ρ x • fderiv ℝ Df x u v - Df x (christoffelVec (∇ ρ x) u v) with hX
  obtain ⟨z, hz⟩ := hsurj X
  have Eu := inner_fderiv_Df_add_eq_zero hVo hρ hx hρx hDfx v z u
  have Ev := inner_fderiv_Df_add_eq_zero hVo hρ hx hρx hDfx u z v
  have Ez := inner_fderiv_Df_add_eq_zero hVo hρ hx hρx hDfx u v z
  rw [hsymm v u] at Ev
  rw [hsymm z u, hsymm z v] at Ez
  have h1 := hρ x hx (∇ ρ x) z
  have h2 := hρ x hx u v
  have key : ρ x ^ 2 * ⟪X, Df x z⟫ = 0 := by
    simp only [hX, christoffelVec, inner_sub_left, inner_smul_left, map_sub, map_smul,
      RCLike.conj_to_real]
    linear_combination (ρ x / 2) * (Eu + Ev - Ez) - ⟪u, v⟫ * h1 + ⟪∇ ρ x, z⟫ * h2
  rw [hz] at key
  exact inner_self_eq_zero.1 ((mul_eq_zero.1 key).resolve_left (by positivity))

private lemma pointwise_pairing_identities
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Df : E → E →L[ℝ] E} {ρ : E → ℝ} {V : Set E} (hVo : IsOpen V)
    (hρ : ∀ y ∈ V, ∀ u v : E, ρ y ^ 2 * ⟪Df y u, Df y v⟫ = ⟪u, v⟫)
    {x : E} (hx : x ∈ V) (hρ_pos : 0 < ρ x) (hρx : DifferentiableAt ℝ ρ x)
    (hDfx : DifferentiableAt ℝ Df x)
    (hsymm : ∀ a b : E, fderiv ℝ Df x a b = fderiv ℝ Df x b a) (u v w z : E) :
    let M_z : E → E := fun y ↦ ρ y ^ 3 • Df y z
    DifferentiableAt ℝ M_z x ∧
      ⟪fderiv ℝ Df x u v, M_z x⟫ = ⟪christoffelVec (∇ ρ x) u v, z⟫ ∧
      ⟪fderiv ℝ Df x u v, fderiv ℝ M_z x w⟫ - ⟪fderiv ℝ Df x w v, fderiv ℝ M_z x u⟫ =
        (ρ x)⁻¹ * ‖∇ ρ x‖ ^ 2 * (⟪u, v⟫ * ⟪w, z⟫ - ⟪w, v⟫ * ⟪u, z⟫) := by
  intro M_z
  have hρg : HasFDerivAt ρ (toDual ℝ E (∇ ρ x)) x :=
    hasGradientAt_iff_hasFDerivAt.1 hρx.hasGradientAt
  have hDz : HasFDerivAt (fun y ↦ Df y z)
      ((ContinuousLinearMap.apply ℝ E z).comp (fderiv ℝ Df x)) x :=
    (ContinuousLinearMap.apply ℝ E z).hasFDerivAt.comp x hDfx.hasFDerivAt
  have hMz_fd : HasFDerivAt M_z _ x := (hρg.pow 3).smul hDz
  have hMz_diff : DifferentiableAt ℝ M_z x := hMz_fd.differentiableAt
  have hMz_apply : ∀ a : E, fderiv ℝ M_z x a =
      (3 * ρ x ^ 2 * ⟪∇ ρ x, a⟫) • Df x z + ρ x ^ 3 • fderiv ℝ Df x a z := fun a ↦ by
    have h := congrArg (fun L : E →L[ℝ] E ↦ L a) hMz_fd.fderiv
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.apply_apply,
      smul_apply, toDual_apply_apply, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat,
      Nat.add_one_sub_one] at h
    rw [h, add_comm]
  have hkosz : ∀ a b : E, fderiv ℝ Df x a b =
      (ρ x)⁻¹ • Df x (christoffelVec (∇ ρ x) a b) := fun a b ↦ by
    have hk := pointwise_koszul_of_symm hVo hρ hx hρ_pos hρx hDfx hsymm a b
    rw [← hk, inv_smul_smul₀ hρ_pos.ne']
  have hρ_ne : ρ x ≠ 0 := hρ_pos.ne'
  have hpair1 : ⟪fderiv ℝ Df x u v, M_z x⟫ = ⟪christoffelVec (∇ ρ x) u v, z⟫ := by
    dsimp only [M_z]
    rw [hkosz u v, real_inner_smul_left, real_inner_smul_right,
      ← hρ x hx (christoffelVec (∇ ρ x) u v) z]
    field_simp
  have hpair_deriv : ∀ a b : E,
      ⟪fderiv ℝ Df x a v, fderiv ℝ M_z x b⟫ =
        (ρ x)⁻¹ * (3 * ⟪∇ ρ x, b⟫ * ⟪christoffelVec (∇ ρ x) a v, z⟫ +
          ⟪christoffelVec (∇ ρ x) a v, christoffelVec (∇ ρ x) b z⟫) := fun a b ↦ by
    rw [hMz_apply b, hkosz a v, hkosz b z, inner_add_right, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right, ← hρ x hx (christoffelVec (∇ ρ x) a v) z,
      ← hρ x hx (christoffelVec (∇ ρ x) a v) (christoffelVec (∇ ρ x) b z)]
    field_simp
  refine ⟨hMz_diff, hpair1, ?_⟩
  rw [hpair_deriv u w, hpair_deriv w u]
  have hquad := christoffelVec_antisymm_quad (∇ ρ x) u v w z
  calc (ρ x)⁻¹ * (3 * ⟪∇ ρ x, w⟫ * ⟪christoffelVec (∇ ρ x) u v, z⟫ +
          ⟪christoffelVec (∇ ρ x) u v, christoffelVec (∇ ρ x) w z⟫) -
        (ρ x)⁻¹ * (3 * ⟪∇ ρ x, u⟫ * ⟪christoffelVec (∇ ρ x) w v, z⟫ +
          ⟪christoffelVec (∇ ρ x) w v, christoffelVec (∇ ρ x) u z⟫)
      = (ρ x)⁻¹ * (3 * ⟪∇ ρ x, w⟫ * ⟪christoffelVec (∇ ρ x) u v, z⟫ +
          ⟪christoffelVec (∇ ρ x) u v, christoffelVec (∇ ρ x) w z⟫ -
          3 * ⟪∇ ρ x, u⟫ * ⟪christoffelVec (∇ ρ x) w v, z⟫ -
          ⟪christoffelVec (∇ ρ x) w v, christoffelVec (∇ ρ x) u z⟫) := by ring
    _ = (ρ x)⁻¹ * ‖∇ ρ x‖ ^ 2 * (⟪u, v⟫ * ⟪w, z⟫ - ⟪w, v⟫ * ⟪u, z⟫) := by
          rw [hquad]; ring

end KoszulAlgebra

/-! ### Higher-dimensional ($d \ge 3$) Sobolev bootstrap on Euclidean balls -/

section HigherDimCase

private lemma ae_symm_fderiv_fderiv_of_lipschitz
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {V : Opens E} {f : E → E} (hf_c1 : ContDiffOn ℝ 1 f V)
    (hDf_lip : LocallyLipschitzOn V (fderiv ℝ f)) :
    ∀ᵐ x ∂(μ.restrict V),
      ∀ a b : E, fderiv ℝ (fderiv ℝ f) x a b = fderiv ℝ (fderiv ℝ f) x b a := by
  have hw_Df : HasWeakFDerivOn μ V (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f)) :=
    hDf_lip.hasWeakFDerivOn_fderiv
  have hw_f : ∀ a : E, HasWeakLineDerivOn μ V f (fun x ↦ fderiv ℝ f x a) a := fun a ↦ by
    have hf_loc : LocallyIntegrableOn f V μ :=
      hf_c1.continuousOn.locallyIntegrableOn V.isOpen.measurableSet
    have hDfa_loc : LocallyIntegrableOn (fun x ↦ fderiv ℝ f x a) V μ :=
      ((hf_c1.continuousOn_fderiv_of_isOpen V.isOpen le_rfl).clm_apply
        continuousOn_const).locallyIntegrableOn V.isOpen.measurableSet
    exact hasWeakLineDerivOn_of_hasLineDerivAt hf_loc hDfa_loc fun x hx ↦
      ((hf_c1.differentiableOn one_ne_zero).differentiableAt
        (V.isOpen.mem_nhds hx)).hasFDerivAt.hasLineDerivAt a
  have hpair : ∀ a b : E, ∀ᵐ x ∂(μ.restrict V),
      fderiv ℝ (fderiv ℝ f) x b a = fderiv ℝ (fderiv ℝ f) x a b := fun a b ↦ by
    have h12 : HasWeakLineDerivOn μ V (fun x ↦ fderiv ℝ f x a)
        (fun x ↦ fderiv ℝ (fderiv ℝ f) x b a) b :=
      (hw_Df.hasWeakLineDerivOn b).clm_comp (ContinuousLinearMap.apply ℝ E a)
    have h21 : HasWeakLineDerivOn μ V (fun x ↦ fderiv ℝ f x b)
        (fun x ↦ fderiv ℝ (fderiv ℝ f) x a b) a :=
      (hw_Df.hasWeakLineDerivOn a).clm_comp (ContinuousLinearMap.apply ℝ E b)
    have hcomm : HasWeakLineDerivOn μ V (fun x ↦ fderiv ℝ f x b)
        (fun x ↦ fderiv ℝ (fderiv ℝ f) x b a) a :=
      (hw_f a).comm h12 (hw_f b)
    exact hcomm.ae_eq h21
  let e := stdOrthonormalBasis ℝ E
  have hall : ∀ᵐ x ∂(μ.restrict V), ∀ i j : Fin (Module.finrank ℝ E),
      fderiv ℝ (fderiv ℝ f) x (e j) (e i) = fderiv ℝ (fderiv ℝ f) x (e i) (e j) :=
    eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ hpair (e i) (e j)
  filter_upwards [hall] with x hx a b
  let L₁ : E →L[ℝ] E →L[ℝ] E := fderiv ℝ (fderiv ℝ f) x
  let L₂ : E →L[ℝ] E →L[ℝ] E := (fderiv ℝ (fderiv ℝ f) x).flip
  suffices hL : L₁ = L₂ from congrArg (fun M : E →L[ℝ] E →L[ℝ] E ↦ M a b) hL
  apply ContinuousLinearMap.coe_injective
  refine e.toBasis.ext fun i ↦ ?_
  apply ContinuousLinearMap.coe_injective
  refine e.toBasis.ext fun j ↦ ?_
  simpa [L₁, L₂] using hx j i

private lemma locallyLipschitzOn_inner {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {s : Set E} {g₁ g₂ : E → F}
    (hg₁ : LocallyLipschitzOn s g₁) (hg₂ : LocallyLipschitzOn s g₂) :
    LocallyLipschitzOn s (fun x ↦ ⟪g₁ x, g₂ x⟫) := by
  intro x hx
  obtain ⟨K₁, t₁, ht₁, hL₁⟩ := hg₁ hx
  obtain ⟨K₂, t₂, ht₂, hL₂⟩ := hg₂ hx
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp (Filter.inter_mem ht₁ ht₂)
  set t := ball x r ∩ s
  have ht_mem : t ∈ 𝓝[s] x := Metric.mem_nhdsWithin_iff.mpr ⟨r, hr, Subset.rfl⟩
  have h1t : LipschitzOnWith K₁ g₁ t := hL₁.mono (hball.trans inter_subset_left)
  have h2t : LipschitzOnWith K₂ g₂ t := hL₂.mono (hball.trans inter_subset_right)
  have hx_t : x ∈ t := ⟨mem_ball_self hr, hx⟩
  set M₁ : ℝ := ‖g₁ x‖ + K₁ * r
  set M₂ : ℝ := ‖g₂ x‖ + K₂ * r
  have hbd₁ : ∀ y ∈ t, ‖g₁ y‖ ≤ M₁ := fun y hy ↦ by
    have hd : dist (g₁ y) (g₁ x) ≤ K₁ * dist y x := h1t.dist_le_mul y hy x hx_t
    have hyr : dist y x ≤ r := (mem_ball.mp hy.1).le
    calc ‖g₁ y‖ = ‖g₁ x + (g₁ y - g₁ x)‖ := by congr 1; abel
      _ ≤ ‖g₁ x‖ + ‖g₁ y - g₁ x‖ := norm_add_le _ _
      _ = ‖g₁ x‖ + dist (g₁ y) (g₁ x) := by rw [dist_eq_norm]
      _ ≤ ‖g₁ x‖ + K₁ * r :=
        add_le_add le_rfl (hd.trans (mul_le_mul_of_nonneg_left hyr K₁.val_nonneg))
  have hbd₂ : ∀ y ∈ t, ‖g₂ y‖ ≤ M₂ := fun y hy ↦ by
    have hd : dist (g₂ y) (g₂ x) ≤ K₂ * dist y x := h2t.dist_le_mul y hy x hx_t
    have hyr : dist y x ≤ r := (mem_ball.mp hy.1).le
    calc ‖g₂ y‖ = ‖g₂ x + (g₂ y - g₂ x)‖ := by congr 1; abel
      _ ≤ ‖g₂ x‖ + ‖g₂ y - g₂ x‖ := norm_add_le _ _
      _ = ‖g₂ x‖ + dist (g₂ y) (g₂ x) := by rw [dist_eq_norm]
      _ ≤ ‖g₂ x‖ + K₂ * r :=
        add_le_add le_rfl (hd.trans (mul_le_mul_of_nonneg_left hyr K₂.val_nonneg))
  set K_tot : ℝ≥0 := ⟨M₂ * K₁ + M₁ * K₂, by positivity⟩
  refine ⟨K_tot, t, ht_mem, LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ ?_⟩
  rw [Real.dist_eq]
  have hsplit : ⟪g₁ y, g₂ y⟫ - ⟪g₁ z, g₂ z⟫ =
      ⟪g₁ y - g₁ z, g₂ y⟫ + ⟪g₁ z, g₂ y - g₂ z⟫ := by
    simp only [inner_sub_left, inner_sub_right]
    ring
  rw [hsplit]
  have hd₁ : ‖g₁ y - g₁ z‖ ≤ K₁ * dist y z := by
    simpa [dist_eq_norm] using h1t.dist_le_mul y hy z hz
  have hd₂ : ‖g₂ y - g₂ z‖ ≤ K₂ * dist y z := by
    simpa [dist_eq_norm] using h2t.dist_le_mul y hy z hz
  calc |⟪g₁ y - g₁ z, g₂ y⟫ + ⟪g₁ z, g₂ y - g₂ z⟫|
      ≤ |⟪g₁ y - g₁ z, g₂ y⟫| + |⟪g₁ z, g₂ y - g₂ z⟫| := abs_add_le _ _
    _ ≤ ‖g₁ y - g₁ z‖ * ‖g₂ y‖ + ‖g₁ z‖ * ‖g₂ y - g₂ z‖ :=
        add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
    _ ≤ (K₁ * dist y z) * M₂ + M₁ * (K₂ * dist y z) :=
        add_le_add (mul_le_mul hd₁ (hbd₂ y hy) (norm_nonneg _) (by positivity))
          (mul_le_mul (hbd₁ z hz) hd₂ (norm_nonneg _) (by positivity))
    _ = K_tot * dist y z := by change _ = (M₂ * K₁ + M₁ * K₂) * dist y z; ring

private lemma lipschitzOnWith_locallyLipschitzOn {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {K : ℝ≥0} {s : Set X} {g : X → Y} (h : LipschitzOnWith K g s) :
    LocallyLipschitzOn s g :=
  fun _ _ ↦ ⟨K, s, self_mem_nhdsWithin, h⟩

private lemma measurable_inner_of {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {g₁ g₂ : α → F} (h₁ : Measurable g₁) (h₂ : Measurable g₂) :
    Measurable (fun x ↦ ⟪g₁ x, g₂ x⟫) :=
  continuous_inner.measurable.comp (h₁.prodMk h₂)

private lemma mollified_christoffel_integral_identity
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {x₀ : E} {R : ℝ} (hR : 0 < R) {f : E → E} {ρ : E → ℝ} (hρ_meas : Measurable ρ)
    (hf_c1 : ContDiffOn ℝ 1 f (ball x₀ (2 * R)))
    {K_Df K_ρ : ℝ≥0}
    (hDf_lip : LipschitzOnWith K_Df (fderiv ℝ f) (ball x₀ (2 * R)))
    (hρ_lip : LipschitzOnWith K_ρ ρ (ball x₀ (2 * R)))
    {m₀ M₀ C_Df : ℝ} (hm₀ : 0 < m₀) (hM₀ : 0 < M₀) (hCDf : 0 ≤ C_Df)
    (hρ_bd : ∀ x ∈ ball x₀ (2 * R), m₀ ≤ ρ x ∧ ρ x ≤ M₀)
    (hDf_bd : ∀ x ∈ ball x₀ (2 * R), ‖fderiv ℝ f x‖ ≤ C_Df)
    (hρ_conf : ∀ x ∈ ball x₀ (2 * R), ∀ a b : E,
      ρ x ^ 2 * ⟪fderiv ℝ f x a, fderiv ℝ f x b⟫ = ⟪a, b⟫)
    (u v w z : E) (φ : 𝓓(⟨ball x₀ R, isOpen_ball⟩, ℝ)) :
    ∫ x, (lineDeriv ℝ (φ : E → ℝ) x w * ⟪christoffelVec (∇ ρ x) u v, z⟫ -
        lineDeriv ℝ (φ : E → ℝ) x u * ⟪christoffelVec (∇ ρ x) w v, z⟫) ∂μ =
      -∫ x, (φ : E → ℝ) x *
        ((ρ x)⁻¹ * ‖∇ ρ x‖ ^ 2 * (⟪u, v⟫ * ⟪w, z⟫ - ⟪w, v⟫ * ⟪u, z⟫)) ∂μ := by
  let B₂ : Set E := ball x₀ (2 * R)
  let B₂_o : Opens E := ⟨B₂, isOpen_ball⟩
  let B : Set E := ball x₀ R
  let B_o : Opens E := ⟨B, isOpen_ball⟩
  have : IsFiniteMeasure (μ.restrict B₂) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  let Df : E → E →L[ℝ] E := fderiv ℝ f
  let H : E → E := fun x ↦ Df x v
  let U_H : E → E →L[ℝ] E := fun x ↦ (ContinuousLinearMap.apply ℝ E v).comp (fderiv ℝ Df x)
  have hDf_loclip : LocallyLipschitzOn B₂_o Df := lipschitzOnWith_locallyLipschitzOn hDf_lip
  have hρ_loclip : LocallyLipschitzOn B₂_o ρ := lipschitzOnWith_locallyLipschitzOn hρ_lip
  have hw_H : HasWeakFDerivOn μ B₂_o H U_H :=
    (hDf_loclip.hasWeakFDerivOn_fderiv).clm_comp (ContinuousLinearMap.apply ℝ E v)
  have hH_meas : AEStronglyMeasurable H (μ.restrict B₂) :=
    (measurable_fderiv_apply_const ℝ f v).aestronglyMeasurable
  have hUH_meas : AEStronglyMeasurable U_H (μ.restrict B₂) :=
    ((ContinuousLinearMap.compL ℝ E (E →L[ℝ] E) E
      (ContinuousLinearMap.apply ℝ E v)).measurable.comp
        (measurable_fderiv ℝ Df)).aestronglyMeasurable
  have hUH_norm_B₂ : ∀ x ∈ B₂, ‖U_H x‖ ≤ K_Df * ‖v‖ := fun x hx ↦ by
    have hd : ‖fderiv ℝ Df x‖ ≤ K_Df :=
      norm_fderiv_le_of_lipschitzOn ℝ (isOpen_ball.mem_nhds hx) hDf_lip
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun q ↦ ?_
    calc ‖U_H x q‖ = ‖fderiv ℝ Df x q v‖ := rfl
      _ ≤ ‖fderiv ℝ Df x q‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖fderiv ℝ Df x‖ * ‖q‖) * ‖v‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg v)
      _ ≤ (K_Df * ‖q‖) * ‖v‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd (norm_nonneg q))
            (norm_nonneg v)
      _ = K_Df * ‖v‖ * ‖q‖ := by ring
  have hH_lp : MemLp H 1 (μ.restrict B₂) := by
    refine MemLp.of_bound hH_meas (C_Df * ‖v‖) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact (ContinuousLinearMap.le_opNorm (Df x) v).trans
      (mul_le_mul_of_nonneg_right (hDf_bd x hx) (norm_nonneg v))
  have hUH_lp : MemLp U_H 1 (μ.restrict B₂) := by
    refine MemLp.of_bound hUH_meas (K_Df * ‖v‖) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact hUH_norm_B₂ x hx
  have hR2 : 0 < R / 2 := half_pos hR
  let ψ : ℕ → ContDiffBump (0 : E) := ContDiffBump.shrinking hR2
  have hψ_tend : Tendsto (fun n ↦ (ψ n).rOut) atTop (𝓝 0) :=
    ContDiffBump.tendsto_rOut_shrinking hR2
  have hψ_le : ∀ n : ℕ, (ψ n).rOut ≤ R / 2 := fun n ↦ by
    rw [ContDiffBump.rOut_shrinking]
    exact div_le_self hR2.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hψ_K : ∀ n : ℕ, (ψ n).rOut ≤ 2 * (ψ n).rIn := fun n ↦
    (ContDiffBump.rOut_shrinking_eq_two_mul_rIn hR2 n).le
  let H_seq : ℕ → E → E := fun n ↦
    (B₂.indicator H) ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, μ] ((ψ n).normed μ)
  let U_seq : ℕ → E → E →L[ℝ] E := fun n ↦
    (B₂.indicator U_H) ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, μ] ((ψ n).normed μ)
  have hH_ind_loc : LocallyIntegrable (B₂.indicator H) μ :=
    (IntegrableOn.integrable_indicator (memLp_one_iff_integrable.mp hH_lp)
      measurableSet_ball).locallyIntegrable
  have hUH_ind_loc : LocallyIntegrable (B₂.indicator U_H) μ :=
    (IntegrableOn.integrable_indicator (memLp_one_iff_integrable.mp hUH_lp)
      measurableSet_ball).locallyIntegrable
  have hHn_smooth : ∀ n : ℕ, ContDiff ℝ ∞ (H_seq n) := fun n ↦ by
    have heq : H_seq n = ((ψ n).normed μ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] (B₂.indicator H) :=
      convolution_flip (L := ContinuousLinearMap.lsmul ℝ ℝ)
    rw [heq]
    exact (ψ n).hasCompactSupport_normed.contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (ψ n).contDiff_normed hH_ind_loc
  have hHn_fderiv_B : ∀ n : ℕ, ∀ x ∈ B, fderiv ℝ (H_seq n) x = U_seq n x := fun n x hx ↦ by
    apply hw_H.fderiv_indicator_convolution_normed hH_lp hUH_lp le_rfl le_rfl (ψ n) x
    intro y hy
    rw [mem_closedBall] at hy
    have hx' : dist x x₀ < R := mem_ball.mp hx
    change dist y x₀ < 2 * R
    calc dist y x₀ ≤ dist y x + dist x x₀ := dist_triangle y x x₀
      _ ≤ (ψ n).rOut + R := add_le_add hy hx'.le
      _ ≤ R / 2 + R := add_le_add (hψ_le n) le_rfl
      _ < 2 * R := by linarith
  have hUn_norm : ∀ (n : ℕ) (x : E), ‖U_seq n x‖ ≤ K_Df * ‖v‖ := fun n x ↦ by
    have heq : U_seq n x =
        (((ψ n).normed μ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] (B₂.indicator U_H)) x :=
      congrFun (convolution_flip (L := ContinuousLinearMap.lsmul ℝ ℝ)) x
    rw [heq]
    refine (ψ n).norm_normed_convolution_le (M := K_Df * ‖v‖) (Eventually.of_forall fun y ↦ ?_) x
    by_cases hy : y ∈ B₂
    · simp only [indicator_of_mem hy]
      exact hUH_norm_B₂ y hy
    · simp only [indicator_of_notMem hy, norm_zero]
      positivity
  have hU_ae_lim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ U_seq n x) atTop (𝓝 ((B₂.indicator U_H) x)) := by
    have h := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
      hψ_tend (K := 2) (Eventually.of_forall hψ_K) hUH_ind_loc
    filter_upwards [h] with x hx
    have hflip : U_seq = fun n ↦
        ((ψ n).normed μ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] (B₂.indicator U_H) := by
      funext n y
      exact congrFun (convolution_flip (L := ContinuousLinearMap.lsmul ℝ ℝ)) y
    rwa [hflip]
  let M_z : E → E := fun x ↦ ρ x ^ 3 • Df x z
  have hMz_meas : Measurable M_z :=
    (hρ_meas.pow_const 3).smul (measurable_fderiv_apply_const ℝ f z)
  have hB_sub_B₂ : B ⊆ B₂ := ball_subset_ball (by linarith)
  have hMz_lip_B : ∃ K_Mz : ℝ≥0, LipschitzOnWith K_Mz M_z B := by
    set C_Mz : ℝ := 3 * M₀ ^ 2 * K_ρ * (C_Df * ‖z‖) + M₀ ^ 3 * (K_Df * ‖z‖)
    set K_Mz : ℝ≥0 := ⟨C_Mz, by positivity⟩
    refine ⟨K_Mz, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
    have hx2 := hB_sub_B₂ hx
    have hy2 := hB_sub_B₂ hy
    have hsplit : M_z x - M_z y =
        (ρ x ^ 3 - ρ y ^ 3) • Df x z + ρ y ^ 3 • (Df x z - Df y z) := by
      dsimp only [M_z]
      rw [sub_smul, smul_sub]
      abel
    rw [dist_eq_norm, hsplit]
    have hcube : |ρ x ^ 3 - ρ y ^ 3| ≤ 3 * M₀ ^ 2 * (K_ρ * dist x y) := by
      have hfac : ρ x ^ 3 - ρ y ^ 3 =
          (ρ x - ρ y) * (ρ x ^ 2 + ρ x * ρ y + ρ y ^ 2) := by ring
      rw [hfac, abs_mul]
      have h1 : |ρ x - ρ y| ≤ K_ρ * dist x y := by
        simpa [Real.dist_eq] using hρ_lip.dist_le_mul x hx2 y hy2
      have hx_b := hρ_bd x hx2
      have hy_b := hρ_bd y hy2
      have h2 : |ρ x ^ 2 + ρ x * ρ y + ρ y ^ 2| ≤ 3 * M₀ ^ 2 := by
        rw [abs_of_nonneg (by nlinarith)]
        nlinarith
      calc |ρ x - ρ y| * |ρ x ^ 2 + ρ x * ρ y + ρ y ^ 2|
          ≤ (K_ρ * dist x y) * (3 * M₀ ^ 2) := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        _ = 3 * M₀ ^ 2 * (K_ρ * dist x y) := by ring
    have hDfx_n : ‖Df x z‖ ≤ C_Df * ‖z‖ :=
      (ContinuousLinearMap.le_opNorm (Df x) z).trans
        (mul_le_mul_of_nonneg_right (hDf_bd x hx2) (norm_nonneg z))
    have hDf_diff : ‖Df x z - Df y z‖ ≤ K_Df * ‖z‖ * dist x y := by
      have hop : ‖Df x - Df y‖ ≤ K_Df * dist x y := by
        simpa [dist_eq_norm] using hDf_lip.dist_le_mul x hx2 y hy2
      calc ‖(Df x - Df y) z‖ ≤ ‖Df x - Df y‖ * ‖z‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (K_Df * dist x y) * ‖z‖ := mul_le_mul_of_nonneg_right hop (norm_nonneg z)
        _ = K_Df * ‖z‖ * dist x y := by ring
    have hy_pos : 0 ≤ ρ y ^ 3 := pow_nonneg (hm₀.le.trans (hρ_bd y hy2).1) 3
    have hy_cube : ρ y ^ 3 ≤ M₀ ^ 3 :=
      pow_le_pow_left₀ (hm₀.le.trans (hρ_bd y hy2).1) (hρ_bd y hy2).2 3
    calc ‖(ρ x ^ 3 - ρ y ^ 3) • Df x z + ρ y ^ 3 • (Df x z - Df y z)‖
        ≤ ‖(ρ x ^ 3 - ρ y ^ 3) • Df x z‖ + ‖ρ y ^ 3 • (Df x z - Df y z)‖ := norm_add_le _ _
      _ = |ρ x ^ 3 - ρ y ^ 3| * ‖Df x z‖ + ρ y ^ 3 * ‖Df x z - Df y z‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg hy_pos]
      _ ≤ (3 * M₀ ^ 2 * (K_ρ * dist x y)) * (C_Df * ‖z‖) +
            M₀ ^ 3 * (K_Df * ‖z‖ * dist x y) :=
          add_le_add (mul_le_mul hcube hDfx_n (norm_nonneg _) (by positivity))
            (mul_le_mul hy_cube hDf_diff (norm_nonneg _) (by positivity))
      _ = K_Mz * dist x y := by change _ = C_Mz * dist x y; dsimp only [C_Mz]; ring
  obtain ⟨K_Mz, hMz_lip⟩ := hMz_lip_B
  have hae_ρ : ∀ᵐ x ∂μ, x ∈ B₂ → DifferentiableAt ℝ ρ x :=
    hρ_loclip.ae_differentiableAt_of_mem isOpen_ball
  have hae_Df : ∀ᵐ x ∂μ, x ∈ B₂ → DifferentiableAt ℝ Df x :=
    hDf_loclip.ae_differentiableAt_of_mem isOpen_ball
  have hae_symm : ∀ᵐ x ∂μ, x ∈ B₂ → ∀ a b : E, fderiv ℝ Df x a b = fderiv ℝ Df x b a :=
    (ae_restrict_iff' measurableSet_ball).mp
      (ae_symm_fderiv_fderiv_of_lipschitz hf_c1 hDf_loclip)
  have h_weak_pair : ∀ (n : ℕ) (a b : E),
      HasWeakLineDerivOn μ B_o (fun x ↦ ⟪fderiv ℝ (H_seq n) x a, M_z x⟫)
        (fun x ↦ ⟪fderiv ℝ (fderiv ℝ (H_seq n)) x b a, M_z x⟫ +
          ⟪fderiv ℝ (H_seq n) x a, fderiv ℝ M_z x b⟫) b := fun n a b ↦ by
    have hg₁_c1 : ContDiff ℝ 1 (fun x ↦ fderiv ℝ (H_seq n) x a) :=
      ((hHn_smooth n).fderiv_right (m := 1) (by simp)).clm_apply contDiff_const
    have hg₁_lip : LocallyLipschitzOn B_o (fun x ↦ fderiv ℝ (H_seq n) x a) := fun x _ ↦ by
      obtain ⟨K, t, ht, hL⟩ := hg₁_c1.locallyLipschitz x
      exact ⟨K, t, nhdsWithin_le_nhds ht, hL⟩
    have hp_lip : LocallyLipschitzOn B_o (fun x ↦ ⟪fderiv ℝ (H_seq n) x a, M_z x⟫) :=
      locallyLipschitzOn_inner hg₁_lip (lipschitzOnWith_locallyLipschitzOn hMz_lip)
    refine hp_lip.hasWeakLineDerivOn ?_
    filter_upwards [hae_ρ, hae_Df, hae_symm] with x hxρ hxDf hxs hxB
    have hx2 := hB_sub_B₂ hxB
    have hMz_d : DifferentiableAt ℝ M_z x :=
      (pointwise_pairing_identities isOpen_ball hρ_conf hx2
        (hm₀.trans_le (hρ_bd x hx2).1) (hxρ hx2) (hxDf hx2) (hxs hx2) u v w z).1
    have hg₁_fd : HasFDerivAt (fun y ↦ fderiv ℝ (H_seq n) y a)
        ((ContinuousLinearMap.apply ℝ E a).comp (fderiv ℝ (fderiv ℝ (H_seq n)) x)) x :=
      (ContinuousLinearMap.apply ℝ E a).hasFDerivAt.comp x
        (((hHn_smooth n).fderiv_right (m := 1) (by simp)).differentiable one_ne_zero x).hasFDerivAt
    convert (hg₁_fd.inner ℝ hMz_d.hasFDerivAt).hasLineDerivAt b using 1
    simp only [ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.apply_apply]
    rw [real_inner_comm (M_z x), add_comm]
  have h_ibp_n : ∀ n : ℕ,
      ∫ x, (lineDeriv ℝ (φ : E → ℝ) x w * ⟪fderiv ℝ (H_seq n) x u, M_z x⟫ -
          lineDeriv ℝ (φ : E → ℝ) x u * ⟪fderiv ℝ (H_seq n) x w, M_z x⟫) ∂μ =
        -∫ x, (φ : E → ℝ) x *
          (⟪fderiv ℝ (H_seq n) x u, fderiv ℝ M_z x w⟫ -
            ⟪fderiv ℝ (H_seq n) x w, fderiv ℝ M_z x u⟫) ∂μ := fun n ↦ by
    have h_uw := (h_weak_pair n u w).integral_lineDeriv_smul_eq_neg_integral_smul φ
    have h_wu := (h_weak_pair n w u).integral_lineDeriv_smul_eq_neg_integral_smul φ
    simp only [smul_eq_mul] at h_uw h_wu
    have hL1 : Integrable
        (fun x ↦ lineDeriv ℝ (φ : E → ℝ) x w * ⟪fderiv ℝ (H_seq n) x u, M_z x⟫) μ := by
      simpa only [smul_eq_mul] using integrable_lineDeriv_smul_of_locallyIntegrableOn
        (h_weak_pair n u w).locallyIntegrableOn φ w
    have hL2 : Integrable
        (fun x ↦ lineDeriv ℝ (φ : E → ℝ) x u * ⟪fderiv ℝ (H_seq n) x w, M_z x⟫) μ := by
      simpa only [smul_eq_mul] using integrable_lineDeriv_smul_of_locallyIntegrableOn
        (h_weak_pair n w u).locallyIntegrableOn φ u
    have hR1 : Integrable (fun x ↦ (φ : E → ℝ) x *
        (⟪fderiv ℝ (fderiv ℝ (H_seq n)) x w u, M_z x⟫ +
          ⟪fderiv ℝ (H_seq n) x u, fderiv ℝ M_z x w⟫)) μ := by
      simpa only [smul_eq_mul] using φ.integrable_smul (h_weak_pair n u w).locallyIntegrableOn_deriv
    have hR2_int : Integrable (fun x ↦ (φ : E → ℝ) x *
        (⟪fderiv ℝ (fderiv ℝ (H_seq n)) x u w, M_z x⟫ +
          ⟪fderiv ℝ (H_seq n) x w, fderiv ℝ M_z x u⟫)) μ := by
      simpa only [smul_eq_mul] using φ.integrable_smul (h_weak_pair n w u).locallyIntegrableOn_deriv
    have hsub_L := integral_sub hL1 hL2
    have hsub_R := integral_sub hR1 hR2_int
    have hcongr_R : (∫ x, ((φ : E → ℝ) x *
          (⟪fderiv ℝ (fderiv ℝ (H_seq n)) x w u, M_z x⟫ +
            ⟪fderiv ℝ (H_seq n) x u, fderiv ℝ M_z x w⟫) -
          (φ : E → ℝ) x *
          (⟪fderiv ℝ (fderiv ℝ (H_seq n)) x u w, M_z x⟫ +
            ⟪fderiv ℝ (H_seq n) x w, fderiv ℝ M_z x u⟫)) ∂μ) =
        ∫ x, (φ : E → ℝ) x *
          (⟪fderiv ℝ (H_seq n) x u, fderiv ℝ M_z x w⟫ -
            ⟪fderiv ℝ (H_seq n) x w, fderiv ℝ M_z x u⟫) ∂μ := by
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      have hsym_n : fderiv ℝ (fderiv ℝ (H_seq n)) x w u = fderiv ℝ (fderiv ℝ (H_seq n)) x u w :=
        ((hHn_smooth n).contDiffAt (x := x)).isSymmSndFDerivAt (by simp) w u
      rw [hsym_n]
      ring
    linarith
  -- Dominated convergence for LHS and RHS as `n → ∞`.
  set K_supp := tsupport (φ : E → ℝ)
  have hK_cpt : IsCompact K_supp := φ.hasCompactSupport.isCompact
  have hK_sub_B : K_supp ⊆ B := φ.tsupport_subset
  have hK_meas : MeasurableSet K_supp := hK_cpt.isClosed.measurableSet
  have hK_fin : μ K_supp < ⊤ := hK_cpt.measure_lt_top
  obtain ⟨C_φ, hC_φ⟩ := hK_cpt.exists_bound_of_continuousOn φ.contDiff.continuous.continuousOn
  have hφd_cont : ∀ dir : E, Continuous (fun x ↦ lineDeriv ℝ (φ : E → ℝ) x dir) := fun dir ↦ by
    have hd := φ.contDiff.of_le (m := 1) (by simp)
    have heq : (fun x ↦ lineDeriv ℝ (φ : E → ℝ) x dir) = fun x ↦ fderiv ℝ (φ : E → ℝ) x dir := by
      ext x
      exact (hd.differentiable one_ne_zero x).lineDeriv_eq_fderiv
    rw [heq]
    exact (hd.continuous_fderiv one_ne_zero).clm_apply continuous_const
  obtain ⟨C_φw, hC_φw⟩ := hK_cpt.exists_bound_of_continuousOn (hφd_cont w).continuousOn
  obtain ⟨C_φu, hC_φu⟩ := hK_cpt.exists_bound_of_continuousOn (hφd_cont u).continuousOn
  have hMz_bd : ∀ x ∈ B, ‖M_z x‖ ≤ M₀ ^ 3 * (C_Df * ‖z‖) := fun x hx ↦ by
    have hx2 := hB_sub_B₂ hx
    dsimp only [M_z]
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (hm₀.le.trans (hρ_bd x hx2).1) 3)]
    exact mul_le_mul
      (pow_le_pow_left₀ (hm₀.le.trans (hρ_bd x hx2).1) (hρ_bd x hx2).2 3)
      ((ContinuousLinearMap.le_opNorm (Df x) z).trans
        (mul_le_mul_of_nonneg_right (hDf_bd x hx2) (norm_nonneg z)))
      (norm_nonneg _) (by positivity)
  have hMz_fderiv_bd : ∀ x ∈ B, ‖fderiv ℝ M_z x‖ ≤ K_Mz := fun x hx ↦
    norm_fderiv_le_of_lipschitzOn ℝ (isOpen_ball.mem_nhds hx) hMz_lip
  have hH_dir_bd : ∀ (n : ℕ) {x : E} (_ : x ∈ B) (d : E),
      ‖fderiv ℝ (H_seq n) x d‖ ≤ K_Df * ‖v‖ * ‖d‖ := fun n {x} hxB d ↦ by
    rw [hHn_fderiv_B n x hxB]
    exact (ContinuousLinearMap.le_opNorm _ d).trans
      (mul_le_mul_of_nonneg_right (hUn_norm n x) (norm_nonneg d))
  have hH_dir_lim : ∀ {x : E} (_ : x ∈ B),
      Tendsto (fun n ↦ U_seq n x) atTop (𝓝 ((B₂.indicator U_H) x)) → ∀ d : E,
        Tendsto (fun n ↦ fderiv ℝ (H_seq n) x d) atTop (𝓝 (fderiv ℝ Df x d v)) :=
    fun {x} hxB hxU d ↦ by
      have hxU' : Tendsto (fun n ↦ U_seq n x) atTop (𝓝 (U_H x)) := by
        simpa [indicator_of_mem (hB_sub_B₂ hxB)] using hxU
      have h := ((ContinuousLinearMap.apply ℝ E d).continuous.tendsto (U_H x)).comp hxU'
      simpa only [Function.comp_def, hHn_fderiv_B _ x hxB, U_H,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] using h
  let F_L : ℕ → E → ℝ := fun n x ↦
    lineDeriv ℝ (φ : E → ℝ) x w * ⟪fderiv ℝ (H_seq n) x u, M_z x⟫ -
      lineDeriv ℝ (φ : E → ℝ) x u * ⟪fderiv ℝ (H_seq n) x w, M_z x⟫
  let f_L : E → ℝ := fun x ↦
    lineDeriv ℝ (φ : E → ℝ) x w * ⟪christoffelVec (∇ ρ x) u v, z⟫ -
      lineDeriv ℝ (φ : E → ℝ) x u * ⟪christoffelVec (∇ ρ x) w v, z⟫
  set M_L : ℝ := (|C_φw| * (K_Df * ‖v‖ * ‖u‖) + |C_φu| * (K_Df * ‖v‖ * ‖w‖)) *
    (M₀ ^ 3 * (C_Df * ‖z‖))
  have hFL_meas : ∀ n : ℕ, AEStronglyMeasurable (F_L n) μ := fun n ↦ by
    have hm1 := measurable_inner_of (measurable_fderiv_apply_const ℝ (H_seq n) u) hMz_meas
    have hm2 := measurable_inner_of (measurable_fderiv_apply_const ℝ (H_seq n) w) hMz_meas
    exact (((hφd_cont w).measurable.mul hm1).sub
      ((hφd_cont u).measurable.mul hm2)).aestronglyMeasurable
  have hdom_L_int : Integrable (K_supp.indicator fun _ ↦ M_L) μ :=
    (integrableOn_const (hs := hK_fin.ne)).integrable_indicator hK_meas
  have hFL_bd : ∀ n : ℕ, ∀ᵐ x ∂μ, ‖F_L n x‖ ≤ (K_supp.indicator fun _ ↦ M_L) x := fun n ↦ by
    refine Eventually.of_forall fun x ↦ ?_
    by_cases hxK : x ∈ K_supp
    · simp only [indicator_of_mem hxK]
      have hxB := hK_sub_B hxK
      have hw_le : |lineDeriv ℝ (φ : E → ℝ) x w| ≤ |C_φw| :=
        (Real.norm_eq_abs _ ▸ hC_φw x hxK).trans (le_abs_self _)
      have hu_le : |lineDeriv ℝ (φ : E → ℝ) x u| ≤ |C_φu| :=
        (Real.norm_eq_abs _ ▸ hC_φu x hxK).trans (le_abs_self _)
      have ht1 : |lineDeriv ℝ (φ : E → ℝ) x w * ⟪fderiv ℝ (H_seq n) x u, M_z x⟫| ≤
          |C_φw| * (K_Df * ‖v‖ * ‖u‖ * (M₀ ^ 3 * (C_Df * ‖z‖))) := by
        rw [abs_mul]
        exact mul_le_mul hw_le ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul (hH_dir_bd n hxB u) (hMz_bd x hxB) (norm_nonneg _) (by positivity)))
          (abs_nonneg _) (abs_nonneg _)
      have ht2 : |lineDeriv ℝ (φ : E → ℝ) x u * ⟪fderiv ℝ (H_seq n) x w, M_z x⟫| ≤
          |C_φu| * (K_Df * ‖v‖ * ‖w‖ * (M₀ ^ 3 * (C_Df * ‖z‖))) := by
        rw [abs_mul]
        exact mul_le_mul hu_le ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul (hH_dir_bd n hxB w) (hMz_bd x hxB) (norm_nonneg _) (by positivity)))
          (abs_nonneg _) (abs_nonneg _)
      dsimp only [F_L, M_L]
      rw [Real.norm_eq_abs]
      calc |lineDeriv ℝ (φ : E → ℝ) x w * ⟪fderiv ℝ (H_seq n) x u, M_z x⟫ -
              lineDeriv ℝ (φ : E → ℝ) x u * ⟪fderiv ℝ (H_seq n) x w, M_z x⟫|
          ≤ |lineDeriv ℝ (φ : E → ℝ) x w * ⟪fderiv ℝ (H_seq n) x u, M_z x⟫| +
              |lineDeriv ℝ (φ : E → ℝ) x u * ⟪fderiv ℝ (H_seq n) x w, M_z x⟫| := abs_sub _ _
        _ ≤ |C_φw| * (K_Df * ‖v‖ * ‖u‖ * (M₀ ^ 3 * (C_Df * ‖z‖))) +
              |C_φu| * (K_Df * ‖v‖ * ‖w‖ * (M₀ ^ 3 * (C_Df * ‖z‖))) := add_le_add ht1 ht2
        _ = (|C_φw| * (K_Df * ‖v‖ * ‖u‖) + |C_φu| * (K_Df * ‖v‖ * ‖w‖)) *
              (M₀ ^ 3 * (C_Df * ‖z‖)) := by ring
    · simp [F_L, indicator_of_notMem hxK, lineDeriv_of_notMem_tsupport hxK]
  have hFL_lim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ F_L n x) atTop (𝓝 (f_L x)) := by
    filter_upwards [hU_ae_lim, hae_ρ, hae_Df, hae_symm] with x hxU hxρ hxDf hxs
    by_cases hxK : x ∈ K_supp
    · have hxB := hK_sub_B hxK
      have hx2 := hB_sub_B₂ hxB
      have hp_u := (pointwise_pairing_identities isOpen_ball hρ_conf hx2
        (hm₀.trans_le (hρ_bd x hx2).1) (hxρ hx2) (hxDf hx2) (hxs hx2) u v w z).2.1
      have hp_w := (pointwise_pairing_identities isOpen_ball hρ_conf hx2
        (hm₀.trans_le (hρ_bd x hx2).1) (hxρ hx2) (hxDf hx2) (hxs hx2) w v u z).2.1
      have ht := (((hH_dir_lim hxB hxU u).inner (tendsto_const_nhds (x := M_z x))).const_mul
        (lineDeriv ℝ (φ : E → ℝ) x w)).sub
        (((hH_dir_lim hxB hxU w).inner (tendsto_const_nhds (x := M_z x))).const_mul
          (lineDeriv ℝ (φ : E → ℝ) x u))
      dsimp only [F_L, f_L]
      rw [← hp_u, ← hp_w]
      exact ht
    · simp only [F_L, f_L, lineDeriv_of_notMem_tsupport hxK, zero_mul, sub_zero]
      exact tendsto_const_nhds
  have htend_L := tendsto_integral_of_dominated_convergence
    (K_supp.indicator fun _ ↦ M_L) hFL_meas hdom_L_int hFL_bd hFL_lim
  let F_R : ℕ → E → ℝ := fun n x ↦
    (φ : E → ℝ) x * (⟪fderiv ℝ (H_seq n) x u, fderiv ℝ M_z x w⟫ -
      ⟪fderiv ℝ (H_seq n) x w, fderiv ℝ M_z x u⟫)
  let f_R : E → ℝ := fun x ↦
    (φ : E → ℝ) x * ((ρ x)⁻¹ * ‖∇ ρ x‖ ^ 2 * (⟪u, v⟫ * ⟪w, z⟫ - ⟪w, v⟫ * ⟪u, z⟫))
  set M_R : ℝ := |C_φ| * (2 * (K_Df * ‖v‖) * K_Mz * ‖u‖ * ‖w‖)
  have hFR_meas : ∀ n : ℕ, AEStronglyMeasurable (F_R n) μ := fun n ↦ by
    have hm1 := measurable_inner_of (measurable_fderiv_apply_const ℝ (H_seq n) u)
      (measurable_fderiv_apply_const ℝ M_z w)
    have hm2 := measurable_inner_of (measurable_fderiv_apply_const ℝ (H_seq n) w)
      (measurable_fderiv_apply_const ℝ M_z u)
    exact (φ.contDiff.continuous.measurable.mul (hm1.sub hm2)).aestronglyMeasurable
  have hdom_R_int : Integrable (K_supp.indicator fun _ ↦ M_R) μ :=
    (integrableOn_const (hs := hK_fin.ne)).integrable_indicator hK_meas
  have hFR_bd : ∀ n : ℕ, ∀ᵐ x ∂μ, ‖F_R n x‖ ≤ (K_supp.indicator fun _ ↦ M_R) x := fun n ↦ by
    refine Eventually.of_forall fun x ↦ ?_
    by_cases hxK : x ∈ K_supp
    · simp only [indicator_of_mem hxK]
      have hxB := hK_sub_B hxK
      have hφ_le : |(φ : E → ℝ) x| ≤ |C_φ| :=
        (Real.norm_eq_abs _ ▸ hC_φ x hxK).trans (le_abs_self _)
      have hMzw : ‖fderiv ℝ M_z x w‖ ≤ K_Mz * ‖w‖ :=
        (ContinuousLinearMap.le_opNorm _ w).trans
          (mul_le_mul_of_nonneg_right (hMz_fderiv_bd x hxB) (norm_nonneg w))
      have hMzu : ‖fderiv ℝ M_z x u‖ ≤ K_Mz * ‖u‖ :=
        (ContinuousLinearMap.le_opNorm _ u).trans
          (mul_le_mul_of_nonneg_right (hMz_fderiv_bd x hxB) (norm_nonneg u))
      have hdiff_le : |⟪fderiv ℝ (H_seq n) x u, fderiv ℝ M_z x w⟫ -
          ⟪fderiv ℝ (H_seq n) x w, fderiv ℝ M_z x u⟫| ≤
          2 * (K_Df * ‖v‖) * K_Mz * ‖u‖ * ‖w‖ := by
        calc |⟪fderiv ℝ (H_seq n) x u, fderiv ℝ M_z x w⟫ -
                ⟪fderiv ℝ (H_seq n) x w, fderiv ℝ M_z x u⟫|
            ≤ |⟪fderiv ℝ (H_seq n) x u, fderiv ℝ M_z x w⟫| +
                |⟪fderiv ℝ (H_seq n) x w, fderiv ℝ M_z x u⟫| := abs_sub _ _
          _ ≤ ‖fderiv ℝ (H_seq n) x u‖ * ‖fderiv ℝ M_z x w‖ +
                ‖fderiv ℝ (H_seq n) x w‖ * ‖fderiv ℝ M_z x u‖ :=
              add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
          _ ≤ (K_Df * ‖v‖ * ‖u‖) * (K_Mz * ‖w‖) +
                (K_Df * ‖v‖ * ‖w‖) * (K_Mz * ‖u‖) :=
              add_le_add (mul_le_mul (hH_dir_bd n hxB u) hMzw (norm_nonneg _) (by positivity))
                (mul_le_mul (hH_dir_bd n hxB w) hMzu (norm_nonneg _) (by positivity))
          _ = 2 * (K_Df * ‖v‖) * K_Mz * ‖u‖ * ‖w‖ := by ring
      dsimp only [F_R, M_R]
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul hφ_le hdiff_le (abs_nonneg _) (abs_nonneg _)
    · simp [F_R, indicator_of_notMem hxK, image_eq_zero_of_notMem_tsupport hxK]
  have hFR_lim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ F_R n x) atTop (𝓝 (f_R x)) := by
    filter_upwards [hU_ae_lim, hae_ρ, hae_Df, hae_symm] with x hxU hxρ hxDf hxs
    by_cases hxK : x ∈ K_supp
    · have hxB := hK_sub_B hxK
      have hx2 := hB_sub_B₂ hxB
      have hp_rhs := (pointwise_pairing_identities isOpen_ball hρ_conf hx2
        (hm₀.trans_le (hρ_bd x hx2).1) (hxρ hx2) (hxDf hx2) (hxs hx2) u v w z).2.2
      have ht := ((((hH_dir_lim hxB hxU u).inner
        (tendsto_const_nhds (x := fderiv ℝ M_z x w))).sub
        ((hH_dir_lim hxB hxU w).inner
          (tendsto_const_nhds (x := fderiv ℝ M_z x u)))).const_mul ((φ : E → ℝ) x))
      dsimp only [F_R, f_R]
      rw [← hp_rhs]
      exact ht
    · simp only [F_R, f_R, image_eq_zero_of_notMem_tsupport hxK, zero_mul]
      exact tendsto_const_nhds
  have htend_R := (tendsto_integral_of_dominated_convergence
    (K_supp.indicator fun _ ↦ M_R) hFR_meas hdom_R_int hFR_bd hFR_lim).neg
  have htend_R' : Tendsto (fun n ↦ ∫ x, F_L n x ∂μ) atTop (𝓝 (-∫ x, f_R x ∂μ)) := by
    simpa only [F_L, F_R, h_ibp_n] using htend_R
  exact tendsto_nhds_unique htend_L htend_R'

private lemma weak_hessian_rho_eq_sigma_id
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    (hdim3 : 3 ≤ Module.finrank ℝ E)
    {x₀ : E} {R : ℝ} (hR : 0 < R) {f : E → E} {ρ : E → ℝ} (hρ_meas : Measurable ρ)
    (hf_c1 : ContDiffOn ℝ 1 f (ball x₀ (2 * R)))
    {K_Df K_ρ : ℝ≥0}
    (hDf_lip : LipschitzOnWith K_Df (fderiv ℝ f) (ball x₀ (2 * R)))
    (hρ_lip : LipschitzOnWith K_ρ ρ (ball x₀ (2 * R)))
    {m₀ M₀ C_Df : ℝ} (hm₀ : 0 < m₀) (hM₀ : 0 < M₀) (hCDf : 0 ≤ C_Df)
    (hρ_bd : ∀ x ∈ ball x₀ (2 * R), m₀ ≤ ρ x ∧ ρ x ≤ M₀)
    (hDf_bd : ∀ x ∈ ball x₀ (2 * R), ‖fderiv ℝ f x‖ ≤ C_Df)
    (hρ_conf : ∀ x ∈ ball x₀ (2 * R), ∀ a b : E,
      ρ x ^ 2 * ⟪fderiv ℝ f x a, fderiv ℝ f x b⟫ = ⟪a, b⟫) :
    let B_o : Opens E := ⟨ball x₀ R, isOpen_ball⟩
    let σ : E → ℝ := fun x ↦ ‖∇ ρ x‖ ^ 2 / (2 * ρ x)
    HasWeakFDerivOn μ B_o (∇ ρ) (fun x ↦ σ x • ContinuousLinearMap.id ℝ E) := by
  intro B_o σ
  let B : Set E := ball x₀ R
  have : IsFiniteMeasure (μ.restrict B) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hB_sub_B₂ : B ⊆ ball x₀ (2 * R) := ball_subset_ball (by linarith)
  have hgrad_bd : ∀ x ∈ B, ‖∇ ρ x‖ ≤ K_ρ := fun x hx ↦ by
    rw [TauCeti.norm_gradient_eq_norm_fderiv]
    exact norm_fderiv_le_of_lipschitzOn ℝ (isOpen_ball.mem_nhds (hB_sub_B₂ hx)) hρ_lip
  have hgrad_loc : LocallyIntegrableOn (∇ ρ) B_o μ := by
    have hlp : MemLp (∇ ρ) 1 (μ.restrict B) := by
      refine MemLp.of_bound (TauCeti.measurable_gradient ρ).aestronglyMeasurable K_ρ ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      exact hgrad_bd x hx
    exact IntegrableOn.locallyIntegrableOn (memLp_one_iff_integrable.mp hlp)
  have hσ_bd : ∀ x ∈ B, |σ x| ≤ (K_ρ : ℝ) ^ 2 / (2 * m₀) := fun x hx ↦ by
    have hρ_lo := (hρ_bd x (hB_sub_B₂ hx)).1
    have hρ_pos : 0 < ρ x := hm₀.trans_le hρ_lo
    dsimp only [σ]
    rw [abs_of_nonneg (by positivity)]
    exact div_le_div₀ (by positivity)
      (pow_le_pow_left₀ (norm_nonneg _) (hgrad_bd x hx) 2) (by positivity) (by linarith)
  have hσ_loc : LocallyIntegrableOn σ B_o μ := by
    have hσ_meas : Measurable σ :=
      ((TauCeti.measurable_gradient ρ).norm.pow_const 2).div (measurable_const.mul hρ_meas)
    have hlp : MemLp σ 1 (μ.restrict B) := by
      refine MemLp.of_bound hσ_meas.aestronglyMeasurable ((K_ρ : ℝ) ^ 2 / (2 * m₀)) ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      rw [Real.norm_eq_abs]
      exact hσ_bd x hx
    exact IntegrableOn.locallyIntegrableOn (memLp_one_iff_integrable.mp hlp)
  let b := stdOrthonormalBasis ℝ E
  let g_coord : Fin (Module.finrank ℝ E) → E → ℝ := fun k x ↦ ⟪∇ ρ x, b k⟫
  have hg_loc : ∀ k, LocallyIntegrableOn (g_coord k) B_o μ := fun k ↦ by
    have heq : g_coord k = fun x ↦ innerSL ℝ (b k) (∇ ρ x) :=
      funext fun x ↦ by simp only [g_coord, innerSL_apply_apply, real_inner_comm]
    exact heq ▸ (innerSL ℝ (b k)).locallyIntegrableOn_comp hgrad_loc
  have h_id_uvwz := fun u v w z φ ↦ mollified_christoffel_integral_identity (μ := μ)
    hR hρ_meas hf_c1 hDf_lip hρ_lip hm₀ hM₀ hCDf hρ_bd hDf_bd hρ_conf u v w z φ
  -- Off-diagonal weak directional derivatives (`j ≠ k`).
  have hoff : ∀ j k : Fin (Module.finrank ℝ E), j ≠ k →
      HasWeakLineDerivOn μ B_o (g_coord k) 0 (b j) := fun j k hjk ↦ by
    have hex_m : ∃ m : Fin (Module.finrank ℝ E), m ≠ j ∧ m ≠ k := by
      have hlt : ({j, k} : Finset (Fin (Module.finrank ℝ E))).card <
          (Finset.univ : Finset (Fin (Module.finrank ℝ E))).card :=
        lt_of_le_of_lt (Finset.card_insert_le j {k}) (by simp; omega)
      obtain ⟨m, -, hm⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
      exact ⟨m, hm.1, hm.2⟩
    obtain ⟨m, hmj, hmk⟩ := hex_m
    refine hasWeakLineDerivOn_iff_testFunction.mpr
      ⟨inferInstance, hg_loc k, locallyIntegrableOn_zero, fun φ ↦ ?_⟩
    have hid := h_id_uvwz (b m) (b m) (b j) (b k) φ
    have h1 : ∀ x : E, ⟪christoffelVec (∇ ρ x) (b m) (b m), b k⟫ = g_coord k x := fun x ↦ by
      simp [christoffelVec, g_coord, inner_sub_left, real_inner_smul_left, b.inner_eq_ite, hmk]
    have h2 : ∀ x : E, ⟪christoffelVec (∇ ρ x) (b j) (b m), b k⟫ = 0 := fun x ↦ by
      simp [christoffelVec, inner_sub_left, real_inner_smul_left, b.inner_eq_ite,
        hmj.symm, hmk, hjk]
    have h3 : ⟪b m, b m⟫ * ⟪b j, b k⟫ - ⟪b j, b m⟫ * ⟪b m, b k⟫ = 0 := by
      simp [b.inner_eq_ite, hjk, hmj.symm]
    simp only [h1, h2, h3, mul_zero, sub_zero, integral_zero, neg_zero] at hid
    simpa [smul_eq_mul] using hid
  -- Pairwise sum identity for distinct indices `a ≠ c`.
  have hsum_pair : ∀ a c : Fin (Module.finrank ℝ E), a ≠ c → ∀ φ : 𝓓(B_o, ℝ),
      (∫ x, lineDeriv ℝ (φ : E → ℝ) x (b a) * g_coord a x ∂μ) +
        (∫ x, lineDeriv ℝ (φ : E → ℝ) x (b c) * g_coord c x ∂μ) =
        -2 * ∫ x, (φ : E → ℝ) x * σ x ∂μ := fun a c hac φ ↦ by
    have hid := h_id_uvwz (b c) (b c) (b a) (b a) φ
    have h1 : ∀ x : E, ⟪christoffelVec (∇ ρ x) (b c) (b c), b a⟫ = g_coord a x := fun x ↦ by
      simp [christoffelVec, g_coord, inner_sub_left, real_inner_smul_left, b.inner_eq_ite, hac.symm]
    have h2 : ∀ x : E, ⟪christoffelVec (∇ ρ x) (b a) (b c), b a⟫ = -g_coord c x := fun x ↦ by
      simp [christoffelVec, g_coord, inner_sub_left, real_inner_smul_left, b.inner_eq_ite,
        hac, hac.symm]
    have h3 : ⟪b c, b c⟫ * ⟪b a, b a⟫ - ⟪b a, b c⟫ * ⟪b c, b a⟫ = 1 := by
      simp [b.inner_eq_ite, hac]
    simp only [h1, h2, h3, mul_neg, sub_neg_eq_add, mul_one] at hid
    have hi_a : Integrable (fun x ↦ lineDeriv ℝ (φ : E → ℝ) x (b a) * g_coord a x) μ := by
      simpa only [smul_eq_mul] using integrable_lineDeriv_smul_of_locallyIntegrableOn
        (hg_loc a) φ (b a)
    have hi_c : Integrable (fun x ↦ lineDeriv ℝ (φ : E → ℝ) x (b c) * g_coord c x) μ := by
      simpa only [smul_eq_mul] using integrable_lineDeriv_smul_of_locallyIntegrableOn
        (hg_loc c) φ (b c)
    rw [← integral_add hi_a hi_c, hid]
    have hrhs : (∫ x, (φ : E → ℝ) x * ((ρ x)⁻¹ * ‖∇ ρ x‖ ^ 2) ∂μ) =
        2 * ∫ x, (φ : E → ℝ) x * σ x ∂μ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only [σ]
      ring
    linarith
  -- Diagonal weak directional derivatives (`j = k`).
  have hdiag : ∀ k : Fin (Module.finrank ℝ E),
      HasWeakLineDerivOn μ B_o (g_coord k) σ (b k) := fun k ↦ by
    have hex_m : ∃ m : Fin (Module.finrank ℝ E), m ≠ k := by
      have hlt : ({k} : Finset (Fin (Module.finrank ℝ E))).card <
          (Finset.univ : Finset (Fin (Module.finrank ℝ E))).card := by simp; omega
      obtain ⟨m, -, hmk⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      exact ⟨m, by simpa using hmk⟩
    obtain ⟨m, hmk⟩ := hex_m
    have hex_l : ∃ l : Fin (Module.finrank ℝ E), l ≠ k ∧ l ≠ m := by
      have hlt : ({k, m} : Finset (Fin (Module.finrank ℝ E))).card <
          (Finset.univ : Finset (Fin (Module.finrank ℝ E))).card :=
        lt_of_le_of_lt (Finset.card_insert_le k {m}) (by simp; omega)
      obtain ⟨l, -, hl⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
      exact ⟨l, hl.1, hl.2⟩
    obtain ⟨l, hlk, hlm⟩ := hex_l
    refine hasWeakLineDerivOn_iff_testFunction.mpr
      ⟨inferInstance, hg_loc k, hσ_loc, fun φ ↦ ?_⟩
    have e1 := hsum_pair k m hmk.symm φ
    have e2 := hsum_pair k l hlk.symm φ
    have e3 := hsum_pair m l hlm.symm φ
    simp only [smul_eq_mul]
    linarith
  -- Assemble all basis coordinates into `HasWeakFDerivOn μ B_o (∇ ρ) (σ • id)`.
  refine b.toBasis.hasWeakFDerivOn_of_forall hgrad_loc fun j ↦ ?_
  rw [OrthonormalBasis.coe_toBasis, hasWeakLineDerivOn_iff_coordinates b.toBasis]
  intro k
  have hcoord_eq : ∀ y : E, b.toBasis.coord k y = ⟪y, b k⟫ := fun y ↦ by
    rw [b.toBasis.coord_apply, OrthonormalBasis.coe_toBasis_repr_apply, b.repr_apply_apply,
      real_inner_comm]
  simp_rw [hcoord_eq]
  by_cases hjk : j = k
  · subst hjk
    have hval : (fun x ↦ ⟪(σ x • ContinuousLinearMap.id ℝ E) (b j), b j⟫) = σ :=
      funext fun x ↦ by simp [real_inner_smul_left]
    rw [hval]
    exact hdiag j
  · have hval : (fun x ↦ ⟪(σ x • ContinuousLinearMap.id ℝ E) (b j), b k⟫) = 0 :=
      funext fun x ↦ by simp [real_inner_smul_left, b.inner_eq_ite, hjk]
    rw [hval]
    exact hoff j k hjk

private lemma contDiffAt_three_of_three_le_finrank
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim3 : 3 ≤ Module.finrank ℝ E) {U : Set E} (hUo : IsOpen U)
    {f : E → E} (hf_c1 : ContDiffOn ℝ 1 f U)
    (hDf_loclip : LocallyLipschitzOn U (fderiv ℝ f))
    (hconf : ∀ x ∈ U, ConformalAt f x) {x₀ : E} (hx₀ : x₀ ∈ U) :
    ContDiffAt ℝ 3 f x₀ := by
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let b := stdOrthonormalBasis ℝ E
  let μ : Measure E := b.toBasis.addHaar
  have : μ.IsAddHaarMeasure := inferInstance
  let i₀ : Fin (Module.finrank ℝ E) := ⟨0, by omega⟩
  let e₀ : E := b i₀
  have he₀_norm : ‖e₀‖ = 1 := b.norm_eq_one i₀
  let ρ : E → ℝ := fun x ↦ (‖fderiv ℝ f x e₀‖)⁻¹
  have hρ_meas : Measurable ρ := (measurable_fderiv_apply_const ℝ f e₀).norm.inv
  have hρ_pos_U : ∀ x ∈ U, 0 < ρ x := fun x hx ↦ by
    have hinj := (conformalAt_iff_isConformalMap_fderiv.mp (hconf x hx)).injective
    have hne : fderiv ℝ f x e₀ ≠ 0 := fun h0 ↦ by
      have hz0 : e₀ = 0 := hinj (by simpa using h0)
      rw [hz0, norm_zero] at he₀_norm
      norm_num at he₀_norm
    exact inv_pos.mpr (norm_pos_iff.mpr hne)
  have hρ_conf_U : ∀ x ∈ U, ∀ u v : E,
      ρ x ^ 2 * ⟪fderiv ℝ f x u, fderiv ℝ f x v⟫ = ⟪u, v⟫ := fun x hx u v ↦ by
    rcases conformalAt_iff_isConformalMap_fderiv.mp (hconf x hx) with ⟨c, hc, li, hEq⟩
    have he₀_norm_map : ‖fderiv ℝ f x e₀‖ = |c| := by
      have := congrArg (fun T : E →L[ℝ] E ↦ ‖T e₀‖) hEq
      simpa [norm_smul, Real.norm_eq_abs, li.norm_map, he₀_norm] using this
    have hinner_uv : ⟪fderiv ℝ f x u, fderiv ℝ f x v⟫ = c ^ 2 * ⟪u, v⟫ := by
      have hu : fderiv ℝ f x u = c • li u := by
        simpa [smul_apply] using congrArg (fun T : E →L[ℝ] E ↦ T u) hEq
      have hv : fderiv ℝ f x v = c • li v := by
        simpa [smul_apply] using congrArg (fun T : E →L[ℝ] E ↦ T v) hEq
      rw [hu, hv, real_inner_smul_left, real_inner_smul_right, li.inner_map_map]
      ring
    dsimp only [ρ]
    rw [he₀_norm_map, hinner_uv, inv_pow, sq_abs]
    have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
    field_simp
  -- Choose `R > 0` with `closedBall x₀ (2 * R) ⊆ U`.
  obtain ⟨R₀, hR₀, hsub_R₀⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hUo.mem_nhds hx₀)
  set R := R₀ / 2
  have hR : 0 < R := half_pos hR₀
  have hcb_sub_U : closedBall x₀ (2 * R) ⊆ U := by
    rwa [show 2 * R = R₀ by dsimp only [R]; ring]
  have hB₂_sub_cb : ball x₀ (2 * R) ⊆ closedBall x₀ (2 * R) := ball_subset_closedBall
  have hB₂_sub_U : ball x₀ (2 * R) ⊆ U := hB₂_sub_cb.trans hcb_sub_U
  have hcb_cpt : IsCompact (closedBall x₀ (2 * R)) := isCompact_closedBall x₀ (2 * R)
  have hcb_ne : (closedBall x₀ (2 * R)).Nonempty := nonempty_closedBall.mpr (by positivity)
  obtain ⟨K_Df, hDf_lip_cb⟩ :=
    (hDf_loclip.mono hcb_sub_U).exists_lipschitzOnWith_of_compact hcb_cpt
  have hDf_lip : LipschitzOnWith K_Df (fderiv ℝ f) (ball x₀ (2 * R)) :=
    hDf_lip_cb.mono hB₂_sub_cb
  have hρ_cont_cb : ContinuousOn ρ (closedBall x₀ (2 * R)) :=
    (((hf_c1.continuousOn_fderiv_of_isOpen hUo le_rfl).mono hcb_sub_U).clm_apply
      continuousOn_const).norm.inv₀ fun x hx ↦ norm_ne_zero_iff.mpr fun h0 ↦ by
        have hp := hρ_pos_U x (hcb_sub_U hx); simp [ρ, h0] at hp
  obtain ⟨x_min, hx_min, hmin_ρ⟩ := hcb_cpt.exists_isMinOn hcb_ne hρ_cont_cb
  obtain ⟨x_max, hx_max, hmax_ρ⟩ := hcb_cpt.exists_isMaxOn hcb_ne hρ_cont_cb
  set m₀ := ρ x_min
  set M₀ := ρ x_max
  have hm₀ : 0 < m₀ := hρ_pos_U x_min (hcb_sub_U hx_min)
  have hM₀ : 0 < M₀ := hρ_pos_U x_max (hcb_sub_U hx_max)
  have hρ_bd : ∀ x ∈ ball x₀ (2 * R), m₀ ≤ ρ x ∧ ρ x ≤ M₀ := fun x hx ↦
    ⟨hmin_ρ (hB₂_sub_cb hx), hmax_ρ (hB₂_sub_cb hx)⟩
  set K_ρ : ℝ≥0 := ⟨M₀ ^ 2 * K_Df, by positivity⟩
  have hρ_lip : LipschitzOnWith K_ρ ρ (ball x₀ (2 * R)) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    have hx_ne : ‖fderiv ℝ f x e₀‖ ≠ 0 := (inv_pos.mp (hm₀.trans_le (hρ_bd x hx).1)).ne'
    have hy_ne : ‖fderiv ℝ f y e₀‖ ≠ 0 := (inv_pos.mp (hm₀.trans_le (hρ_bd y hy).1)).ne'
    have hdiff_eq : ρ x - ρ y =
        (‖fderiv ℝ f y e₀‖ - ‖fderiv ℝ f x e₀‖) * (ρ x * ρ y) := by
      dsimp only [ρ]; field_simp
    rw [Real.dist_eq, hdiff_eq, abs_mul]
    have hn_diff : |‖fderiv ℝ f y e₀‖ - ‖fderiv ℝ f x e₀‖| ≤ K_Df * dist x y := by
      calc |‖fderiv ℝ f y e₀‖ - ‖fderiv ℝ f x e₀‖|
          ≤ ‖fderiv ℝ f x e₀ - fderiv ℝ f y e₀‖ := by
            rw [abs_sub_comm]; exact abs_norm_sub_norm_le _ _
        _ = ‖(fderiv ℝ f x - fderiv ℝ f y) e₀‖ := rfl
        _ ≤ ‖fderiv ℝ f x - fderiv ℝ f y‖ * ‖e₀‖ := ContinuousLinearMap.le_opNorm _ _
        _ = dist (fderiv ℝ f x) (fderiv ℝ f y) := by rw [he₀_norm, mul_one, dist_eq_norm]
        _ ≤ K_Df * dist x y := hDf_lip.dist_le_mul x hx y hy
    have hprod_le : |ρ x * ρ y| ≤ M₀ ^ 2 := by
      have hx_b := hρ_bd x hx
      have hy_b := hρ_bd y hy
      rw [abs_of_nonneg (mul_nonneg (hm₀.le.trans hx_b.1) (hm₀.le.trans hy_b.1)), sq]
      exact mul_le_mul hx_b.2 hy_b.2 (hm₀.le.trans hy_b.1) hM₀.le
    calc |‖fderiv ℝ f y e₀‖ - ‖fderiv ℝ f x e₀‖| * |ρ x * ρ y|
        ≤ (K_Df * dist x y) * M₀ ^ 2 := mul_le_mul hn_diff hprod_le (abs_nonneg _) (by positivity)
      _ = K_ρ * dist x y := by change _ = (M₀ ^ 2 * K_Df) * dist x y; ring
  obtain ⟨C_Df0, hC_Df0⟩ := hcb_cpt.exists_bound_of_continuousOn
    ((hf_c1.continuousOn_fderiv_of_isOpen hUo le_rfl).mono hcb_sub_U).norm
  set C_Df := max C_Df0 0
  have hCDf : 0 ≤ C_Df := le_max_right _ _
  have hDf_bd : ∀ x ∈ ball x₀ (2 * R), ‖fderiv ℝ f x‖ ≤ C_Df := fun x hx ↦ by
    have h := hC_Df0 x (hB₂_sub_cb hx)
    rw [Real.norm_of_nonneg (norm_nonneg _)] at h
    exact h.trans (le_max_left _ _)
  -- Weak Hessian of `ρ` on `B = ball x₀ R` is `σ • id`.
  let B : Set E := ball x₀ R
  let B_o : Opens E := ⟨B, isOpen_ball⟩
  have hB_sub_B₂ : B ⊆ ball x₀ (2 * R) := ball_subset_ball (by linarith)
  have : IsFiniteMeasure (μ.restrict B) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  let σ : E → ℝ := fun x ↦ ‖∇ ρ x‖ ^ 2 / (2 * ρ x)
  have hw_grad : HasWeakFDerivOn μ B_o (∇ ρ) (fun x ↦ σ x • ContinuousLinearMap.id ℝ E) :=
    weak_hessian_rho_eq_sigma_id hdim3 hR hρ_meas (hf_c1.mono hB₂_sub_U)
      hDf_lip hρ_lip hm₀ hM₀ hCDf hρ_bd hDf_bd
      (fun x hx a b ↦ hρ_conf_U x (hB₂_sub_U hx) a b)
  -- Show `HasWeakFDerivOn μ B_o σ 0` via `HasWeakLineDerivOn.bilin_self` and `.bilin`.
  have hgrad_bd : ∀ x ∈ B, ‖∇ ρ x‖ ≤ K_ρ := fun x hx ↦ by
    rw [TauCeti.norm_gradient_eq_norm_fderiv]
    exact norm_fderiv_le_of_lipschitzOn ℝ (isOpen_ball.mem_nhds (hB_sub_B₂ hx)) hρ_lip
  have hσ_bd : ∀ x ∈ B, |σ x| ≤ (K_ρ : ℝ) ^ 2 / (2 * m₀) := fun x hx ↦ by
    have hρ_pos : 0 < ρ x := hm₀.trans_le (hρ_bd x (hB_sub_B₂ hx)).1
    dsimp only [σ]
    rw [abs_of_nonneg (by positivity)]
    exact div_le_div₀ (by positivity)
      (pow_le_pow_left₀ (norm_nonneg _) (hgrad_bd x hx) 2) (by positivity)
      (by linarith [(hρ_bd x (hB_sub_B₂ hx)).1])
  have hσ_meas : Measurable σ :=
    ((TauCeti.measurable_gradient ρ).norm.pow_const 2).div (measurable_const.mul hρ_meas)
  have hw_σ_zero : HasWeakFDerivOn μ B_o σ 0 := by
    rw [hasWeakFDerivOn_iff]
    intro v
    -- 1. Weak derivative of `w₂(x) = ‖∇ ρ x‖ ^ 2` via `HasWeakLineDerivOn.bilin_self`.
    let B_in : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
    have hBin_symm : B_in.flip = B_in := by
      ext a c
      simp [B_in]
    have hw_in : HasWeakLineDerivOn μ B_o (fun x ↦ B_in (∇ ρ x))
        (fun x ↦ B_in (σ x • v)) v := by
      simpa using (hw_grad.hasWeakLineDerivOn v).clm_comp B_in
    have hgrad_lp2 : MemLp (∇ ρ) 2 (μ.restrict B) := by
      refine MemLp.of_bound (TauCeti.measurable_gradient ρ).aestronglyMeasurable K_ρ ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      exact hgrad_bd x hx
    have hBin_deriv_lp2 : MemLp (fun x ↦ B_in (σ x • v)) 2 (μ.restrict B) := by
      have hm : Measurable (fun x ↦ B_in (σ x • v)) :=
        B_in.measurable.comp (hσ_meas.smul_const v)
      refine MemLp.of_bound hm.aestronglyMeasurable
        (‖B_in‖ * (((K_ρ : ℝ) ^ 2 / (2 * m₀)) * ‖v‖)) ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      calc ‖B_in (σ x • v)‖ ≤ ‖B_in‖ * ‖σ x • v‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖B_in‖ * (|σ x| * ‖v‖) := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ‖B_in‖ * (((K_ρ : ℝ) ^ 2 / (2 * m₀)) * ‖v‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (hσ_bd x hx) (norm_nonneg v)) (norm_nonneg _)
    have hw_norm_sq : HasWeakLineDerivOn μ B_o (fun x ↦ ‖∇ ρ x‖ ^ 2)
        (fun x ↦ 2 * (B_in (σ x • v) (∇ ρ x))) v := by
      have hb := HasWeakLineDerivOn.bilin_self hBin_symm hw_in hgrad_lp2 hBin_deriv_lp2
      refine hb.congr_ae (Eventually.of_forall fun x ↦ ?_)
      change ⟪∇ ρ x, ∇ ρ x⟫ = ‖∇ ρ x‖ ^ 2
      exact real_inner_self_eq_norm_sq (∇ ρ x)
    -- 2. Weak derivative of `u₁(x) = (2 * ρ x)⁻¹` on `B_o`.
    let u₁ : E → ℝ := fun x ↦ (2 * ρ x)⁻¹
    let u₁' : E → ℝ := fun x ↦ -⟪∇ ρ x, v⟫ / (2 * ρ x ^ 2)
    have hu₁_lip : LocallyLipschitzOn B_o u₁ := by
      set K_u₁ : ℝ≥0 := ⟨(2 * K_ρ : ℝ) / (2 * m₀) ^ 2, by positivity⟩
      refine lipschitzOnWith_locallyLipschitzOn
        (LipschitzOnWith.of_dist_le_mul (K := K_u₁) fun x hx y hy ↦ ?_)
      have hx_lo := (hρ_bd x (hB_sub_B₂ hx)).1
      have hy_lo := (hρ_bd y (hB_sub_B₂ hy)).1
      have hx_pos : 0 < 2 * ρ x := by linarith
      have hy_pos : 0 < 2 * ρ y := by linarith
      have heq : u₁ x - u₁ y = (2 * (ρ y - ρ x)) / ((2 * ρ x) * (2 * ρ y)) := by
        dsimp only [u₁]
        have hρx_ne : ρ x ≠ 0 := (hm₀.trans_le hx_lo).ne'
        have hρy_ne : ρ y ≠ 0 := (hm₀.trans_le hy_lo).ne'
        field_simp
      rw [Real.dist_eq, heq, abs_div, abs_mul, abs_of_pos two_pos,
        abs_of_pos (mul_pos hx_pos hy_pos), abs_sub_comm]
      have hnum : 2 * |ρ x - ρ y| ≤ 2 * K_ρ * dist x y := by
        have hl : |ρ x - ρ y| ≤ K_ρ * dist x y := by
          simpa [Real.dist_eq] using hρ_lip.dist_le_mul x (hB_sub_B₂ hx) y (hB_sub_B₂ hy)
        linarith
      have hden : (2 * m₀) ^ 2 ≤ (2 * ρ x) * (2 * ρ y) := by
        rw [sq]
        exact mul_le_mul (by linarith) (by linarith) (by positivity) hx_pos.le
      calc 2 * |ρ x - ρ y| / ((2 * ρ x) * (2 * ρ y))
          ≤ (2 * K_ρ * dist x y) / (2 * m₀) ^ 2 :=
            div_le_div₀ (by positivity) hnum (by positivity) hden
        _ = K_u₁ * dist x y := by change _ = ((2 * K_ρ : ℝ) / (2 * m₀) ^ 2) * dist x y; ring
    have hw_u₁ : HasWeakLineDerivOn μ B_o u₁ u₁' v := by
      refine hu₁_lip.hasWeakLineDerivOn ?_
      filter_upwards [(lipschitzOnWith_locallyLipschitzOn hρ_lip).ae_differentiableAt_of_mem
        isOpen_ball] with x hxρ hxB
      have hx2 := hB_sub_B₂ hxB
      have hρ_pos : 0 < ρ x := hm₀.trans_le (hρ_bd x hx2).1
      have hρg : HasFDerivAt ρ (toDual ℝ E (∇ ρ x)) x :=
        hasGradientAt_iff_hasFDerivAt.1 (hxρ hx2).hasGradientAt
      have h2ρ : HasFDerivAt (fun y ↦ 2 * ρ y) ((2 : ℝ) • toDual ℝ E (∇ ρ x)) x :=
        hρg.const_mul 2
      have heq_d : u₁' x = (-(((2 * ρ x) ^ 2)⁻¹) • ((2 : ℝ) • toDual ℝ E (∇ ρ x))) v := by
        simp only [u₁', smul_apply, toDual_apply_apply, smul_eq_mul]
        have hne : ρ x ≠ 0 := hρ_pos.ne'
        field_simp
      rw [heq_d]
      exact ((hasDerivAt_inv (by positivity : 2 * ρ x ≠ 0)).comp_hasFDerivAt x
        h2ρ).hasLineDerivAt v
    -- 3. Combine `u₁` and `w₂` via `HasWeakLineDerivOn.bilin` with scalar multiplication.
    let B_mul : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
    have hBmul_symm : B_mul.flip = B_mul :=
      ContinuousLinearMap.ext fun a ↦ ContinuousLinearMap.ext fun c ↦ mul_comm c a
    have hw_u₁_dual : HasWeakLineDerivOn μ B_o (fun x ↦ B_mul (u₁ x))
        (fun x ↦ B_mul (u₁' x)) v :=
      hw_u₁.clm_comp B_mul
    have hw_w₂_dual : HasWeakLineDerivOn μ B_o (fun x ↦ B_mul (‖∇ ρ x‖ ^ 2))
        (fun x ↦ B_mul (2 * (B_in (σ x • v) (∇ ρ x)))) v :=
      hw_norm_sq.clm_comp B_mul
    have hu₁_lp2 : MemLp u₁ 2 (μ.restrict B) := by
      refine MemLp.of_bound (measurable_const.mul hρ_meas).inv.aestronglyMeasurable
        ((2 * m₀)⁻¹) ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      have hlo := (hρ_bd x (hB_sub_B₂ hx)).1
      dsimp only [u₁]
      rw [Real.norm_of_nonneg (by positivity)]
      exact inv_anti₀ (by positivity) (by linarith)
    have hu₁'_lp2 : MemLp (fun x ↦ B_mul (u₁' x)) 2 (μ.restrict B) := by
      have hu₁'_meas : Measurable u₁' :=
        ((measurable_inner_of (TauCeti.measurable_gradient ρ) measurable_const).neg).div
          (measurable_const.mul (hρ_meas.pow_const 2))
      refine MemLp.of_bound (B_mul.measurable.comp hu₁'_meas).aestronglyMeasurable
        (‖B_mul‖ * ((K_ρ * ‖v‖) / (2 * m₀ ^ 2))) ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      have hlo := (hρ_bd x (hB_sub_B₂ hx)).1
      have hpos : 0 < ρ x := hm₀.trans_le hlo
      have hbd_u₁' : |u₁' x| ≤ (K_ρ * ‖v‖) / (2 * m₀ ^ 2) := by
        dsimp only [u₁']
        rw [abs_div, abs_neg, abs_of_pos (by positivity : 0 < 2 * ρ x ^ 2)]
        exact div_le_div₀ (by positivity)
          ((abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_right (hgrad_bd x hx) (norm_nonneg v)))
          (by positivity)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm₀.le hlo 2) zero_le_two)
      calc ‖B_mul (u₁' x)‖ ≤ ‖B_mul‖ * ‖u₁' x‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖B_mul‖ * |u₁' x| := by rw [Real.norm_eq_abs]
        _ ≤ ‖B_mul‖ * ((K_ρ * ‖v‖) / (2 * m₀ ^ 2)) :=
            mul_le_mul_of_nonneg_left hbd_u₁' (norm_nonneg _)
    have hw₂_lp2 : MemLp (fun x ↦ ‖∇ ρ x‖ ^ 2) 2 (μ.restrict B) := by
      refine MemLp.of_bound
        ((TauCeti.measurable_gradient ρ).norm.pow_const 2).aestronglyMeasurable
        ((K_ρ : ℝ) ^ 2) ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hgrad_bd x hx) 2
    have hw₂'_lp2 : MemLp (fun x ↦ B_mul (2 * (B_in (σ x • v) (∇ ρ x)))) 2 (μ.restrict B) := by
      have hm_inner : Measurable (fun x ↦ B_in (σ x • v) (∇ ρ x)) :=
        measurable_inner_of (hσ_meas.smul_const v) (TauCeti.measurable_gradient ρ)
      have hm : Measurable (fun x ↦ B_mul (2 * (B_in (σ x • v) (∇ ρ x)))) :=
        B_mul.measurable.comp (measurable_const.mul hm_inner)
      refine MemLp.of_bound hm.aestronglyMeasurable
        (‖B_mul‖ * (2 * (((K_ρ : ℝ) ^ 2 / (2 * m₀)) * ‖v‖ * K_ρ))) ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      have hbd_in : |B_in (σ x • v) (∇ ρ x)| ≤
          ((K_ρ : ℝ) ^ 2 / (2 * m₀)) * ‖v‖ * K_ρ := by
        change |⟪σ x • v, ∇ ρ x⟫| ≤ ((K_ρ : ℝ) ^ 2 / (2 * m₀)) * ‖v‖ * K_ρ
        calc |⟪σ x • v, ∇ ρ x⟫| ≤ ‖σ x • v‖ * ‖∇ ρ x‖ := abs_real_inner_le_norm _ _
          _ = (|σ x| * ‖v‖) * ‖∇ ρ x‖ := by rw [norm_smul, Real.norm_eq_abs]
          _ ≤ (((K_ρ : ℝ) ^ 2 / (2 * m₀)) * ‖v‖) * K_ρ :=
              mul_le_mul (mul_le_mul_of_nonneg_right (hσ_bd x hx) (norm_nonneg v))
                (hgrad_bd x hx) (norm_nonneg _) (by positivity)
          _ = ((K_ρ : ℝ) ^ 2 / (2 * m₀)) * ‖v‖ * K_ρ := by ring
      calc ‖B_mul (2 * (B_in (σ x • v) (∇ ρ x)))‖
          ≤ ‖B_mul‖ * ‖2 * (B_in (σ x • v) (∇ ρ x))‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖B_mul‖ * (2 * |B_in (σ x • v) (∇ ρ x)|) := by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]
        _ ≤ ‖B_mul‖ * (2 * (((K_ρ : ℝ) ^ 2 / (2 * m₀)) * ‖v‖ * K_ρ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbd_in zero_le_two)
              (norm_nonneg _)
    have hprod := HasWeakLineDerivOn.bilin hBmul_symm hw_u₁_dual hw_w₂_dual
      hu₁_lp2 hu₁'_lp2 hw₂_lp2 hw₂'_lp2
    refine (hprod.congr_ae ?_).congr_ae_deriv ?_
    · filter_upwards [ae_restrict_mem measurableSet_ball] with x _
      change (2 * ρ x)⁻¹ * ‖∇ ρ x‖ ^ 2 = ‖∇ ρ x‖ ^ 2 / (2 * ρ x)
      ring
    · filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      have hpos : 0 < ρ x := hm₀.trans_le (hρ_bd x (hB_sub_B₂ hx)).1
      have hne : ρ x ≠ 0 := hpos.ne'
      change u₁' x * ‖∇ ρ x‖ ^ 2 + 2 * ⟪σ x • v, ∇ ρ x⟫ * u₁ x = 0
      dsimp only [u₁, u₁', σ]
      rw [real_inner_smul_left, real_inner_comm v (∇ ρ x)]
      field_simp
      ring
  -- Smooth representative of `σ` has derivative `0`, so `σ` is a.e. constant on `B`.
  obtain ⟨σ_sm, hσ_sm_c1, hσ_ae, hσ_sm_fd⟩ :=
    hw_σ_zero.exists_contDiffOn_succ_ae_eq (n := 0) contDiffOn_const
  have hσ_sm_diff : DifferentiableOn ℝ σ_sm B :=
    fun x hx ↦ (hσ_sm_fd x hx).differentiableAt.differentiableWithinAt
  have hσ_sm_fderiv0 : B.EqOn (fderiv ℝ σ_sm) 0 :=
    fun x hx ↦ (hσ_sm_fd x hx).fderiv
  obtain ⟨σ₀, hσ₀⟩ := isOpen_ball.exists_is_const_of_fderiv_eq_zero
    (convex_ball x₀ R).isPreconnected hσ_sm_diff hσ_sm_fderiv0
  have hσ_const_ae :
      (fun x ↦ σ x • ContinuousLinearMap.id ℝ E) =ᵐ[μ.restrict B]
        fun _ ↦ σ₀ • ContinuousLinearMap.id ℝ E := by
    filter_upwards [hσ_ae, ae_restrict_mem measurableSet_ball] with x hx_eq hxB
    rw [hx_eq, hσ₀ x hxB]
  have hw_grad_const :
      HasWeakFDerivOn μ B_o (∇ ρ) (fun _ ↦ σ₀ • ContinuousLinearMap.id ℝ E) :=
    hw_grad.congr_ae_deriv hσ_const_ae
  -- Smooth representative of `∇ ρ` upgrades `ρ` to `C^4` on `B`.
  obtain ⟨g_sm, hg_sm_c3, hg_ae, -⟩ :=
    hw_grad_const.exists_contDiffOn_succ_ae_eq (n := 2) contDiffOn_const
  have hg_sm_reg : ContDiffOn ℝ 3 g_sm B := hg_sm_c3
  have hw_ρ_fderiv : HasWeakFDerivOn μ B_o ρ (fderiv ℝ ρ) :=
    (lipschitzOnWith_locallyLipschitzOn (hρ_lip.mono hB_sub_B₂)).hasWeakFDerivOn_fderiv
  have hfderiv_ρ_ae : fderiv ℝ ρ =ᵐ[μ.restrict B] fun x ↦ innerSL ℝ (g_sm x) := by
    have hae_diff : ∀ᵐ x ∂(μ.restrict B), DifferentiableAt ℝ ρ x := by
      filter_upwards [ae_restrict_of_ae
        ((lipschitzOnWith_locallyLipschitzOn hρ_lip).ae_differentiableAt_of_mem isOpen_ball),
        ae_restrict_mem measurableSet_ball] with x hx hxB
      exact hx (hB_sub_B₂ hxB)
    filter_upwards [hae_diff, hg_ae] with x _ hxg
    have h1 : fderiv ℝ ρ x = toDual ℝ E (∇ ρ x) := toDual_gradient.symm
    rw [h1, hxg]
    rfl
  have hw_ρ_sm : HasWeakFDerivOn μ B_o ρ (fun x ↦ innerSL ℝ (g_sm x)) :=
    hw_ρ_fderiv.congr_ae_deriv hfderiv_ρ_ae
  have hρ_c4 : ContDiffOn ℝ 4 ρ B :=
    hw_ρ_sm.contDiffOn_succ (hρ_cont_cb.mono (hB_sub_B₂.trans hB₂_sub_cb))
      ((innerSL ℝ).contDiff.comp_contDiffOn hg_sm_reg)
  have hρ_inv_c2 : ContDiffOn ℝ 2 (fun x ↦ (ρ x)⁻¹) B :=
    (hρ_c4.of_le (by norm_num)).inv fun x hx ↦
      (hm₀.trans_le (hρ_bd x (hB_sub_B₂ hx)).1).ne'
  have hgrad_c2 : ContDiffOn ℝ 2 (∇ ρ) B := by
    have hfd_c3 : ContDiffOn ℝ 3 (fderiv ℝ ρ) B :=
      hρ_c4.fderiv_of_isOpen isOpen_ball (by norm_num)
    exact ((toDual ℝ E).symm.contDiff.comp_contDiffOn hfd_c3).of_le (by norm_num)
  -- Express `fderiv ℝ (fderiv ℝ f)` a.e. on `B` via `christoffelCLM` and bootstrap `Df` to `C²`.
  let Df : E → E →L[ℝ] E := fderiv ℝ f
  let K_map : E → E →L[ℝ] E →L[ℝ] E := fun x ↦
    (ρ x)⁻¹ • (ContinuousLinearMap.compL ℝ E E E (Df x)).comp (christoffelCLM E (∇ ρ x))
  have hK_apply : ∀ x u v, K_map x u v = (ρ x)⁻¹ • Df x (christoffelVec (∇ ρ x) u v) :=
    fun x u v ↦ by simp [K_map, christoffelCLM_apply]
  have hw_Df_B : HasWeakFDerivOn μ B_o Df (fderiv ℝ Df) :=
    (lipschitzOnWith_locallyLipschitzOn (hDf_lip.mono hB_sub_B₂)).hasWeakFDerivOn_fderiv
  have hDf_ae_K : fderiv ℝ Df =ᵐ[μ.restrict B] K_map := by
    have hae_ρ : ∀ᵐ x ∂μ, x ∈ ball x₀ (2 * R) → DifferentiableAt ℝ ρ x :=
      (lipschitzOnWith_locallyLipschitzOn hρ_lip).ae_differentiableAt_of_mem isOpen_ball
    have hae_Df : ∀ᵐ x ∂μ, x ∈ ball x₀ (2 * R) → DifferentiableAt ℝ Df x :=
      (lipschitzOnWith_locallyLipschitzOn hDf_lip).ae_differentiableAt_of_mem isOpen_ball
    have hae_symm : ∀ᵐ x ∂μ, x ∈ ball x₀ (2 * R) →
        ∀ a c : E, fderiv ℝ Df x a c = fderiv ℝ Df x c a :=
      (ae_restrict_iff' measurableSet_ball).mp
        (ae_symm_fderiv_fderiv_of_lipschitz (μ := μ) (V := ⟨ball x₀ (2 * R), isOpen_ball⟩)
          (hf_c1.mono hB₂_sub_U) (lipschitzOnWith_locallyLipschitzOn hDf_lip))
    filter_upwards [ae_restrict_of_ae hae_ρ, ae_restrict_of_ae hae_Df,
      ae_restrict_of_ae hae_symm, ae_restrict_mem measurableSet_ball] with x hxρ hxDf hxs hxB
    have hx2 := hB_sub_B₂ hxB
    have hpos : 0 < ρ x := hm₀.trans_le (hρ_bd x hx2).1
    ext u v
    rw [hK_apply]
    have hk := pointwise_koszul_of_symm isOpen_ball
      (fun y hy a c ↦ hρ_conf_U y (hB₂_sub_U hy) a c) hx2 hpos (hxρ hx2) (hxDf hx2) (hxs hx2) u v
    rw [← hk, inv_smul_smul₀ hpos.ne']
  have hw_Df_K : HasWeakFDerivOn μ B_o Df K_map := hw_Df_B.congr_ae_deriv hDf_ae_K
  have hK_reg : ∀ {m : ℕ}, m ≤ 2 → ContDiffOn ℝ m Df B → ContDiffOn ℝ m K_map B :=
    fun {m} hm hDf_m ↦ by
      have h1 : ContDiffOn ℝ m (fun x ↦ ContinuousLinearMap.compL ℝ E E E (Df x)) B :=
        (ContinuousLinearMap.compL ℝ E E E).contDiff.comp_contDiffOn hDf_m
      have h2 : ContDiffOn ℝ m (fun x ↦ christoffelCLM E (∇ ρ x)) B :=
        ((christoffelCLM E).contDiff.comp_contDiffOn hgrad_c2).of_le (by exact_mod_cast hm)
      exact (hρ_inv_c2.of_le (by exact_mod_cast hm)).smul (h1.clm_comp h2)
  have hDf_cont_B : ContinuousOn Df B :=
    (hf_c1.continuousOn_fderiv_of_isOpen hUo le_rfl).mono (hB_sub_B₂.trans hB₂_sub_U)
  have hDf_c1 : ContDiffOn ℝ 1 Df B :=
    hw_Df_K.contDiffOn_succ hDf_cont_B
      (hK_reg (m := 0) (by omega) (contDiffOn_zero.mpr hDf_cont_B))
  have hDf_c2 : ContDiffOn ℝ 2 Df B :=
    hw_Df_K.contDiffOn_succ hDf_cont_B (hK_reg (m := 1) (by omega) hDf_c1)
  have hf_c3_B : ContDiffOn ℝ 3 f B := by
    change ContDiffOn ℝ ((2 : ℕ∞ω) + 1) f B
    rw [contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
    exact ⟨(hf_c1.differentiableOn one_ne_zero).mono (hB_sub_B₂.trans hB₂_sub_U),
      by simp, hDf_c2⟩
  exact hf_c3_B.contDiffAt (ball_mem_nhds x₀ hR)

end HigherDimCase

/-! ### Main regularity theorem -/

/-- **$C^3$ regularity of $C^{1,1}$ conformal maps**: let $E$ be a finite-dimensional real inner
product space with $\dim_{\mathbb{R}} E \ge 2$, let $U \subseteq E$ be open, and let $f : E \to E$
be $C^1$ on $U$, conformal at every point $x \in U$, and have locally Lipschitz Fréchet derivative
`fderiv ℝ f` on $U$. Then $f$ is $C^3$-smooth on $U$. -/
theorem contDiffOn_three_of_conformalAt_locallyLipschitzOn
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : 2 ≤ Module.finrank ℝ E) {U : Set E} (hUo : IsOpen U)
    {f : E → E} (hf_c1 : ContDiffOn ℝ 1 f U)
    (hDf_lip : LocallyLipschitzOn U (fderiv ℝ f))
    (hconf : ∀ x ∈ U, ConformalAt f x) :
    ContDiffOn ℝ 3 f U := fun _ hx₀ ↦
  (eq_or_lt_of_le hdim).elim
    (fun h2 ↦ (contDiffAt_three_of_finrank_eq_two h2.symm hUo hf_c1 hconf hx₀).contDiffWithinAt)
    (fun hgt2 ↦
      (contDiffAt_three_of_three_le_finrank hgt2 hUo hf_c1 hDf_lip hconf hx₀).contDiffWithinAt)

end

end InnerProductSpace

