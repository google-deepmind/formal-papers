module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import PaperLib.Analysis.SpecialFunctions.LambertW

import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Inverse
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Real and Complex Analytic Implicit Function Theorem on Banach Spaces

This module formalizes the analytic Implicit Function Theorem over complete nontrivially normed
fields (including $\mathbb{R}$ and $\mathbb{C}$) on Banach spaces, together with local uniqueness,
analyticity upgrade for continuous implicit solutions, one-dimensional scalar specializations, and
non-vacuity and vertical-tangent sharpness witnesses.

Given an analytic map $f \colon E \times F \to G$ at $(x_0, y_0)$ with $f(x_0, y_0) = z_0$ whose
partial Fréchet derivative $D_2 f(x_0, y_0) \colon F \to_L G$ is a continuous linear isomorphism,
applying the analytic inverse function theorem to the lifted map $\Phi(x, y) = (x, f(x, y))$
produces open neighborhoods $U$ of $x_0$ and $V$ of $y_0$ and an analytic map $g \colon E \to F$ on
$U$ such that $g(x_0) = y_0$, $g(U) \subseteq V$, and $f(x, y) = z_0 \iff y = g(x)$ on $U \times V$.
Consequently, any function $h \colon E \to F$ that is continuous at $x_0$ with $h(x_0) = y_0$ and
solves $f(x, h(x)) = z_0$ near $x_0$ agrees locally with $g$ and is therefore itself analytic at
$x_0$.

## Main declarations

* `AnalyticAt.exists_analyticOnNhd_implicit`,
  `AnalyticAt.exists_analyticOnNhd_implicit_of_isInvertible`,
  `AnalyticAt.exists_analyticOnNhd_implicit_of_isInvertible_inr`: existence and local uniqueness of
  an analytic implicit solution $g \colon E \to F$ on open neighborhoods $U \times V$.
* `AnalyticAt.eventuallyEq_of_implicit`, `AnalyticAt.eventuallyEq_of_implicit_of_isInvertible`:
  local uniqueness of any continuous implicit solution $h \colon E \to F$ near $x_0$.
* `AnalyticAt.analyticAt_of_implicit`, `AnalyticAt.analyticAt_of_implicit_of_isInvertible`,
  `AnalyticAt.analyticOnNhd_of_implicit`: analytic regularity upgrade for continuous implicit
  solutions.
* `AnalyticAt.fderiv_eq_of_implicit`: Fréchet derivative formula for implicit solutions.
* `AnalyticAt.exists_analyticOnNhd_implicit_scalar`, `AnalyticAt.eventuallyEq_of_implicit_scalar`,
  `AnalyticAt.analyticAt_of_implicit_scalar`, `AnalyticAt.analyticOnNhd_of_implicit_scalar`,
  `AnalyticAt.deriv_eq_of_implicit_scalar`: 1D scalar specializations for $f \colon E \times
  \mathbb{K} \to \mathbb{K}$ with nonvanishing partial derivative $\partial_y f(x_0, y_0) \neq 0$.
* `Real.analyticOnNhd_lambertW`, `Real.analyticAt_lambertW`, `Real.analyticAt_lambertW_zero`,
  `Real.deriv_lambertW_zero`: real-analyticity of the canonical principal Lambert $W$ branch
  `Real.lambertW` on $(-e^{-1}, \infty)$ and at $0$ via the analytic implicit function theorem.
* `AnalyticImplicit.exists_analyticOnNhd_lambertW_witness`,
  `AnalyticImplicit.exists_analyticOnNhd_complex_exp_witness`,
  `AnalyticImplicit.not_exists_implicit_sq_sub`: real and complex Lambert $W$ witnesses and the
  vertical-tangent sharpness counterexample $y^2 - x = 0$.

## References

* Alain Joye, Marco Merkli, *The contact temperature of arbitrary quantum states*,
  arXiv:2606.31969 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set Topology

/-! ### 1. Banach-Space Analytic Implicit Function Theorem -/

section BanachAnalyticImplicit

/-- Explicit continuous linear equivalence for the derivative of `(x, y) ↦ (x, f (x, y))`
when the partial derivative in the second variable is a continuous linear equivalence
`L : F ≃L[𝕜] G`. -/
private def implicitProdEquiv {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    (D : E × F →L[𝕜] G) (L : F ≃L[𝕜] G)
    (hL : D ∘L ContinuousLinearMap.inr 𝕜 E F = (L : F →L[𝕜] G)) :
    (E × F) ≃L[𝕜] (E × G) :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    ((ContinuousLinearMap.fst 𝕜 E F).prod D)
    ((ContinuousLinearMap.fst 𝕜 E G).prod
      ((L.symm : G →L[𝕜] F) ∘L
        (ContinuousLinearMap.snd 𝕜 E G -
          D ∘L ContinuousLinearMap.inl 𝕜 E F ∘L ContinuousLinearMap.fst 𝕜 E G)))
    (ContinuousLinearMap.ext fun q ↦ by
      rcases q with ⟨dx, dz⟩
      set w : F := L.symm (dz - D (dx, 0))
      have hsplit : (dx, w) = (dx, (0 : F)) + ((0 : E), w) := by ext <;> simp
      have h2 : D ((0 : E), w) = dz - D (dx, 0) := by
        have hL' := DFunLike.congr_fun hL w
        simpa [ContinuousLinearMap.inr_apply, w] using hL'
      have hD : D (dx, w) = dz := by
        rw [hsplit, map_add, h2, add_sub_cancel]
      ext
      · rfl
      · exact hD)
    (ContinuousLinearMap.ext fun p ↦ by
      rcases p with ⟨dx, dy⟩
      have hsplit : (dx, dy) = (dx, (0 : F)) + ((0 : E), dy) := by ext <;> simp
      have h2 : D ((0 : E), dy) = L dy := by
        simpa [ContinuousLinearMap.inr_apply] using DFunLike.congr_fun hL dy
      have hD : D (dx, dy) = D (dx, 0) + L dy := by
        rw [hsplit, map_add, h2]
      ext
      · rfl
      · simp [hD])

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- **Analytic Implicit Function Theorem on Banach spaces.**
Let $E, F, G$ be normed spaces over a nontrivially normed field $\mathbb{K}$ with $E$ and $F$
complete, and let $f \colon E \times F \to G$ be analytic at $(x_0, y_0)$ with
$f(x_0, y_0) = z_0$. If the partial Fréchet derivative of $y \mapsto f(x_0, y)$ at $y_0$ is a
continuous linear equivalence $L \colon F \simeq_L G$, then there exist open neighborhoods $U$ of
$x_0$ and $V$ of $y_0$ and a function $g \colon E \to F$ analytic on $U$ such that $g(x_0) = y_0$,
$g(U) \subseteq V$, and for all $(x, y) \in U \times V$, $f(x, y) = z_0 \iff y = g(x)$. -/
theorem AnalyticAt.exists_analyticOnNhd_implicit
    {f : E × F → G} {x₀ : E} {y₀ : F} {z₀ : G}
    (hf : AnalyticAt 𝕜 f (x₀, y₀)) (hf0 : f (x₀, y₀) = z₀)
    (L : F ≃L[𝕜] G) (hL : HasFDerivAt (fun y ↦ f (x₀, y)) (L : F →L[𝕜] G) y₀) :
    ∃ (U : Set E) (V : Set F) (g : E → F),
      IsOpen U ∧ x₀ ∈ U ∧ IsOpen V ∧ y₀ ∈ V ∧
      g x₀ = y₀ ∧ AnalyticOnNhd 𝕜 g U ∧
      (∀ x ∈ U, g x ∈ V) ∧
      (∀ x ∈ U, ∀ y ∈ V, f (x, y) = z₀ ↔ y = g x) := by
  let D : E × F →L[𝕜] G := fderiv 𝕜 f (x₀, y₀)
  have hf_strict : HasStrictFDerivAt f D (x₀, y₀) := hf.hasStrictFDerivAt
  have hinr : HasStrictFDerivAt (fun y : F ↦ (x₀, y)) (ContinuousLinearMap.inr 𝕜 E F) y₀ :=
    (hasStrictFDerivAt_const x₀ y₀).prodMk (hasStrictFDerivAt_id y₀)
  have hcomp : HasFDerivAt (fun y ↦ f (x₀, y)) (D ∘L ContinuousLinearMap.inr 𝕜 E F) y₀ :=
    (hf_strict.comp y₀ hinr).hasFDerivAt
  have hD₂ : D ∘L ContinuousLinearMap.inr 𝕜 E F = (L : F →L[𝕜] G) := hcomp.unique hL
  let M : (E × F) ≃L[𝕜] (E × G) := implicitProdEquiv D L hD₂
  let Φ : E × F → E × G := fun p ↦ (p.1, f p)
  have hΦ_an : AnalyticAt 𝕜 Φ (x₀, y₀) := analyticAt_fst.prod hf
  have hΦ_strict : HasStrictFDerivAt Φ (M : E × F →L[𝕜] E × G) (x₀, y₀) :=
    hasStrictFDerivAt_fst.prodMk hf_strict
  let e : OpenPartialHomeomorph (E × F) (E × G) := hΦ_strict.toOpenPartialHomeomorph Φ
  have he_coe : (e : E × F → E × G) = Φ := hΦ_strict.toOpenPartialHomeomorph_coe
  have hsrc : (x₀, y₀) ∈ e.source := hΦ_strict.mem_toOpenPartialHomeomorph_source
  have he_self : e (x₀, y₀) = (x₀, z₀) := by simp [he_coe, Φ, hf0]
  have htgt : (x₀, z₀) ∈ e.target := he_self ▸ e.map_source hsrc
  have he_symm_self : e.symm (x₀, z₀) = (x₀, y₀) := by
    rw [← he_self]
    exact e.left_inv hsrc
  rcases hΦ_an with ⟨pΦ, hpΦ⟩
  have hpΦ1 : pΦ 1 = (continuousMultilinearCurryFin1 𝕜 (E × F) (E × G)).symm M := by
    have hfderiv : fderiv 𝕜 Φ (x₀, y₀) = (M : E × F →L[𝕜] E × G) :=
      hΦ_strict.hasFDerivAt.fderiv
    rw [hpΦ.fderiv_eq] at hfderiv
    exact (continuousMultilinearCurryFin1 𝕜 (E × F) (E × G)).eq_symm_apply.2 hfderiv
  have hsymm_an : AnalyticAt 𝕜 e.symm (x₀, z₀) := by
    rw [← he_self]
    exact (e.hasFPowerSeriesAt_symm hsrc hpΦ hpΦ1).analyticAt
  let W₀ : Set (E × G) := e.target ∩ {q | AnalyticAt 𝕜 e.symm q}
  have hW₀_open : IsOpen W₀ := e.open_target.inter (isOpen_analyticAt 𝕜 e.symm)
  have hx₀z₀_W₀ : (x₀, z₀) ∈ W₀ := ⟨htgt, hsymm_an⟩
  let U₁ : Set E := (fun x ↦ (x, z₀)) ⁻¹' W₀
  have hU₁_open : IsOpen U₁ := hW₀_open.preimage (continuous_id.prodMk continuous_const)
  have hx₀U₁ : x₀ ∈ U₁ := hx₀z₀_W₀
  obtain ⟨U₀, V, hU₀_open, hV_open, hx₀U₀, hy₀V, hUV_src⟩ :=
    isOpen_prod_iff.1 e.open_source x₀ y₀ hsrc
  let g : E → F := fun x ↦ (e.symm (x, z₀)).2
  have hg_an_pre : AnalyticOnNhd 𝕜 g (U₀ ∩ U₁) := by
    intro x hx
    have hsymm_x : AnalyticAt 𝕜 e.symm (x, z₀) := hx.2.2
    exact analyticAt_snd.comp (hsymm_x.comp₂ analyticAt_id analyticAt_const)
  have hg_x₀ : g x₀ = y₀ := by simp [g, he_symm_self]
  let U : Set E := (U₀ ∩ U₁) ∩ (g ⁻¹' V)
  have hU_open : IsOpen U :=
    hg_an_pre.continuousOn.isOpen_inter_preimage (hU₀_open.inter hU₁_open) hV_open
  have hx₀U : x₀ ∈ U := ⟨⟨hx₀U₀, hx₀U₁⟩, by simpa [hg_x₀] using hy₀V⟩
  refine ⟨U, V, g, hU_open, hx₀U, hV_open, hy₀V, hg_x₀, hg_an_pre.mono inter_subset_left,
    fun x hx ↦ hx.2, fun x hx y hy ↦ ?_⟩
  have hxU₀ : x ∈ U₀ := hx.1.1
  have hxW₀ : (x, z₀) ∈ W₀ := hx.1.2
  constructor
  · intro hxy
    have hex : e (x, y) = (x, z₀) := by simp [he_coe, Φ, hxy]
    have hleft : e.symm (e (x, y)) = (x, y) := e.left_inv (hUV_src ⟨hxU₀, hy⟩)
    rw [hex] at hleft
    simpa [g] using congrArg Prod.snd hleft.symm
  · intro hyg
    subst hyg
    have hright : e (e.symm (x, z₀)) = (x, z₀) := e.right_inv hxW₀.1
    have hfst : (e.symm (x, z₀)).1 = x := by
      simpa [he_coe, Φ] using congrArg Prod.fst hright
    have hp : e.symm (x, z₀) = (x, g x) := Prod.ext hfst rfl
    rw [hp] at hright
    simpa [he_coe, Φ] using congrArg Prod.snd hright

omit [CompleteSpace E] [CompleteSpace F] in
private lemma hasFDerivAt_equiv_of_isInvertible
    {f : E × F → G} {x₀ : E} {y₀ : F}
    (hf : AnalyticAt 𝕜 f (x₀, y₀))
    (hinv : (fderiv 𝕜 (fun y ↦ f (x₀, y)) y₀).IsInvertible) :
    ∃ L : F ≃L[𝕜] G, HasFDerivAt (fun y ↦ f (x₀, y)) (L : F →L[𝕜] G) y₀ := by
  obtain ⟨L, hL⟩ := hinv
  have hdiff : DifferentiableAt 𝕜 (fun y ↦ f (x₀, y)) y₀ :=
    hf.curry_right.differentiableAt
  exact ⟨L, hL ▸ hdiff.hasFDerivAt⟩

omit [CompleteSpace E] [CompleteSpace F] in
private lemma hasFDerivAt_inr_of_isInvertible
    {f : E × F → G} {x₀ : E} {y₀ : F}
    (hf : AnalyticAt 𝕜 f (x₀, y₀))
    (hinv : (fderiv 𝕜 f (x₀, y₀) ∘L ContinuousLinearMap.inr 𝕜 E F).IsInvertible) :
    ∃ L : F ≃L[𝕜] G, HasFDerivAt (fun y ↦ f (x₀, y)) (L : F →L[𝕜] G) y₀ := by
  have hinr : HasFDerivAt (fun y ↦ f (x₀, y))
      (fderiv 𝕜 f (x₀, y₀) ∘L ContinuousLinearMap.inr 𝕜 E F) y₀ :=
    (hf.hasStrictFDerivAt.comp y₀
      ((hasStrictFDerivAt_const x₀ y₀).prodMk (hasStrictFDerivAt_id y₀))).hasFDerivAt
  rw [← hinr.fderiv] at hinv
  exact hasFDerivAt_equiv_of_isInvertible hf hinv

omit [CompleteSpace E] in
private lemma hasFDerivAt_scalar_of_deriv_ne_zero
    {f : E × 𝕜 → 𝕜} {x₀ : E} {y₀ : 𝕜}
    (hf : AnalyticAt 𝕜 f (x₀, y₀))
    (hderiv : deriv (fun y ↦ f (x₀, y)) y₀ ≠ 0) :
    ∃ L : 𝕜 ≃L[𝕜] 𝕜, HasFDerivAt (fun y ↦ f (x₀, y)) (L : 𝕜 →L[𝕜] 𝕜) y₀ := by
  let L : 𝕜 ≃L[𝕜] 𝕜 := ContinuousLinearEquiv.unitsEquivAut 𝕜 (Units.mk0 _ hderiv)
  have hdiff : DifferentiableAt 𝕜 (fun y ↦ f (x₀, y)) y₀ :=
    hf.curry_right.differentiableAt
  exact ⟨L, hdiff.hasDerivAt.hasFDerivAt⟩

/-- **Analytic Implicit Function Theorem (invertible partial Fréchet derivative form).**
Variant of `AnalyticAt.exists_analyticOnNhd_implicit` taking invertibility of the partial
Fréchet derivative `fderiv 𝕜 (fun y ↦ f (x₀, y)) y₀`. -/
theorem AnalyticAt.exists_analyticOnNhd_implicit_of_isInvertible
    {f : E × F → G} {x₀ : E} {y₀ : F} {z₀ : G}
    (hf : AnalyticAt 𝕜 f (x₀, y₀)) (hf0 : f (x₀, y₀) = z₀)
    (hinv : (fderiv 𝕜 (fun y ↦ f (x₀, y)) y₀).IsInvertible) :
    ∃ (U : Set E) (V : Set F) (g : E → F),
      IsOpen U ∧ x₀ ∈ U ∧ IsOpen V ∧ y₀ ∈ V ∧
      g x₀ = y₀ ∧ AnalyticOnNhd 𝕜 g U ∧
      (∀ x ∈ U, g x ∈ V) ∧
      (∀ x ∈ U, ∀ y ∈ V, f (x, y) = z₀ ↔ y = g x) := by
  obtain ⟨L, hfd⟩ := hasFDerivAt_equiv_of_isInvertible hf hinv
  exact hf.exists_analyticOnNhd_implicit hf0 L hfd

/-- **Analytic Implicit Function Theorem (joint-derivative second-factor form).**
Variant of `AnalyticAt.exists_analyticOnNhd_implicit` taking invertibility of
`fderiv 𝕜 f (x₀, y₀) ∘L ContinuousLinearMap.inr 𝕜 E F`. -/
theorem AnalyticAt.exists_analyticOnNhd_implicit_of_isInvertible_inr
    {f : E × F → G} {x₀ : E} {y₀ : F} {z₀ : G}
    (hf : AnalyticAt 𝕜 f (x₀, y₀)) (hf0 : f (x₀, y₀) = z₀)
    (hinv : (fderiv 𝕜 f (x₀, y₀) ∘L ContinuousLinearMap.inr 𝕜 E F).IsInvertible) :
    ∃ (U : Set E) (V : Set F) (g : E → F),
      IsOpen U ∧ x₀ ∈ U ∧ IsOpen V ∧ y₀ ∈ V ∧
      g x₀ = y₀ ∧ AnalyticOnNhd 𝕜 g U ∧
      (∀ x ∈ U, g x ∈ V) ∧
      (∀ x ∈ U, ∀ y ∈ V, f (x, y) = z₀ ↔ y = g x) := by
  obtain ⟨L, hfd⟩ := hasFDerivAt_inr_of_isInvertible hf hinv
  exact hf.exists_analyticOnNhd_implicit hf0 L hfd

end BanachAnalyticImplicit

/-! ### 2. Uniqueness, Regularity Upgrade, and Derivative Formula -/

section UniquenessAndUpgrade

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- **Local uniqueness of continuous implicit solutions.**
If $f \colon E \times F \to G$ is analytic at $(x_0, y_0)$ with $f(x_0, y_0) = z_0$ and
invertible partial Fréchet derivative $L \colon F \simeq_L G$ at $y_0$, then any two functions
$h_1, h_2 \colon E \to F$ that are continuous at $x_0$, map $x_0$ to $y_0$, and solve
$f(x, h_i(x)) = z_0$ near $x_0$ agree on a neighborhood of $x_0$. -/
theorem AnalyticAt.eventuallyEq_of_implicit
    {f : E × F → G} {x₀ : E} {y₀ : F} {z₀ : G} {h₁ h₂ : E → F}
    (hf : AnalyticAt 𝕜 f (x₀, y₀)) (hf0 : f (x₀, y₀) = z₀)
    (L : F ≃L[𝕜] G) (hL : HasFDerivAt (fun y ↦ f (x₀, y)) (L : F →L[𝕜] G) y₀)
    (hh₁0 : h₁ x₀ = y₀) (hh₁_cont : ContinuousAt h₁ x₀)
    (hfh₁ : ∀ᶠ x in 𝓝 x₀, f (x, h₁ x) = z₀)
    (hh₂0 : h₂ x₀ = y₀) (hh₂_cont : ContinuousAt h₂ x₀)
    (hfh₂ : ∀ᶠ x in 𝓝 x₀, f (x, h₂ x) = z₀) :
    h₁ =ᶠ[𝓝 x₀] h₂ := by
  obtain ⟨U, V, g, hU, hx₀, hV, hy₀, -, -, -, hfg⟩ :=
    hf.exists_analyticOnNhd_implicit hf0 L hL
  have hh₁V : ∀ᶠ x in 𝓝 x₀, h₁ x ∈ V :=
    hh₁_cont.preimage_mem_nhds (hh₁0 ▸ hV.mem_nhds hy₀)
  have hh₂V : ∀ᶠ x in 𝓝 x₀, h₂ x ∈ V :=
    hh₂_cont.preimage_mem_nhds (hh₂0 ▸ hV.mem_nhds hy₀)
  filter_upwards [hU.mem_nhds hx₀, hh₁V, hfh₁, hh₂V, hfh₂] with x hxU hx₁ hx1eq hx₂ hx2eq
  exact ((hfg x hxU (h₁ x) hx₁).1 hx1eq).trans ((hfg x hxU (h₂ x) hx₂).1 hx2eq).symm

/-- **Local uniqueness of continuous implicit solutions (invertible partial derivative form).** -/
theorem AnalyticAt.eventuallyEq_of_implicit_of_isInvertible
    {f : E × F → G} {x₀ : E} {y₀ : F} {z₀ : G} {h₁ h₂ : E → F}
    (hf : AnalyticAt 𝕜 f (x₀, y₀)) (hf0 : f (x₀, y₀) = z₀)
    (hinv : (fderiv 𝕜 (fun y ↦ f (x₀, y)) y₀).IsInvertible)
    (hh₁0 : h₁ x₀ = y₀) (hh₁_cont : ContinuousAt h₁ x₀)
    (hfh₁ : ∀ᶠ x in 𝓝 x₀, f (x, h₁ x) = z₀)
    (hh₂0 : h₂ x₀ = y₀) (hh₂_cont : ContinuousAt h₂ x₀)
    (hfh₂ : ∀ᶠ x in 𝓝 x₀, f (x, h₂ x) = z₀) :
    h₁ =ᶠ[𝓝 x₀] h₂ := by
  obtain ⟨L, hfd⟩ := hasFDerivAt_equiv_of_isInvertible hf hinv
  exact hf.eventuallyEq_of_implicit hf0 L hfd hh₁0 hh₁_cont hfh₁ hh₂0 hh₂_cont hfh₂

/-- **Analytic regularity upgrade for continuous implicit solutions.**
If $f \colon E \times F \to G$ is analytic at $(x_0, y_0)$ with $f(x_0, y_0) = z_0$ and
invertible partial Fréchet derivative $L \colon F \simeq_L G$ at $y_0$, then any function
$h \colon E \to F$ satisfying $h(x_0) = y_0$, `ContinuousAt h x₀`, and $f(x, h(x)) = z_0$ on a
neighborhood of $x_0$ agrees near $x_0$ with the analytic implicit solution and is therefore
analytic at $x_0$. -/
theorem AnalyticAt.analyticAt_of_implicit
    {f : E × F → G} {x₀ : E} {y₀ : F} {z₀ : G} {h : E → F}
    (hf : AnalyticAt 𝕜 f (x₀, y₀)) (hf0 : f (x₀, y₀) = z₀)
    (L : F ≃L[𝕜] G) (hL : HasFDerivAt (fun y ↦ f (x₀, y)) (L : F →L[𝕜] G) y₀)
    (hh0 : h x₀ = y₀) (hh_cont : ContinuousAt h x₀)
    (hfh : ∀ᶠ x in 𝓝 x₀, f (x, h x) = z₀) :
    AnalyticAt 𝕜 h x₀ := by
  obtain ⟨U, V, g, hU, hx₀, hV, hy₀, hgx₀, hg_an, hgV, hfg⟩ :=
    hf.exists_analyticOnNhd_implicit hf0 L hL
  have hg_at : AnalyticAt 𝕜 g x₀ := hg_an x₀ hx₀
  have hfg_ev : ∀ᶠ x in 𝓝 x₀, f (x, g x) = z₀ := by
    filter_upwards [hU.mem_nhds hx₀] with x hx
    exact (hfg x hx (g x) (hgV x hx)).2 rfl
  have heq : g =ᶠ[𝓝 x₀] h :=
    hf.eventuallyEq_of_implicit hf0 L hL hgx₀ hg_at.continuousAt hfg_ev hh0 hh_cont hfh
  exact hg_at.congr heq

/-- **Analytic regularity upgrade (invertible partial Fréchet derivative form).** -/
theorem AnalyticAt.analyticAt_of_implicit_of_isInvertible
    {f : E × F → G} {x₀ : E} {y₀ : F} {z₀ : G} {h : E → F}
    (hf : AnalyticAt 𝕜 f (x₀, y₀)) (hf0 : f (x₀, y₀) = z₀)
    (hinv : (fderiv 𝕜 (fun y ↦ f (x₀, y)) y₀).IsInvertible)
    (hh0 : h x₀ = y₀) (hh_cont : ContinuousAt h x₀)
    (hfh : ∀ᶠ x in 𝓝 x₀, f (x, h x) = z₀) :
    AnalyticAt 𝕜 h x₀ := by
  obtain ⟨L, hfd⟩ := hasFDerivAt_equiv_of_isInvertible hf hinv
  exact hf.analyticAt_of_implicit hf0 L hfd hh0 hh_cont hfh

/-- **Analytic regularity upgrade (joint-derivative second-factor form).** -/
theorem AnalyticAt.analyticAt_of_implicit_of_isInvertible_inr
    {f : E × F → G} {x₀ : E} {y₀ : F} {z₀ : G} {h : E → F}
    (hf : AnalyticAt 𝕜 f (x₀, y₀)) (hf0 : f (x₀, y₀) = z₀)
    (hinv : (fderiv 𝕜 f (x₀, y₀) ∘L ContinuousLinearMap.inr 𝕜 E F).IsInvertible)
    (hh0 : h x₀ = y₀) (hh_cont : ContinuousAt h x₀)
    (hfh : ∀ᶠ x in 𝓝 x₀, f (x, h x) = z₀) :
    AnalyticAt 𝕜 h x₀ := by
  obtain ⟨L, hfd⟩ := hasFDerivAt_inr_of_isInvertible hf hinv
  exact hf.analyticAt_of_implicit hf0 L hfd hh0 hh_cont hfh

/-- **Analyticity on an open neighborhood for continuous implicit branches.**
If $U \subseteq E$ is open and $h \colon E \to F$ is continuous at every $x \in U$, satisfies
$f(x, h(x)) = z_0$ on $U$, and has invertible partial Fréchet derivative in the second variable at
every $(x, h(x))$ ($x \in U$), then $h$ is analytic on $U$. -/
theorem AnalyticAt.analyticOnNhd_of_implicit
    {U : Set E} (hU : IsOpen U) {f : E × F → G} {h : E → F} {z₀ : G}
    (hf : ∀ x ∈ U, AnalyticAt 𝕜 f (x, h x))
    (hf0 : ∀ x ∈ U, f (x, h x) = z₀)
    (hh_cont : ∀ x ∈ U, ContinuousAt h x)
    (hinv : ∀ x ∈ U, (fderiv 𝕜 (fun y ↦ f (x, y)) (h x)).IsInvertible) :
    AnalyticOnNhd 𝕜 h U := by
  intro x hx
  have hfh : ∀ᶠ y in 𝓝 x, f (y, h y) = z₀ := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact hf0 y hy
  exact (hf x hx).analyticAt_of_implicit_of_isInvertible
    (hf0 x hx) (hinv x hx) rfl (hh_cont x hx) hfh

/-- **Fréchet derivative of an implicit solution.**
Under the hypotheses of `AnalyticAt.analyticAt_of_implicit`, the Fréchet derivative of $h$ at
$x_0$ is given by $-L^{-1} \circ D_1 f(x_0, y_0)$. -/
theorem AnalyticAt.fderiv_eq_of_implicit
    {f : E × F → G} {x₀ : E} {y₀ : F} {z₀ : G} {h : E → F}
    (hf : AnalyticAt 𝕜 f (x₀, y₀)) (hf0 : f (x₀, y₀) = z₀)
    (L : F ≃L[𝕜] G) (hL : HasFDerivAt (fun y ↦ f (x₀, y)) (L : F →L[𝕜] G) y₀)
    (hh0 : h x₀ = y₀) (hh_cont : ContinuousAt h x₀)
    (hfh : ∀ᶠ x in 𝓝 x₀, f (x, h x) = z₀) :
    fderiv 𝕜 h x₀ =
      -((L.symm : G →L[𝕜] F) ∘L (fderiv 𝕜 f (x₀, y₀) ∘L ContinuousLinearMap.inl 𝕜 E F)) := by
  have hh_an : AnalyticAt 𝕜 h x₀ := hf.analyticAt_of_implicit hf0 L hL hh0 hh_cont hfh
  rcases hh0 with rfl
  have hh_diff : DifferentiableAt 𝕜 h x₀ := hh_an.differentiableAt
  have hf_diff : DifferentiableAt 𝕜 f (x₀, h x₀) := hf.differentiableAt
  have hcomp : HasFDerivAt (fun x ↦ f (x, h x))
      (fderiv 𝕜 f (x₀, h x₀) ∘L ((ContinuousLinearMap.id 𝕜 E).prod (fderiv 𝕜 h x₀))) x₀ :=
    hf_diff.hasFDerivAt.comp x₀ ((hasFDerivAt_id x₀).prodMk hh_diff.hasFDerivAt)
  have hconst : HasFDerivAt (fun _ : E ↦ z₀) (0 : E →L[𝕜] G) x₀ := hasFDerivAt_const z₀ x₀
  have hzero :
      fderiv 𝕜 f (x₀, h x₀) ∘L ((ContinuousLinearMap.id 𝕜 E).prod (fderiv 𝕜 h x₀)) = 0 :=
    (hcomp.congr_of_eventuallyEq (hfh.mono fun x hx ↦ hx.symm)).unique hconst
  have hinr : HasFDerivAt (fun y : F ↦ (x₀, y)) (ContinuousLinearMap.inr 𝕜 E F) (h x₀) :=
    (hasFDerivAt_const x₀ (h x₀)).prodMk (hasFDerivAt_id (h x₀))
  have hD₂ : fderiv 𝕜 f (x₀, h x₀) ∘L ContinuousLinearMap.inr 𝕜 E F = (L : F →L[𝕜] G) :=
    (hf_diff.hasFDerivAt.comp (h x₀) hinr).unique hL
  ext dx
  have hdx : fderiv 𝕜 f (x₀, h x₀) (dx, fderiv 𝕜 h x₀ dx) = 0 := by
    simpa using DFunLike.congr_fun hzero dx
  have hsplit : (dx, fderiv 𝕜 h x₀ dx) = (dx, (0 : F)) + ((0 : E), fderiv 𝕜 h x₀ dx) := by
    ext <;> simp
  have h2 : fderiv 𝕜 f (x₀, h x₀) ((0 : E), fderiv 𝕜 h x₀ dx) = L (fderiv 𝕜 h x₀ dx) := by
    simpa [ContinuousLinearMap.inr_apply] using DFunLike.congr_fun hD₂ (fderiv 𝕜 h x₀ dx)
  rw [hsplit, map_add, h2] at hdx
  have hLdx : L (fderiv 𝕜 h x₀ dx) = -(fderiv 𝕜 f (x₀, h x₀) (dx, 0)) :=
    eq_neg_of_add_eq_zero_right hdx
  have hsymm := congrArg L.symm hLdx
  simpa [ContinuousLinearMap.inl_apply] using hsymm

end UniquenessAndUpgrade

/-! ### 3. One-Dimensional Scalar Specializations -/

section ScalarAnalyticImplicit

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]

/-- **One-dimensional scalar Analytic Implicit Function Theorem.**
If $f \colon E \times \mathbb{K} \to \mathbb{K}$ is analytic at $(x_0, y_0)$ with
$f(x_0, y_0) = z_0$ and nonvanishing partial derivative $\partial_y f(x_0, y_0) \neq 0$, then
there exist open neighborhoods $U$ of $x_0$ and $V$ of $y_0$ and a function $g \colon E \to
\mathbb{K}$ analytic on $U$ such that $g(x_0) = y_0$, $g(U) \subseteq V$, and
$f(x, y) = z_0 \iff y = g(x)$ on $U \times V$. -/
theorem AnalyticAt.exists_analyticOnNhd_implicit_scalar
    {f : E × 𝕜 → 𝕜} {x₀ : E} {y₀ z₀ : 𝕜}
    (hf : AnalyticAt 𝕜 f (x₀, y₀)) (hf0 : f (x₀, y₀) = z₀)
    (hderiv : deriv (fun y ↦ f (x₀, y)) y₀ ≠ 0) :
    ∃ (U : Set E) (V : Set 𝕜) (g : E → 𝕜),
      IsOpen U ∧ x₀ ∈ U ∧ IsOpen V ∧ y₀ ∈ V ∧
      g x₀ = y₀ ∧ AnalyticOnNhd 𝕜 g U ∧
      (∀ x ∈ U, g x ∈ V) ∧
      (∀ x ∈ U, ∀ y ∈ V, f (x, y) = z₀ ↔ y = g x) := by
  obtain ⟨L, hfd⟩ := hasFDerivAt_scalar_of_deriv_ne_zero hf hderiv
  exact hf.exists_analyticOnNhd_implicit hf0 L hfd

/-- **Local uniqueness of continuous implicit solutions (1D scalar form).** -/
theorem AnalyticAt.eventuallyEq_of_implicit_scalar
    {f : E × 𝕜 → 𝕜} {x₀ : E} {y₀ z₀ : 𝕜} {h₁ h₂ : E → 𝕜}
    (hf : AnalyticAt 𝕜 f (x₀, y₀)) (hf0 : f (x₀, y₀) = z₀)
    (hderiv : deriv (fun y ↦ f (x₀, y)) y₀ ≠ 0)
    (hh₁0 : h₁ x₀ = y₀) (hh₁_cont : ContinuousAt h₁ x₀)
    (hfh₁ : ∀ᶠ x in 𝓝 x₀, f (x, h₁ x) = z₀)
    (hh₂0 : h₂ x₀ = y₀) (hh₂_cont : ContinuousAt h₂ x₀)
    (hfh₂ : ∀ᶠ x in 𝓝 x₀, f (x, h₂ x) = z₀) :
    h₁ =ᶠ[𝓝 x₀] h₂ := by
  obtain ⟨L, hfd⟩ := hasFDerivAt_scalar_of_deriv_ne_zero hf hderiv
  exact hf.eventuallyEq_of_implicit hf0 L hfd hh₁0 hh₁_cont hfh₁ hh₂0 hh₂_cont hfh₂

/-- **Analytic regularity upgrade for continuous implicit solutions (1D scalar form).**
If $f \colon E \times \mathbb{K} \to \mathbb{K}$ is analytic at $(x_0, y_0)$ with
$f(x_0, y_0) = z_0$ and $\partial_y f(x_0, y_0) \neq 0$, then any function $h \colon E \to
\mathbb{K}$ with $h(x_0) = y_0$, `ContinuousAt h x₀`, and $f(x, h(x)) = z_0$ near $x_0$ is
analytic at $x_0$. -/
theorem AnalyticAt.analyticAt_of_implicit_scalar
    {f : E × 𝕜 → 𝕜} {x₀ : E} {y₀ z₀ : 𝕜} {h : E → 𝕜}
    (hf : AnalyticAt 𝕜 f (x₀, y₀)) (hf0 : f (x₀, y₀) = z₀)
    (hderiv : deriv (fun y ↦ f (x₀, y)) y₀ ≠ 0)
    (hh0 : h x₀ = y₀) (hh_cont : ContinuousAt h x₀)
    (hfh : ∀ᶠ x in 𝓝 x₀, f (x, h x) = z₀) :
    AnalyticAt 𝕜 h x₀ := by
  obtain ⟨L, hfd⟩ := hasFDerivAt_scalar_of_deriv_ne_zero hf hderiv
  exact hf.analyticAt_of_implicit hf0 L hfd hh0 hh_cont hfh

/-- **Analyticity on an open set for continuous implicit branches (1D scalar form).** -/
theorem AnalyticAt.analyticOnNhd_of_implicit_scalar
    {U : Set E} (hU : IsOpen U) {f : E × 𝕜 → 𝕜} {h : E → 𝕜} {z₀ : 𝕜}
    (hf : ∀ x ∈ U, AnalyticAt 𝕜 f (x, h x))
    (hf0 : ∀ x ∈ U, f (x, h x) = z₀)
    (hh_cont : ∀ x ∈ U, ContinuousAt h x)
    (hderiv : ∀ x ∈ U, deriv (fun y ↦ f (x, y)) (h x) ≠ 0) :
    AnalyticOnNhd 𝕜 h U := by
  intro x hx
  have hfh : ∀ᶠ y in 𝓝 x, f (y, h y) = z₀ := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact hf0 y hy
  exact (hf x hx).analyticAt_of_implicit_scalar
    (hf0 x hx) (hderiv x hx) rfl (hh_cont x hx) hfh

/-- **Fréchet derivative of a scalar implicit solution.**
For $f \colon E \times \mathbb{K} \to \mathbb{K}$ analytic at $(x_0, y_0)$ with
$\partial_y f(x_0, y_0) \neq 0$, any continuous solution $h \colon E \to \mathbb{K}$ of
$f(x, h(x)) = z_0$ near $x_0$ with $h(x_0) = y_0$ has Fréchet derivative
$-(\partial_y f(x_0, y_0))^{-1} \cdot D_1 f(x_0, y_0)$ at $x_0$. -/
theorem AnalyticAt.fderiv_eq_of_implicit_scalar
    {f : E × 𝕜 → 𝕜} {x₀ : E} {y₀ z₀ : 𝕜} {h : E → 𝕜}
    (hf : AnalyticAt 𝕜 f (x₀, y₀)) (hf0 : f (x₀, y₀) = z₀)
    (hderiv : deriv (fun y ↦ f (x₀, y)) y₀ ≠ 0)
    (hh0 : h x₀ = y₀) (hh_cont : ContinuousAt h x₀)
    (hfh : ∀ᶠ x in 𝓝 x₀, f (x, h x) = z₀) :
    fderiv 𝕜 h x₀ = -(deriv (fun y ↦ f (x₀, y)) y₀)⁻¹ •
      (fderiv 𝕜 f (x₀, y₀) ∘L ContinuousLinearMap.inl 𝕜 E 𝕜) := by
  let L : 𝕜 ≃L[𝕜] 𝕜 := ContinuousLinearEquiv.unitsEquivAut 𝕜 (Units.mk0 _ hderiv)
  have hdiff_y : DifferentiableAt 𝕜 (fun y ↦ f (x₀, y)) y₀ :=
    hf.curry_right.differentiableAt
  have hfd_y : HasFDerivAt (fun y ↦ f (x₀, y)) (L : 𝕜 →L[𝕜] 𝕜) y₀ :=
    hdiff_y.hasDerivAt.hasFDerivAt
  have hfd_h := hf.fderiv_eq_of_implicit hf0 L hfd_y hh0 hh_cont hfh
  rw [hfd_h]
  ext dx
  simp [L, mul_comm]

/-- **One-dimensional scalar implicit derivative formula.**
For $f \colon \mathbb{K} \times \mathbb{K} \to \mathbb{K}$ analytic at $(x_0, y_0)$ with
$\partial_y f(x_0, y_0) \neq 0$, any continuous solution $h \colon \mathbb{K} \to \mathbb{K}$ of
$f(x, h(x)) = z_0$ near $x_0$ with $h(x_0) = y_0$ satisfies
$h'(x_0) = -\partial_x f(x_0, y_0) / \partial_y f(x_0, y_0)$. -/
theorem AnalyticAt.deriv_eq_of_implicit_scalar
    {f : 𝕜 × 𝕜 → 𝕜} {x₀ y₀ z₀ : 𝕜} {h : 𝕜 → 𝕜}
    (hf : AnalyticAt 𝕜 f (x₀, y₀)) (hf0 : f (x₀, y₀) = z₀)
    (hderiv : deriv (fun y ↦ f (x₀, y)) y₀ ≠ 0)
    (hh0 : h x₀ = y₀) (hh_cont : ContinuousAt h x₀)
    (hfh : ∀ᶠ x in 𝓝 x₀, f (x, h x) = z₀) :
    deriv h x₀ = -deriv (fun x ↦ f (x, y₀)) x₀ / deriv (fun y ↦ f (x₀, y)) y₀ := by
  let L : 𝕜 ≃L[𝕜] 𝕜 := ContinuousLinearEquiv.unitsEquivAut 𝕜 (Units.mk0 _ hderiv)
  have hdiff_y : DifferentiableAt 𝕜 (fun y ↦ f (x₀, y)) y₀ :=
    hf.curry_right.differentiableAt
  have hfd_y : HasFDerivAt (fun y ↦ f (x₀, y)) (L : 𝕜 →L[𝕜] 𝕜) y₀ :=
    hdiff_y.hasDerivAt.hasFDerivAt
  have hfd_h := hf.fderiv_eq_of_implicit hf0 L hfd_y hh0 hh_cont hfh
  have hfd_x : HasFDerivAt (fun x ↦ f (x, y₀))
      (fderiv 𝕜 f (x₀, y₀) ∘L ContinuousLinearMap.inl 𝕜 𝕜 𝕜) x₀ :=
    hf.hasStrictFDerivAt.hasFDerivAt.comp x₀
      ((hasFDerivAt_id x₀).prodMk (hasFDerivAt_const y₀ x₀))
  have hderiv_x : deriv (fun x ↦ f (x, y₀)) x₀ = fderiv 𝕜 f (x₀, y₀) (1, 0) := by
    simpa [ContinuousLinearMap.inl_apply] using (HasFDerivAt.hasDerivAt hfd_x).deriv
  change fderiv 𝕜 h x₀ 1 = -deriv (fun x ↦ f (x, y₀)) x₀ / deriv (fun y ↦ f (x₀, y)) y₀
  rw [hfd_h]
  simp only [neg_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ← hderiv_x]
  change -(L.symm (deriv (fun x ↦ f (x, y₀)) x₀)) =
    -deriv (fun x ↦ f (x, y₀)) x₀ / deriv (fun y ↦ f (x₀, y)) y₀
  simp [L, div_eq_mul_inv]

end ScalarAnalyticImplicit

/-! ### 4. Analyticity of `Real.lambertW` and Implicit-Function Witnesses -/

private lemma lambertW_setup :
    AnalyticAt ℝ (fun p : ℝ × ℝ ↦ p.2 * Real.exp p.2 - p.1) (0, 0) ∧
    deriv (fun y : ℝ ↦ y * Real.exp y - (0 : ℝ)) 0 = 1 ∧
    deriv (fun x : ℝ ↦ (0 : ℝ) * Real.exp 0 - x) 0 = -1 := by
  refine ⟨(analyticAt_snd.mul analyticAt_snd.rexp').sub analyticAt_fst, ?_, ?_⟩
  · have hmul := (hasDerivAt_id (0 : ℝ)).mul (Real.hasDerivAt_exp 0)
    have hderiv_y : HasDerivAt (fun y : ℝ ↦ y * Real.exp y - (0 : ℝ)) 1 0 := by
      simpa using hmul.sub_const (0 : ℝ)
    exact hderiv_y.deriv
  · have hderiv_x : HasDerivAt (fun x : ℝ ↦ (0 : ℝ) * Real.exp 0 - x) (0 - 1) 0 :=
      (hasDerivAt_const (0 : ℝ) ((0 : ℝ) * Real.exp 0)).sub (hasDerivAt_id (0 : ℝ))
    rw [hderiv_x.deriv]
    norm_num

namespace Real

/-- **Real-analyticity of the principal Lambert $W$ branch on $(-e^{-1}, \infty)$.**
Since `Real.lambertW` is continuous on $(-e^{-1}, \infty)$, solves $W(x) e^{W(x)} - x = 0$, and
satisfies $\partial_y(y e^y - x)\big|_{y = W(x)} = (1 + W(x)) e^{W(x)} > 0$ (as $W(x) > -1$ for
$x > -e^{-1}$), `AnalyticAt.analyticOnNhd_of_implicit_scalar` upgrades `Real.lambertW` to be
real-analytic on $(-e^{-1}, \infty)$. -/
theorem analyticOnNhd_lambertW :
    AnalyticOnNhd ℝ lambertW (Ioi (-exp (-1))) := by
  let f : ℝ × ℝ → ℝ := fun p ↦ p.2 * exp p.2 - p.1
  have hf_an : ∀ x ∈ Ioi (-exp (-1)), AnalyticAt ℝ f (x, lambertW x) :=
    fun _ _ ↦ (analyticAt_snd.mul analyticAt_snd.rexp').sub analyticAt_fst
  have hf0 : ∀ x ∈ Ioi (-exp (-1)), f (x, lambertW x) = 0 :=
    fun x hx ↦ sub_eq_zero.2 (lambertW_mul_exp hx.le)
  have hcont : ∀ x ∈ Ioi (-exp (-1)), ContinuousAt lambertW x :=
    fun _ hx ↦ continuousAt_lambertW hx
  have hderiv : ∀ x ∈ Ioi (-exp (-1)), deriv (fun y ↦ f (x, y)) (lambertW x) ≠ 0 := by
    intro x hx
    set w : ℝ := lambertW x
    have hmul : HasDerivAt (fun y : ℝ ↦ y * exp y) (1 * exp w + w * exp w) w :=
      (hasDerivAt_id w).mul (hasDerivAt_exp w)
    have hfd : HasDerivAt (fun y : ℝ ↦ f (x, y)) ((1 + w) * exp w) w := by
      convert hmul.sub_const x using 1
      ring
    rw [hfd.deriv]
    have hw : -1 < w := lambertW_neg_one_lt hx
    exact mul_ne_zero (by linarith) (exp_ne_zero w)
  exact AnalyticAt.analyticOnNhd_of_implicit_scalar isOpen_Ioi hf_an hf0 hcont hderiv

/-- The principal Lambert $W$ branch `Real.lambertW` is real-analytic at every $x > -e^{-1}$. -/
theorem analyticAt_lambertW {x : ℝ} (hx : -exp (-1) < x) :
    AnalyticAt ℝ lambertW x :=
  analyticOnNhd_lambertW x hx

/-- The principal Lambert $W$ branch `Real.lambertW` is real-analytic at $0$. -/
theorem analyticAt_lambertW_zero : AnalyticAt ℝ lambertW 0 :=
  analyticAt_lambertW (neg_lt_zero.2 (exp_pos (-1)))

/-- Derivative of the principal Lambert $W$ branch at $0$ via the implicit derivative formula:
$W'(0) = 1$. -/
theorem deriv_lambertW_zero : deriv lambertW 0 = 1 := by
  obtain ⟨hf_an, hy_val, hx_val⟩ := lambertW_setup
  have hne : deriv (fun y : ℝ ↦ y * exp y - (0 : ℝ)) 0 ≠ 0 := by
    rw [hy_val]
    exact one_ne_zero
  have h0_lt : -exp (-1) < (0 : ℝ) := neg_lt_zero.2 (exp_pos (-1))
  have hev : ∀ᶠ x in 𝓝 (0 : ℝ), lambertW x * exp (lambertW x) - x = 0 := by
    filter_upwards [Ici_mem_nhds h0_lt] with x hx
    exact sub_eq_zero.2 (lambertW_mul_exp hx)
  have hderiv_eq := hf_an.deriv_eq_of_implicit_scalar (z₀ := (0 : ℝ)) (by simp) hne
    lambertW_zero (continuousAt_lambertW h0_lt) hev
  rw [hderiv_eq, hx_val, hy_val]
  norm_num

end Real

namespace AnalyticImplicit

section Witnesses

/-- **Real Lambert $W$ existence witness.**
For $f(x, y) = y e^y - x$ on $\mathbb{R} \times \mathbb{R}$, we have $f(0, 0) = 0$ and
$\partial_y f(0, 0) = 1 \neq 0$, so `AnalyticAt.exists_analyticOnNhd_implicit_scalar` produces
open neighborhoods $U, V$ of $0$ and a real-analytic function $W$ on $U$ with $W(0) = 0$,
$W(x) e^{W(x)} = x$ on $U$, and $W'(0) = 1$. -/
theorem exists_analyticOnNhd_lambertW_witness :
    ∃ (U : Set ℝ) (V : Set ℝ) (W : ℝ → ℝ),
      IsOpen U ∧ (0 : ℝ) ∈ U ∧ IsOpen V ∧ (0 : ℝ) ∈ V ∧
      W 0 = 0 ∧ AnalyticOnNhd ℝ W U ∧
      (∀ x ∈ U, W x ∈ V) ∧
      (∀ x ∈ U, ∀ y ∈ V, y * Real.exp y - x = 0 ↔ y = W x) ∧
      deriv W 0 = 1 := by
  obtain ⟨hf_an, hy_val, hx_val⟩ := lambertW_setup
  have hne : deriv (fun y : ℝ ↦ y * Real.exp y - (0 : ℝ)) 0 ≠ 0 := by
    rw [hy_val]
    exact one_ne_zero
  obtain ⟨U, V, W, hU, h0U, hV, h0V, hW0, hW_an, hWV, hfg⟩ :=
    hf_an.exists_analyticOnNhd_implicit_scalar (z₀ := (0 : ℝ)) (by simp) hne
  refine ⟨U, V, W, hU, h0U, hV, h0V, hW0, hW_an, hWV, hfg, ?_⟩
  have hW_ev : ∀ᶠ x in 𝓝 (0 : ℝ), W x * Real.exp (W x) - x = 0 := by
    filter_upwards [hU.mem_nhds h0U] with x hx
    exact (hfg x hx (W x) (hWV x hx)).2 rfl
  have hderiv_eq := hf_an.deriv_eq_of_implicit_scalar (z₀ := (0 : ℝ)) (by simp) hne hW0
    (hW_an 0 h0U).continuousAt hW_ev
  rw [hderiv_eq, hx_val, hy_val]
  norm_num

/-- **Complex analytic Lambert $W$ witness.**
For $f(z, w) = w e^w - z$ on $\mathbb{C} \times \mathbb{C}$, $f(0, 0) = 0$ and
$\partial_w f(0, 0) = 1 \neq 0$, yielding open neighborhoods $U, V \subseteq \mathbb{C}$ of $0$
and a complex-analytic implicit solution $W$ on $U$ with $W(0) = 0$ and $W'(0) = 1$. -/
theorem exists_analyticOnNhd_complex_exp_witness :
    ∃ (U : Set ℂ) (V : Set ℂ) (W : ℂ → ℂ),
      IsOpen U ∧ (0 : ℂ) ∈ U ∧ IsOpen V ∧ (0 : ℂ) ∈ V ∧
      W 0 = 0 ∧ AnalyticOnNhd ℂ W U ∧
      (∀ z ∈ U, W z ∈ V) ∧
      (∀ z ∈ U, ∀ w ∈ V, w * Complex.exp w - z = 0 ↔ w = W z) ∧
      deriv W 0 = 1 := by
  let f : ℂ × ℂ → ℂ := fun p ↦ p.2 * Complex.exp p.2 - p.1
  have hf_an : AnalyticAt ℂ f (0, 0) :=
    (analyticAt_snd.mul analyticAt_snd.cexp').sub analyticAt_fst
  have hf0 : f (0, 0) = 0 := by simp [f]
  have hderiv_y : HasDerivAt (fun w : ℂ ↦ w * Complex.exp w - (0 : ℂ)) 1 0 := by
    have hmul := (hasDerivAt_id (0 : ℂ)).mul (Complex.hasDerivAt_exp 0)
    simpa using hmul.sub_const (0 : ℂ)
  have hne : deriv (fun w : ℂ ↦ f (0, w)) 0 ≠ 0 := by
    change deriv (fun w : ℂ ↦ w * Complex.exp w - (0 : ℂ)) 0 ≠ 0
    rw [hderiv_y.deriv]
    exact one_ne_zero
  obtain ⟨U, V, W, hU, h0U, hV, h0V, hW0, hW_an, hWV, hfg⟩ :=
    hf_an.exists_analyticOnNhd_implicit_scalar hf0 hne
  refine ⟨U, V, W, hU, h0U, hV, h0V, hW0, hW_an, hWV, hfg, ?_⟩
  have hW_ev : ∀ᶠ z in 𝓝 (0 : ℂ), f (z, W z) = 0 := by
    filter_upwards [hU.mem_nhds h0U] with z hz
    exact (hfg z hz (W z) (hWV z hz)).2 rfl
  have hderiv_eq := hf_an.deriv_eq_of_implicit_scalar hf0 hne hW0
    (hW_an 0 h0U).continuousAt hW_ev
  have hderiv_x : HasDerivAt (fun z : ℂ ↦ (0 : ℂ) * Complex.exp 0 - z) (0 - 1) 0 :=
    (hasDerivAt_const (0 : ℂ) ((0 : ℂ) * Complex.exp 0)).sub (hasDerivAt_id (0 : ℂ))
  have hx_val : deriv (fun z : ℂ ↦ f (z, 0)) 0 = -1 := by
    change deriv (fun z : ℂ ↦ (0 : ℂ) * Complex.exp 0 - z) 0 = -1
    rw [hderiv_x.deriv]
    norm_num
  rw [hderiv_eq, hx_val, hderiv_y.deriv]
  norm_num

/-- **Vertical-tangent sharpness counterexample.**
For $f(x, y) = y^2 - x$ on $\mathbb{R} \times \mathbb{R}$, $f$ is real-analytic at $(0, 0)$ with
vanishing vertical derivative $\partial_y f(0, 0) = 0$, yet no open neighborhood $U$ of $0$
admits any function $g \colon \mathbb{R} \to \mathbb{R}$ solving $g(x)^2 - x = 0$ on $U$. -/
theorem not_exists_implicit_sq_sub :
    AnalyticAt ℝ (fun p : ℝ × ℝ ↦ p.2 ^ 2 - p.1) (0, 0) ∧
    deriv (fun y : ℝ ↦ y ^ 2 - (0 : ℝ)) 0 = 0 ∧
    ¬ ∃ (U : Set ℝ) (g : ℝ → ℝ),
      IsOpen U ∧ (0 : ℝ) ∈ U ∧ ∀ x ∈ U, g x ^ 2 - x = 0 := by
  refine ⟨(analyticAt_snd.pow 2).sub analyticAt_fst, by simp, ?_⟩
  rintro ⟨U, g, hU, h0U, hsol⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU 0 h0U
  have hneg : -(ε / 2) ∈ U := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hε)]
    linarith
  have hsq : g (-(ε / 2)) ^ 2 = -(ε / 2) := sub_eq_zero.1 (hsol (-(ε / 2)) hneg)
  nlinarith [sq_nonneg (g (-(ε / 2)))]

end Witnesses

end AnalyticImplicit
