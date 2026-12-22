module

public import PaperLib.Analysis.MarkusYamabe.Basic
public import PaperLib.Meta.Megatheorem

import Mathlib.Analysis.Calculus.MeanValue

/-!
# The Planar Markus–Yamabe Theorem (Feßler–Glutsyuk–Gutiérrez) and Global Corollaries

Canonical missing-pillar megatheorem leaf stating the two-dimensional Markus–Yamabe global
asymptotic stability theorem proved independently by A. A. Glutsyuk (1994), R. Feßler (1995), and
C. Gutiérrez (1995), together with its `@[megatheorem_corollary]` consequences:

1. **Coordinate-free planar Markus–Yamabe pillar**:
   `ODE.fessler_gutierrez_glutsyuk_markus_yamabe_two` on any two-dimensional real normed vector
   space `E` (`Module.finrank ℝ E = 2`).
2. **Global forward existence, uniqueness on `[0, ∞)`, and trajectory convergence**:
   `ODE.exists_globalForwardODESol_of_markus_yamabe_two`,
   `ODE.isGloballyAsymptoticallyStableIn_of_markus_yamabe_two`, and
   `ODE.tendsto_of_isGlobalForwardODESol_of_markus_yamabe_two`.
3. **Trace-determinant and coordinate-model specializations**:
   `ODE.markus_yamabe_two_of_trace_neg_det_pos`, `ODE.markus_yamabe_euclidean_fin_two`,
   `ODE.markus_yamabe_euclidean_fin_two_zero`, and `ODE.markus_yamabe_prod_real`.
4. **Global planar Hurwitz injectivity without an equilibrium and equilibrium uniqueness**:
   `ODE.injective_of_isHurwitzStable_two` and `ODE.eq_iff_of_markus_yamabe_two`.

## Main declarations

* `ODE.fessler_gutierrez_glutsyuk_markus_yamabe_two`
* `ODE.exists_globalForwardODESol_of_markus_yamabe_two`,
  `ODE.isGloballyAsymptoticallyStableIn_of_markus_yamabe_two`,
  `ODE.tendsto_of_isGlobalForwardODESol_of_markus_yamabe_two`
* `ODE.markus_yamabe_two_of_trace_neg_det_pos`,
  `ODE.markus_yamabe_euclidean_fin_two`, `ODE.markus_yamabe_euclidean_fin_two_zero`,
  `ODE.markus_yamabe_prod_real`
* `ODE.injective_of_isHurwitzStable_two`, `ODE.eq_iff_of_markus_yamabe_two`

## References

* Cheng Zhao, Lei Guo, *Towards a Theoretical Foundation of PID Control for Uncertain Nonlinear
  Systems*, arXiv:2010.06864 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Topology

namespace ODE

/-- **Planar Markus–Yamabe Global Stability Theorem** (A. A. Glutsyuk, *Uspekhi Mat. Nauk* 49
(1994), no. 3, 183–184; R. Feßler, *Ann. Polon. Math.* 62 (1995), 45–74; C. Gutiérrez, *Ann. Inst.
H. Poincaré Anal. Non Linéaire* 12 (1995), 627–671; conjectured by L. Markus and H. Yamabe, *Osaka
Math. J.* 12 (1960), 305–317): if `E` is a two-dimensional real normed space, `f : E → E` is `C¹`
with an equilibrium `f x_star = 0`, and `fderiv ℝ f x` is Hurwitz stable at every `x : E`, then
every initial state `x₀ : E` admits a global forward ODE solution on `[0, ∞)` and `x_star` is
globally asymptotically stable in `Set.univ` for `f`. -/
megatheorem fessler_gutierrez_glutsyuk_markus_yamabe_two
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 2)
    {f : E → E} {x_star : E}
    (hf : ContDiff ℝ 1 f) (hf_eq : f x_star = 0)
    (hhurw : ∀ x : E, (fderiv ℝ f x).IsHurwitzStable) :
    (∀ x₀ : E, ∃ x : ℝ → E, IsGlobalForwardODESol f Set.univ x₀ x) ∧
      IsGloballyAsymptoticallyStableIn f Set.univ x_star

/-- **Global forward existence and uniqueness on `[0, ∞)`** for a `C¹` everywhere-Hurwitz planar
vector field `f` possessing an equilibrium `f x_star = 0`. -/
@[megatheorem_corollary]
theorem exists_globalForwardODESol_of_markus_yamabe_two
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 2)
    {f : E → E} {x_star : E}
    (hf : ContDiff ℝ 1 f) (hf_eq : f x_star = 0)
    (hhurw : ∀ x : E, (fderiv ℝ f x).IsHurwitzStable) (x₀ : E) :
    ∃ x : ℝ → E, IsGlobalForwardODESol f Set.univ x₀ x ∧
      ∀ y : ℝ → E, IsGlobalForwardODESol f Set.univ x₀ y → EqOn y x (Ici 0) := by
  obtain ⟨x, hx⟩ := (fessler_gutierrez_glutsyuk_markus_yamabe_two hdim hf hf_eq hhurw).1 x₀
  have hlip : LocallyLipschitzOn Set.univ f := fun _ _ ↦
    let ⟨K, U, hU, hK⟩ := hf.contDiffAt.exists_lipschitzOnWith
    ⟨K, U, nhdsWithin_le_nhds hU, hK⟩
  exact ⟨x, hx, fun y hy ↦ eqOn_Ici_of_locallyLipschitzOn hlip hy hx⟩

/-- **Global asymptotic stability in `Set.univ`** of the equilibrium `x_star` for a `C¹`
everywhere-Hurwitz planar vector field `f`. -/
@[megatheorem_corollary]
theorem isGloballyAsymptoticallyStableIn_of_markus_yamabe_two
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 2)
    {f : E → E} {x_star : E}
    (hf : ContDiff ℝ 1 f) (hf_eq : f x_star = 0)
    (hhurw : ∀ x : E, (fderiv ℝ f x).IsHurwitzStable) :
    IsGloballyAsymptoticallyStableIn f Set.univ x_star :=
  (fessler_gutierrez_glutsyuk_markus_yamabe_two hdim hf hf_eq hhurw).2

/-- Every global forward ODE solution `x` of a `C¹` everywhere-Hurwitz planar vector field `f` with
equilibrium `f x_star = 0` converges to `x_star` as `t → +∞`. -/
@[megatheorem_corollary]
theorem tendsto_of_isGlobalForwardODESol_of_markus_yamabe_two
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 2)
    {f : E → E} {x_star x₀ : E} {x : ℝ → E}
    (hf : ContDiff ℝ 1 f) (hf_eq : f x_star = 0)
    (hhurw : ∀ x : E, (fderiv ℝ f x).IsHurwitzStable)
    (hx : IsGlobalForwardODESol f Set.univ x₀ x) :
    Tendsto x atTop (𝓝 x_star) :=
  (isGloballyAsymptoticallyStableIn_of_markus_yamabe_two hdim hf hf_eq hhurw).2.2 x
    (by rwa [hx.apply_zero]) (mem_univ _)

/-- **Coordinate-free planar Markus–Yamabe theorem (trace-determinant form)**: if
`Module.finrank ℝ E = 2`, `f : E → E` is `C¹` with `f x_star = 0`, and at every `x : E` one has
`LinearMap.trace ℝ E (fderiv ℝ f x).toLinearMap < 0` and
`0 < LinearMap.det (fderiv ℝ f x).toLinearMap`, then every initial state admits a global forward
solution and `x_star` is globally asymptotically stable in `Set.univ`. -/
@[megatheorem_corollary]
theorem markus_yamabe_two_of_trace_neg_det_pos
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 2)
    {f : E → E} {x_star : E}
    (hf : ContDiff ℝ 1 f) (hf_eq : f x_star = 0)
    (htr : ∀ x : E, LinearMap.trace ℝ E (fderiv ℝ f x).toLinearMap < 0)
    (hdet : ∀ x : E, 0 < LinearMap.det (fderiv ℝ f x).toLinearMap) :
    (∀ x₀ : E, ∃ x : ℝ → E, IsGlobalForwardODESol f Set.univ x₀ x) ∧
      IsGloballyAsymptoticallyStableIn f Set.univ x_star :=
  fessler_gutierrez_glutsyuk_markus_yamabe_two hdim hf hf_eq fun x ↦
    (ContinuousLinearMap.isHurwitzStable_iff_trace_neg_and_det_pos hdim (fderiv ℝ f x)).mpr
      ⟨htr x, hdet x⟩

/-- **Planar Markus–Yamabe theorem on `EuclideanSpace ℝ (Fin 2)`**. -/
@[megatheorem_corollary]
theorem markus_yamabe_euclidean_fin_two
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {x_star : EuclideanSpace ℝ (Fin 2)}
    (hf : ContDiff ℝ 1 f) (hf_eq : f x_star = 0)
    (hhurw : ∀ x : EuclideanSpace ℝ (Fin 2), (fderiv ℝ f x).IsHurwitzStable) :
    (∀ x₀ : EuclideanSpace ℝ (Fin 2), ∃ x : ℝ → EuclideanSpace ℝ (Fin 2),
      IsGlobalForwardODESol f Set.univ x₀ x) ∧
      IsGloballyAsymptoticallyStableIn f Set.univ x_star :=
  fessler_gutierrez_glutsyuk_markus_yamabe_two (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))
    hf hf_eq hhurw

/-- **Planar Markus–Yamabe theorem on `EuclideanSpace ℝ (Fin 2)` at `0` in matrix trace-determinant
form**: if `f 0 = 0` and the `2 × 2` Jacobian matrix of `f` in the standard orthonormal basis has
negative trace and positive determinant everywhere, then every initial state admits a global
forward ODE solution and `0` is globally asymptotically stable in `Set.univ`. -/
@[megatheorem_corollary]
theorem markus_yamabe_euclidean_fin_two_zero
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hf : ContDiff ℝ 1 f) (hf_zero : f 0 = 0)
    (htr : ∀ x : EuclideanSpace ℝ (Fin 2),
      (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (fderiv ℝ f x).toLinearMap).trace < 0)
    (hdet : ∀ x : EuclideanSpace ℝ (Fin 2),
      0 < (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (fderiv ℝ f x).toLinearMap).det) :
    (∀ x₀ : EuclideanSpace ℝ (Fin 2), ∃ x : ℝ → EuclideanSpace ℝ (Fin 2),
      IsGlobalForwardODESol f Set.univ x₀ x) ∧
      IsGloballyAsymptoticallyStableIn f Set.univ 0 :=
  markus_yamabe_euclidean_fin_two hf hf_zero fun x ↦
    (ContinuousLinearMap.isHurwitzStable_euclideanSpace_fin_two_iff (fderiv ℝ f x)).mpr
      ⟨htr x, hdet x⟩

/-- **Planar Markus–Yamabe theorem on `ℝ × ℝ`**. -/
@[megatheorem_corollary]
theorem markus_yamabe_prod_real
    {f : ℝ × ℝ → ℝ × ℝ} {x_star : ℝ × ℝ}
    (hf : ContDiff ℝ 1 f) (hf_eq : f x_star = 0)
    (hhurw : ∀ p : ℝ × ℝ, (fderiv ℝ f p).IsHurwitzStable) :
    (∀ p₀ : ℝ × ℝ, ∃ x : ℝ → ℝ × ℝ, IsGlobalForwardODESol f Set.univ p₀ x) ∧
      IsGloballyAsymptoticallyStableIn f Set.univ x_star :=
  fessler_gutierrez_glutsyuk_markus_yamabe_two
    (by simp [Module.finrank_prod]) hf hf_eq hhurw

/-- **Global planar Hurwitz injectivity**: on any two-dimensional real normed space `E`, every `C¹`
map `f : E → E` whose Fréchet derivative `fderiv ℝ f x` is Hurwitz stable at all `x : E` is
globally injective (without assuming `f` admits an equilibrium). -/
@[megatheorem_corollary]
theorem injective_of_isHurwitzStable_two
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 2)
    {f : E → E} (hf : ContDiff ℝ 1 f)
    (hhurw : ∀ x : E, (fderiv ℝ f x).IsHurwitzStable) :
    Function.Injective f := by
  intro x₁ x₂ hfx
  let g : E → E := fun x ↦ f x - f x₁
  have hg : ContDiff ℝ 1 g := hf.sub contDiff_const
  have hg₁ : g x₁ = 0 := sub_self (f x₁)
  have hg₂ : g x₂ = 0 := by dsimp [g]; rw [← hfx, sub_self]
  have hghurw : ∀ x : E, (fderiv ℝ g x).IsHurwitzStable := fun x ↦ by
    have hfd : HasFDerivAt g (fderiv ℝ f x) x :=
      ((hf.differentiable one_ne_zero x).hasFDerivAt).sub_const (f x₁)
    rw [hfd.fderiv]
    exact hhurw x
  have hc : IsGlobalForwardODESol g Set.univ x₂ (fun _ : ℝ ↦ x₂) :=
    ⟨rfl, fun _ _ ↦ mem_univ _, fun t _ ↦ by
      rw [hg₂]
      exact (hasDerivAt_const t x₂).hasDerivWithinAt⟩
  have hlim : Tendsto (fun _ : ℝ ↦ x₂) atTop (𝓝 x₁) :=
    tendsto_of_isGlobalForwardODESol_of_markus_yamabe_two hdim hg hg₁ hghurw hc
  exact (tendsto_nhds_unique tendsto_const_nhds hlim).symm

/-- **Uniqueness of equilibrium for everywhere-Hurwitz `C¹` planar vector fields**: if
`Module.finrank ℝ E = 2`, `f : E → E` is `C¹` with `f x_star = 0`, and `fderiv ℝ f x` is Hurwitz
stable for all `x : E`, then `f x = 0 ↔ x = x_star`. -/
@[megatheorem_corollary]
theorem eq_iff_of_markus_yamabe_two
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 2)
    {f : E → E} {x_star : E}
    (hf : ContDiff ℝ 1 f) (hf_eq : f x_star = 0)
    (hhurw : ∀ x : E, (fderiv ℝ f x).IsHurwitzStable) (x : E) :
    f x = 0 ↔ x = x_star :=
  ⟨fun hx ↦ injective_of_isHurwitzStable_two hdim hf hhurw (hx.trans hf_eq.symm),
   fun h ↦ h ▸ hf_eq⟩

end ODE
