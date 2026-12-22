module

public import PaperLib.Geometry.Diffeology.Basic
public import PaperLib.Geometry.Diffeology.DifferentialForm
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic

import TauCeti.Analysis.Calculus.DifferentialForm.Regularity

/-!
# De Rham Cohomology of Diffeological Spaces

This module develops the exterior calculus and De Rham cohomology of diffeological spaces on top of
`PaperLib.Geometry.Diffeology.Basic` and `PaperLib.Geometry.Diffeology.DifferentialForm`:

1. **Diffeomorphism pullback isomorphism**: every diffeomorphism $e : X \simeq_d Y$ induces an
   $\mathbb{R}$-linear equivalence $e^* : \Omega^k(Y; V) \simeq_{\mathbb{R}} \Omega^k(X; V)$ with
   inverse $(e^{-1})^*$.
2. **Identification of $0$-forms with smooth maps**: evaluation on constant $0$-dimensional plots
   defines a canonical $\mathbb{R}$-linear equivalence
   $\Omega^0(X; V) \simeq_{\mathbb{R}} C^\infty(X, V)$ (`DifferentialForm.zeroFormLinearEquiv`).
3. **Exterior derivative, closed and exact forms, and De Rham cohomology**: plotwise exterior
   differentiation $d : \Omega^k(X; V) \to \Omega^{k+1}(X; V)$ commutes with pullback along smooth
   maps and satisfies $d^2 = 0$, yielding the submodules of closed forms $Z^k_{\mathrm{dR}}(X; V)$
   and exact forms $B^k_{\mathrm{dR}}(X; V) \subseteq Z^k_{\mathrm{dR}}(X; V)$, the quotient De Rham
   cohomology spaces $H^k_{\mathrm{dR}}(X; V)$, contravariant functoriality $H^k_{\mathrm{dR}}(f)$,
   and diffeomorphism invariance.
4. **Explicit witnesses on $\mathbb{R}$**: $d(\mathrm{id}_{\mathbb{R}}) = dx$, separating closed
   from non-closed $0$-forms and exact from non-exact closed forms, and witnessing
   `Nontrivial (DeRhamCohomology 0 ℝ ℝ)`.

## Main declarations

- `Diffeology.DDiffeomorph.differentialFormPullback`: $\mathbb{R}$-linear isomorphism
  $\Omega^k(Y; V) \simeq_{\mathbb{R}} \Omega^k(X; V)$ induced by a diffeomorphism $X \simeq_d Y$.
- `Diffeology.DifferentialForm.ofDSmoothMap`,
  `Diffeology.DifferentialForm.zeroFormLinearEquiv`: canonical $\mathbb{R}$-linear equivalence
  $\Omega^0(X; V) \simeq_{\mathbb{R}} C^\infty(X, V)$.
- `Diffeology.DifferentialForm.extDeriv`: plotwise exterior derivative
  $d : \Omega^k(X; V) \to_{\mathbb{R}} \Omega^{k+1}(X; V)$.
- `Diffeology.DifferentialForm.closedForms`, `Diffeology.DifferentialForm.exactForms`,
  `Diffeology.DifferentialForm.exactForms_le_closedForms`: De Rham cocycle and coboundary
  submodules.
- `Diffeology.DeRhamCohomology`, `Diffeology.RealDeRhamCohomology`,
  `Diffeology.DeRhamCohomology.mk`, `Diffeology.DeRhamCohomology.map`,
  `Diffeology.DDiffeomorph.deRhamCohomologyLinearEquiv`: De Rham cohomology space
  $H^k_{\mathrm{dR}}(X; V)$, contravariant functoriality, and diffeomorphism invariance.
-/

@[expose] public section

noncomputable section

namespace Diffeology

local macro:max "𝔼" noWs n:superscript(term) : term =>
  `(EuclideanSpace ℝ (Fin $(⟨n.raw[0]⟩)))

open Function Set ContDiff
open scoped Topology

/-! ### 1. Diffeomorphism pullback isomorphism on `k`-forms -/

namespace DDiffeomorph

section Pullback

variable {k : ℕ} {X Y V : Type*} [DiffeologicalSpace X] [DiffeologicalSpace Y]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Every diffeomorphism `e : X ≃ᵈ Y` induces a canonical `ℝ`-linear equivalence
`e* : Ω^k(Y; V) ≃ₗ[ℝ] Ω^k(X; V)` on differential `k`-forms with inverse `(e.symm)*`. -/
def differentialFormPullback (e : X ≃ᵈ Y) :
    DifferentialForm k Y V ≃ₗ[ℝ] DifferentialForm k X V :=
  LinearEquiv.ofLinearMap
    (DifferentialForm.pullback e.dSmooth)
    (DifferentialForm.pullback e.dSmooth_symm)
    (by
      ext α n p hp z v
      have hcomp : ⇑e.symm ∘ (⇑e ∘ p) = p := funext fun w ↦ e.symm_apply_apply (p w)
      simp only [LinearMap.comp_apply, DifferentialForm.pullback_evalPlot, LinearMap.id_apply]
      rw [α.evalPlot_congr (hp₂ := hp) hcomp])
    (by
      ext α n p hp z v
      have hcomp : ⇑e ∘ (⇑e.symm ∘ p) = p := funext fun w ↦ e.apply_symm_apply (p w)
      simp only [LinearMap.comp_apply, DifferentialForm.pullback_evalPlot, LinearMap.id_apply]
      rw [α.evalPlot_congr (hp₂ := hp) hcomp])

/-- The underlying linear map of `e.differentialFormPullback` is `DifferentialForm.pullback`. -/
theorem differentialFormPullback_def (e : X ≃ᵈ Y) :
    (e.differentialFormPullback : DifferentialForm k Y V ≃ₗ[ℝ] _).toLinearMap =
      DifferentialForm.pullback e.dSmooth :=
  rfl

/-- Applying `e.differentialFormPullback` pulls back a differential `k`-form along `e`. -/
@[simp, grind =]
theorem differentialFormPullback_apply (e : X ≃ᵈ Y) (α : DifferentialForm k Y V) :
    e.differentialFormPullback α = DifferentialForm.pullback e.dSmooth α :=
  rfl

/-- Applying `e.differentialFormPullback.symm` pulls back a differential `k`-form along `e.symm`. -/
@[simp, grind =]
theorem differentialFormPullback_symm_apply (e : X ≃ᵈ Y) (α : DifferentialForm k X V) :
    e.differentialFormPullback.symm α = DifferentialForm.pullback e.dSmooth_symm α :=
  rfl

/-- Symmetry of diffeomorphism pullback on `k`-forms agrees with `(e.symm)*`. -/
theorem differentialFormPullback_symm (e : X ≃ᵈ Y) :
    (e.differentialFormPullback (k := k) (V := V)).symm = e.symm.differentialFormPullback :=
  rfl

/-- Pullback on `k`-forms along the identity diffeomorphism is the identity linear equivalence. -/
@[simp, grind =]
theorem differentialFormPullback_refl :
    (DDiffeomorph.refl X).differentialFormPullback (k := k) (V := V) =
      LinearEquiv.refl ℝ (DifferentialForm k X V) := by
  ext α n p hp z v
  simp only [differentialFormPullback_apply, DifferentialForm.pullback_evalPlot,
    LinearEquiv.refl_apply]
  have hcomp : ⇑(DDiffeomorph.refl X) ∘ p = p := funext fun w ↦ DDiffeomorph.refl_apply (p w)
  rw [α.evalPlot_congr (hp₂ := hp) hcomp]

/-- Pullback on `k`-forms is contravariantly functorial under composition of diffeomorphisms. -/
@[simp, grind =]
theorem differentialFormPullback_trans {Z : Type*} [DiffeologicalSpace Z]
    (e₁ : X ≃ᵈ Y) (e₂ : Y ≃ᵈ Z) :
    (e₁.trans e₂).differentialFormPullback (k := k) (V := V) =
      e₂.differentialFormPullback.trans e₁.differentialFormPullback := by
  ext α n p hp z v
  simp only [differentialFormPullback_apply, LinearEquiv.trans_apply,
    DifferentialForm.pullback_evalPlot]
  have hcomp : ⇑(e₁.trans e₂) ∘ p = ⇑e₂ ∘ (⇑e₁ ∘ p) :=
    funext fun w ↦ e₁.trans_apply e₂ (p w)
  rw [α.evalPlot_congr (hp₂ := (hp.dSmooth_comp e₁.dSmooth).dSmooth_comp e₂.dSmooth) hcomp]

end Pullback

end DDiffeomorph

/-! ### 2. Identification of `0`-forms with smooth maps -/

namespace DifferentialForm

section ZeroFormsPointwise

variable {X V : Type*} [DiffeologicalSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Every `0`-form `α` evaluated on an `n`-dimensional plot `p` at `z : 𝔼ⁿ` agrees with its value
on the constant `0`-dimensional plot `fun _ : 𝔼⁰ ↦ p z` at `0 : 𝔼⁰`. -/
theorem evalPlot_zero_eq_const (α : DifferentialForm 0 X V) {n : ℕ}
    (p : 𝔼ⁿ → X) (hp : IsPlot p) (z : 𝔼ⁿ) :
    α.evalPlot p hp z ![] = α.evalPlot (fun _ : 𝔼⁰ ↦ p z) isPlot_const 0 ![] := by
  have hconst : p ∘ (fun _ : 𝔼⁰ ↦ z) = fun _ : 𝔼⁰ ↦ p z := rfl
  have hrep := α.evalPlot_reparam_apply p hp (fun _ : 𝔼⁰ ↦ z) contDiff_const 0 ![]
  rw [α.evalPlot_congr (hp₂ := isPlot_const) hconst] at hrep
  exact (congr_arg (α.evalPlot p hp z) (Subsingleton.elim ![] _)).trans hrep.symm

end ZeroFormsPointwise

section OfDSmoothMap

variable {X V : Type*} [DiffeologicalSpace X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [DiffeologicalSpace V] [IsContDiffCompatible V]

/-- Construct a differential `0`-form on `X` from a bundled smooth map `f : DSmoothMap X V` by
assigning to each plot `p : 𝔼ⁿ → X` the smooth `0`-form `z ↦ constOfIsEmpty (f (p z))`. -/
def ofDSmoothMap (f : DSmoothMap X V) : DifferentialForm 0 X V where
  evalPlot p _ z := ContinuousAlternatingMap.constOfIsEmpty ℝ _ (Fin 0) (f (p z))
  contDiff_evalPlot p hp := by
    change ContDiff ℝ ∞
      (⇑(ContinuousAlternatingMap.constOfIsEmptyLIE ℝ _ V (Fin 0)) ∘ (⇑f ∘ p))
    exact (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ _ V (Fin 0)).contDiff.comp
      (hp.dSmooth_comp f.dSmooth).contDiff
  evalPlot_reparam _ _ _ _ _ := by
    ext v
    simp

/-- Definitional formula for `(ofDSmoothMap f).evalPlot p hp`. -/
theorem ofDSmoothMap_def (f : DSmoothMap X V) {n : ℕ} (p : 𝔼ⁿ → X) (hp : IsPlot p) :
    (ofDSmoothMap f).evalPlot p hp =
      fun z ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ 𝔼ⁿ (Fin 0) (f (p z)) := rfl

/-- Pointwise plot evaluation of `ofDSmoothMap f`. -/
@[simp, grind =]
theorem ofDSmoothMap_evalPlot (f : DSmoothMap X V) {n : ℕ} (p : 𝔼ⁿ → X) (hp : IsPlot p) (z : 𝔼ⁿ) :
    (ofDSmoothMap f).evalPlot p hp z =
      ContinuousAlternatingMap.constOfIsEmpty ℝ 𝔼ⁿ (Fin 0) (f (p z)) :=
  rfl

private lemma dSmooth_evalPlot_const_zero (α : DifferentialForm 0 X V) :
    DSmooth (fun x : X ↦ α.evalPlot (fun _ : 𝔼⁰ ↦ x) isPlot_const 0 ![]) := fun n p hp ↦ by
  have heq : (fun x ↦ α.evalPlot (fun _ : 𝔼⁰ ↦ x) isPlot_const 0 ![]) ∘ p =
      ⇑(ContinuousAlternatingMap.constOfIsEmptyLIE ℝ 𝔼ⁿ V (Fin 0)).symm ∘ α.evalPlot p hp := by
    ext z
    simp only [Function.comp_apply, ContinuousAlternatingMap.constOfIsEmptyLIE_symm_apply,
      ← α.evalPlot_zero_eq_const p hp z]
    exact congr_arg (α.evalPlot p hp z) (Subsingleton.elim ![] 0)
  rw [heq]
  exact ((ContinuousAlternatingMap.constOfIsEmptyLIE ℝ 𝔼ⁿ V (Fin 0)).symm.contDiff.comp
    (α.contDiff_evalPlot p hp)).isPlot

end OfDSmoothMap

/-- **Identification of `0`-forms with smooth functions**: evaluation on constant `0`-dimensional
plots defines a canonical `ℝ`-linear equivalence `Ω^0(X; V) ≃ₗ[ℝ] DSmoothMap X V`. -/
def zeroFormLinearEquiv (X V : Type*) [DiffeologicalSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [DiffeologicalSpace V] [IsContDiffCompatible V] :
    DifferentialForm 0 X V ≃ₗ[ℝ] DSmoothMap X V where
  toFun α := ⟨fun x ↦ α.evalPlot (fun _ : 𝔼⁰ ↦ x) isPlot_const 0 ![],
    by exact dSmooth_evalPlot_const_zero α⟩
  invFun := ofDSmoothMap
  left_inv α := by
    ext n p hp z v
    rw [Subsingleton.elim v ![]]
    simp [ofDSmoothMap_evalPlot, α.evalPlot_zero_eq_const p hp z]
  right_inv f := by
    ext x
    simp [ofDSmoothMap_evalPlot]
  map_add' _ _ := by
    ext x
    simp
  map_smul' _ _ := by
    ext x
    simp

section ZeroFormSimp

variable {X V : Type*} [DiffeologicalSpace X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [DiffeologicalSpace V] [IsContDiffCompatible V]

/-- Underlying function of `zeroFormLinearEquiv X V α`. -/
theorem zeroFormLinearEquiv_def (α : DifferentialForm 0 X V) :
    ⇑(zeroFormLinearEquiv X V α) =
      fun x ↦ α.evalPlot (fun _ : 𝔼⁰ ↦ x) isPlot_const 0 ![] :=
  rfl

/-- Applying `zeroFormLinearEquiv X V α` at `x` evaluates `α` on the constant `0`-plot at `x`. -/
@[simp, grind =]
theorem zeroFormLinearEquiv_apply (α : DifferentialForm 0 X V) (x : X) :
    zeroFormLinearEquiv X V α x = α.evalPlot (fun _ : 𝔼⁰ ↦ x) isPlot_const 0 ![] :=
  rfl

/-- Pointwise plot evaluation of `(zeroFormLinearEquiv X V).symm f`. -/
@[simp, grind =]
theorem zeroFormLinearEquiv_symm_evalPlot (f : DSmoothMap X V)
    {n : ℕ} (p : 𝔼ⁿ → X) (hp : IsPlot p) (z : 𝔼ⁿ) :
    ((zeroFormLinearEquiv X V).symm f).evalPlot p hp z =
      ContinuousAlternatingMap.constOfIsEmpty ℝ 𝔼ⁿ (Fin 0) (f (p z)) :=
  rfl

/-- The inverse of `zeroFormLinearEquiv` is `ofDSmoothMap`. -/
theorem zeroFormLinearEquiv_symm_eq_ofDSmoothMap (f : DSmoothMap X V) :
    (zeroFormLinearEquiv X V).symm f = ofDSmoothMap f :=
  rfl

end ZeroFormSimp

/-! ### 3. Exterior derivative, closed and exact forms, and naturality -/

section ExtDeriv

variable {k : ℕ} {X V : Type*} [DiffeologicalSpace X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The exterior derivative $d : \Omega^k(X; V) \to \Omega^{k+1}(X; V)$ on a diffeological space
`X`, defined plotwise by applying the classical exterior derivative on `𝔼ⁿ`. -/
def extDeriv : DifferentialForm k X V →ₗ[ℝ] DifferentialForm (k + 1) X V where
  toFun α :=
    { evalPlot := fun p hp ↦ _root_.extDeriv (α.evalPlot p hp)
      contDiff_evalPlot := fun p hp ↦ by
        exact TauCeti.contDiff_extDeriv (α.contDiff_evalPlot p hp)
          (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)
      evalPlot_reparam := fun p hp f hf z ↦ by
        have hfun : α.evalPlot (p ∘ f) (isPlot_reparam hp hf) =
            fun y ↦ (α.evalPlot p hp (f y)).compContinuousLinearMap (fderiv ℝ f y) :=
          funext (α.evalPlot_reparam p hp f hf)
        rw [hfun]
        exact _root_.extDeriv_pullback
          ((α.contDiff_evalPlot p hp).differentiable (by simp) (f z))
          hf.contDiffAt
          (by simp : minSmoothness ℝ 2 ≤ (∞ : WithTop ℕ∞)) }
  map_add' α₁ α₂ := by
    ext n p hp z v
    simp only [add_evalPlot]
    rw [_root_.extDeriv_add
      ((α₁.contDiff_evalPlot p hp).differentiable (by simp) z)
      ((α₂.contDiff_evalPlot p hp).differentiable (by simp) z)]
    rfl
  map_smul' c α := by
    ext n p hp z v
    simp only [smul_evalPlot, RingHom.id_apply]
    rw [_root_.extDeriv_smul c (α.evalPlot p hp)]
    rfl

/-- Plotwise evaluation of `extDeriv α` applies the classical exterior derivative on `𝔼ⁿ`. -/
@[simp, grind =]
theorem extDeriv_evalPlot (α : DifferentialForm k X V) {n : ℕ} (p : 𝔼ⁿ → X) (hp : IsPlot p) :
    (extDeriv α).evalPlot p hp = _root_.extDeriv (α.evalPlot p hp) :=
  rfl

/-- **Nilpotency of the exterior derivative ($d^2 = 0$)**: for every differential `k`-form `α`,
`extDeriv (extDeriv α) = 0`. -/
@[simp]
theorem extDeriv_extDeriv (α : DifferentialForm k X V) :
    extDeriv (extDeriv α) = 0 := by
  ext n p hp z v
  simp only [extDeriv_evalPlot, zero_evalPlot]
  rw [_root_.extDeriv_extDeriv (α.contDiff_evalPlot p hp)
    (by simp : minSmoothness ℝ 2 ≤ (∞ : WithTop ℕ∞))]

/-- Operator form of $d^2 = 0$: `extDeriv.comp extDeriv = 0`. -/
@[simp]
theorem extDeriv_comp_extDeriv :
    (extDeriv (k := k + 1) (X := X) (V := V)).comp extDeriv = 0 := by
  ext α : 1
  exact extDeriv_extDeriv α

end ExtDeriv

section ExtDerivPullback

variable {k : ℕ} {X Y V : Type*} [DiffeologicalSpace X] [DiffeologicalSpace Y]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Naturality of the exterior derivative under pullback**: $f^*(d\alpha) = d(f^*\alpha)$ for
every smooth map $f : X \to Y$. -/
theorem pullback_extDeriv {f : X → Y} (hf : DSmooth f) (α : DifferentialForm k Y V) :
    pullback hf (extDeriv α) = extDeriv (pullback hf α) := by
  ext n p hp z v
  simp only [pullback_evalPlot, extDeriv_evalPlot]

/-- Linear-map form of naturality: `(pullback hf).comp extDeriv = extDeriv.comp (pullback hf)`. -/
theorem pullback_comp_extDeriv {f : X → Y} (hf : DSmooth f) :
    (pullback (k := k + 1) (V := V) hf).comp extDeriv = extDeriv.comp (pullback hf) := by
  ext α : 1
  exact pullback_extDeriv hf α

end ExtDerivPullback

section ClosedAndExact

/-- The submodule $Z^k_{\mathrm{dR}}(X; V) = \ker(d)$ of closed differential `k`-forms (De Rham
`k`-cocycles) on `X`. -/
def closedForms (k : ℕ) (X V : Type*) [DiffeologicalSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] : Submodule ℝ (DifferentialForm k X V) :=
  LinearMap.ker extDeriv

/-- Definitional unfolding of `closedForms k X V` as `LinearMap.ker extDeriv`. -/
theorem closedForms_def (k : ℕ) (X V : Type*) [DiffeologicalSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] :
    closedForms k X V = LinearMap.ker extDeriv :=
  rfl

/-- The submodule $B^k_{\mathrm{dR}}(X; V)$ of exact differential `k`-forms (De Rham
`k`-coboundaries) on `X`: $\{0\}$ in degree `0` and $\mathrm{im}(d)$ in degree `k + 1`. -/
def exactForms : (k : ℕ) → (X V : Type*) → [DiffeologicalSpace X] →
    [NormedAddCommGroup V] → [NormedSpace ℝ V] → Submodule ℝ (DifferentialForm k X V)
  | 0, _, _, _, _, _ => ⊥
  | k + 1, X, V, _, _, _ => LinearMap.range (extDeriv (k := k) (X := X) (V := V))

/-- In degree `0`, the exact `0`-forms are `{0}`. -/
theorem exactForms_zero (X V : Type*) [DiffeologicalSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] :
    exactForms 0 X V = ⊥ :=
  rfl

/-- In degree `k + 1`, the exact forms are the range of `extDeriv` in degree `k`. -/
theorem exactForms_succ (k : ℕ) (X V : Type*) [DiffeologicalSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] :
    exactForms (k + 1) X V = LinearMap.range (extDeriv (k := k) (X := X) (V := V)) :=
  rfl

section ClosedExactMembership

variable {k : ℕ} {X V : Type*} [DiffeologicalSpace X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A differential `k`-form is closed if and only if its exterior derivative vanishes. -/
@[simp, grind =]
theorem mem_closedForms_iff {α : DifferentialForm k X V} :
    α ∈ closedForms k X V ↔ extDeriv α = 0 :=
  Iff.rfl

/-- A differential `0`-form is exact if and only if it is `0`. -/
@[simp, grind =]
theorem mem_exactForms_zero_iff {α : DifferentialForm 0 X V} :
    α ∈ exactForms 0 X V ↔ α = 0 :=
  Submodule.mem_bot ℝ

/-- A differential `(k + 1)`-form is exact if and only if it equals `extDeriv η` for some
`k`-form `η`. -/
@[simp, grind =]
theorem mem_exactForms_succ_iff {α : DifferentialForm (k + 1) X V} :
    α ∈ exactForms (k + 1) X V ↔ ∃ η : DifferentialForm k X V, extDeriv η = α :=
  LinearMap.mem_range

/-- The exterior derivative of any `k`-form is exact. -/
theorem extDeriv_mem_exactForms (α : DifferentialForm k X V) :
    extDeriv α ∈ exactForms (k + 1) X V :=
  ⟨α, rfl⟩

/-- The exterior derivative of any `k`-form is closed. -/
theorem extDeriv_mem_closedForms (α : DifferentialForm k X V) :
    extDeriv α ∈ closedForms (k + 1) X V := by
  rw [mem_closedForms_iff, extDeriv_extDeriv]

end ClosedExactMembership

/-- Every exact differential `k`-form is closed:
$B^k_{\mathrm{dR}}(X; V) \subseteq Z^k_{\mathrm{dR}}(X; V)$. -/
theorem exactForms_le_closedForms (k : ℕ) (X V : Type*) [DiffeologicalSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] :
    exactForms k X V ≤ closedForms k X V := by
  cases k with
  | zero => exact bot_le
  | succ k =>
    rintro _ ⟨η, rfl⟩
    exact extDeriv_mem_closedForms η

section ClosedExactPullback

variable {k : ℕ} {X Y V : Type*} [DiffeologicalSpace X] [DiffeologicalSpace Y]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Pullback along a smooth map preserves closed differential `k`-forms. -/
theorem pullback_mem_closedForms {f : X → Y} (hf : DSmooth f) {α : DifferentialForm k Y V}
    (hα : α ∈ closedForms k Y V) :
    pullback hf α ∈ closedForms k X V := by
  rw [mem_closedForms_iff] at hα ⊢
  rw [← pullback_extDeriv, hα, map_zero]

/-- Pullback along a smooth map preserves exact differential `k`-forms. -/
theorem pullback_mem_exactForms {f : X → Y} (hf : DSmooth f) {α : DifferentialForm k Y V}
    (hα : α ∈ exactForms k Y V) :
    pullback hf α ∈ exactForms k X V := by
  cases k with
  | zero =>
    rw [mem_exactForms_zero_iff] at hα ⊢
    rw [hα, map_zero]
  | succ k =>
    rw [mem_exactForms_succ_iff] at hα ⊢
    obtain ⟨η, rfl⟩ := hα
    exact ⟨pullback hf η, (pullback_extDeriv hf η).symm⟩

end ClosedExactPullback

end ClosedAndExact

end DifferentialForm

/-! ### 4. De Rham cohomology, functoriality, and diffeomorphism invariance -/

/-- The `k`-th De Rham cohomology space $H^k_{\mathrm{dR}}(X; V) =
Z^k_{\mathrm{dR}}(X; V) / B^k_{\mathrm{dR}}(X; V)$ of a diffeological space `X` with coefficients
in a real normed vector space `V`. -/
def DeRhamCohomology (k : ℕ) (X V : Type*) [DiffeologicalSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] : Type _ :=
  DifferentialForm.closedForms k X V ⧸
    (DifferentialForm.exactForms k X V).comap (DifferentialForm.closedForms k X V).subtype

/-- Definitional unfolding of `DeRhamCohomology k X V` as the quotient of closed `k`-forms by exact
`k`-forms. -/
theorem DeRhamCohomology_def (k : ℕ) (X V : Type*) [DiffeologicalSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] :
    DeRhamCohomology k X V =
      (DifferentialForm.closedForms k X V ⧸
        (DifferentialForm.exactForms k X V).comap (DifferentialForm.closedForms k X V).subtype) :=
  rfl

/-- Real-valued `k`-th De Rham cohomology $H^k_{\mathrm{dR}}(X) = H^k_{\mathrm{dR}}(X; \mathbb{R})$
of a diffeological space `X`. -/
abbrev RealDeRhamCohomology (k : ℕ) (X : Type*) [DiffeologicalSpace X] : Type _ :=
  DeRhamCohomology k X ℝ

namespace DeRhamCohomology

section Module

variable {k : ℕ} {X V : Type*} [DiffeologicalSpace X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Additive commutative group structure on $H^k_{\mathrm{dR}}(X; V)$. -/
instance instAddCommGroup : AddCommGroup (DeRhamCohomology k X V) :=
  inferInstanceAs
    (AddCommGroup (DifferentialForm.closedForms k X V ⧸
      (DifferentialForm.exactForms k X V).comap (DifferentialForm.closedForms k X V).subtype))

/-- Real vector space structure on $H^k_{\mathrm{dR}}(X; V)$. -/
instance instModule : Module ℝ (DeRhamCohomology k X V) :=
  inferInstanceAs
    (Module ℝ (DifferentialForm.closedForms k X V ⧸
      (DifferentialForm.exactForms k X V).comap (DifferentialForm.closedForms k X V).subtype))

/-- Canonical quotient projection $Z^k_{\mathrm{dR}}(X; V) \to_{\mathbb{R}} H^k_{\mathrm{dR}}(X; V)$
sending a closed `k`-form to its De Rham cohomology class. -/
def mk : DifferentialForm.closedForms k X V →ₗ[ℝ] DeRhamCohomology k X V :=
  Submodule.mkQ
    ((DifferentialForm.exactForms k X V).comap (DifferentialForm.closedForms k X V).subtype)

/-- Definitional unfolding of `DeRhamCohomology.mk` as `Submodule.mkQ`. -/
theorem mk_def :
    (mk : DifferentialForm.closedForms k X V →ₗ[ℝ] DeRhamCohomology k X V) =
      Submodule.mkQ
        ((DifferentialForm.exactForms k X V).comap (DifferentialForm.closedForms k X V).subtype) :=
  rfl

/-- Every De Rham cohomology class is represented by a closed `k`-form. -/
theorem mk_surjective : Function.Surjective (mk (k := k) (X := X) (V := V)) :=
  Submodule.mkQ_surjective _

/-- A closed `k`-form represents the zero De Rham cohomology class if and only if it is exact. -/
@[simp, grind =]
theorem mk_eq_zero_iff {α : DifferentialForm.closedForms k X V} :
    mk α = 0 ↔ (α : DifferentialForm k X V) ∈ DifferentialForm.exactForms k X V :=
  Submodule.Quotient.mk_eq_zero _

/-- Two closed `k`-forms represent the same De Rham cohomology class if and only if their
difference is exact. -/
theorem mk_eq_mk_iff {α₁ α₂ : DifferentialForm.closedForms k X V} :
    mk α₁ = mk α₂ ↔ (α₁ - α₂ : DifferentialForm k X V) ∈ DifferentialForm.exactForms k X V := by
  rw [← sub_eq_zero, ← map_sub, mk_eq_zero_iff, Submodule.coe_sub]

end Module

section Functoriality

variable {k : ℕ} {X Y V : Type*} [DiffeologicalSpace X] [DiffeologicalSpace Y]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Contravariant $\mathbb{R}$-linear map $H^k_{\mathrm{dR}}(f) : H^k_{\mathrm{dR}}(Y; V) \to
H^k_{\mathrm{dR}}(X; V)$ induced in De Rham cohomology by a smooth map $f : X \to Y$. -/
def map {f : X → Y} (hf : DSmooth f) :
    DeRhamCohomology k Y V →ₗ[ℝ] DeRhamCohomology k X V :=
  Submodule.mapQ
    ((DifferentialForm.exactForms k Y V).comap (DifferentialForm.closedForms k Y V).subtype)
    ((DifferentialForm.exactForms k X V).comap (DifferentialForm.closedForms k X V).subtype)
    (LinearMap.codRestrict (DifferentialForm.closedForms k X V)
      ((DifferentialForm.pullback hf).comp (DifferentialForm.closedForms k Y V).subtype)
      fun α ↦ DifferentialForm.pullback_mem_closedForms hf α.property)
    fun _ hα ↦ DifferentialForm.pullback_mem_exactForms hf hα

/-- Definitional unfolding of `DeRhamCohomology.map` as `Submodule.mapQ`. -/
theorem map_def {f : X → Y} (hf : DSmooth f) :
    map (k := k) (V := V) hf =
      Submodule.mapQ
        ((DifferentialForm.exactForms k Y V).comap (DifferentialForm.closedForms k Y V).subtype)
        ((DifferentialForm.exactForms k X V).comap (DifferentialForm.closedForms k X V).subtype)
        (LinearMap.codRestrict (DifferentialForm.closedForms k X V)
          ((DifferentialForm.pullback hf).comp (DifferentialForm.closedForms k Y V).subtype)
          fun α ↦ DifferentialForm.pullback_mem_closedForms hf α.property)
        fun _ hα ↦ DifferentialForm.pullback_mem_exactForms hf hα :=
  rfl

/-- Action of `DeRhamCohomology.map hf` on the cohomology class of a closed `k`-form. -/
@[simp, grind =]
theorem map_mk {f : X → Y} (hf : DSmooth f) (α : DifferentialForm.closedForms k Y V) :
    map hf (mk α) =
      mk ⟨DifferentialForm.pullback hf α,
        DifferentialForm.pullback_mem_closedForms hf α.property⟩ :=
  rfl

/-- Contravariant functoriality on the identity smooth map:
$H^k_{\mathrm{dR}}(\mathrm{id}_X) = \mathrm{id}$. -/
@[simp]
theorem map_id :
    map (k := k) (V := V) (dSmooth_id (X := X)) = LinearMap.id := by
  apply LinearMap.ext
  refine mk_surjective.forall.mpr fun α ↦ ?_
  simp

/-- Pointwise form of `DeRhamCohomology.map_id`. -/
theorem map_id_apply (c : DeRhamCohomology k X V) :
    map dSmooth_id c = c := by
  rw [map_id, LinearMap.id_apply]

/-- Contravariant functoriality under composition:
$H^k_{\mathrm{dR}}(g \circ f) = H^k_{\mathrm{dR}}(f) \circ H^k_{\mathrm{dR}}(g)$. -/
theorem map_comp {Z : Type*} [DiffeologicalSpace Z] {f : X → Y} {g : Y → Z}
    (hf : DSmooth f) (hg : DSmooth g) :
    map (k := k) (V := V) (hg.comp hf) = (map hf).comp (map hg) := by
  apply LinearMap.ext
  refine mk_surjective.forall.mpr fun α ↦ ?_
  rfl

/-- Pointwise form of `DeRhamCohomology.map_comp`. -/
theorem map_comp_apply {Z : Type*} [DiffeologicalSpace Z] {f : X → Y} {g : Y → Z}
    (hf : DSmooth f) (hg : DSmooth g) (c : DeRhamCohomology k Z V) :
    map (hg.comp hf) c = map hf (map hg c) := by
  rw [map_comp, LinearMap.comp_apply]

end Functoriality

end DeRhamCohomology

namespace DDiffeomorph

section DeRham

variable {k : ℕ} {X Y V : Type*} [DiffeologicalSpace X] [DiffeologicalSpace Y]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Diffeomorphism invariance of De Rham cohomology**: every diffeomorphism `e : X ≃ᵈ Y` induces a
canonical `ℝ`-linear isomorphism `H^k_dR(Y; V) ≃ₗ[ℝ] H^k_dR(X; V)` with inverse induced by
`e.symm`. -/
def deRhamCohomologyLinearEquiv (e : X ≃ᵈ Y) :
    DeRhamCohomology k Y V ≃ₗ[ℝ] DeRhamCohomology k X V :=
  LinearEquiv.ofLinearMap
    (DeRhamCohomology.map e.dSmooth)
    (DeRhamCohomology.map e.dSmooth_symm)
    (by
      apply LinearMap.ext
      refine DeRhamCohomology.mk_surjective.forall.mpr fun α ↦ ?_
      simp only [LinearMap.comp_apply, DeRhamCohomology.map_mk, LinearMap.id_apply]
      congr 1
      ext1
      change e.differentialFormPullback (e.differentialFormPullback.symm α.val) = α.val
      exact e.differentialFormPullback.apply_symm_apply α.val)
    (by
      apply LinearMap.ext
      refine DeRhamCohomology.mk_surjective.forall.mpr fun α ↦ ?_
      simp only [LinearMap.comp_apply, DeRhamCohomology.map_mk, LinearMap.id_apply]
      congr 1
      ext1
      change e.differentialFormPullback.symm (e.differentialFormPullback α.val) = α.val
      exact e.differentialFormPullback.symm_apply_apply α.val)

/-- The underlying linear map of `e.deRhamCohomologyLinearEquiv` is `DeRhamCohomology.map`. -/
theorem deRhamCohomologyLinearEquiv_def (e : X ≃ᵈ Y) :
    (e.deRhamCohomologyLinearEquiv : DeRhamCohomology k Y V ≃ₗ[ℝ] _).toLinearMap =
      DeRhamCohomology.map e.dSmooth :=
  rfl

/-- Applying `e.deRhamCohomologyLinearEquiv` acts by `DeRhamCohomology.map e.dSmooth`. -/
@[simp, grind =]
theorem deRhamCohomologyLinearEquiv_apply (e : X ≃ᵈ Y) (c : DeRhamCohomology k Y V) :
    e.deRhamCohomologyLinearEquiv c = DeRhamCohomology.map e.dSmooth c :=
  rfl

/-- Applying `e.deRhamCohomologyLinearEquiv.symm` acts by `DeRhamCohomology.map e.dSmooth_symm`. -/
@[simp, grind =]
theorem deRhamCohomologyLinearEquiv_symm_apply (e : X ≃ᵈ Y) (c : DeRhamCohomology k X V) :
    e.deRhamCohomologyLinearEquiv.symm c = DeRhamCohomology.map e.dSmooth_symm c :=
  rfl

/-- Symmetry of `deRhamCohomologyLinearEquiv` agrees with `e.symm.deRhamCohomologyLinearEquiv`. -/
theorem deRhamCohomologyLinearEquiv_symm (e : X ≃ᵈ Y) :
    (e.deRhamCohomologyLinearEquiv (k := k) (V := V)).symm = e.symm.deRhamCohomologyLinearEquiv :=
  rfl

/-- The De Rham cohomology equivalence induced by `DDiffeomorph.refl X` is the identity. -/
@[simp, grind =]
theorem deRhamCohomologyLinearEquiv_refl :
    (DDiffeomorph.refl X).deRhamCohomologyLinearEquiv (k := k) (V := V) =
      LinearEquiv.refl ℝ (DeRhamCohomology k X V) := by
  apply LinearEquiv.ext
  exact DeRhamCohomology.mk_surjective.forall.mpr fun _ ↦ rfl

/-- `deRhamCohomologyLinearEquiv` is contravariantly functorial under composition of
diffeomorphisms. -/
@[simp, grind =]
theorem deRhamCohomologyLinearEquiv_trans {Z : Type*} [DiffeologicalSpace Z]
    (e₁ : X ≃ᵈ Y) (e₂ : Y ≃ᵈ Z) :
    (e₁.trans e₂).deRhamCohomologyLinearEquiv (k := k) (V := V) =
      e₂.deRhamCohomologyLinearEquiv.trans e₁.deRhamCohomologyLinearEquiv := by
  apply LinearEquiv.ext
  exact DeRhamCohomology.mk_surjective.forall.mpr fun _ ↦ rfl

end DeRham

end DDiffeomorph

/-! ### 5. Non-vacuity and non-tautology witnesses on `ℝ` -/

section NonVacuity

namespace DifferentialForm

/-- The exterior derivative of the coordinate `0`-form `(zeroFormLinearEquiv ℝ ℝ).symm (.id ℝ)`
on `ℝ` is the canonical `1`-form `dx`. -/
@[simp]
theorem extDeriv_zeroFormLinearEquiv_symm_id :
    extDeriv ((zeroFormLinearEquiv ℝ ℝ).symm (DSmoothMap.id ℝ)) = dx := by
  ext n p hp z v
  have heval : ((zeroFormLinearEquiv ℝ ℝ).symm (DSmoothMap.id ℝ)).evalPlot p hp =
      fun w ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ 𝔼ⁿ (Fin 0) (p w) := by
    ext w u
    simp
  rw [extDeriv_evalPlot, heval, _root_.extDeriv_constOfIsEmpty p z, ← dx_evalPlot p hp z]

/-- Non-closed `0`-form witness: the coordinate `0`-form on `ℝ` is not closed. -/
theorem zeroFormLinearEquiv_symm_id_not_mem_closedForms :
    (zeroFormLinearEquiv ℝ ℝ).symm (DSmoothMap.id ℝ) ∉ closedForms 0 ℝ ℝ := by
  rw [mem_closedForms_iff, extDeriv_zeroFormLinearEquiv_symm_id]
  exact dx_ne_zero

/-- Exactness of `dx` on `ℝ`: the nonzero `1`-form `dx` lies in `exactForms 1 ℝ ℝ`. -/
theorem dx_mem_exactForms : dx ∈ exactForms 1 ℝ ℝ :=
  ⟨(zeroFormLinearEquiv ℝ ℝ).symm (DSmoothMap.id ℝ), extDeriv_zeroFormLinearEquiv_symm_id⟩

/-- Closedness of `dx` on `ℝ`: `dx` lies in `closedForms 1 ℝ ℝ`. -/
theorem dx_mem_closedForms : dx ∈ closedForms 1 ℝ ℝ :=
  exactForms_le_closedForms 1 ℝ ℝ dx_mem_exactForms

/-- Every constant `0`-form `(zeroFormLinearEquiv X V).symm (DSmoothMap.const X c)` has vanishing
exterior derivative. -/
@[simp]
theorem extDeriv_zeroFormLinearEquiv_symm_const {X V : Type*} [DiffeologicalSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [DiffeologicalSpace V] [IsContDiffCompatible V]
    (c : V) :
    extDeriv ((zeroFormLinearEquiv X V).symm (DSmoothMap.const X c)) = 0 := by
  ext n p hp z v
  have heval : ((zeroFormLinearEquiv X V).symm (DSmoothMap.const X c)).evalPlot p hp =
      fun _ ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ 𝔼ⁿ (Fin 0) c := by
    ext w u
    simp
  rw [extDeriv_evalPlot, heval, _root_.extDeriv_constOfIsEmpty (fun _ : 𝔼ⁿ ↦ c) z,
    fderiv_const_apply c]
  simp

/-- Every constant `0`-form `(zeroFormLinearEquiv X V).symm (DSmoothMap.const X c)` is closed. -/
theorem zeroFormLinearEquiv_symm_const_mem_closedForms {X V : Type*} [DiffeologicalSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [DiffeologicalSpace V] [IsContDiffCompatible V]
    (c : V) :
    (zeroFormLinearEquiv X V).symm (DSmoothMap.const X c) ∈ closedForms 0 X V := by
  rw [mem_closedForms_iff, extDeriv_zeroFormLinearEquiv_symm_const]

/-- Non-exact closed `0`-form witness: the constant `0`-form `1` on `ℝ` is not exact. -/
theorem zeroFormLinearEquiv_symm_const_one_not_mem_exactForms :
    (zeroFormLinearEquiv ℝ ℝ).symm (DSmoothMap.const ℝ (1 : ℝ)) ∉ exactForms 0 ℝ ℝ := by
  rw [mem_exactForms_zero_iff]
  intro h
  have h1 := congr_arg (fun α ↦ zeroFormLinearEquiv ℝ ℝ α 0) h
  simp at h1

end DifferentialForm

/-- Degree-zero real De Rham cohomology of `ℝ` is nontrivial. -/
scoped instance instNontrivialDeRhamCohomologyZeroReal : Nontrivial (DeRhamCohomology 0 ℝ ℝ) := by
  refine ⟨⟨DeRhamCohomology.mk
    ⟨(DifferentialForm.zeroFormLinearEquiv ℝ ℝ).symm (DSmoothMap.const ℝ (1 : ℝ)),
      DifferentialForm.zeroFormLinearEquiv_symm_const_mem_closedForms 1⟩, 0, ?_⟩⟩
  rw [ne_eq, DeRhamCohomology.mk_eq_zero_iff]
  exact DifferentialForm.zeroFormLinearEquiv_symm_const_one_not_mem_exactForms

end NonVacuity

end Diffeology
