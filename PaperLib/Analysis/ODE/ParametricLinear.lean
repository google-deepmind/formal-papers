module

public import PaperLib.Analysis.ODE.Wronskian
public import TauCeti.Analysis.Matrix.Normed

/-!
# Parametric Linear ODEs, Duhamel Fréchet Derivatives, and Matrix-Inverse Calculus

This module develops compact-interval clamping extensions for time-dependent generators, the exact
algebraic Duhamel perturbation identity for two-parameter Dyson propagators and left Dyson series in
a real Banach algebra, continuous and $C^1$ parameter dependence together with the exact
Duhamel integral representation of the Fréchet derivative, and Fréchet / $C^m$ inversion calculus
and open uniform-invertibility domains for square matrices.

## Main declarations

* `TauCeti.extendIcc`: constant clamping extension of a path `M : ℝ → β` from `[a, b]` to `ℝ` via
  `Set.projIcc`, with `TauCeti.extendIcc_def`, `TauCeti.extendIcc_apply`,
  `TauCeti.extendIcc_of_mem`, `TauCeti.continuous_extendIcc_of_continuousOn`,
  `TauCeti.continuousOn_extendIcc_prod`, `TauCeti.hasDerivAt_dysonSeriesLeft_extendIcc`,
  `TauCeti.hasDerivWithinAt_dysonSeriesLeft_extendIcc`,
  `TauCeti.hasDerivAt_linearPropagator_extendIcc_left`,
  `TauCeti.hasDerivWithinAt_linearPropagator_extendIcc_left`,
  `TauCeti.hasDerivAt_linearPropagator_extendIcc_right`, and
  `TauCeti.hasDerivWithinAt_linearPropagator_extendIcc_right`.
* `TauCeti.linearPropagator_sub_linearPropagator`, `TauCeti.dysonSeriesLeft_sub_dysonSeriesLeft`:
  exact algebraic Duhamel perturbation identities expressing the difference of two propagators or
  left Dyson series as an interval integral of the generator perturbation.
* `TauCeti.continuousOn_parametric_dysonSeries`,
  `TauCeti.continuousOn_parametric_dysonSeriesLeft`,
  `TauCeti.continuousOn_parametric_linearPropagator`,
  `TauCeti.continuousOn_parametric_dysonSeriesLeft_extendIcc`,
  `TauCeti.continuousOn_parametric_linearPropagator_extendIcc`: joint parameter-time continuity of
  Dyson propagators on arbitrary parameter subsets `U`.
* `TauCeti.linearPropagatorFDeriv`, `TauCeti.dysonLeftFDeriv`: operator-valued Duhamel integral
  giving the Fréchet derivative of `linearPropagator` and `dysonSeriesLeft` with respect to a
  Banach-space parameter, together with `TauCeti.linearPropagatorFDeriv_apply`,
  `TauCeti.dysonLeftFDeriv_apply`, `TauCeti.continuousOn_linearPropagatorFDeriv`,
  `TauCeti.continuousOn_dysonLeftFDeriv`, `TauCeti.hasFDerivAt_linearPropagator`,
  `TauCeti.hasFDerivAt_dysonSeriesLeft`, `TauCeti.contDiffOn_linearPropagator`,
  `TauCeti.contDiffOn_dysonSeriesLeft`, and their compact-interval `[a, b]`-restricted variants
  `TauCeti.hasFDerivAt_linearPropagator_extendIcc`,
  `TauCeti.contDiffOn_linearPropagator_extendIcc`,
  `TauCeti.hasFDerivAt_dysonSeriesLeft_extendIcc`, and
  `TauCeti.contDiffOn_dysonSeriesLeft_extendIcc`.
* `TauCeti.isOpen_setOf_forall_Icc_isUnit`, `Matrix.isOpen_setOf_forall_Icc_isUnit`,
  `Matrix.hasFDerivAt_inv_of_isUnit`, `Matrix.hasStrictFDerivAt_inv_of_isUnit`,
  `Matrix.contDiffAt_inv_of_isUnit`, `Matrix.contDiffOn_inv_isUnit`: openness of uniform
  invertibility over a compact time interval and Fréchet / $C^m$ calculus of matrix inversion.
* `Matrix.shearFinTwo`, `Matrix.dysonSeriesLeft_smul_shearFinTwo`,
  `Matrix.hasFDerivAt_dysonSeriesLeft_smul_shearFinTwo`,
  `Matrix.dysonLeftFDeriv_smul_shearFinTwo_apply`, `Matrix.not_isUnit_shearFinTwo`,
  `Matrix.isUnit_one_add_smul_shearFinTwo`: explicit nontrivial `2 × 2` shear-matrix witnesses for
  exact Duhamel differentiation, invertible matrix-inverse calculus, and non-invertibility.

## References

* C. Durán, D. Otero, *The projective symplectic geometry of higher order variational problems:
  minimality conditions*, arXiv:1510.02762 (2015) (source licensed under CC0 1.0).
-/

public section

open Set Filter intervalIntegral
open scoped Matrix Matrix.Norms.Operator Topology ContDiff

namespace TauCeti

/-! ### Compact-Interval Clamping Extension and Local Dyson ODEs -/

section ExtendIcc

variable {β : Type*}

/-- Constant clamping extension of a path `M : ℝ → β` from a compact interval `[a, b]` to `ℝ`,
defined by `extendIcc a b hab M t = M (Set.projIcc a b hab t)`. It agrees with `M` on `[a, b]`
and stays constant at `M a` for `t ≤ a` and at `M b` for `b ≤ t`. -/
noncomputable def extendIcc (a b : ℝ) (hab : a ≤ b) (M : ℝ → β) (t : ℝ) : β :=
  M (Set.projIcc a b hab t)

/-- Function-level unfolding of `TauCeti.extendIcc`. -/
theorem extendIcc_def (a b : ℝ) (hab : a ≤ b) (M : ℝ → β) :
    extendIcc a b hab M = fun t ↦ M (Set.projIcc a b hab t) := by rfl

/-- Pointwise evaluation of `TauCeti.extendIcc`. -/
@[simp, grind =]
theorem extendIcc_apply (a b : ℝ) (hab : a ≤ b) (M : ℝ → β) (t : ℝ) :
    extendIcc a b hab M t = M (Set.projIcc a b hab t) := by rfl

/-- On `[a, b]`, `TauCeti.extendIcc a b hab M` agrees pointwise with `M`. -/
theorem extendIcc_of_mem {a b : ℝ} (hab : a ≤ b) (M : ℝ → β) {t : ℝ} (ht : t ∈ Icc a b) :
    extendIcc a b hab M t = M t := by
  rw [extendIcc_apply, Set.projIcc_of_mem hab ht]

/-- For `t ≤ a`, `TauCeti.extendIcc a b hab M t` equals `M a`. -/
theorem extendIcc_of_le_left {a b : ℝ} (hab : a ≤ b) (M : ℝ → β) {t : ℝ} (ht : t ≤ a) :
    extendIcc a b hab M t = M a := by
  rw [extendIcc_apply, Set.projIcc_of_le_left hab ht]

/-- For `b ≤ t`, `TauCeti.extendIcc a b hab M t` equals `M b`. -/
theorem extendIcc_of_right_le {a b : ℝ} (hab : a ≤ b) (M : ℝ → β) {t : ℝ} (ht : b ≤ t) :
    extendIcc a b hab M t = M b := by
  rw [extendIcc_apply, Set.projIcc_of_right_le hab ht]

/-- On `[a, b]`, `TauCeti.extendIcc a b hab M` agrees with `M` as a `Set.EqOn` equality. -/
theorem extendIcc_eqOn_Icc {a b : ℝ} (hab : a ≤ b) (M : ℝ → β) :
    EqOn (extendIcc a b hab M) M (Icc a b) :=
  fun _ ht ↦ extendIcc_of_mem hab M ht

/-- Clamping extension commutes with post-composition. -/
theorem extendIcc_comp {γ : Type*} {a b : ℝ} (hab : a ≤ b) (g : β → γ) (M : ℝ → β) :
    extendIcc a b hab (g ∘ M) = g ∘ extendIcc a b hab M := by rfl

/-- Clamping extension commutes with negation. -/
theorem extendIcc_neg [Neg β] {a b : ℝ} (hab : a ≤ b) (M : ℝ → β) :
    extendIcc a b hab (-M) = -extendIcc a b hab M := by rfl

/-- If `M : ℝ → β` is continuous on `[a, b]`, its clamping extension `extendIcc a b hab M` is
globally continuous on `ℝ`. -/
theorem continuous_extendIcc_of_continuousOn [TopologicalSpace β] {a b : ℝ} (hab : a ≤ b)
    {M : ℝ → β} (hM : ContinuousOn M (Icc a b)) :
    Continuous (extendIcc a b hab M) :=
  hM.comp_continuous (continuous_subtypeVal.comp continuous_projIcc) fun t ↦
    (Set.projIcc a b hab t).property

/-- If a parametric family `M : X → ℝ → β` is jointly continuous on `U ×ˢ [a, b]`, then the
clamped family `(x, t) ↦ extendIcc a b hab (M x) t` is jointly continuous on `U ×ˢ Set.univ`. -/
theorem continuousOn_extendIcc_prod {X : Type*} [TopologicalSpace X] [TopologicalSpace β]
    {U : Set X} {a b : ℝ} (hab : a ≤ b) {M : X → ℝ → β}
    (hM : ContinuousOn (fun x : X × ℝ ↦ M x.1 x.2) (U ×ˢ Icc a b)) :
    ContinuousOn (fun x : X × ℝ ↦ extendIcc a b hab (M x.1) x.2) (U ×ˢ univ) := by
  have hproj : Continuous (fun x : X × ℝ ↦ (x.1, (Set.projIcc a b hab x.2 : ℝ))) :=
    continuous_fst.prodMk (continuous_subtypeVal.comp (continuous_projIcc.comp continuous_snd))
  exact hM.comp hproj.continuousOn fun x hx ↦ ⟨hx.1, (Set.projIcc a b hab x.2).property⟩

/-- Pointwise parameter Fréchet differentiability on `[a, b]` transfers to the clamped family
`extendIcc a b hab (M ·)` at every real time `t : ℝ`. -/
theorem hasFDerivAt_extendIcc {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {a b : ℝ} (hab : a ≤ b) {M : E → ℝ → F}
    {DM : E → ℝ → E →L[ℝ] F} {p : E}
    (hderiv : ∀ t ∈ Icc a b, HasFDerivAt (fun q ↦ M q t) (DM p t) p) (t : ℝ) :
    HasFDerivAt (fun q ↦ extendIcc a b hab (M q) t) (extendIcc a b hab (DM p) t) p :=
  hderiv (Set.projIcc a b hab t) (Set.projIcc a b hab t).property

end ExtendIcc

section ExtendIccODE

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]

/-- For `M : ℝ → B` continuous on `[a, b]`, the left Dyson series of `extendIcc a b hab M` has
full derivative `M t * Γ t` at every `t ∈ [a, b]` (in particular on `(a, b)`). -/
theorem hasDerivAt_dysonSeriesLeft_extendIcc {a b : ℝ} (hab : a ≤ b) {M : ℝ → B}
    (hM : ContinuousOn M (Icc a b)) {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivAt (dysonSeriesLeft (extendIcc a b hab M))
      (M t * dysonSeriesLeft (extendIcc a b hab M) t) t := by
  simpa only [extendIcc_of_mem hab M ht] using
    hasDerivAt_dysonSeriesLeft (continuous_extendIcc_of_continuousOn hab hM) t

/-- For `M : ℝ → B` continuous on `[a, b]`, the left Dyson series of `extendIcc a b hab M` solves
`Γ' t = M t * Γ t` within `[a, b]` at every `t ∈ [a, b]`. -/
theorem hasDerivWithinAt_dysonSeriesLeft_extendIcc {a b : ℝ} (hab : a ≤ b) {M : ℝ → B}
    (hM : ContinuousOn M (Icc a b)) {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivWithinAt (dysonSeriesLeft (extendIcc a b hab M))
      (M t * dysonSeriesLeft (extendIcc a b hab M) t) (Icc a b) t :=
  (hasDerivAt_dysonSeriesLeft_extendIcc hab hM ht).hasDerivWithinAt

/-- Forward derivative of `linearPropagator (extendIcc a b hab M)` in its target time at every
`t ∈ [a, b]` (and arbitrary initial time `s : ℝ`). -/
theorem hasDerivAt_linearPropagator_extendIcc_left {a b : ℝ} (hab : a ≤ b) {M : ℝ → B}
    (hM : ContinuousOn M (Icc a b)) {t : ℝ} (ht : t ∈ Icc a b) (s : ℝ) :
    HasDerivAt (fun τ ↦ linearPropagator (extendIcc a b hab M) τ s)
      (M t * linearPropagator (extendIcc a b hab M) t s) t := by
  simpa only [extendIcc_of_mem hab M ht] using
    hasDerivAt_linearPropagator_left (continuous_extendIcc_of_continuousOn hab hM) t s

/-- Forward within-`[a, b]` derivative of `linearPropagator (extendIcc a b hab M)` in its target
time at every `t ∈ [a, b]`. -/
theorem hasDerivWithinAt_linearPropagator_extendIcc_left {a b : ℝ} (hab : a ≤ b) {M : ℝ → B}
    (hM : ContinuousOn M (Icc a b)) {t : ℝ} (ht : t ∈ Icc a b) (s : ℝ) :
    HasDerivWithinAt (fun τ ↦ linearPropagator (extendIcc a b hab M) τ s)
      (M t * linearPropagator (extendIcc a b hab M) t s) (Icc a b) t :=
  (hasDerivAt_linearPropagator_extendIcc_left hab hM ht s).hasDerivWithinAt

/-- Backward (adjoint) derivative of `linearPropagator (extendIcc a b hab M)` in its initial time
at every `s ∈ [a, b]` (and arbitrary target time `t : ℝ`). -/
theorem hasDerivAt_linearPropagator_extendIcc_right {a b : ℝ} (hab : a ≤ b) {M : ℝ → B}
    (hM : ContinuousOn M (Icc a b)) (t : ℝ) {s : ℝ} (hs : s ∈ Icc a b) :
    HasDerivAt (fun σ ↦ linearPropagator (extendIcc a b hab M) t σ)
      (-(linearPropagator (extendIcc a b hab M) t s * M s)) s := by
  simpa only [extendIcc_of_mem hab M hs] using
    hasDerivAt_linearPropagator_right (continuous_extendIcc_of_continuousOn hab hM) t s

/-- Backward within-`[a, b]` derivative of `linearPropagator (extendIcc a b hab M)` in its initial
time at every `s ∈ [a, b]`. -/
theorem hasDerivWithinAt_linearPropagator_extendIcc_right {a b : ℝ} (hab : a ≤ b) {M : ℝ → B}
    (hM : ContinuousOn M (Icc a b)) (t : ℝ) {s : ℝ} (hs : s ∈ Icc a b) :
    HasDerivWithinAt (fun σ ↦ linearPropagator (extendIcc a b hab M) t σ)
      (-(linearPropagator (extendIcc a b hab M) t s * M s)) (Icc a b) s :=
  (hasDerivAt_linearPropagator_extendIcc_right hab hM t hs).hasDerivWithinAt

end ExtendIccODE

/-! ### Exact Algebraic Duhamel Perturbation Identities -/

section DuhamelPerturbation

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]

/-- **Exact algebraic Duhamel perturbation identity for two-parameter propagators.** For any two
continuous paths `p, q : ℝ → B` in a real Banach algebra and all `t, s₀ : ℝ`,
`linearPropagator q t s₀ - linearPropagator p t s₀ = ∫ s in s₀..t, linearPropagator p t s *
(q s - p s) * linearPropagator q s s₀`. -/
theorem linearPropagator_sub_linearPropagator {p q : ℝ → B} (hp : Continuous p) (hq : Continuous q)
    (t s₀ : ℝ) :
    linearPropagator q t s₀ - linearPropagator p t s₀ =
      ∫ s in s₀..t, linearPropagator p t s * (q s - p s) * linearPropagator q s s₀ := by
  have hderiv : ∀ s ∈ uIcc s₀ t,
      HasDerivAt (fun σ ↦ linearPropagator p t σ * linearPropagator q σ s₀)
        (linearPropagator p t s * (q s - p s) * linearPropagator q s s₀) s := fun s _ ↦ by
    refine ((hasDerivAt_linearPropagator_right hp t s).mul
      (hasDerivAt_linearPropagator_left hq s s₀)).congr_deriv ?_
    noncomm_ring
  have hcont : Continuous
      (fun s ↦ linearPropagator p t s * (q s - p s) * linearPropagator q s s₀) := by
    have hp' : Continuous (fun s ↦ linearPropagator p t s) :=
      (continuous_linearPropagator hp).comp (continuous_const.prodMk continuous_id)
    have hq' : Continuous (fun s ↦ linearPropagator q s s₀) :=
      (continuous_linearPropagator hq).comp (continuous_id.prodMk continuous_const)
    exact (hp'.mul (hq.sub hp)).mul hq'
  have hint := integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable s₀ t)
  simpa only [linearPropagator_self hp t, linearPropagator_self hq s₀, one_mul, mul_one] using
    hint.symm

/-- **Exact algebraic Duhamel perturbation identity for left Dyson series.** For any two continuous
paths `p, q : ℝ → B` in a real Banach algebra and every `t : ℝ`,
`dysonSeriesLeft q t - dysonSeriesLeft p t = ∫ s in (0 : ℝ)..t, linearPropagator p t s *
(q s - p s) * dysonSeriesLeft q s`. -/
theorem dysonSeriesLeft_sub_dysonSeriesLeft {p q : ℝ → B} (hp : Continuous p) (hq : Continuous q)
    (t : ℝ) :
    dysonSeriesLeft q t - dysonSeriesLeft p t =
      ∫ s in (0 : ℝ)..t, linearPropagator p t s * (q s - p s) * dysonSeriesLeft q s := by
  simpa only [linearPropagator_zero_right] using
    linearPropagator_sub_linearPropagator hp hq t 0

end DuhamelPerturbation

/-! ### Joint Parameter-Time Continuity on Arbitrary Subsets -/

section ParametricContinuity

variable {X B : Type*} [TopologicalSpace X] [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]

private theorem continuousOn_prod_univ_iff {Y : Type*} [TopologicalSpace Y] {U : Set X}
    {f : X → ℝ → Y} :
    ContinuousOn (fun x : X × ℝ ↦ f x.1 x.2) (U ×ˢ univ) ↔
      Continuous (fun x : U × ℝ ↦ f x.1.val x.2) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let e : U × ℝ ≃ₜ (U ×ˢ (univ : Set ℝ)) :=
    { toFun := fun x ↦ ⟨(x.1.val, x.2), ⟨x.1.property, trivial⟩⟩
      invFun := fun y ↦ (⟨y.val.1, y.property.1⟩, y.val.2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := ((continuous_subtypeVal.comp continuous_fst).prodMk
        continuous_snd).subtype_mk _
      continuous_invFun := ((continuous_fst.comp continuous_subtypeVal).subtype_mk _).prodMk
        (continuous_snd.comp continuous_subtypeVal) }
  exact ⟨fun h ↦ h.comp e.continuous, fun h ↦ h.comp e.symm.continuous⟩

/-- Joint parameter-time continuity of the right Dyson series on `U ×ˢ Set.univ` for any parameter
subset `U ⊆ X`. -/
theorem continuousOn_parametric_dysonSeries {U : Set X} {M : X → ℝ → B}
    (hM : ContinuousOn (fun x : X × ℝ ↦ M x.1 x.2) (U ×ˢ univ)) :
    ContinuousOn (fun x : X × ℝ ↦ dysonSeries (M x.1) x.2) (U ×ˢ univ) := by
  have hM' : Continuous (fun x : U × ℝ ↦ M x.1.val x.2) :=
    (continuousOn_prod_univ_iff (f := M)).1 hM
  exact (continuousOn_prod_univ_iff (f := fun p t ↦ dysonSeries (M p) t)).2
    (continuous_parametric_dysonSeries (p := fun u : U ↦ M u.val) hM')

/-- Joint parameter-time continuity of the left Dyson series on `U ×ˢ Set.univ` for any parameter
subset `U ⊆ X`. -/
theorem continuousOn_parametric_dysonSeriesLeft {U : Set X} {M : X → ℝ → B}
    (hM : ContinuousOn (fun x : X × ℝ ↦ M x.1 x.2) (U ×ˢ univ)) :
    ContinuousOn (fun x : X × ℝ ↦ dysonSeriesLeft (M x.1) x.2) (U ×ˢ univ) := by
  have hM' : Continuous (fun x : U × ℝ ↦ M x.1.val x.2) :=
    (continuousOn_prod_univ_iff (f := M)).1 hM
  exact (continuousOn_prod_univ_iff (f := fun p t ↦ dysonSeriesLeft (M p) t)).2
    (continuous_parametric_dysonSeriesLeft (p := fun u : U ↦ M u.val) hM')

/-- Joint parameter and two-time continuity of `TauCeti.linearPropagator` on `U ×ˢ Set.univ`. -/
theorem continuousOn_parametric_linearPropagator {U : Set X} {M : X → ℝ → B}
    (hM : ContinuousOn (fun x : X × ℝ ↦ M x.1 x.2) (U ×ˢ univ)) :
    ContinuousOn (fun x : X × ℝ × ℝ ↦ linearPropagator (M x.1) x.2.1 x.2.2) (U ×ˢ univ) := by
  have hL : ContinuousOn (fun x : X × ℝ ↦ dysonSeriesLeft (M x.1) x.2) (U ×ˢ univ) :=
    continuousOn_parametric_dysonSeriesLeft hM
  have hR : ContinuousOn (fun x : X × ℝ ↦ dysonSeries (-M x.1) x.2) (U ×ˢ univ) :=
    continuousOn_parametric_dysonSeries (M := fun p s ↦ -M p s) hM.neg
  have h1 : ContinuousOn (fun x : X × ℝ × ℝ ↦ dysonSeriesLeft (M x.1) x.2.1) (U ×ˢ univ) :=
    hL.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
      fun x hx ↦ ⟨hx.1, trivial⟩
  have h2 : ContinuousOn (fun x : X × ℝ × ℝ ↦ dysonSeries (-M x.1) x.2.2) (U ×ˢ univ) :=
    hR.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousOn
      fun x hx ↦ ⟨hx.1, trivial⟩
  have hmul : ContinuousOn
      (fun x : X × ℝ × ℝ ↦ dysonSeriesLeft (M x.1) x.2.1 * dysonSeries (-M x.1) x.2.2)
      (U ×ˢ univ) := h1.mul h2
  simpa only [linearPropagator_def] using hmul

/-- Joint parameter-time continuity on `U ×ˢ Set.univ` of the clamped left Dyson series
`(p, t) ↦ dysonSeriesLeft (extendIcc a b hab (M p)) t` from continuity of `M` on `U ×ˢ [a, b]`. -/
theorem continuousOn_parametric_dysonSeriesLeft_extendIcc {U : Set X} {a b : ℝ} (hab : a ≤ b)
    {M : X → ℝ → B} (hM : ContinuousOn (fun x : X × ℝ ↦ M x.1 x.2) (U ×ˢ Icc a b)) :
    ContinuousOn (fun x : X × ℝ ↦ dysonSeriesLeft (extendIcc a b hab (M x.1)) x.2) (U ×ˢ univ) :=
  continuousOn_parametric_dysonSeriesLeft (M := fun p ↦ extendIcc a b hab (M p))
    (continuousOn_extendIcc_prod hab hM)

/-- Joint parameter and two-time continuity on `U ×ˢ Set.univ` of the clamped linear propagator
`(p, t, s) ↦ linearPropagator (extendIcc a b hab (M p)) t s` from continuity of `M` on
`U ×ˢ [a, b]`. -/
theorem continuousOn_parametric_linearPropagator_extendIcc {U : Set X} {a b : ℝ} (hab : a ≤ b)
    {M : X → ℝ → B} (hM : ContinuousOn (fun x : X × ℝ ↦ M x.1 x.2) (U ×ˢ Icc a b)) :
    ContinuousOn (fun x : X × ℝ × ℝ ↦ linearPropagator (extendIcc a b hab (M x.1)) x.2.1 x.2.2)
      (U ×ˢ univ) :=
  continuousOn_parametric_linearPropagator (M := fun p ↦ extendIcc a b hab (M p))
    (continuousOn_extendIcc_prod hab hM)

end ParametricContinuity

/-! ### Exact Duhamel Fréchet Derivative and $C^1$ Parameter Dependence -/

section ParametricFDerivDefs

variable {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedRing B] [NormedAlgebra ℝ B]

/-- The operator-valued **Duhamel Fréchet derivative** of the two-parameter linear propagator
`q ↦ linearPropagator (M q) t s₀` at parameter `p`, defined as the Bochner interval integral in
`E →L[ℝ] B` of `s ↦ (mulLeftRight ℝ B (linearPropagator (M p) t s)
(linearPropagator (M p) s s₀)).comp (DM p s)`. -/
noncomputable def linearPropagatorFDeriv (M : E → ℝ → B) (DM : E → ℝ → E →L[ℝ] B)
    (p : E) (t s₀ : ℝ) : E →L[ℝ] B :=
  ∫ s in s₀..t,
    (ContinuousLinearMap.mulLeftRight ℝ B (linearPropagator (M p) t s)
      (linearPropagator (M p) s s₀)).comp (DM p s)

/-- Unfolded Bochner-integral definition of `TauCeti.linearPropagatorFDeriv`. -/
theorem linearPropagatorFDeriv_def (M : E → ℝ → B) (DM : E → ℝ → E →L[ℝ] B)
    (p : E) (t s₀ : ℝ) :
    linearPropagatorFDeriv M DM p t s₀ =
      ∫ s in s₀..t,
        (ContinuousLinearMap.mulLeftRight ℝ B (linearPropagator (M p) t s)
          (linearPropagator (M p) s s₀)).comp (DM p s) := by rfl

/-- At coinciding times `t = s₀`, the Duhamel derivative `linearPropagatorFDeriv` vanishes. -/
@[simp]
theorem linearPropagatorFDeriv_self (M : E → ℝ → B) (DM : E → ℝ → E →L[ℝ] B) (p : E) (t : ℝ) :
    linearPropagatorFDeriv M DM p t t = 0 := by
  simp [linearPropagatorFDeriv_def]

/-- The operator-valued **Duhamel Fréchet derivative** of the left Dyson series
`q ↦ dysonSeriesLeft (M q) t` at parameter `p`, defined as the Bochner interval integral in
`E →L[ℝ] B` of `s ↦ (mulLeftRight ℝ B (linearPropagator (M p) t s)
(dysonSeriesLeft (M p) s)).comp (DM p s)`. -/
noncomputable def dysonLeftFDeriv (M : E → ℝ → B) (DM : E → ℝ → E →L[ℝ] B)
    (p : E) (t : ℝ) : E →L[ℝ] B :=
  ∫ s in (0 : ℝ)..t,
    (ContinuousLinearMap.mulLeftRight ℝ B (linearPropagator (M p) t s)
      (dysonSeriesLeft (M p) s)).comp (DM p s)

/-- Unfolded Bochner-integral definition of `TauCeti.dysonLeftFDeriv`. -/
theorem dysonLeftFDeriv_def (M : E → ℝ → B) (DM : E → ℝ → E →L[ℝ] B) (p : E) (t : ℝ) :
    dysonLeftFDeriv M DM p t =
      ∫ s in (0 : ℝ)..t,
        (ContinuousLinearMap.mulLeftRight ℝ B (linearPropagator (M p) t s)
          (dysonSeriesLeft (M p) s)).comp (DM p s) := by rfl

/-- Anchoring `TauCeti.linearPropagatorFDeriv` at initial time `0` recovers
`TauCeti.dysonLeftFDeriv`. -/
@[simp, grind =]
theorem linearPropagatorFDeriv_zero_right (M : E → ℝ → B) (DM : E → ℝ → E →L[ℝ] B)
    (p : E) (t : ℝ) :
    linearPropagatorFDeriv M DM p t 0 = dysonLeftFDeriv M DM p t := by
  simp only [linearPropagatorFDeriv_def, dysonLeftFDeriv_def, linearPropagator_zero_right]

/-- At `t = 0`, `TauCeti.dysonLeftFDeriv` vanishes. -/
@[simp]
theorem dysonLeftFDeriv_zero (M : E → ℝ → B) (DM : E → ℝ → E →L[ℝ] B) (p : E) :
    dysonLeftFDeriv M DM p 0 = 0 := by
  simp [dysonLeftFDeriv_def]

end ParametricFDerivDefs

section ParametricFDeriv

variable {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]

private theorem continuous_linearPropagatorFDeriv_integrand {M : E → ℝ → B}
    {DM : E → ℝ → E →L[ℝ] B} {p : E} (hMp : Continuous (M p)) (hDMp : Continuous (DM p))
    (t s₀ : ℝ) :
    Continuous fun s : ℝ ↦
      (ContinuousLinearMap.mulLeftRight ℝ B (linearPropagator (M p) t s)
        (linearPropagator (M p) s s₀)).comp (DM p s) := by
  have h1 : Continuous fun s : ℝ ↦ linearPropagator (M p) t s :=
    (continuous_linearPropagator hMp).comp (continuous_const.prodMk continuous_id)
  have h2 : Continuous fun s : ℝ ↦ linearPropagator (M p) s s₀ :=
    (continuous_linearPropagator hMp).comp (continuous_id.prodMk continuous_const)
  have hmlr : Continuous fun s : ℝ ↦
      ContinuousLinearMap.mulLeftRight ℝ B (linearPropagator (M p) t s)
        (linearPropagator (M p) s s₀) :=
    ((ContinuousLinearMap.mulLeftRight ℝ B).continuous.comp h1).clm_apply h2
  exact ((ContinuousLinearMap.compL ℝ E B B).continuous.comp hmlr).clm_apply hDMp

/-- Pointwise directional evaluation of `TauCeti.linearPropagatorFDeriv`: when `M p` and `DM p` are
continuous, applying `linearPropagatorFDeriv M DM p t s₀` to `v : E` yields the Duhamel integral
`∫ s in s₀..t, linearPropagator (M p) t s * DM p s v * linearPropagator (M p) s s₀`. -/
theorem linearPropagatorFDeriv_apply {M : E → ℝ → B} {DM : E → ℝ → E →L[ℝ] B} {p : E}
    (hMp : Continuous (M p)) (hDMp : Continuous (DM p)) (t s₀ : ℝ) (v : E) :
    linearPropagatorFDeriv M DM p t s₀ v =
      ∫ s in s₀..t, linearPropagator (M p) t s * DM p s v * linearPropagator (M p) s s₀ := by
  rw [linearPropagatorFDeriv_def]
  have hint := (continuous_linearPropagatorFDeriv_integrand hMp hDMp t s₀).intervalIntegrable
    (μ := MeasureTheory.volume) s₀ t
  have hcomm := (ContinuousLinearMap.apply ℝ B v).intervalIntegral_comp_comm hint
  simpa only [ContinuousLinearMap.apply_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.mulLeftRight_apply] using hcomm.symm

/-- Pointwise directional evaluation of `TauCeti.dysonLeftFDeriv`: when `M p` and `DM p` are
continuous, applying `dysonLeftFDeriv M DM p t` to `v : E` yields the Duhamel integral
`∫ s in (0 : ℝ)..t, linearPropagator (M p) t s * DM p s v * dysonSeriesLeft (M p) s`. -/
theorem dysonLeftFDeriv_apply {M : E → ℝ → B} {DM : E → ℝ → E →L[ℝ] B} {p : E}
    (hMp : Continuous (M p)) (hDMp : Continuous (DM p)) (t : ℝ) (v : E) :
    dysonLeftFDeriv M DM p t v =
      ∫ s in (0 : ℝ)..t, linearPropagator (M p) t s * DM p s v * dysonSeriesLeft (M p) s := by
  simpa only [linearPropagatorFDeriv_zero_right, linearPropagator_zero_right] using
    linearPropagatorFDeriv_apply hMp hDMp t 0 v

/-- **Operator-norm joint continuity of `linearPropagatorFDeriv`.** If `M` and `DM` are jointly
continuous on `U ×ˢ Set.univ`, then `(p, t, s₀) ↦ linearPropagatorFDeriv M DM p t s₀` is
continuous on `U ×ˢ Set.univ` with respect to the operator norm on `E →L[ℝ] B`. -/
theorem continuousOn_linearPropagatorFDeriv {U : Set E} {M : E → ℝ → B} {DM : E → ℝ → E →L[ℝ] B}
    (hM : ContinuousOn (fun x : E × ℝ ↦ M x.1 x.2) (U ×ˢ univ))
    (hDM : ContinuousOn (fun x : E × ℝ ↦ DM x.1 x.2) (U ×ˢ univ)) :
    ContinuousOn (fun x : E × ℝ × ℝ ↦ linearPropagatorFDeriv M DM x.1 x.2.1 x.2.2)
      (U ×ˢ univ) := by
  have hP0 := continuousOn_parametric_linearPropagator hM
  have hP : Continuous (fun q : (U × ℝ × ℝ) × ℝ ↦ linearPropagator (M q.1.1.val) q.1.2.1 q.2) :=
    hP0.comp_continuous
      ((continuous_subtypeVal.comp (continuous_fst.comp continuous_fst)).prodMk
        ((continuous_fst.comp (continuous_snd.comp continuous_fst)).prodMk continuous_snd))
      fun q ↦ ⟨q.1.1.property, trivial⟩
  have hQ : Continuous (fun q : (U × ℝ × ℝ) × ℝ ↦ linearPropagator (M q.1.1.val) q.2 q.1.2.2) :=
    hP0.comp_continuous
      ((continuous_subtypeVal.comp (continuous_fst.comp continuous_fst)).prodMk
        (continuous_snd.prodMk (continuous_snd.comp (continuous_snd.comp continuous_fst))))
      fun q ↦ ⟨q.1.1.property, trivial⟩
  have hD : Continuous (fun q : (U × ℝ × ℝ) × ℝ ↦ DM q.1.1.val q.2) :=
    hDM.comp_continuous
      ((continuous_subtypeVal.comp (continuous_fst.comp continuous_fst)).prodMk continuous_snd)
      fun q ↦ ⟨q.1.1.property, trivial⟩
  set K : (U × ℝ × ℝ) → ℝ → E →L[ℝ] B := fun q s ↦
    (ContinuousLinearMap.mulLeftRight ℝ B (linearPropagator (M q.1.val) q.2.1 s)
      (linearPropagator (M q.1.val) s q.2.2)).comp (DM q.1.val s)
  have hK : Continuous (Function.uncurry K) := by
    have hmlr : Continuous fun q : (U × ℝ × ℝ) × ℝ ↦
        ContinuousLinearMap.mulLeftRight ℝ B (linearPropagator (M q.1.1.val) q.1.2.1 q.2)
          (linearPropagator (M q.1.1.val) q.2 q.1.2.2) :=
      ((ContinuousLinearMap.mulLeftRight ℝ B).continuous.comp hP).clm_apply hQ
    exact ((ContinuousLinearMap.compL ℝ E B B).continuous.comp hmlr).clm_apply hD
  have hint_t : Continuous fun q : U × ℝ × ℝ ↦ ∫ s in (0 : ℝ)..q.2.1, K q s :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (μ := MeasureTheory.volume) hK (continuous_fst.comp continuous_snd)
  have hint_s : Continuous fun q : U × ℝ × ℝ ↦ ∫ s in (0 : ℝ)..q.2.2, K q s :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (μ := MeasureTheory.volume) hK (continuous_snd.comp continuous_snd)
  have hdiff : Continuous fun q : U × ℝ × ℝ ↦
      (∫ s in (0 : ℝ)..q.2.1, K q s) - (∫ s in (0 : ℝ)..q.2.2, K q s) :=
    hint_t.sub hint_s
  have hsub : Continuous fun q : U × ℝ × ℝ ↦ linearPropagatorFDeriv M DM q.1.val q.2.1 q.2.2 := by
    refine hdiff.congr fun q ↦ ?_
    have hKq : Continuous (K q) := hK.uncurry_left q
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hKq.intervalIntegrable (μ := MeasureTheory.volume) 0 q.2.2)
      (hKq.intervalIntegrable (μ := MeasureTheory.volume) q.2.2 q.2.1)
    rw [linearPropagatorFDeriv_def]
    exact (eq_sub_of_add_eq' hadd).symm
  intro x hx
  have hx' : ContinuousAt (fun q : U × ℝ × ℝ ↦ linearPropagatorFDeriv M DM q.1.val q.2.1 q.2.2)
      (⟨x.1, hx.1⟩, x.2) := hsub.continuousAt
  rw [continuousWithinAt_iff_continuousAt_domRestrict _ hx]
  have he : ContinuousAt (fun y : (U ×ˢ (univ : Set (ℝ × ℝ))) ↦ (⟨y.val.1, y.property.1⟩, y.val.2) :
      (U ×ˢ (univ : Set (ℝ × ℝ))) → U × ℝ × ℝ) ⟨x, hx⟩ :=
    (((continuous_fst.comp continuous_subtypeVal).subtype_mk _).prodMk
      (continuous_snd.comp continuous_subtypeVal)).continuousAt
  have hcomp := hx'.comp_of_eq he rfl
  exact hcomp.congr (Eventually.of_forall fun _ ↦ rfl)

/-- **Operator-norm joint continuity of `dysonLeftFDeriv`.** If `M` and `DM` are jointly continuous
on `U ×ˢ Set.univ`, then `(p, t) ↦ dysonLeftFDeriv M DM p t` is continuous on `U ×ˢ Set.univ` with
respect to the operator norm on `E →L[ℝ] B`. -/
theorem continuousOn_dysonLeftFDeriv {U : Set E} {M : E → ℝ → B} {DM : E → ℝ → E →L[ℝ] B}
    (hM : ContinuousOn (fun x : E × ℝ ↦ M x.1 x.2) (U ×ˢ univ))
    (hDM : ContinuousOn (fun x : E × ℝ ↦ DM x.1 x.2) (U ×ˢ univ)) :
    ContinuousOn (fun x : E × ℝ ↦ dysonLeftFDeriv M DM x.1 x.2) (U ×ˢ univ) := by
  have hmap : ContinuousOn (fun x : E × ℝ ↦ (x.1, (x.2, (0 : ℝ)))) (U ×ˢ univ) :=
    (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).continuousOn
  have h := (continuousOn_linearPropagatorFDeriv hM hDM).comp hmap
    fun x hx ↦ ⟨hx.1, trivial⟩
  simpa only [Function.comp_def, linearPropagatorFDeriv_zero_right] using h

private theorem eventually_forall_uIcc_norm_sub_lt {X Y : Type*} [TopologicalSpace X]
    [NormedAddCommGroup Y] {U : Set X} (hU : IsOpen U) {p : X} (hp : p ∈ U) {f : X → ℝ → Y}
    (hf : ContinuousOn (fun x : X × ℝ ↦ f x.1 x.2) (U ×ˢ univ)) (a b : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ q in 𝓝 p, ∀ s ∈ uIcc a b, ‖f q s - f p s‖ < δ := by
  have hopen : IsOpen (U ×ˢ (univ : Set ℝ)) := hU.prod isOpen_univ
  refine isCompact_uIcc.eventually_forall_of_forall_eventually fun s _ ↦ ?_
  have hcont1 : ContinuousAt (fun x : X × ℝ ↦ f x.1 x.2) (p, s) :=
    hf.continuousAt (hopen.mem_nhds ⟨hp, trivial⟩)
  have hinner : ContinuousAt (fun x : X × ℝ ↦ (p, x.2)) (p, s) :=
    (continuous_const.prodMk continuous_snd).continuousAt
  have hcont2 : ContinuousAt (fun x : X × ℝ ↦ f p x.2) (p, s) := hcont1.comp_of_eq hinner rfl
  have hcontAt : ContinuousAt (fun x : X × ℝ ↦ ‖f x.1 x.2 - f p x.2‖) (p, s) :=
    (hcont1.sub hcont2).norm
  have h0 : ‖f p s - f p s‖ < δ := by simpa using hδ
  exact hcontAt.eventually (gt_mem_nhds h0)

private theorem duhamel_remainder_eq {M : E → ℝ → B} {DM : E → ℝ → E →L[ℝ] B}
    {p q : E} (hMp : Continuous (M p)) (hMq : Continuous (M q)) (hDMp : Continuous (DM p))
    (t s₀ : ℝ) :
    linearPropagator (M q) t s₀ - linearPropagator (M p) t s₀ -
        linearPropagatorFDeriv M DM p t s₀ (q - p) =
      ∫ s in s₀..t,
        (linearPropagator (M p) t s * (M q s - M p s - DM p s (q - p)) *
          linearPropagator (M q) s s₀ +
        linearPropagator (M p) t s * DM p s (q - p) *
          (linearPropagator (M q) s s₀ - linearPropagator (M p) s s₀)) := by
  rw [linearPropagator_sub_linearPropagator hMp hMq t s₀,
    linearPropagatorFDeriv_apply hMp hDMp t s₀ (q - p)]
  have hcont1 : Continuous fun s ↦
      linearPropagator (M p) t s * (M q s - M p s) * linearPropagator (M q) s s₀ :=
    (((continuous_linearPropagator hMp).comp (continuous_const.prodMk continuous_id)).mul
      (hMq.sub hMp)).mul
      ((continuous_linearPropagator hMq).comp (continuous_id.prodMk continuous_const))
  have hcont2 : Continuous fun s ↦
      linearPropagator (M p) t s * DM p s (q - p) * linearPropagator (M p) s s₀ :=
    (((continuous_linearPropagator hMp).comp (continuous_const.prodMk continuous_id)).mul
      (hDMp.clm_apply continuous_const)).mul
      ((continuous_linearPropagator hMp).comp (continuous_id.prodMk continuous_const))
  rw [← intervalIntegral.integral_sub (hcont1.intervalIntegrable s₀ t)
    (hcont2.intervalIntegrable s₀ t)]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  noncomm_ring

private theorem norm_mul_mul_le_of_le {R : Type*} [NormedRing R] {a b c : R} {A B' C : ℝ}
    (hA : ‖a‖ ≤ A) (hB : ‖b‖ ≤ B') (hC : ‖c‖ ≤ C) :
    ‖a * b * c‖ ≤ A * B' * C := by
  have hA0 : 0 ≤ A := (norm_nonneg a).trans hA
  have hB0 : 0 ≤ B' := (norm_nonneg b).trans hB
  calc ‖a * b * c‖ ≤ ‖a * b‖ * ‖c‖ := norm_mul_le _ _
    _ ≤ (‖a‖ * ‖b‖) * ‖c‖ := by gcongr; exact norm_mul_le _ _
    _ ≤ (A * B') * C := by gcongr

/-- **Exact Duhamel Fréchet derivative of `TauCeti.linearPropagator`.** Let `U ⊆ E` be open, let
`M : E → ℝ → B` and `DM : E → ℝ → E →L[ℝ] B` be jointly continuous on `U ×ˢ Set.univ`, and suppose
`HasFDerivAt (fun q ↦ M q t) (DM p t) p` for all `p ∈ U` and `t : ℝ`. Then at every `p ∈ U` and
for all `t, s₀ : ℝ`, `q ↦ linearPropagator (M q) t s₀` has Fréchet derivative
`linearPropagatorFDeriv M DM p t s₀` at `p`. -/
theorem hasFDerivAt_linearPropagator {U : Set E} (hU : IsOpen U) {M : E → ℝ → B}
    {DM : E → ℝ → E →L[ℝ] B}
    (hM : ContinuousOn (fun x : E × ℝ ↦ M x.1 x.2) (U ×ˢ univ))
    (hDM : ContinuousOn (fun x : E × ℝ ↦ DM x.1 x.2) (U ×ˢ univ))
    (hderiv : ∀ p ∈ U, ∀ t : ℝ, HasFDerivAt (fun q ↦ M q t) (DM p t) p)
    {p : E} (hp : p ∈ U) (t s₀ : ℝ) :
    HasFDerivAt (fun q ↦ linearPropagator (M q) t s₀) (linearPropagatorFDeriv M DM p t s₀) p := by
  have hcontM : ∀ q ∈ U, Continuous (M q) := fun q hq ↦
    hM.comp_continuous (continuous_const.prodMk continuous_id) fun s ↦ ⟨hq, trivial⟩
  have hMp : Continuous (M p) := hcontM p hp
  have hDMp : Continuous (DM p) :=
    hDM.comp_continuous (continuous_const.prodMk continuous_id) fun s ↦ ⟨hp, trivial⟩
  have hPcont : ContinuousOn (fun x : E × ℝ ↦ linearPropagator (M x.1) x.2 s₀) (U ×ˢ univ) :=
    (continuousOn_parametric_linearPropagator hM).comp
      (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).continuousOn
      fun x hx ↦ ⟨hx.1, trivial⟩
  obtain ⟨C₁, hC₁⟩ := isCompact_uIcc.exists_bound_of_continuousOn
    ((continuous_linearPropagator hMp).comp
      (continuous_const.prodMk continuous_id)).continuousOn (s := uIcc s₀ t)
  obtain ⟨C₂, hC₂⟩ := isCompact_uIcc.exists_bound_of_continuousOn
    (hDMp.continuousOn (s := uIcc s₀ t))
  obtain ⟨C₃, hC₃⟩ := isCompact_uIcc.exists_bound_of_continuousOn
    ((continuous_linearPropagator hMp).comp
      (continuous_id.prodMk continuous_const)).continuousOn (s := uIcc s₀ t)
  set K₁ : ℝ := max C₁ 0 + 1
  set K₂ : ℝ := max C₂ 0 + 1
  set K₃ : ℝ := max C₃ 0 + 1
  have hK₁ : 0 < K₁ := by positivity
  have hK₂ : 0 < K₂ := by positivity
  have hK₃ : 0 < K₃ := by positivity
  have hb₁ : ∀ s ∈ uIcc s₀ t, ‖linearPropagator (M p) t s‖ ≤ K₁ := fun s hs ↦
    (hC₁ s hs).trans ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one))
  have hb₂ : ∀ s ∈ uIcc s₀ t, ‖DM p s‖ ≤ K₂ := fun s hs ↦
    (hC₂ s hs).trans ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one))
  have hb₃ : ∀ s ∈ uIcc s₀ t, ‖linearPropagator (M p) s s₀‖ ≤ K₃ - 1 := fun s hs ↦ by
    have : C₃ ≤ K₃ - 1 := by simp only [K₃, add_sub_cancel_right]; exact le_max_left _ _
    exact (hC₃ s hs).trans this
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  set L : ℝ := |t - s₀| + 1
  have hL : 0 < L := by positivity
  set δ₁ : ℝ := min 1 (c / (2 * L * K₁ * K₂))
  set δ₂ : ℝ := c / (2 * L * K₁ * K₃)
  have hδ₁ : 0 < δ₁ := lt_min zero_lt_one (by positivity)
  have hδ₂ : 0 < δ₂ := by positivity
  have hevP : ∀ᶠ q in 𝓝 p, ∀ s ∈ uIcc s₀ t,
      ‖linearPropagator (M q) s s₀ - linearPropagator (M p) s s₀‖ < δ₁ :=
    eventually_forall_uIcc_norm_sub_lt hU hp hPcont s₀ t hδ₁
  have hevD : ∀ᶠ q in 𝓝 p, ∀ s ∈ uIcc s₀ t, ‖DM q s - DM p s‖ < δ₂ :=
    eventually_forall_uIcc_norm_sub_lt hU hp hDM s₀ t hδ₂
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.1 (inter_mem (hU.mem_nhds hp) hevD)
  filter_upwards [Metric.ball_mem_nhds p hr_pos, hevP] with q hq_ball hqP
  have hMq : Continuous (M q) := hcontM q (hr_sub hq_ball).1
  rw [duhamel_remainder_eq hMp hMq hDMp t s₀]
  have hint_bound : ∀ s ∈ uIoc s₀ t,
      ‖linearPropagator (M p) t s * (M q s - M p s - DM p s (q - p)) *
          linearPropagator (M q) s s₀ +
        linearPropagator (M p) t s * DM p s (q - p) *
          (linearPropagator (M q) s s₀ - linearPropagator (M p) s s₀)‖ ≤
      (K₁ * δ₂ * K₃ + K₁ * K₂ * δ₁) * ‖q - p‖ := by
    intro s hs
    have hs' : s ∈ uIcc s₀ t := Set.uIoc_subset_uIcc hs
    have hmvt : ‖M q s - M p s - DM p s (q - p)‖ ≤ δ₂ * ‖q - p‖ :=
      (convex_ball p r).norm_image_sub_le_of_norm_hasFDerivWithin_le'
        (fun z hz ↦ (hderiv z (hr_sub hz).1 s).hasFDerivWithinAt)
        (fun z hz ↦ ((hr_sub hz).2 s hs').le)
        (Metric.mem_ball_self hr_pos) hq_ball
    have hPq_norm : ‖linearPropagator (M q) s s₀‖ ≤ K₃ := by
      have h1 : ‖linearPropagator (M q) s s₀ - linearPropagator (M p) s s₀‖ ≤ 1 :=
        (hqP s hs').le.trans (min_le_left _ _)
      have htri := norm_le_norm_sub_add (linearPropagator (M q) s s₀) (linearPropagator (M p) s s₀)
      linarith [hb₃ s hs']
    have hDM_le : ‖DM p s (q - p)‖ ≤ K₂ * ‖q - p‖ :=
      (DM p s).le_opNorm (q - p) |>.trans (mul_le_mul_of_nonneg_right (hb₂ s hs') (norm_nonneg _))
    have ht1 := norm_mul_mul_le_of_le (hb₁ s hs') hmvt hPq_norm
    have ht2 := norm_mul_mul_le_of_le (hb₁ s hs') hDM_le (hqP s hs').le
    exact (norm_add_le _ _).trans <| (add_le_add ht1 ht2).trans_eq (by ring)
  have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le_const hint_bound
  have hcoeff1 : L * (K₁ * δ₂ * K₃) = c / 2 := by simp only [δ₂]; field_simp
  have hcoeff2 : L * (K₁ * K₂ * δ₁) ≤ c / 2 := by
    have hδ₁_le : δ₁ ≤ c / (2 * L * K₁ * K₂) := min_le_right _ _
    calc L * (K₁ * K₂ * δ₁) ≤ L * (K₁ * K₂ * (c / (2 * L * K₁ * K₂))) := by gcongr
      _ = c / 2 := by field_simp
  have habs_le : |t - s₀| ≤ L := by simp only [L]; linarith
  calc ‖∫ s in s₀..t,
          (linearPropagator (M p) t s * (M q s - M p s - DM p s (q - p)) *
            linearPropagator (M q) s s₀ +
          linearPropagator (M p) t s * DM p s (q - p) *
            (linearPropagator (M q) s s₀ - linearPropagator (M p) s s₀))‖
      ≤ (K₁ * δ₂ * K₃ + K₁ * K₂ * δ₁) * ‖q - p‖ * |t - s₀| := hnorm_le
    _ = (|t - s₀| * (K₁ * δ₂ * K₃) + |t - s₀| * (K₁ * K₂ * δ₁)) * ‖q - p‖ := by ring
    _ ≤ (L * (K₁ * δ₂ * K₃) + L * (K₁ * K₂ * δ₁)) * ‖q - p‖ := by gcongr
    _ ≤ (c / 2 + c / 2) * ‖q - p‖ := by gcongr; exact hcoeff1.le
    _ = c * ‖q - p‖ := by ring

/-- **Exact Duhamel Fréchet derivative of `TauCeti.dysonSeriesLeft`.** Under joint continuity of
`M` and `DM` on `U ×ˢ Set.univ` (`U` open) and pointwise parameter differentiability, at every
`p ∈ U` and `t : ℝ`, `q ↦ dysonSeriesLeft (M q) t` has Fréchet derivative
`dysonLeftFDeriv M DM p t` at `p`. -/
theorem hasFDerivAt_dysonSeriesLeft {U : Set E} (hU : IsOpen U) {M : E → ℝ → B}
    {DM : E → ℝ → E →L[ℝ] B}
    (hM : ContinuousOn (fun x : E × ℝ ↦ M x.1 x.2) (U ×ˢ univ))
    (hDM : ContinuousOn (fun x : E × ℝ ↦ DM x.1 x.2) (U ×ˢ univ))
    (hderiv : ∀ p ∈ U, ∀ t : ℝ, HasFDerivAt (fun q ↦ M q t) (DM p t) p)
    {p : E} (hp : p ∈ U) (t : ℝ) :
    HasFDerivAt (fun q ↦ dysonSeriesLeft (M q) t) (dysonLeftFDeriv M DM p t) p := by
  simpa only [linearPropagator_zero_right, linearPropagatorFDeriv_zero_right] using
    hasFDerivAt_linearPropagator hU hM hDM hderiv hp t 0

/-- **$C^1$ parameter dependence of `TauCeti.linearPropagator`.** Under joint continuity of `M` and
`DM` on `U ×ˢ Set.univ` (`U` open) and pointwise parameter differentiability, the map
`q ↦ linearPropagator (M q) t s₀` is `C^1` on `U` for all `t, s₀ : ℝ`. -/
theorem contDiffOn_linearPropagator {U : Set E} (hU : IsOpen U) {M : E → ℝ → B}
    {DM : E → ℝ → E →L[ℝ] B}
    (hM : ContinuousOn (fun x : E × ℝ ↦ M x.1 x.2) (U ×ˢ univ))
    (hDM : ContinuousOn (fun x : E × ℝ ↦ DM x.1 x.2) (U ×ˢ univ))
    (hderiv : ∀ p ∈ U, ∀ t : ℝ, HasFDerivAt (fun q ↦ M q t) (DM p t) p) (t s₀ : ℝ) :
    ContDiffOn ℝ 1 (fun q ↦ linearPropagator (M q) t s₀) U := by
  refine (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn (n := 0) hU.uniqueDiffOn).2
    ⟨by simp, fun q ↦ linearPropagatorFDeriv M DM q t s₀, ?_, fun q hq ↦
      (hasFDerivAt_linearPropagator hU hM hDM hderiv hq t s₀).hasFDerivWithinAt⟩
  have hmap : ContinuousOn (fun q : E ↦ (q, (t, s₀))) U :=
    (continuous_id.prodMk (continuous_const : Continuous fun _ : E ↦ (t, s₀))).continuousOn
  have hcont : ContinuousOn (fun q : E ↦ linearPropagatorFDeriv M DM q t s₀) U := by
    have h := (continuousOn_linearPropagatorFDeriv hM hDM).comp hmap fun q hq ↦ ⟨hq, trivial⟩
    simpa only [Function.comp_def] using h
  exact contDiffOn_zero.2 hcont

/-- **$C^1$ parameter dependence of `TauCeti.dysonSeriesLeft`.** Under joint continuity of `M` and
`DM` on `U ×ˢ Set.univ` (`U` open) and pointwise parameter differentiability, the map
`q ↦ dysonSeriesLeft (M q) t` is `C^1` on `U` for every `t : ℝ`. -/
theorem contDiffOn_dysonSeriesLeft {U : Set E} (hU : IsOpen U) {M : E → ℝ → B}
    {DM : E → ℝ → E →L[ℝ] B}
    (hM : ContinuousOn (fun x : E × ℝ ↦ M x.1 x.2) (U ×ˢ univ))
    (hDM : ContinuousOn (fun x : E × ℝ ↦ DM x.1 x.2) (U ×ˢ univ))
    (hderiv : ∀ p ∈ U, ∀ t : ℝ, HasFDerivAt (fun q ↦ M q t) (DM p t) p) (t : ℝ) :
    ContDiffOn ℝ 1 (fun q ↦ dysonSeriesLeft (M q) t) U := by
  simpa only [linearPropagator_zero_right] using
    contDiffOn_linearPropagator hU hM hDM hderiv t 0

/-- Compact-interval `[a, b]`-restricted Duhamel Fréchet derivative for the clamped linear
propagator `q ↦ linearPropagator (extendIcc a b hab (M q)) t s₀`. -/
theorem hasFDerivAt_linearPropagator_extendIcc {U : Set E} (hU : IsOpen U) {a b : ℝ} (hab : a ≤ b)
    {M : E → ℝ → B} {DM : E → ℝ → E →L[ℝ] B}
    (hM : ContinuousOn (fun x : E × ℝ ↦ M x.1 x.2) (U ×ˢ Icc a b))
    (hDM : ContinuousOn (fun x : E × ℝ ↦ DM x.1 x.2) (U ×ˢ Icc a b))
    (hderiv : ∀ p ∈ U, ∀ t ∈ Icc a b, HasFDerivAt (fun q ↦ M q t) (DM p t) p)
    {p : E} (hp : p ∈ U) (t s₀ : ℝ) :
    HasFDerivAt (fun q ↦ linearPropagator (extendIcc a b hab (M q)) t s₀)
      (linearPropagatorFDeriv (fun q ↦ extendIcc a b hab (M q))
        (fun q ↦ extendIcc a b hab (DM q)) p t s₀) p :=
  hasFDerivAt_linearPropagator hU (continuousOn_extendIcc_prod hab hM)
    (continuousOn_extendIcc_prod hab hDM)
    (fun q hq s ↦ hasFDerivAt_extendIcc hab (hderiv q hq) s) hp t s₀

/-- Compact-interval `[a, b]`-restricted $C^1$ parameter dependence of the clamped linear
propagator `q ↦ linearPropagator (extendIcc a b hab (M q)) t s₀`. -/
theorem contDiffOn_linearPropagator_extendIcc {U : Set E} (hU : IsOpen U) {a b : ℝ} (hab : a ≤ b)
    {M : E → ℝ → B} {DM : E → ℝ → E →L[ℝ] B}
    (hM : ContinuousOn (fun x : E × ℝ ↦ M x.1 x.2) (U ×ˢ Icc a b))
    (hDM : ContinuousOn (fun x : E × ℝ ↦ DM x.1 x.2) (U ×ˢ Icc a b))
    (hderiv : ∀ p ∈ U, ∀ t ∈ Icc a b, HasFDerivAt (fun q ↦ M q t) (DM p t) p) (t s₀ : ℝ) :
    ContDiffOn ℝ 1 (fun q ↦ linearPropagator (extendIcc a b hab (M q)) t s₀) U :=
  contDiffOn_linearPropagator hU (continuousOn_extendIcc_prod hab hM)
    (continuousOn_extendIcc_prod hab hDM)
    (fun q hq s ↦ hasFDerivAt_extendIcc hab (hderiv q hq) s) t s₀

/-- Compact-interval `[a, b]`-restricted Duhamel Fréchet derivative for the clamped left Dyson
series `q ↦ dysonSeriesLeft (extendIcc a b hab (M q)) t`. -/
theorem hasFDerivAt_dysonSeriesLeft_extendIcc {U : Set E} (hU : IsOpen U) {a b : ℝ} (hab : a ≤ b)
    {M : E → ℝ → B} {DM : E → ℝ → E →L[ℝ] B}
    (hM : ContinuousOn (fun x : E × ℝ ↦ M x.1 x.2) (U ×ˢ Icc a b))
    (hDM : ContinuousOn (fun x : E × ℝ ↦ DM x.1 x.2) (U ×ˢ Icc a b))
    (hderiv : ∀ p ∈ U, ∀ t ∈ Icc a b, HasFDerivAt (fun q ↦ M q t) (DM p t) p)
    {p : E} (hp : p ∈ U) (t : ℝ) :
    HasFDerivAt (fun q ↦ dysonSeriesLeft (extendIcc a b hab (M q)) t)
      (dysonLeftFDeriv (fun q ↦ extendIcc a b hab (M q))
        (fun q ↦ extendIcc a b hab (DM q)) p t) p :=
  hasFDerivAt_dysonSeriesLeft hU (continuousOn_extendIcc_prod hab hM)
    (continuousOn_extendIcc_prod hab hDM)
    (fun q hq s ↦ hasFDerivAt_extendIcc hab (hderiv q hq) s) hp t

/-- Compact-interval `[a, b]`-restricted $C^1$ parameter dependence of the clamped left Dyson
series `q ↦ dysonSeriesLeft (extendIcc a b hab (M q)) t`. -/
theorem contDiffOn_dysonSeriesLeft_extendIcc {U : Set E} (hU : IsOpen U) {a b : ℝ} (hab : a ≤ b)
    {M : E → ℝ → B} {DM : E → ℝ → E →L[ℝ] B}
    (hM : ContinuousOn (fun x : E × ℝ ↦ M x.1 x.2) (U ×ˢ Icc a b))
    (hDM : ContinuousOn (fun x : E × ℝ ↦ DM x.1 x.2) (U ×ˢ Icc a b))
    (hderiv : ∀ p ∈ U, ∀ t ∈ Icc a b, HasFDerivAt (fun q ↦ M q t) (DM p t) p) (t : ℝ) :
    ContDiffOn ℝ 1 (fun q ↦ dysonSeriesLeft (extendIcc a b hab (M q)) t) U :=
  contDiffOn_dysonSeriesLeft hU (continuousOn_extendIcc_prod hab hM)
    (continuousOn_extendIcc_prod hab hDM)
    (fun q hq s ↦ hasFDerivAt_extendIcc hab (hderiv q hq) s) t

end ParametricFDeriv

/-! ### Open Uniform-Invertibility Domains in Banach Algebras -/

section OpenUnitsIcc

/-- In any normed ring `B` with summable geometric series (in particular, any Banach algebra), if a
parametric path `F : X → ℝ → B` is jointly continuous on `U ×ˢ [a, b]` with `U` open, then the set
of parameters `p ∈ U` for which `F p t` is invertible for all `t ∈ [a, b]` is open. -/
theorem isOpen_setOf_forall_Icc_isUnit {X B : Type*} [TopologicalSpace X] [NormedRing B]
    [HasSummableGeomSeries B] {U : Set X} {a b : ℝ} {F : X → ℝ → B} (hU : IsOpen U)
    (hF : ContinuousOn (fun x : X × ℝ ↦ F x.1 x.2) (U ×ˢ Icc a b)) :
    IsOpen {p ∈ U | ∀ t ∈ Icc a b, IsUnit (F p t)} := by
  have hFsub : ContinuousOn (fun x : X × Icc a b ↦ F x.1 x.2.val) (U ×ˢ univ) :=
    hF.comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)).continuousOn
      fun x hx ↦ ⟨hx.1, x.2.property⟩
  have hopen : IsOpen (U ×ˢ (univ : Set (Icc a b))) := hU.prod isOpen_univ
  have hcomp : IsCompact (univ : Set (Icc a b)) := isCompact_iff_isCompact_univ.1 isCompact_Icc
  rw [isOpen_iff_mem_nhds]
  rintro p ⟨hpU, hpunit⟩
  have hev : ∀ᶠ q in 𝓝 p, ∀ t : Icc a b, t ∈ (univ : Set (Icc a b)) → IsUnit (F q t.val) := by
    refine hcomp.eventually_forall_of_forall_eventually fun t _ ↦ ?_
    have hcontAt : ContinuousAt (fun x : X × Icc a b ↦ F x.1 x.2.val) (p, t) :=
      hFsub.continuousAt (hopen.mem_nhds ⟨hpU, trivial⟩)
    exact hcontAt.eventually (Units.isOpen.mem_nhds (hpunit t.val t.property))
  filter_upwards [hU.mem_nhds hpU, hev] with q hqU hqunit
  exact ⟨hqU, fun t ht ↦ hqunit ⟨t, ht⟩ trivial⟩

end OpenUnitsIcc

end TauCeti

/-! ### Matrix-Inverse Fréchet / $C^m$ Calculus and Open Uniform-Invertibility Domains -/

namespace Matrix

section MatrixInverseCalculus

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n]

/-- **Fréchet derivative of matrix inversion.** At any invertible matrix `A : Matrix n n 𝕜` over a
complete nontrivially normed field `𝕜` (equipped with the operator norm `Matrix.Norms.Operator`),
the matrix inverse map `Inv.inv` has Fréchet derivative
`H ↦ -(A⁻¹ * H * A⁻¹)` = `-ContinuousLinearMap.mulLeftRight 𝕜 (Matrix n n 𝕜) A⁻¹ A⁻¹`. -/
theorem hasFDerivAt_inv_of_isUnit [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {A : Matrix n n 𝕜} (hA : IsUnit A) :
    HasFDerivAt (Inv.inv : Matrix n n 𝕜 → Matrix n n 𝕜)
      (-ContinuousLinearMap.mulLeftRight 𝕜 (Matrix n n 𝕜) A⁻¹ A⁻¹) A := by
  obtain ⟨u, rfl⟩ := hA
  have hinv_eq : (Inv.inv : Matrix n n 𝕜 → Matrix n n 𝕜) = Ring.inverse :=
    funext nonsing_inv_eq_ringInverse
  rw [hinv_eq, Ring.inverse_unit]
  exact hasFDerivAt_ringInverse (𝕜 := 𝕜) u

/-- **Strict Fréchet derivative of matrix inversion** at an invertible matrix `A : Matrix n n 𝕜`
over a complete nontrivially normed field `𝕜`. -/
theorem hasStrictFDerivAt_inv_of_isUnit [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {A : Matrix n n 𝕜} (hA : IsUnit A) :
    HasStrictFDerivAt (Inv.inv : Matrix n n 𝕜 → Matrix n n 𝕜)
      (-ContinuousLinearMap.mulLeftRight 𝕜 (Matrix n n 𝕜) A⁻¹ A⁻¹) A := by
  obtain ⟨u, rfl⟩ := hA
  have hinv_eq : (Inv.inv : Matrix n n 𝕜 → Matrix n n 𝕜) = Ring.inverse :=
    funext nonsing_inv_eq_ringInverse
  rw [hinv_eq, Ring.inverse_unit]
  exact hasStrictFDerivAt_ringInverse (𝕜 := 𝕜) u

/-- **$C^m$ regularity of matrix inversion at an invertible matrix.** For any smoothness order
`m : WithTop ℕ∞` (including `ℕ`, `∞`, and `ω`) and any invertible matrix `A : Matrix n n 𝕜` over a
complete nontrivially normed field `𝕜`, `Inv.inv` is `ContDiffAt 𝕜 m` at `A`. -/
theorem contDiffAt_inv_of_isUnit [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {m : WithTop ℕ∞} {A : Matrix n n 𝕜} (hA : IsUnit A) :
    ContDiffAt 𝕜 m (Inv.inv : Matrix n n 𝕜 → Matrix n n 𝕜) A := by
  obtain ⟨u, rfl⟩ := hA
  have hinv_eq : (Inv.inv : Matrix n n 𝕜 → Matrix n n 𝕜) = Ring.inverse :=
    funext nonsing_inv_eq_ringInverse
  rw [hinv_eq]
  exact contDiffAt_ringInverse (n := m) 𝕜 u

/-- **$C^m$ regularity of matrix inversion on the open general linear group `{A | IsUnit A}`.** -/
theorem contDiffOn_inv_isUnit [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {m : WithTop ℕ∞} :
    ContDiffOn 𝕜 m (Inv.inv : Matrix n n 𝕜 → Matrix n n 𝕜) {A : Matrix n n 𝕜 | IsUnit A} :=
  fun _ hA ↦ (contDiffAt_inv_of_isUnit hA).contDiffWithinAt

/-- **Openness of the uniform-invertibility domain over a compact interval.** If
`X : E → ℝ → Matrix n n 𝕜` is jointly continuous on `U ×ˢ [a, b]` with `U` open in a topological
space `E` and `𝕜` any normed field (equipped with `Matrix.Norms.Operator`), then
`{p ∈ U | ∀ t ∈ [a, b], IsUnit (X p t)}` is open in `E`. -/
theorem isOpen_setOf_forall_Icc_isUnit {E : Type*} [TopologicalSpace E] [NormedField 𝕜]
    {U : Set E} {a b : ℝ} {X : E → ℝ → Matrix n n 𝕜} (hU : IsOpen U)
    (hX : ContinuousOn (fun x : E × ℝ ↦ X x.1 x.2) (U ×ˢ Icc a b)) :
    IsOpen {p ∈ U | ∀ t ∈ Icc a b, IsUnit (X p t)} := by
  have hentry (i j : n) : Continuous (fun A : Matrix n n 𝕜 ↦ A i j) := by
    refine Metric.continuous_iff.mpr fun A ε hε ↦ ⟨ε, hε, fun B hB ↦ ?_⟩
    rw [dist_eq_norm] at hB ⊢
    have hle : ‖(B - A) i j‖ ≤ ‖B - A‖ := by
      have h1 : ‖(B - A) i j‖₊ ≤ ∑ k, ‖(B - A) i k‖₊ :=
        Finset.single_le_sum (f := fun k ↦ ‖(B - A) i k‖₊) (fun _ _ ↦ zero_le)
          (Finset.mem_univ j)
      have h2 : ∑ k, ‖(B - A) i k‖₊ ≤ Finset.univ.sup fun r ↦ ∑ k, ‖(B - A) r k‖₊ :=
        Finset.le_sup (f := fun r ↦ ∑ k, ‖(B - A) r k‖₊) (Finset.mem_univ i)
      rw [Matrix.linfty_opNorm_def]
      exact_mod_cast h1.trans h2
    exact lt_of_le_of_lt hle hB
  have hdet : Continuous (Matrix.det : Matrix n n 𝕜 → 𝕜) := by
    have hfun : (Matrix.det : Matrix n n 𝕜 → 𝕜) =
        fun A ↦ ∑ σ : Equiv.Perm n, Equiv.Perm.sign σ • ∏ i : n, A (σ i) i :=
      funext Matrix.det_apply
    rw [hfun]
    have hsum : ∀ (s : Finset (Equiv.Perm n)),
        Continuous (fun A : Matrix n n 𝕜 ↦ ∑ σ ∈ s, Equiv.Perm.sign σ • ∏ i : n, A (σ i) i) := by
      intro s
      refine Finset.induction_on s continuous_const fun σ s hσ ih ↦ ?_
      simp only [Finset.sum_insert hσ]
      have hprod : ∀ (t : Finset n), Continuous (fun A : Matrix n n 𝕜 ↦ ∏ i ∈ t, A (σ i) i) := by
        intro t
        refine Finset.induction_on t continuous_const fun i t hi iht ↦ ?_
        simp only [Finset.prod_insert hi]
        exact (hentry (σ i) i).mul iht
      exact ((hprod Finset.univ).const_smul _).add ih
    exact hsum Finset.univ
  have hopen_gl : IsOpen {A : Matrix n n 𝕜 | IsUnit A} := by
    have hset : {A : Matrix n n 𝕜 | IsUnit A} = Matrix.det ⁻¹' {c : 𝕜 | c ≠ 0} := by
      ext A
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Matrix.isUnit_iff_isUnit_det,
        isUnit_iff_ne_zero]
    rw [hset]
    exact isOpen_ne.preimage hdet
  have hXsub : ContinuousOn (fun x : E × Icc a b ↦ X x.1 x.2.val) (U ×ˢ univ) :=
    hX.comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)).continuousOn
      fun x hx ↦ ⟨hx.1, x.2.property⟩
  have hopen : IsOpen (U ×ˢ (univ : Set (Icc a b))) := hU.prod isOpen_univ
  have hcomp : IsCompact (univ : Set (Icc a b)) := isCompact_iff_isCompact_univ.1 isCompact_Icc
  rw [isOpen_iff_mem_nhds]
  rintro p ⟨hpU, hpunit⟩
  have hev : ∀ᶠ q in 𝓝 p, ∀ t : Icc a b, t ∈ (univ : Set (Icc a b)) → IsUnit (X q t.val) := by
    refine hcomp.eventually_forall_of_forall_eventually fun t _ ↦ ?_
    have hcontAt : ContinuousAt (fun x : E × Icc a b ↦ X x.1 x.2.val) (p, t) :=
      hXsub.continuousAt (hopen.mem_nhds ⟨hpU, trivial⟩)
    exact hcontAt.eventually (hopen_gl.mem_nhds (hpunit t.val t.property))
  filter_upwards [hU.mem_nhds hpU, hev] with q hqU hqunit
  exact ⟨hqU, fun t ht ↦ hqunit ⟨t, ht⟩ trivial⟩

end MatrixInverseCalculus

/-! ### Nontrivial `2 × 2` Witnesses for Duhamel Differentiation and Matrix Inversion -/

section Witnesses

/-- Strictly upper-triangular nilpotent `2 × 2` shear matrix `[[0, 1], [0, 0]]`, constructed via
`Matrix.of` as a nontrivial witness for parametric Dyson differentiation and singular matrices. -/
def shearFinTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then (1 : ℝ) else 0

/-- Unfolded `Matrix.of` formula for `Matrix.shearFinTwo`. -/
theorem shearFinTwo_def :
    shearFinTwo = Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then (1 : ℝ) else 0 := by rfl

/-- Entrywise evaluation of `Matrix.shearFinTwo`. -/
@[simp, grind =]
theorem shearFinTwo_apply (i j : Fin 2) :
    shearFinTwo i j = if i = 0 ∧ j = 1 then (1 : ℝ) else 0 := by rfl

/-- `Matrix.shearFinTwo` is nonzero. -/
theorem shearFinTwo_ne_zero : shearFinTwo ≠ 0 := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp at h01

/-- The square of `Matrix.shearFinTwo` is zero. -/
@[simp]
theorem shearFinTwo_mul_self : shearFinTwo * shearFinTwo = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- The determinant of `Matrix.shearFinTwo` is `0`. -/
@[simp]
theorem det_shearFinTwo : shearFinTwo.det = 0 := by
  rw [Matrix.det_fin_two]
  simp

/-- Negative (non-invertible) witness: `Matrix.shearFinTwo` is a nonzero `2 × 2` real matrix that
is not a unit. -/
theorem not_isUnit_shearFinTwo : ¬ IsUnit shearFinTwo := by
  rw [isUnit_iff_isUnit_det, det_shearFinTwo]
  exact not_isUnit_zero

/-- Positive (invertible) witness: for every scalar `c : ℝ`, the shear perturbation
`1 + c • shearFinTwo` is a unit in `Matrix (Fin 2) (Fin 2) ℝ` with inverse `1 - c • shearFinTwo`. -/
theorem isUnit_one_add_smul_shearFinTwo (c : ℝ) : IsUnit (1 + c • shearFinTwo) := by
  refine ⟨⟨1 + c • shearFinTwo, 1 - c • shearFinTwo, ?_, ?_⟩, rfl⟩ <;>
    simp [mul_sub, sub_mul, add_mul, mul_add]

private theorem exp_of_mul_self_eq_zero {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    {a : B} (ha : a * a = 0) :
    NormedSpace.exp a = 1 + a := by
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
  dsimp only
  have hzero : ∀ n : ℕ, 2 ≤ n → ((Nat.factorial n : ℝ)⁻¹ • a ^ n) = 0 := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [pow_add, pow_two, ha, mul_zero, smul_zero]
  rw [tsum_eq_sum (s := Finset.range 2) fun n hn ↦
    hzero n (by simp only [Finset.mem_range, not_lt] at hn; exact hn)]
  simp [Finset.sum_range_succ]

/-- Closed-form left Dyson series of the parametric `2 × 2` shear generator
`p ↦ (fun _ ↦ p • shearFinTwo)`: `dysonSeriesLeft (fun _ ↦ p • shearFinTwo) t =
1 + (t * p) • shearFinTwo`. -/
theorem dysonSeriesLeft_smul_shearFinTwo (p t : ℝ) :
    TauCeti.dysonSeriesLeft (fun _ : ℝ ↦ p • shearFinTwo) t =
      1 + (t * p) • shearFinTwo := by
  rw [TauCeti.dysonSeriesLeft_const, smul_smul, exp_of_mul_self_eq_zero (by simp)]

/-- Exact evaluation of `TauCeti.dysonLeftFDeriv` on the parametric `2 × 2` shear family
`M p _ = p • shearFinTwo`, `DM p _ = (id : ℝ →L[ℝ] ℝ).smulRight shearFinTwo`:
`dysonLeftFDeriv M DM p t v = (t * v) • shearFinTwo`. -/
theorem dysonLeftFDeriv_smul_shearFinTwo_apply (p t v : ℝ) :
    TauCeti.dysonLeftFDeriv (fun q _ : ℝ ↦ q • shearFinTwo)
      (fun _ _ : ℝ ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight shearFinTwo) p t v =
      (t * v) • shearFinTwo := by
  rw [TauCeti.dysonLeftFDeriv_apply continuous_const continuous_const]
  refine (intervalIntegral.integral_congr (g := fun _ : ℝ ↦ v • shearFinTwo) fun s _ ↦ ?_).trans ?_
  · rw [TauCeti.linearPropagator_const, dysonSeriesLeft_smul_shearFinTwo, smul_smul,
      exp_of_mul_self_eq_zero (by simp)]
    simp [add_mul, mul_add]
  · rw [intervalIntegral.integral_const, sub_zero, smul_smul]

/-- Concrete witness of `TauCeti.hasFDerivAt_dysonSeriesLeft` on the nontrivial `2 × 2` parametric
shear ODE `M p t = p • shearFinTwo`. -/
theorem hasFDerivAt_dysonSeriesLeft_smul_shearFinTwo (p t : ℝ) :
    HasFDerivAt (fun q : ℝ ↦ TauCeti.dysonSeriesLeft (fun _ : ℝ ↦ q • shearFinTwo) t)
      (TauCeti.dysonLeftFDeriv (fun q _ : ℝ ↦ q • shearFinTwo)
        (fun _ _ : ℝ ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight shearFinTwo) p t) p := by
  refine TauCeti.hasFDerivAt_dysonSeriesLeft isOpen_univ ?_ ?_ ?_ (mem_univ p) t
  · exact (continuous_fst.smul continuous_const).continuousOn
  · exact continuousOn_const
  · intro q _ _
    exact (hasFDerivAt_id q).smul_const shearFinTwo

end Witnesses

end Matrix
