module

public import PaperLib.Dynamics.Flow.SubmanifoldChart
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Instances.AddCircle.Real

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Compact One-Dimensional $C^1$-Submanifolds and Milnor's Classification

This module develops subspace $C^1$-diffeomorphisms between subsets of real normed vector spaces,
chart characterizations of $1$-dimensional $C^1$-submanifolds, circle $C^1$-diffeomorphisms
modeled on `UnitAddCircle` ($\mathbb{R}/\mathbb{Z}$), pushforward vector fields, the canonical
planar unit-circle parametrization, and Milnor's classification of compact connected
$1$-dimensional $C^1$-submanifolds without boundary in any real normed vector space (in particular
any finite-dimensional real inner product space).

## Main declarations

* `Dynamics.SubspaceC1Diffeomorph`: `abbrev` specializing `Dynamics.SubspaceCkDiffeomorph 1`,
  with compatibility operations (`refl`, `symm`, `trans`, `ofContDiffOn`).
* `Dynamics.isCkSubmanifold_one_univ_iff_subspaceC1Diffeomorph`: local chart characterization of
  $1$-dimensional $C^1$-submanifolds.
* `Dynamics.CircleC1Diffeomorph`: $1$-periodic $C^1$ immersion lifts descending to homeomorphisms
  `UnitAddCircle ≃ₜ M`, with `pushforwardVecField`, `pushforwardVecField_coe`,
  `pushforwardVecField_eq_zero_iff`, `hasDerivAt_lift_comp`, `isCkSubmanifold`, and
  `toSubspaceC1Diffeomorph`.
* `Dynamics.unitCircleLift`, `Dynamics.unitCircleC1Diffeomorph`: canonical $C^1$-diffeomorphism
  onto `Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1`.
* `Dynamics.nonempty_circleC1Diffeomorph_iff`: Milnor's classification theorem.
* `Dynamics.IsCkSubmanifold.nonempty_subspaceC1Diffeomorph_unitCircle`: diffeomorphism onto the
  planar unit circle.
* Positive and sharpness witnesses: `Dynamics.nonempty_circleC1Diffeomorph_unitCircle`,
  `Dynamics.isCkSubmanifold_unitCircle`, `Dynamics.not_nonempty_circleC1Diffeomorph_empty`,
  `Dynamics.not_nonempty_circleC1Diffeomorph_pair`,
  `Dynamics.not_nonempty_circleC1Diffeomorph_singleton`,
  `Dynamics.not_nonempty_circleC1Diffeomorph_zero_axis`.
-/

public section

namespace Dynamics

open Set Filter Topology Metric

/-! ### Subspace $C^1$-diffeomorphisms -/

section SubspaceC1Diffeomorph

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A subspace $C^1$-diffeomorphism between subsets $A \subseteq E$ and $B \subseteq F$ of real
normed vector spaces, defined as `Dynamics.SubspaceCkDiffeomorph 1 A B`. -/
abbrev SubspaceC1Diffeomorph (A : Set E) (B : Set F) := SubspaceCkDiffeomorph 1 A B

namespace SubspaceC1Diffeomorph

/-- The identity subspace $C^1$-diffeomorphism on $A \subseteq E$. -/
abbrev refl (A : Set E) : SubspaceC1Diffeomorph A A := SubspaceCkDiffeomorph.refl 1 A

/-- The inverse of a subspace $C^1$-diffeomorphism. -/
abbrev symm {A : Set E} {B : Set F} (e : SubspaceC1Diffeomorph A B) :
    SubspaceC1Diffeomorph B A :=
  SubspaceCkDiffeomorph.symm e

/-- Composition of two subspace $C^1$-diffeomorphisms. -/
abbrev trans {A : Set E} {B : Set F} {C : Set G}
    (e₁ : SubspaceC1Diffeomorph A B) (e₂ : SubspaceC1Diffeomorph B C) :
    SubspaceC1Diffeomorph A C :=
  SubspaceCkDiffeomorph.trans e₁ e₂

/-- Constructor for a subspace $C^1$-diffeomorphism from globally defined $C^1$ maps on open
neighborhoods `U ⊇ A` and `V ⊇ B`. -/
abbrev ofContDiffOn {A : Set E} {B : Set F} (e : A ≃ₜ B)
    {U : Set E} {V : Set F} (hU : IsOpen U) (hAU : A ⊆ U) (hV : IsOpen V) (hBV : B ⊆ V)
    {f : E → F} {g : F → E} (hf : ContDiffOn ℝ 1 f U) (hg : ContDiffOn ℝ 1 g V)
    (hfe : ∀ y (hy : y ∈ A), f y = (e ⟨y, hy⟩ : F))
    (hge : ∀ z (hz : z ∈ B), g z = (e.symm ⟨z, hz⟩ : E)) :
    SubspaceC1Diffeomorph A B :=
  SubspaceCkDiffeomorph.ofContDiffOn e hU hAU hV hBV hf hg hfe hge

lemma toHomeomorph_refl (A : Set E) :
    (refl A).toHomeomorph = Homeomorph.refl A := rfl

lemma toHomeomorph_symm {A : Set E} {B : Set F} (e : SubspaceC1Diffeomorph A B) :
    e.symm.toHomeomorph = e.toHomeomorph.symm := rfl

lemma toHomeomorph_trans {A : Set E} {B : Set F} {C : Set G}
    (e₁ : SubspaceC1Diffeomorph A B) (e₂ : SubspaceC1Diffeomorph B C) :
    (e₁.trans e₂).toHomeomorph = e₁.toHomeomorph.trans e₂.toHomeomorph := rfl

lemma refl_apply {A : Set E} (x : A) : refl A x = x := rfl

lemma symm_apply {A : Set E} {B : Set F} (e : SubspaceC1Diffeomorph A B) (y : B) :
    e.symm y = e.toHomeomorph.symm y := rfl

lemma trans_apply {A : Set E} {B : Set F} {C : Set G}
    (e₁ : SubspaceC1Diffeomorph A B) (e₂ : SubspaceC1Diffeomorph B C) (x : A) :
    (e₁.trans e₂) x = e₂ (e₁ x) := rfl

lemma symm_symm {A : Set E} {B : Set F} (e : SubspaceC1Diffeomorph A B) :
    e.symm.symm = e := rfl

lemma symm_apply_apply {A : Set E} {B : Set F} (e : SubspaceC1Diffeomorph A B) (x : A) :
    e.symm (e x) = x := e.toHomeomorph.symm_apply_apply x

lemma apply_symm_apply {A : Set E} {B : Set F} (e : SubspaceC1Diffeomorph A B) (y : B) :
    e (e.symm y) = y := e.toHomeomorph.apply_symm_apply y

end SubspaceC1Diffeomorph

end SubspaceC1Diffeomorph

/-! ### Chart characterization of $1$-dimensional $C^1$-submanifolds -/

section ChartCharacterization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A subset $M \subseteq E$ of a real normed vector space is a $1$-dimensional $C^1$-submanifold
of $E$ if and only if every point $p \in M$ admits an open neighborhood $W \subseteq E$ such that
$M \cap W$ is subspace $C^1$-diffeomorphic to an open subset $U \subseteq \mathbb{R}$. -/
theorem isCkSubmanifold_one_univ_iff_subspaceC1Diffeomorph (M : Set E) :
    IsCkSubmanifold 1 (Set.univ : Set E) M 1 ↔
      ∀ p ∈ M, ∃ (W : Set E) (U : Set ℝ),
        IsOpen W ∧ p ∈ W ∧ IsOpen U ∧ Nonempty (SubspaceC1Diffeomorph (M ∩ W) U) := by
  let eqv : (Fin 1 → ℝ) ≃L[ℝ] ℝ := ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ
  rw [isCkSubmanifold_iff]
  constructor
  · rintro ⟨_, _, hcharts⟩ p hp
    obtain ⟨c⟩ := hcharts p hp
    let U : Set ℝ := eqv.symm ⁻¹' c.U
    have hU : IsOpen U := c.isOpen_U.preimage eqv.symm.continuous
    have hmem_psi : ∀ y : ↥(M ∩ c.W), eqv (c.ψ y.val) ∈ U := fun y ↦ by
      have hy : y.val ∈ c.φ '' c.U := by rw [c.image_φ]; exact y.property
      obtain ⟨u, hu, hφu⟩ := hy
      rw [← hφu]; simpa [U, c.left_inv u hu] using hu
    let h : ↥(M ∩ c.W) ≃ₜ ↥U :=
      { toFun := fun y ↦ ⟨eqv (c.ψ y.val), hmem_psi y⟩
        invFun := fun t ↦ ⟨c.φ (eqv.symm t.val), c.image_φ ▸ ⟨eqv.symm t.val, t.property, rfl⟩⟩
        left_inv := fun y ↦ Subtype.ext <| by simpa using c.right_inv y.val y.property
        right_inv := fun t ↦ Subtype.ext <| by simpa using congr_arg eqv (c.left_inv _ t.property)
        continuous_toFun := (eqv.continuous.comp
          (c.contDiffOn_ψ.continuousOn.comp_continuous continuous_subtypeVal
            fun y ↦ y.property.2)).subtype_mk _
        continuous_invFun := (c.contDiffOn_φ.continuousOn.comp_continuous
          (eqv.symm.continuous.comp continuous_subtypeVal) fun t ↦ t.property).subtype_mk _ }
    refine ⟨c.W, U, c.isOpen_W, c.center_mem_W, hU, ⟨SubspaceC1Diffeomorph.ofContDiffOn h
      c.isOpen_W inter_subset_right hU Subset.rfl (eqv.contDiff.comp_contDiffOn c.contDiffOn_ψ)
      (c.contDiffOn_φ.comp eqv.symm.contDiff.contDiffOn fun _ ht ↦ ht)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)⟩⟩
  · intro hloc
    refine ⟨le_rfl, subset_univ _, fun p hp ↦ ?_⟩
    obtain ⟨W, U, hW, hpW, hU, ⟨e⟩⟩ := hloc p hp
    let t₀ : ℝ := (e.toHomeomorph ⟨p, hp, hpW⟩ : ℝ)
    have ht₀U : t₀ ∈ U := (e.toHomeomorph ⟨p, hp, hpW⟩).property
    obtain ⟨W₁, hW₁, hpW₁, f, hf, hfe⟩ := e.fwd_ext p ⟨hp, hpW⟩
    obtain ⟨U₁, hU₁, ht₀U₁, g, hg, hge⟩ := e.inv_ext t₀ ht₀U
    have hgt₀ : g t₀ = p := (hge t₀ ht₀U ht₀U₁).trans <| by simp [t₀]
    let U₂ : Set ℝ := (U ∩ U₁) ∩ g ⁻¹' (W ∩ W₁)
    have hU₂ : IsOpen U₂ :=
      (hg.continuousOn.mono inter_subset_right).isOpen_inter_preimage (hU.inter hU₁) (hW.inter hW₁)
    have ht₀U₂ : t₀ ∈ U₂ := ⟨⟨ht₀U, ht₀U₁⟩, by simpa [mem_preimage, hgt₀] using ⟨hpW, hpW₁⟩⟩
    obtain ⟨W₀, hW₀, hW₀_eq⟩ := isOpen_induced_iff.mp
      ((hU₂.preimage continuous_subtypeVal).preimage e.toHomeomorph.continuous)
    let W' : Set E := W ∩ W₁ ∩ W₀
    have hpW₀ : p ∈ W₀ := by
      have : (⟨p, hp, hpW⟩ : ↥(M ∩ W)) ∈ Subtype.val ⁻¹' W₀ := by rw [hW₀_eq]; exact ht₀U₂
      exact this
    have hgf : ∀ y ∈ M ∩ W', f y ∈ U₂ ∧ g (f y) = y := by
      rintro y ⟨hyM, ⟨hyW, hyW₁⟩, hyW₀⟩
      have hyS : (e.toHomeomorph ⟨y, hyM, hyW⟩ : ℝ) ∈ U₂ := by
        have : (⟨y, hyM, hyW⟩ : ↥(M ∩ W)) ∈ Subtype.val ⁻¹' W₀ := hyW₀
        rwa [hW₀_eq] at this
      have hfy : f y = (e.toHomeomorph ⟨y, hyM, hyW⟩ : ℝ) := hfe y ⟨hyM, hyW⟩ hyW₁
      have hfyU₂ : f y ∈ U₂ := hfy.symm ▸ hyS
      refine ⟨hfyU₂, ?_⟩
      rw [hge (f y) hfyU₂.1.1 hfyU₂.1.2, show (⟨f y, hfyU₂.1.1⟩ : U) = e.toHomeomorph ⟨y, hyM, hyW⟩
        from Subtype.ext hfy, e.toHomeomorph.symm_apply_apply]
    have hfg : ∀ t ∈ U₂, g t ∈ M ∩ W' ∧ f (g t) = t := by
      intro t ht
      have hgt_eq : g t = (e.toHomeomorph.symm ⟨t, ht.1.1⟩ : E) := hge t ht.1.1 ht.1.2
      have hgt_mem : g t ∈ M ∩ W := hgt_eq ▸ (e.toHomeomorph.symm ⟨t, ht.1.1⟩).property
      have hsub : (⟨g t, hgt_mem⟩ : ↥(M ∩ W)) = e.toHomeomorph.symm ⟨t, ht.1.1⟩ :=
        Subtype.ext hgt_eq
      have hgt_W₀ : g t ∈ W₀ := by
        have : (⟨g t, hgt_mem⟩ : ↥(M ∩ W)) ∈ Subtype.val ⁻¹' W₀ := by
          rw [hW₀_eq]; change (e.toHomeomorph ⟨g t, hgt_mem⟩ : ℝ) ∈ U₂
          rw [hsub, e.toHomeomorph.apply_symm_apply]; exact ht
        exact this
      refine ⟨⟨hgt_mem.1, ⟨ht.2.1, ht.2.2⟩, hgt_W₀⟩, ?_⟩
      rw [hfe (g t) hgt_mem ht.2.2, hsub, e.toHomeomorph.apply_symm_apply]
    refine ⟨{
      U := (fun u ↦ t₀ + eqv u) ⁻¹' U₂, W := W'
      φ := fun u ↦ g (t₀ + eqv u), ψ := fun y ↦ eqv.symm (f y - t₀)
      isOpen_U := hU₂.preimage (continuous_const.add eqv.continuous)
      zero_mem_U := by simpa [mem_preimage] using ht₀U₂
      isOpen_W := (hW.inter hW₁).inter hW₀
      center_mem_W := ⟨⟨hpW, hpW₁⟩, hpW₀⟩, W_subset := subset_univ _
      contDiffOn_φ := hg.comp (contDiff_const.add eqv.contDiff).contDiffOn fun _ hu ↦ hu.1.2
      φ_zero := by simpa using hgt₀
      contDiffOn_ψ := eqv.symm.contDiff.comp_contDiffOn
        ((hf.mono (inter_subset_left.trans inter_subset_right)).sub contDiffOn_const)
      ψ_center := by simp [hfe p ⟨hp, hpW⟩ hpW₁, t₀]
      image_φ := Set.ext fun y ↦ ⟨fun ⟨u, hu, hy⟩ ↦ hy ▸ (hfg _ hu).1, fun hy ↦
        ⟨eqv.symm (f y - t₀), by simpa [mem_preimage] using (hgf y hy).1,
          by simpa using (hgf y hy).2⟩⟩
      left_inv := fun u hu ↦ by simp [(hfg (t₀ + eqv u) hu).2]
      right_inv := fun y hy ↦ by simpa using (hgf y hy).2 }⟩

end ChartCharacterization

/-! ### Circle $C^1$-diffeomorphisms and pushforward vector fields -/

section CircleC1Diffeomorph

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A circle $C^1$-diffeomorphism onto a subset $M \subseteq E$ of a real normed vector space:
a $1$-periodic $C^1$ immersion $\gamma \colon \mathbb{R} \to E$ ($\gamma'(t) \neq 0$ for all $t$)
descending to a homeomorphism `UnitAddCircle ≃ₜ M`. -/
structure CircleC1Diffeomorph (M : Set E) where
  /-- The $1$-periodic $C^1$ lift $\gamma \colon \mathbb{R} \to E$. -/
  lift : ℝ → E
  /-- Unit periodicity $\gamma(t + 1) = \gamma(t)$. -/
  periodic : Function.Periodic lift 1
  /-- Global $C^1$ regularity of the lift. -/
  contDiff_lift : ContDiff ℝ 1 lift
  /-- Immersion condition $\gamma'(t) \neq 0$ for all $t \in \mathbb{R}$. -/
  deriv_ne_zero : ∀ t : ℝ, deriv lift t ≠ 0
  /-- Containment of the lift inside $M$. -/
  lift_mem : ∀ t : ℝ, lift t ∈ M
  /-- Induced homeomorphism $\mathbb{R}/\mathbb{Z} \simeqₜ M$. -/
  toHomeomorph : UnitAddCircle ≃ₜ M
  /-- Coherence between `toHomeomorph` and `lift` on quotient projections. -/
  toHomeomorph_coe : ∀ t : ℝ, (toHomeomorph (t : UnitAddCircle) : E) = lift t

/-- Helper building a `CircleC1Diffeomorph` from a $1$-periodic $C^1$ immersion whose quotient map
is bijective onto $M$. -/
private noncomputable def mkCircleC1Diffeomorph {M : Set E} (lift : ℝ → E)
    (hper : Function.Periodic lift 1) (hcd : ContDiff ℝ 1 lift)
    (hdne : ∀ t : ℝ, deriv lift t ≠ 0) (hmem : ∀ t : ℝ, lift t ∈ M)
    (hinj : ∀ t s : ℝ, lift t = lift s → (t : UnitAddCircle) = (s : UnitAddCircle))
    (hsurj : ∀ y ∈ M, ∃ t : ℝ, lift t = y) : CircleC1Diffeomorph M :=
  let liftM : ℝ → M := fun t ↦ ⟨lift t, hmem t⟩
  have hperM : Function.Periodic liftM 1 := fun t ↦ Subtype.ext (hper t)
  let f : UnitAddCircle → M := hperM.lift
  have hf_cont : Continuous f := continuous_coinduced_dom.mpr <| by
    change Continuous (fun t : ℝ ↦ f (t : UnitAddCircle))
    rw [show (fun t : ℝ ↦ f (t : UnitAddCircle)) = liftM from funext fun t ↦ hperM.lift_coe t]
    exact hcd.continuous.subtype_mk hmem
  have hf_inj : Function.Injective f := fun x y hxy ↦
    QuotientAddGroup.induction_on x (fun t ↦ QuotientAddGroup.induction_on y fun s h ↦
      hinj t s (by simpa [f, liftM, Function.Periodic.lift_coe] using congr_arg Subtype.val h)) hxy
  have hf_surj : Function.Surjective f := fun ⟨y, hy⟩ ↦
    let ⟨t, ht⟩ := hsurj y hy
    ⟨(t : UnitAddCircle), Subtype.ext <| by simpa [f, liftM, Function.Periodic.lift_coe] using ht⟩
  let e : UnitAddCircle ≃ M := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  have he_cont : Continuous e := hf_cont
  { lift := lift, periodic := hper, contDiff_lift := hcd, deriv_ne_zero := hdne, lift_mem := hmem
    toHomeomorph := he_cont.homeoOfEquivCompactToT2
    toHomeomorph_coe := fun t ↦ by
      change (f (t : UnitAddCircle) : E) = lift t; simp [f, liftM, Function.Periodic.lift_coe] }

namespace CircleC1Diffeomorph

@[ext]
theorem ext {M : Set E} {d₁ d₂ : CircleC1Diffeomorph M} (h : d₁.lift = d₂.lift) : d₁ = d₂ := by
  have hhomeo : d₁.toHomeomorph = d₂.toHomeomorph := by
    ext x
    refine QuotientAddGroup.induction_on x fun t ↦ ?_
    exact (d₁.toHomeomorph_coe t).trans (h ▸ (d₂.toHomeomorph_coe t).symm)
  cases d₁; cases d₂; simp only [mk.injEq]; exact ⟨h, hhomeo⟩

/-- The lift of a `CircleC1Diffeomorph` is differentiable everywhere. -/
theorem differentiable_lift {M : Set E} (d : CircleC1Diffeomorph M) : Differentiable ℝ d.lift :=
  d.contDiff_lift.differentiable one_ne_zero

/-- The lift of a `CircleC1Diffeomorph` is continuous everywhere. -/
theorem continuous_lift {M : Set E} (d : CircleC1Diffeomorph M) : Continuous d.lift :=
  d.contDiff_lift.continuous

/-- The lift of a `CircleC1Diffeomorph` has derivative `deriv d.lift t` at every `t : ℝ`. -/
theorem hasDerivAt_lift {M : Set E} (d : CircleC1Diffeomorph M) (t : ℝ) :
    HasDerivAt d.lift (deriv d.lift t) t :=
  (d.differentiable_lift t).hasDerivAt

/-- The derivative `deriv d.lift` is $1$-periodic. -/
theorem deriv_periodic {M : Set E} (d : CircleC1Diffeomorph M) :
    Function.Periodic (deriv d.lift) 1 := by
  intro t
  have hd := (d.hasDerivAt_lift (t + 1)).scomp t ((hasDerivAt_id t).add_const (1 : ℝ))
  rw [show (d.lift ∘ fun x : ℝ ↦ id x + 1) = d.lift from funext d.periodic, one_smul] at hd
  exact hd.unique (d.hasDerivAt_lift t)

/-- Two real parameters map to the same point under `d.lift` if and only if they represent the
same class in `UnitAddCircle`. -/
theorem lift_eq_lift_iff {M : Set E} (d : CircleC1Diffeomorph M) {t s : ℝ} :
    d.lift t = d.lift s ↔ (t : UnitAddCircle) = (s : UnitAddCircle) := by
  rw [← d.toHomeomorph_coe t, ← d.toHomeomorph_coe s, Subtype.coe_inj,
    d.toHomeomorph.injective.eq_iff]

/-- The range of `d.lift` is all of $M$. -/
theorem range_lift {M : Set E} (d : CircleC1Diffeomorph M) : Set.range d.lift = M := by
  ext y
  refine ⟨fun ⟨t, ht⟩ ↦ ht ▸ d.lift_mem t, fun hy ↦ ?_⟩
  obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (d.toHomeomorph.symm ⟨y, hy⟩)
  exact ⟨t, by rw [← d.toHomeomorph_coe t, ht, d.toHomeomorph.apply_symm_apply]⟩

/-- Every subset admitting a `CircleC1Diffeomorph` is nonempty. -/
theorem nonempty {M : Set E} (d : CircleC1Diffeomorph M) : M.Nonempty := ⟨d.lift 0, d.lift_mem 0⟩

/-- Every subset admitting a `CircleC1Diffeomorph` is compact. -/
theorem isCompact {M : Set E} (d : CircleC1Diffeomorph M) : IsCompact M := by
  have himg : Set.range (fun z : UnitAddCircle ↦ (d.toHomeomorph z : E)) = M := Set.ext fun y ↦
    ⟨fun ⟨z, hz⟩ ↦ hz ▸ (d.toHomeomorph z).property, fun hy ↦ ⟨d.toHomeomorph.symm ⟨y, hy⟩, by
        simp⟩⟩
  rw [← himg]; exact isCompact_range (continuous_subtypeVal.comp d.toHomeomorph.continuous)

/-- Every subset admitting a `CircleC1Diffeomorph` is connected. -/
theorem isConnected {M : Set E} (d : CircleC1Diffeomorph M) : IsConnected M := by
  rw [← d.range_lift]; exact isConnected_range d.continuous_lift

/-- Pushforward of a scalar circle vector field $f \colon \mathbb{R} \to \mathbb{R}$ along
$d \colon \mathbb{R}/\mathbb{Z} \xrightarrow{\sim} M$, evaluated at $y \in M$ via a representative
of $d^{-1}(y)$ in $\mathbb{R}$. -/
noncomputable def pushforwardVecField {M : Set E} (d : CircleC1Diffeomorph M)
    (f : ℝ → ℝ) (y : M) : E :=
  f (Quotient.out (d.toHomeomorph.symm y)) • deriv d.lift (Quotient.out (d.toHomeomorph.symm y))

/-- Definitional equality for `Dynamics.CircleC1Diffeomorph.pushforwardVecField`. -/
lemma pushforwardVecField_def {M : Set E} (d : CircleC1Diffeomorph M) (f : ℝ → ℝ) (y : M) :
    d.pushforwardVecField f y =
      f (Quotient.out (d.toHomeomorph.symm y)) •
        deriv d.lift (Quotient.out (d.toHomeomorph.symm y)) := by rfl

private lemma periodic_eq_of_unitAddCircle_eq {α : Type*} {g : ℝ → α}
    (hg : Function.Periodic g 1) {s t : ℝ} (h : (s : UnitAddCircle) = (t : UnitAddCircle)) :
    g s = g t := by
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp h)
  have hst : t = s + k * (1 : ℝ) := by
    have : (k : ℝ) * 1 = -s + t := by simpa [zsmul_eq_mul] using hk
    linarith
  rw [hst, hg.int_mul k s]

/-- On a $1$-periodic scalar field $f$, `pushforwardVecField` evaluates explicitly to
$f(t) \cdot \gamma'(t)$ at $d([t])$. -/
theorem pushforwardVecField_coe {M : Set E} (d : CircleC1Diffeomorph M)
    {f : ℝ → ℝ} (hf : Function.Periodic f 1) (t : ℝ) :
    d.pushforwardVecField f (d.toHomeomorph (t : UnitAddCircle)) = f t • deriv d.lift t := by
  rw [pushforwardVecField_def, d.toHomeomorph.symm_apply_apply]
  let z : UnitAddCircle := (t : UnitAddCircle)
  have hout : ((Quotient.out z : ℝ) : UnitAddCircle) = (t : UnitAddCircle) := Quotient.out_eq z
  rw [periodic_eq_of_unitAddCircle_eq hf hout,
    periodic_eq_of_unitAddCircle_eq d.deriv_periodic hout]

/-- For a $1$-periodic scalar field $f$, the pushforward vector field vanishes at $d([t])$ if and
only if $f(t) = 0$. -/
theorem pushforwardVecField_eq_zero_iff {M : Set E} (d : CircleC1Diffeomorph M)
    {f : ℝ → ℝ} (hf : Function.Periodic f 1) (t : ℝ) :
    d.pushforwardVecField f (d.toHomeomorph (t : UnitAddCircle)) = 0 ↔ f t = 0 := by
  rw [d.pushforwardVecField_coe hf t, smul_eq_zero]
  exact or_iff_left (d.deriv_ne_zero t)

/-- Chain rule for composing `d.lift` with a differentiable scalar curve
$\gamma \colon \mathbb{R} \to \mathbb{R}$. -/
theorem hasDerivAt_lift_comp {M : Set E} (d : CircleC1Diffeomorph M)
    {γ : ℝ → ℝ} {v s : ℝ} (hγ : HasDerivAt γ v s) :
    HasDerivAt (d.lift ∘ γ) (v • deriv d.lift (γ s)) s :=
  (d.hasDerivAt_lift (γ s)).scomp s hγ

/-- Pushforward ODE chain rule: if $f$ is $1$-periodic and $\gamma'(s) = f(\gamma(s))$, then
$(d.\mathrm{lift} \circ \gamma)'(s)$ equals `d.pushforwardVecField f (d.toHomeomorph (γ s))`. -/
theorem hasDerivAt_lift_comp_pushforward {M : Set E} (d : CircleC1Diffeomorph M)
    {f : ℝ → ℝ} (hf : Function.Periodic f 1) {γ : ℝ → ℝ} {s : ℝ}
    (hγ : HasDerivAt γ (f (γ s)) s) :
    HasDerivAt (d.lift ∘ γ)
      (d.pushforwardVecField f (d.toHomeomorph (γ s : UnitAddCircle))) s := by
  rw [d.pushforwardVecField_coe hf (γ s)]; exact d.hasDerivAt_lift_comp hγ

private lemma exists_localRetraction {M : Set E} (d : CircleC1Diffeomorph M) (t₀ : ℝ) :
    ∃ (I : Set ℝ) (W : Set E) (ψ : E → ℝ),
      IsOpen I ∧ t₀ ∈ I ∧ IsOpen W ∧ d.lift t₀ ∈ W ∧ ContDiffOn ℝ 1 ψ W ∧
      d.lift '' I = M ∩ W ∧ ∀ t ∈ I, ψ (d.lift t) = t := by
  have hv₀ : ‖deriv d.lift t₀‖ ≠ 0 := norm_ne_zero_iff.mpr (d.deriv_ne_zero t₀)
  obtain ⟨ℓ, -, hℓ⟩ := exists_dual_vector ℝ (deriv d.lift t₀) hv₀
  let π : E → ℝ := fun y ↦ ℓ (y - d.lift t₀)
  have hπ_cd : ContDiff ℝ 1 π := ℓ.contDiff.comp (contDiff_id.sub contDiff_const)
  let h : ℝ → ℝ := π ∘ d.lift
  have hh0 : h t₀ = 0 := by simp [h, π]
  have hh_deriv : HasDerivAt h ‖deriv d.lift t₀‖ t₀ := by
    have h1 : HasDerivAt h (ℓ (deriv d.lift t₀)) t₀ :=
      ℓ.hasFDerivAt.comp_hasDerivAt t₀ ((d.hasDerivAt_lift t₀).sub_const _)
    rwa [hℓ] at h1
  let c₀ : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hv₀)
  have hh_fderiv : HasFDerivAt h (c₀ : ℝ →L[ℝ] ℝ) t₀ := by
    convert hh_deriv.hasFDerivAt using 1; ext; simp [c₀, ContinuousLinearEquiv.unitsEquivAut]
  have hcd_at : ContDiffAt ℝ (1 : WithTop ℕ∞) h t₀ := (hπ_cd.comp d.contDiff_lift).contDiffAt
  let φ_inv : ℝ → ℝ := hcd_at.localInverse hh_fderiv one_ne_zero
  obtain ⟨u, hu_nhds, hu_cd⟩ :=
    (show ContDiffAt ℝ (1 : WithTop ℕ∞) φ_inv 0 by
      simpa [hh0] using hcd_at.to_localInverse hh_fderiv one_ne_zero).contDiffOn le_rfl (by simp)
  obtain ⟨V, hVu, hV_open, h0V⟩ := _root_.mem_nhds_iff.mp hu_nhds
  obtain ⟨I₀, hI₀_sub, hI₀_open, ht₀I₀⟩ := _root_.mem_nhds_iff.mp
    (hcd_at.hasStrictFDerivAt hh_fderiv one_ne_zero).eventually_left_inverse
  let W₀ : Set E := π ⁻¹' V; have hW₀_open : IsOpen W₀ := hV_open.preimage hπ_cd.continuous
  have hW₀_mem : d.lift t₀ ∈ W₀ := by
    rw [mem_preimage, show π (d.lift t₀) = 0 by simp [π]]; exact h0V
  let I : Set ℝ := I₀ ∩ Ioo (t₀ - 1 / 2) (t₀ + 1 / 2) ∩ d.lift ⁻¹' W₀
  have hI_open : IsOpen I :=
    (hI₀_open.inter isOpen_Ioo).inter (hW₀_open.preimage d.continuous_lift)
  have ht₀I : t₀ ∈ I := ⟨⟨ht₀I₀, by constructor <;> linarith⟩, hW₀_mem⟩
  obtain ⟨W₁, hW₁_open, hW₁_eq⟩ := isOpen_induced_iff.mp <|
    d.toHomeomorph.isOpenMap _ (QuotientAddGroup.isOpenMap_coe _ hI_open)
  have hmem_W₁ : ∀ y : M, y.val ∈ W₁ ↔ ∃ t ∈ I, d.lift t = y.val := fun y ↦ by
    change y ∈ Subtype.val ⁻¹' W₁ ↔ _; rw [hW₁_eq]
    exact ⟨fun ⟨_, ⟨t, htI, rfl⟩, hy⟩ ↦ ⟨t, htI, by rw [← d.toHomeomorph_coe t, hy]⟩,
      fun ⟨t, htI, hty⟩ ↦ ⟨(t : UnitAddCircle), ⟨t, htI, rfl⟩,
        Subtype.ext ((d.toHomeomorph_coe t).trans hty)⟩⟩
  refine ⟨I, W₀ ∩ W₁, φ_inv ∘ π, hI_open, ht₀I, hW₀_open.inter hW₁_open,
    ⟨hW₀_mem, (hmem_W₁ ⟨d.lift t₀, d.lift_mem t₀⟩).mpr ⟨t₀, ht₀I, rfl⟩⟩,
    (hu_cd.mono hVu).comp (hπ_cd.contDiffOn.mono inter_subset_left) fun _ hy ↦ hy.1, ?_,
    fun t ht ↦ hI₀_sub ht.1.1⟩
  ext y
  exact ⟨fun ⟨t, htI, hty⟩ ↦ hty ▸ ⟨d.lift_mem t, htI.2,
      (hmem_W₁ ⟨d.lift t, d.lift_mem t⟩).mpr ⟨t, htI, rfl⟩⟩,
    fun ⟨hyM, _, hyW₁⟩ ↦ (hmem_W₁ ⟨y, hyM⟩).mp hyW₁⟩

/-- Any subset admitting a `CircleC1Diffeomorph` is a $1$-dimensional $C^1$-submanifold of $E$. -/
theorem isCkSubmanifold {M : Set E} (d : CircleC1Diffeomorph M) :
    IsCkSubmanifold 1 (Set.univ : Set E) M 1 := by
  let eqv : (Fin 1 → ℝ) ≃L[ℝ] ℝ := ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ
  refine ⟨le_rfl, subset_univ _, fun p hp ↦ ?_⟩
  obtain ⟨t₀, rfl⟩ := d.range_lift.symm ▸ hp
  obtain ⟨I, W, ψ, hI_open, ht₀I, hW_open, hW_mem, hψ_cd, hlift_img, hψ_left⟩ :=
    d.exists_localRetraction t₀
  refine ⟨{
    U := (fun u ↦ t₀ + eqv u) ⁻¹' I, W := W
    φ := fun u ↦ d.lift (t₀ + eqv u), ψ := fun y ↦ eqv.symm (ψ y - t₀)
    isOpen_U := hI_open.preimage (continuous_const.add eqv.continuous)
    zero_mem_U := by simpa [mem_preimage] using ht₀I
    isOpen_W := hW_open, center_mem_W := hW_mem, W_subset := subset_univ _
    contDiffOn_φ := (d.contDiff_lift.comp (contDiff_const.add eqv.contDiff)).contDiffOn
    φ_zero := by simp
    contDiffOn_ψ := eqv.symm.contDiff.comp_contDiffOn (hψ_cd.sub contDiffOn_const)
    ψ_center := by simp [hψ_left t₀ ht₀I]
    image_φ := by
      rw [← hlift_img]
      exact Set.ext fun y ↦ ⟨fun ⟨u, hu, hy⟩ ↦ ⟨t₀ + eqv u, hu, hy⟩,
        fun ⟨t, htI, hy⟩ ↦ ⟨eqv.symm (t - t₀), by simpa [mem_preimage] using htI, by simpa⟩⟩
    left_inv := fun u hu ↦ by simp [hψ_left (t₀ + eqv u) hu]
    right_inv := fun y hy ↦ by
      obtain ⟨t, htI, rfl⟩ := hlift_img.symm ▸ hy; simp [hψ_left t htI] }⟩

private lemma exists_transfer_ext {M₁ : Set E} {M₂ : Set F}
    (d₁ : CircleC1Diffeomorph M₁) (d₂ : CircleC1Diffeomorph M₂) :
    ∀ x ∈ M₁, ∃ U : Set E, IsOpen U ∧ x ∈ U ∧
      ∃ f : E → F, ContDiffOn ℝ 1 f U ∧
        ∀ y (hy : y ∈ M₁), y ∈ U →
          f y = ((d₁.toHomeomorph.symm.trans d₂.toHomeomorph) ⟨y, hy⟩ : F) := by
  intro x hx
  obtain ⟨t₀, rfl⟩ := d₁.range_lift.symm ▸ hx
  obtain ⟨I, W, ψ, -, -, hW_open, hW_mem, hψ_cd, hlift_img, hψ_left⟩ :=
    d₁.exists_localRetraction t₀
  refine ⟨W, hW_open, hW_mem, d₂.lift ∘ ψ, d₂.contDiff_lift.comp_contDiffOn hψ_cd, ?_⟩
  intro y hy hyW
  have hyimg : y ∈ d₁.lift '' I := by rw [hlift_img]; exact ⟨hy, hyW⟩
  obtain ⟨t, htI, rfl⟩ := hyimg
  change d₂.lift (ψ (d₁.lift t)) = (d₂.toHomeomorph (d₁.toHomeomorph.symm ⟨d₁.lift t, hy⟩) : F)
  rw [hψ_left t htI, show (⟨d₁.lift t, hy⟩ : M₁) = d₁.toHomeomorph (t : UnitAddCircle) from
    Subtype.ext (d₁.toHomeomorph_coe t).symm, d₁.toHomeomorph.symm_apply_apply,
    d₂.toHomeomorph_coe]

/-- Any two `CircleC1Diffeomorph`s induce a `SubspaceC1Diffeomorph` between their target sets. -/
noncomputable def toSubspaceC1Diffeomorph {M₁ : Set E} {M₂ : Set F}
    (d₁ : CircleC1Diffeomorph M₁) (d₂ : CircleC1Diffeomorph M₂) :
    SubspaceC1Diffeomorph M₁ M₂ where
  toHomeomorph := d₁.toHomeomorph.symm.trans d₂.toHomeomorph
  fwd_ext := exists_transfer_ext d₁ d₂
  inv_ext := exists_transfer_ext d₂ d₁

@[simp] lemma toSubspaceC1Diffeomorph_toHomeomorph {M₁ : Set E} {M₂ : Set F}
    (d₁ : CircleC1Diffeomorph M₁) (d₂ : CircleC1Diffeomorph M₂) :
    (d₁.toSubspaceC1Diffeomorph d₂).toHomeomorph = d₁.toHomeomorph.symm.trans d₂.toHomeomorph := by
  rfl

lemma toSubspaceC1Diffeomorph_apply {M₁ : Set E} {M₂ : Set F}
    (d₁ : CircleC1Diffeomorph M₁) (d₂ : CircleC1Diffeomorph M₂) (x : M₁) :
    d₁.toSubspaceC1Diffeomorph d₂ x = d₂.toHomeomorph (d₁.toHomeomorph.symm x) := by rfl

end CircleC1Diffeomorph

/-- Canonical $1$-periodic parametrization $t \mapsto (\cos(2\pi t), \sin(2\pi t))$ of the
Euclidean unit circle in $\mathbb{R}^2$. -/
noncomputable def unitCircleLift (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)]

lemma unitCircleLift_def (t : ℝ) :
    unitCircleLift t = (EuclideanSpace.equiv (Fin 2) ℝ).symm
      ![Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)] := by rfl

@[simp] lemma unitCircleLift_apply_zero (t : ℝ) :
    unitCircleLift t 0 = Real.cos (2 * Real.pi * t) := by rfl

@[simp] lemma unitCircleLift_apply_one (t : ℝ) :
    unitCircleLift t 1 = Real.sin (2 * Real.pi * t) := by rfl

private lemma unitCircleLift_eq_smul_add (t : ℝ) :
    unitCircleLift t =
      Real.cos (2 * Real.pi * t) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        Real.sin (2 * Real.pi * t) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  ext i; fin_cases i <;> simp [unitCircleLift]

/-- Canonical `CircleC1Diffeomorph` onto the Euclidean unit circle
`Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1`, induced by
$t \mapsto (\cos(2\pi t), \sin(2\pi t))$. -/
noncomputable def unitCircleC1Diffeomorph :
    CircleC1Diffeomorph (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  mkCircleC1Diffeomorph unitCircleLift
    (fun t ↦ by ext i; fin_cases i <;> simp [mul_add, Real.cos_add_two_pi, Real.sin_add_two_pi])
    (by
      rw [funext unitCircleLift_eq_smul_add]
      exact ((Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).smul contDiff_const).add
        ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).smul contDiff_const))
    (fun t ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * s) (2 * Real.pi) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
      have hd : HasDerivAt unitCircleLift
          ((-Real.sin (2 * Real.pi * t) * (2 * Real.pi)) • EuclideanSpace.single (0 : Fin 2) 1 +
            (Real.cos (2 * Real.pi * t) * (2 * Real.pi)) • EuclideanSpace.single (1 : Fin 2) 1)
          t := by
        rw [funext unitCircleLift_eq_smul_add]
        exact (((Real.hasDerivAt_cos _).comp t hlin).smul_const _).add
          (((Real.hasDerivAt_sin _).comp t hlin).smul_const _)
      rw [hd.deriv]; intro hzero; have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      have hs0 : Real.sin (2 * Real.pi * t) = 0 := by
        have h : -Real.sin (2 * Real.pi * t) * (2 * Real.pi) = 0 := by
          simpa using congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) hzero
        exact neg_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hpi)
      have hc0 : Real.cos (2 * Real.pi * t) = 0 := by
        have h : Real.cos (2 * Real.pi * t) * (2 * Real.pi) = 0 := by
          simpa using congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) hzero
        exact (mul_eq_zero.mp h).resolve_right hpi
      have hsq := Real.cos_sq_add_sin_sq (2 * Real.pi * t)
      rw [hc0, hs0] at hsq; norm_num at hsq)
    (fun t ↦ by
      rw [mem_sphere_zero_iff_norm]
      have hsq : ‖unitCircleLift t‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, Real.cos_sq_add_sin_sq]
      nlinarith [norm_nonneg (unitCircleLift t)])
    (fun t s hval ↦ by
      have hexp : Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) =
          Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I) := Complex.ext
        (by rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re]
            exact congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) hval)
        (by rw [Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im]
            exact congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) hval)
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
      have h2 : 2 * Real.pi * t = 2 * Real.pi * s + k * (2 * Real.pi) := by
        simpa [mul_assoc] using congr_arg Complex.im hk
      have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      have hts : t = s + k := by
        linarith [(mul_eq_zero.mp (by linarith : 2 * Real.pi * (t - s - k) = 0)).resolve_left hpi]
      rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
      exact ⟨-k, by simp [zsmul_eq_mul]; linarith⟩)
    (fun v hv ↦ by
      let z : ℂ := ⟨v 0, v 1⟩
      have hz_sq : Complex.normSq z = 1 := by
        have hsq : ‖v‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp hv]; norm_num
        rw [EuclideanSpace.norm_sq_eq] at hsq
        simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] at hsq
        simp [z, Complex.normSq_apply, sq] at hsq ⊢; linarith
      have hz_norm : ‖z‖ = 1 := by rw [Complex.norm_def, hz_sq, Real.sqrt_one]
      have hz_ne : z ≠ 0 := fun h ↦ by rw [h, map_zero] at hz_sq; norm_num at hz_sq
      refine ⟨z.arg / (2 * Real.pi), ?_⟩
      have harg : 2 * Real.pi * (z.arg / (2 * Real.pi)) = z.arg :=
        mul_div_cancel₀ _ (by positivity)
      ext i; fin_cases i
      · change Real.cos (2 * Real.pi * (z.arg / (2 * Real.pi))) = v 0
        rw [harg]; simpa [z, hz_norm] using Complex.cos_arg hz_ne
      · change Real.sin (2 * Real.pi * (z.arg / (2 * Real.pi))) = v 1
        rw [harg]; simpa [z, hz_norm] using Complex.sin_arg z)

@[simp] lemma unitCircleC1Diffeomorph_lift :
    unitCircleC1Diffeomorph.lift = unitCircleLift := by rfl

end CircleC1Diffeomorph

/-! ### Milnor's classification of compact connected $1$-dimensional $C^1$-submanifolds -/

section MilnorClassification

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A local unit-speed $C^1$ chart for a $1$-dimensional submanifold $M \subseteq E$ centered at
$p \in M$. -/
private structure UnitSpeedChart (M : Set E) (p : E) where
  radius : ℝ
  radius_pos : 0 < radius
  W : Set E
  isOpen_W : IsOpen W
  mem_W : p ∈ W
  α : ℝ → E
  ψ : E → ℝ
  contDiffOn_α : ContDiffOn ℝ 1 α (Ioo (-radius) radius)
  α_zero : α 0 = p
  norm_deriv_α : ∀ t ∈ Ioo (-radius) radius, ‖deriv α t‖ = 1
  image_α : α '' Ioo (-radius) radius = M ∩ W
  contDiffOn_ψ : ContDiffOn ℝ 1 ψ W
  left_inv : ∀ t ∈ Ioo (-radius) radius, ψ (α t) = t
  right_inv : ∀ y ∈ M ∩ W, α (ψ y) = y

private lemma UnitSpeedChart.mem_domain_of_mem {M : Set E} {p : E} (u : UnitSpeedChart M p)
    {y : E} (hy : y ∈ M ∩ u.W) : u.ψ y ∈ Ioo (-u.radius) u.radius := by
  obtain ⟨t, ht, rfl⟩ := u.image_α.symm ▸ hy; rwa [u.left_inv t ht]

private lemma UnitSpeedChart.mem_M {M : Set E} {p : E} (u : UnitSpeedChart M p)
    {t : ℝ} (ht : t ∈ Ioo (-u.radius) u.radius) : u.α t ∈ M :=
  (show u.α t ∈ M ∩ u.W by rw [← u.image_α]; exact ⟨t, ht, rfl⟩).1

private lemma UnitSpeedChart.mem_W_apply {M : Set E} {p : E} (u : UnitSpeedChart M p)
    {t : ℝ} (ht : t ∈ Ioo (-u.radius) u.radius) : u.α t ∈ u.W :=
  (show u.α t ∈ M ∩ u.W by rw [← u.image_α]; exact ⟨t, ht, rfl⟩).2

private lemma hasDerivAt_affine {f : ℝ → E} {a c t : ℝ} {v : E}
    (hf : HasDerivAt f v (a + c * t)) :
    HasDerivAt (fun s : ℝ ↦ f (a + c * s)) (c • v) t := by
  have hl : HasDerivAt (fun s : ℝ ↦ a + c * s) c t := by
    simpa using ((hasDerivAt_id t).const_mul c).const_add a
  exact hf.scomp t hl

private lemma exists_unitSpeedChart {M : Set E} {p : E}
    (c : SubmanifoldChart 1 Set.univ M 1 p) : Nonempty (UnitSpeedChart M p) := by
  let eqv : (Fin 1 → ℝ) ≃L[ℝ] ℝ := ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ
  let U₀ : Set ℝ := eqv.symm ⁻¹' c.U
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp (c.isOpen_U.preimage eqv.symm.continuous) 0
    (by simpa [U₀] using c.zero_mem_U)
  have hIoo_sub : Ioo (-r) r ⊆ U₀ := fun t ht ↦ hr_ball <| by
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt]; exact ht
  let γ : ℝ → E := fun t ↦ c.φ (eqv.symm t)
  let ψ₀ : E → ℝ := fun y ↦ eqv (c.ψ y)
  have hγ_cd : ContDiffOn ℝ 1 γ (Ioo (-r) r) :=
    c.contDiffOn_φ.comp eqv.symm.contDiff.contDiffOn fun _ ht ↦ hIoo_sub ht
  have hψ₀_cd : ContDiffOn ℝ 1 ψ₀ c.W := eqv.contDiff.comp_contDiffOn c.contDiffOn_ψ
  have hψ₀_γ : ∀ t ∈ Ioo (-r) r, ψ₀ (γ t) = t := fun t ht ↦
    (congr_arg eqv (c.left_inv (eqv.symm t) (hIoo_sub ht))).trans (eqv.apply_symm_apply t)
  have hγ_deriv_ne : ∀ t ∈ Ioo (-r) r, deriv γ t ≠ 0 := by
    intro t ht
    have hγW : γ t ∈ c.W :=
      (show γ t ∈ M ∩ c.W by rw [← c.image_φ]; exact ⟨eqv.symm t, hIoo_sub ht, rfl⟩).2
    have hγ_d := (hγ_cd.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt one_ne_zero
    have hψ_d := (hψ₀_cd.contDiffAt (c.isOpen_W.mem_nhds hγW)).differentiableAt one_ne_zero
    have heq : ψ₀ ∘ γ =ᶠ[𝓝 t] id := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs; exact hψ₀_γ s hs
    have h1 : fderiv ℝ ψ₀ (γ t) (deriv γ t) = 1 :=
      ((hψ_d.hasFDerivAt.comp_hasDerivAt t hγ_d.hasDerivAt).congr_of_eventuallyEq heq.symm).unique
        (hasDerivAt_id t)
    intro h0; rw [h0, map_zero] at h1; norm_num at h1
  let δ₀ : ℝ := r / 2; have hδ₀_eq : δ₀ = r / 2 := rfl; have hδ₀ : 0 < δ₀ := half_pos hr_pos
  have hIcc_sub : Icc (-δ₀) δ₀ ⊆ Ioo (-r) r := fun _ ht ↦
    ⟨by linarith [ht.1, hδ₀_eq, hr_pos], by linarith [ht.2, hδ₀_eq, hr_pos]⟩
  let clamp : ℝ → ℝ := fun u ↦ max (-δ₀) (min δ₀ u)
  have hclamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ u : ℝ, clamp u ∈ Icc (-δ₀) δ₀ := fun _ ↦
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  let v : ℝ → ℝ := fun u ↦ ‖deriv γ (clamp u)‖
  have hv_cont : Continuous v :=
    ((hγ_cd.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).comp_continuous hclamp_cont
      fun u ↦ hIcc_sub (hclamp_mem u)).norm
  have hv_pos : ∀ u : ℝ, 0 < v u := fun u ↦
    norm_pos_iff.mpr (hγ_deriv_ne _ (hIcc_sub (hclamp_mem u)))
  let s : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t, v u
  have hs_deriv : ∀ t : ℝ, HasDerivAt s (v t) t := fun t ↦
    (hv_cont.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hs_cd : ContDiff ℝ 1 s := contDiff_one_iff_deriv.mpr
    ⟨fun t ↦ (hs_deriv t).differentiableAt,
     by rw [show deriv s = v from funext fun t ↦ (hs_deriv t).deriv]; exact hv_cont⟩
  have hs_strict : StrictMono s := strictMono_of_deriv_pos fun t ↦ by
    rw [(hs_deriv t).deriv]; exact hv_pos t
  have hs0 : s 0 = 0 := intervalIntegral.integral_same
  have hs_le : s (-δ₀) ≤ s δ₀ := hs_strict.monotone (by linarith)
  let ε : ℝ := min (-s (-δ₀)) (s δ₀)
  have hε : 0 < ε := lt_min
    (by have := hs_strict (show -δ₀ < 0 by linarith); linarith [hs0])
    (by simpa [hs0] using hs_strict hδ₀)
  let fIcc : ↥(Icc (-δ₀) δ₀) → ↥(Icc (s (-δ₀)) (s δ₀)) :=
    fun x ↦ ⟨s x.val, hs_strict.monotone x.property.1, hs_strict.monotone x.property.2⟩
  have hfIcc_bij : Function.Bijective fIcc :=
    ⟨fun _ _ h ↦ Subtype.ext (hs_strict.injective (congr_arg Subtype.val h)),
     fun ⟨y, hy⟩ ↦ let ⟨t, ht, hst⟩ :=
       intermediate_value_Icc (by linarith : -δ₀ ≤ δ₀) hs_cd.continuous.continuousOn hy
       ⟨⟨t, ht⟩, Subtype.ext hst⟩⟩
  let eIcc : ↥(Icc (-δ₀) δ₀) ≃ₜ ↥(Icc (s (-δ₀)) (s δ₀)) :=
    (show Continuous (Equiv.ofBijective fIcc hfIcc_bij) from
      (hs_cd.continuous.comp continuous_subtypeVal).subtype_mk _).homeoOfEquivCompactToT2
  let clampS : ℝ → ↥(Icc (s (-δ₀)) (s δ₀)) := fun u ↦
    ⟨max (s (-δ₀)) (min (s δ₀) u), le_max_left _ _, max_le hs_le (min_le_left _ _)⟩
  let τ : ℝ → ℝ := fun u ↦ (eIcc.symm (clampS u) : ℝ)
  have hτ_cont : Continuous τ := continuous_subtypeVal.comp <| eIcc.symm.continuous.comp <|
    (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _
  have hK_sub : Ioo (-ε) ε ⊆ Ioo (s (-δ₀)) (s δ₀) := fun _ hu ↦
    ⟨lt_of_le_of_lt (by have := min_le_left (-s (-δ₀)) (s δ₀); linarith) hu.1,
      lt_of_lt_of_le hu.2 (min_le_right _ _)⟩
  have heIcc_apply : ∀ x, (eIcc x : ℝ) = s x.val := fun _ ↦ rfl
  have hτ_s : ∀ t ∈ Icc (-δ₀) δ₀, τ (s t) = t := fun t ht ↦ by
    have hmem : s t ∈ Icc (s (-δ₀)) (s δ₀) := ⟨hs_strict.monotone ht.1, hs_strict.monotone ht.2⟩
    have hc : clampS (s t) = eIcc ⟨t, ht⟩ := Subtype.ext <| by
      rw [heIcc_apply]; simp [clampS, min_eq_right hmem.2, max_eq_right hmem.1]
    simp only [τ, hc, eIcc.symm_apply_apply]
  have hs_τ : ∀ u ∈ Icc (s (-δ₀)) (s δ₀), s (τ u) = u := fun u hu ↦ by
    have hc : clampS u = ⟨u, hu⟩ := Subtype.ext <| by
      simp [clampS, min_eq_right hu.2, max_eq_right hu.1]
    have h := congr_arg Subtype.val (eIcc.apply_symm_apply ⟨u, hu⟩)
    rw [heIcc_apply] at h; simpa only [τ, hc] using h
  have hτ_mem : ∀ u ∈ Ioo (s (-δ₀)) (s δ₀), τ u ∈ Ioo (-δ₀) δ₀ := fun u hu ↦ by
    have hu' := Ioo_subset_Icc_self hu
    have hmem : τ u ∈ Icc (-δ₀) δ₀ := (eIcc.symm (clampS u)).property
    refine ⟨lt_of_le_of_ne hmem.1 fun h ↦ ?_, lt_of_le_of_ne hmem.2 fun h ↦ ?_⟩
    · have := hs_τ u hu'; rw [← h] at this; linarith [hu.1]
    · have := hs_τ u hu'; rw [h] at this; linarith [hu.2]
  have hτ_in : ∀ u ∈ Ioo (-ε) ε, τ u ∈ Ioo (-δ₀) δ₀ := fun u hu ↦ hτ_mem u (hK_sub hu)
  have hτ_dom : ∀ u ∈ Ioo (-ε) ε, τ u ∈ Ioo (-r) r := fun u hu ↦
    hIcc_sub (Ioo_subset_Icc_self (hτ_in u hu))
  have hτ_deriv : ∀ u ∈ Ioo (-ε) ε, HasDerivAt τ (v (τ u))⁻¹ u := fun u hu ↦
    (hs_deriv (τ u)).of_local_left_inverse hτ_cont.continuousAt (hv_pos (τ u)).ne' <| by
      filter_upwards [isOpen_Ioo.mem_nhds (hK_sub hu)] with w hw
      exact hs_τ w (Ioo_subset_Icc_self hw)
  let α : ℝ → E := γ ∘ τ
  have hα_deriv : ∀ u ∈ Ioo (-ε) ε,
      HasDerivAt α ((‖deriv γ (τ u)‖)⁻¹ • deriv γ (τ u)) u := fun u hu ↦ by
    have hτu := Ioo_subset_Icc_self (hτ_in u hu)
    have hγ_at := ((hγ_cd.contDiffAt (isOpen_Ioo.mem_nhds (hτ_dom u hu))).differentiableAt
      one_ne_zero).hasDerivAt
    have hv_eq : v (τ u) = ‖deriv γ (τ u)‖ := by
      simp [v, clamp, min_eq_right hτu.2, max_eq_right hτu.1]
    exact hγ_at.scomp u (hv_eq ▸ hτ_deriv u hu)
  have hα_norm : ∀ u ∈ Ioo (-ε) ε, ‖deriv α u‖ = 1 := fun u hu ↦ by
    rw [(hα_deriv u hu).deriv, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
    exact inv_mul_cancel₀ <| norm_ne_zero_iff.mpr <| hγ_deriv_ne _ (hτ_dom u hu)
  have hα_cd : ContDiffOn ℝ 1 α (Ioo (-ε) ε) := by
    rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 from rfl,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun u hu ↦ (hα_deriv u hu).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero]
    have hcomp : ContinuousOn (fun u ↦ deriv γ (τ u)) (Ioo (-ε) ε) :=
      (hγ_cd.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).comp hτ_cont.continuousOn hτ_dom
    exact ((hcomp.norm.inv₀ fun u hu ↦ norm_ne_zero_iff.mpr <|
      hγ_deriv_ne _ (hτ_dom u hu)).smul hcomp).congr fun u hu ↦ (hα_deriv u hu).deriv
  let ψ : E → ℝ := s ∘ ψ₀
  let W : Set E := (c.W ∩ ψ₀ ⁻¹' Ioo (-δ₀) δ₀) ∩ ψ ⁻¹' Ioo (-ε) ε
  have hleft : ∀ u ∈ Ioo (-ε) ε, ψ (α u) = u := fun u hu ↦ by
    change s (ψ₀ (γ (τ u))) = u; rw [hψ₀_γ (τ u) (hτ_dom u hu)]
    exact hs_τ u (Ioo_subset_Icc_self (hK_sub hu))
  have hright : ∀ y ∈ M ∩ W, α (ψ y) = y := fun y ⟨hyM, ⟨hyW, hyψ₀⟩, _⟩ ↦ by
    change γ (τ (s (ψ₀ y))) = y; rw [hτ_s (ψ₀ y) (Ioo_subset_Icc_self hyψ₀)]
    change c.φ (eqv.symm (eqv (c.ψ y))) = y
    rw [eqv.symm_apply_apply]; exact c.right_inv y ⟨hyM, hyW⟩
  refine ⟨{
    radius := ε, radius_pos := hε, W := W
    isOpen_W := ContinuousOn.isOpen_inter_preimage
      (hs_cd.continuous.comp_continuousOn (hψ₀_cd.continuousOn.mono inter_subset_left))
      (hψ₀_cd.continuousOn.isOpen_inter_preimage c.isOpen_W isOpen_Ioo) isOpen_Ioo
    mem_W := by
      have h0 : ψ₀ p = 0 := by simp [ψ₀, c.ψ_center]
      exact ⟨⟨c.center_mem_W, by simp [h0, hδ₀]⟩, by simp [ψ, h0, hs0, hε]⟩
    α := α, ψ := ψ, contDiffOn_α := hα_cd, norm_deriv_α := hα_norm
    α_zero := by
      have hτ0 : τ 0 = 0 := by simpa [hs0] using hτ_s 0 ⟨by linarith, by linarith⟩
      change γ (τ 0) = p; simp [γ, hτ0, c.φ_zero]
    image_α := Set.ext fun y ↦ ⟨fun ⟨u, hu, hy⟩ ↦ hy ▸ by
      have hmem : α u ∈ M ∩ c.W := by
        rw [← c.image_φ]; exact ⟨eqv.symm (τ u), hIoo_sub (hτ_dom u hu), rfl⟩
      refine ⟨hmem.1, ⟨hmem.2, ?_⟩, ?_⟩
      · change ψ₀ (γ (τ u)) ∈ Ioo (-δ₀) δ₀; rw [hψ₀_γ _ (hτ_dom u hu)]; exact hτ_in u hu
      · change ψ (α u) ∈ Ioo (-ε) ε; rwa [hleft u hu],
      fun hy ↦ ⟨ψ y, hy.2.2, hright y hy⟩⟩
    contDiffOn_ψ := hs_cd.comp_contDiffOn (hψ₀_cd.mono (inter_subset_left.trans inter_subset_left))
    left_inv := hleft, right_inv := hright }⟩

private lemma eq_const_of_abs_eq_one {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ioo a b)) (habs : ∀ t ∈ Ioo a b, |f t| = 1)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ Ioo a b) (ht : t ∈ Ioo a b) : f t = f t₀ := by
  by_contra hne
  have h1 : f t = 1 ∨ f t = -1 := (abs_eq (by norm_num)).mp (habs t ht)
  have h2 : f t₀ = 1 ∨ f t₀ = -1 := (abs_eq (by norm_num)).mp (habs t₀ ht₀)
  have hzero : (0 : ℝ) ∈ uIcc (f t) (f t₀) := by
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact (hne (h1.trans h2.symm)).elim
    · rw [h1, h2, uIcc_of_ge (by norm_num)]; constructor <;> norm_num
    · rw [h1, h2, uIcc_of_le (by norm_num)]; constructor <;> norm_num
    · exact (hne (h1.trans h2.symm)).elim
  have hsub : uIcc t t₀ ⊆ Ioo a b := (convex_Ioo a b).ordConnected.uIcc_subset ht ht₀
  obtain ⟨x, hx, hfx⟩ := intermediate_value_uIcc (hf.mono hsub) hzero
  have := habs x (hsub hx); rw [hfx, abs_zero] at this; norm_num at this

private lemma unitSpeed_deriv_eq_pm {M : Set E} {p : E} (u : UnitSpeedChart M p)
    {γ : ℝ → E} {t₀ s₀ : ℝ} (hs₀ : s₀ ∈ Ioo (-u.radius) u.radius)
    (hγ_diff : DifferentiableAt ℝ γ t₀) (hγ_eq : γ t₀ = u.α s₀)
    (hγM : ∀ᶠ t in 𝓝 t₀, γ t ∈ M) (hnorm : ‖deriv γ t₀‖ = 1) :
    deriv γ t₀ = deriv u.α s₀ ∨ deriv γ t₀ = -deriv u.α s₀ := by
  have hW : u.α s₀ ∈ u.W := u.mem_W_apply hs₀
  have hψ_d := (u.contDiffOn_ψ.contDiffAt (u.isOpen_W.mem_nhds (hγ_eq.symm ▸ hW))).differentiableAt
    one_ne_zero
  have hα_d := (u.contDiffOn_α.contDiffAt (isOpen_Ioo.mem_nhds hs₀)).differentiableAt one_ne_zero
  have hg0 : (u.ψ ∘ γ) t₀ = s₀ := by change u.ψ (γ t₀) = s₀; rw [hγ_eq, u.left_inv s₀ hs₀]
  have hcomp := (hg0.symm ▸ hα_d.hasDerivAt).scomp t₀
    (hψ_d.hasFDerivAt.comp_hasDerivAt t₀ hγ_diff.hasDerivAt)
  have heq : u.α ∘ u.ψ ∘ γ =ᶠ[𝓝 t₀] γ := by
    filter_upwards [hγM, hγ_diff.continuousAt.eventually (u.isOpen_W.mem_nhds (hγ_eq.symm ▸ hW))]
      with t htM htW
    exact u.right_inv (γ t) ⟨htM, htW⟩
  have hsmul : (fderiv ℝ u.ψ (γ t₀) (deriv γ t₀)) • deriv u.α s₀ = deriv γ t₀ := by
    have h := (hcomp.congr_of_eventuallyEq heq.symm).unique hγ_diff.hasDerivAt
    rwa [hg0] at h
  have hc_abs : |fderiv ℝ u.ψ (γ t₀) (deriv γ t₀)| = 1 := by
    have hn := congr_arg norm hsmul
    rw [norm_smul, Real.norm_eq_abs, u.norm_deriv_α s₀ hs₀, mul_one, hnorm] at hn; exact hn
  rcases (abs_eq (by norm_num)).mp hc_abs with hc | hc
  · left; rw [← hsmul, hc, one_smul]
  · right; rw [← hsmul, hc, neg_one_smul]

private lemma unitSpeed_eq_on {M : Set E} (hM : IsCkSubmanifold 1 (Set.univ : Set E) M 1)
    {I : Set ℝ} (hI_open : IsOpen I) (hI_conn : IsPreconnected I)
    {γ₁ γ₂ : ℝ → E} (hγ₁_cd : ContDiffOn ℝ 1 γ₁ I) (hγ₂_cd : ContDiffOn ℝ 1 γ₂ I)
    (hγ₁ : ∀ t ∈ I, γ₁ t ∈ M ∧ ‖deriv γ₁ t‖ = 1)
    (hγ₂ : ∀ t ∈ I, γ₂ t ∈ M ∧ ‖deriv γ₂ t‖ = 1)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hval : γ₁ t₀ = γ₂ t₀) (hder : deriv γ₁ t₀ = deriv γ₂ t₀) :
    ∀ t ∈ I, γ₁ t = γ₂ t := by
  let U : Set ℝ := {t | t ∈ I ∧ γ₁ t = γ₂ t ∧ deriv γ₁ t = deriv γ₂ t}
  let V : Set ℝ := {t | t ∈ I ∧ (γ₁ t ≠ γ₂ t ∨ deriv γ₁ t ≠ deriv γ₂ t)}
  have hV_open : IsOpen V := by
    have h1 := (hγ₁_cd.continuousOn.sub hγ₂_cd.continuousOn).isOpen_inter_preimage hI_open
      (isClosed_singleton (x := (0 : E))).isOpen_compl
    have h2 := ((hγ₁_cd.continuousOn_deriv_of_isOpen hI_open le_rfl).sub
      (hγ₂_cd.continuousOn_deriv_of_isOpen hI_open le_rfl)).isOpen_inter_preimage hI_open
      (isClosed_singleton (x := (0 : E))).isOpen_compl
    convert h1.union h2 using 1
    ext t; simp [V, sub_eq_zero]
  have hU_open : IsOpen U := by
    rw [Metric.isOpen_iff]
    rintro t₁ ⟨ht₁I, hval₁, hder₁⟩
    obtain ⟨c⟩ := hM.2.2 (γ₁ t₁) (hγ₁ t₁ ht₁I).1
    obtain ⟨u⟩ := exists_unitSpeedChart c
    have hW₁ := hγ₁_cd.continuousOn.isOpen_inter_preimage hI_open u.isOpen_W
    have hW₂ := hγ₂_cd.continuousOn.isOpen_inter_preimage hI_open u.isOpen_W
    have ht₁_mem : t₁ ∈ (I ∩ γ₁ ⁻¹' u.W) ∩ (I ∩ γ₂ ⁻¹' u.W) :=
      ⟨⟨ht₁I, u.mem_W⟩, ⟨ht₁I, show γ₂ t₁ ∈ u.W by rw [← hval₁]; exact u.mem_W⟩⟩
    obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.mp (hW₁.inter hW₂) t₁ ht₁_mem
    refine ⟨η, hη, fun t ht ↦ ?_⟩
    let J := Ioo (t₁ - η) (t₁ + η)
    have hsub : J ⊆ (I ∩ γ₁ ⁻¹' u.W) ∩ (I ∩ γ₂ ⁻¹' u.W) := fun s hs ↦ hball <| by
      rw [mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have ht_ioo : t ∈ J := by
      rw [mem_ball, Real.dist_eq, abs_lt] at ht; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hcoord : ∀ {γ : ℝ → E} (hγc : ContDiffOn ℝ 1 γ I)
        (hγM : ∀ s ∈ I, γ s ∈ M ∧ ‖deriv γ s‖ = 1) (hγW : J ⊆ I ∩ γ ⁻¹' u.W),
        ContDiffOn ℝ 1 (u.ψ ∘ γ) J ∧
          (∀ s ∈ J, deriv (u.ψ ∘ γ) s • deriv u.α (u.ψ (γ s)) = deriv γ s) ∧
          (∀ s ∈ J, |deriv (u.ψ ∘ γ) s| = 1) := by
      intro γ hγc hγM hγW
      have hMW : ∀ s ∈ J, γ s ∈ M ∩ u.W := fun s hs ↦ ⟨(hγM s (hγW hs).1).1, (hγW hs).2⟩
      have hgc : ContDiffOn ℝ 1 (u.ψ ∘ γ) J :=
        u.contDiffOn_ψ.comp (hγc.mono fun _ hs ↦ (hγW hs).1) fun _ hs ↦ (hγW hs).2
      have hrel : ∀ s ∈ J, deriv (u.ψ ∘ γ) s • deriv u.α (u.ψ (γ s)) = deriv γ s := fun s hs ↦ by
        have hα_at := ((u.contDiffOn_α.contDiffAt (isOpen_Ioo.mem_nhds
          (u.mem_domain_of_mem (hMW s hs)))).differentiableAt one_ne_zero).hasDerivAt
        have hg_at := ((hgc.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt
          one_ne_zero).hasDerivAt
        have hev : u.α ∘ (u.ψ ∘ γ) =ᶠ[𝓝 s] γ := by
          filter_upwards [isOpen_Ioo.mem_nhds hs] with w hw; exact u.right_inv (γ w) (hMW w hw)
        have hγ_at := (((hγc.mono fun _ h ↦ (hγW h).1).contDiffAt
          (isOpen_Ioo.mem_nhds hs)).differentiableAt one_ne_zero).hasDerivAt
        exact ((hα_at.scomp s hg_at).congr_of_eventuallyEq hev.symm).unique hγ_at
      refine ⟨hgc, hrel, fun s hs ↦ ?_⟩
      have hn := congr_arg norm (hrel s hs)
      rwa [norm_smul, Real.norm_eq_abs, u.norm_deriv_α _ (u.mem_domain_of_mem (hMW s hs)),
        mul_one, (hγM s (hγW hs).1).2] at hn
    obtain ⟨hg₁_cd, hrel₁, habs₁⟩ := hcoord hγ₁_cd hγ₁ (hsub.trans inter_subset_left)
    obtain ⟨hg₂_cd, hrel₂, habs₂⟩ := hcoord hγ₂_cd hγ₂ (hsub.trans inter_subset_right)
    have ht₁_ioo : t₁ ∈ J := ⟨by linarith, by linarith⟩
    have hdg_eq₀ : deriv (u.ψ ∘ γ₁) t₁ = deriv (u.ψ ∘ γ₂) t₁ := by
      have h1 := hrel₁ t₁ ht₁_ioo; have h2 := hrel₂ t₁ ht₁_ioo
      rw [show u.ψ (γ₁ t₁) = u.ψ (γ₂ t₁) from congr_arg u.ψ hval₁] at h1
      have hne : deriv u.α (u.ψ (γ₂ t₁)) ≠ 0 := fun hz ↦ by
        have := u.norm_deriv_α _ (u.mem_domain_of_mem ⟨(hγ₂ t₁ ht₁I).1, (hsub ht₁_ioo).2.2⟩)
        rw [hz, norm_zero] at this; norm_num at this
      exact sub_eq_zero.mp ((smul_eq_zero.mp
        (by rw [sub_smul, h1, h2, hder₁, sub_self])).resolve_right hne)
    have hdg_eq : J.EqOn (deriv (u.ψ ∘ γ₁)) (deriv (u.ψ ∘ γ₂)) := fun s hs ↦ by
      have hc₁ := hg₁_cd.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl
      have hc₂ := hg₂_cd.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl
      rw [eq_const_of_abs_eq_one hc₁ habs₁ ht₁_ioo hs,
        eq_const_of_abs_eq_one hc₂ habs₂ ht₁_ioo hs, hdg_eq₀]
    have hg_eq : J.EqOn (u.ψ ∘ γ₁) (u.ψ ∘ γ₂) :=
      isOpen_Ioo.eqOn_of_deriv_eq isPreconnected_Ioo (hg₁_cd.differentiableOn one_ne_zero)
        (hg₂_cd.differentiableOn one_ne_zero) hdg_eq ht₁_ioo (congr_arg u.ψ hval₁)
    have hγ_eq : ∀ s ∈ J, γ₁ s = γ₂ s := fun s hs ↦ by
      rw [← u.right_inv (γ₁ s) ⟨(hγ₁ s (hsub hs).1.1).1, (hsub hs).1.2⟩,
        ← u.right_inv (γ₂ s) ⟨(hγ₂ s (hsub hs).2.1).1, (hsub hs).2.2⟩]
      exact congr_arg u.α (hg_eq hs)
    exact ⟨(hsub ht_ioo).1.1, hγ_eq t ht_ioo,
      Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht_ioo) hγ_eq)⟩
  have hcov : I ⊆ U ∪ V := fun t ht ↦ by
    by_cases h1 : γ₁ t = γ₂ t ∧ deriv γ₁ t = deriv γ₂ t
    · exact Or.inl ⟨ht, h1⟩
    · push Not at h1
      by_cases h2 : γ₁ t = γ₂ t
      · exact Or.inr ⟨ht, Or.inr (h1 h2)⟩
      · exact Or.inr ⟨ht, Or.inl h2⟩
  have hIV : ¬ (I ∩ V).Nonempty := fun hne ↦ by
    obtain ⟨x, _, hxU, hxV⟩ := hI_conn U V hU_open hV_open hcov ⟨t₀, ht₀, ht₀, hval, hder⟩ hne
    rcases hxV.2 with h | h <;> [exact h hxU.2.1; exact h hxU.2.2]
  intro t ht; by_contra hne; exact hIV ⟨t, ht, ht, Or.inl hne⟩

/-- Finite half-radius unit-speed chart cover of a compact nonempty $1$-dimensional
$C^1$-submanifold. -/
private structure FiniteUnitCover (M : Set E) where
  chart : (p : M) → UnitSpeedChart M p.val
  fin : Finset M
  fin_ne : fin.Nonempty
  cov : M ⊆ ⋃ p ∈ fin, (chart p).W ∩
    (chart p).ψ ⁻¹' Ioo (-(chart p).radius / 2) ((chart p).radius / 2)

private noncomputable def FiniteUnitCover.V {M : Set E} (fc : FiniteUnitCover M) (p : M) : Set E :=
  (fc.chart p).W ∩ (fc.chart p).ψ ⁻¹' Ioo (-(fc.chart p).radius / 2) ((fc.chart p).radius / 2)

private lemma FiniteUnitCover.isOpen_V {M : Set E} (fc : FiniteUnitCover M) (p : M) :
    IsOpen (fc.V p) :=
  (fc.chart p).contDiffOn_ψ.continuousOn.isOpen_inter_preimage (fc.chart p).isOpen_W isOpen_Ioo

private noncomputable def FiniteUnitCover.δ {M : Set E} (fc : FiniteUnitCover M) : ℝ :=
  fc.fin.inf' fc.fin_ne fun p ↦ (fc.chart p).radius / 2

private lemma FiniteUnitCover.δ_pos {M : Set E} (fc : FiniteUnitCover M) : 0 < fc.δ :=
  (Finset.lt_inf'_iff _).mpr fun p _ ↦ half_pos (fc.chart p).radius_pos

private def IsUnitTangent (M : Set E) (q v : E) : Prop :=
  ∃ (β₀ : ℝ → E) (η : ℝ), 0 < η ∧ ContDiffOn ℝ 1 β₀ (Ioo (-η) η) ∧
    (∀ s ∈ Ioo (-η) η, β₀ s ∈ M ∧ ‖deriv β₀ s‖ = 1) ∧ β₀ 0 = q ∧ deriv β₀ 0 = v

private lemma exists_local_unitSpeed_step {M : Set E} (fc : FiniteUnitCover M)
    {q v : E} (hqM : q ∈ M) (hv : IsUnitTangent M q v) :
    ∃ β : ℝ → E, ContDiffOn ℝ 1 β (Ioo (-fc.δ) fc.δ) ∧
      (∀ s ∈ Ioo (-fc.δ) fc.δ, β s ∈ M ∧ ‖deriv β s‖ = 1) ∧
      β 0 = q ∧ deriv β 0 = v ∧ InjOn β (Ioo (-fc.δ) fc.δ) := by
  classical
  rcases hv with ⟨β₀, η, hη, hβ₀_cd, hβ₀_M, hβ₀0, hβ₀d⟩
  obtain ⟨p, hp_fin, hqV⟩ := mem_iUnion₂.mp (fc.cov hqM)
  let u := fc.chart p; let s₀ := u.ψ q
  have hs₀_dom : s₀ ∈ Ioo (-u.radius) u.radius :=
    ⟨by linarith [hqV.2.1, u.radius_pos], by linarith [hqV.2.2, u.radius_pos]⟩
  have hq_eq : u.α s₀ = q := u.right_inv q ⟨hqM, hqV.1⟩
  have hpm : v = deriv u.α s₀ ∨ v = -deriv u.α s₀ := by
    have h := unitSpeed_deriv_eq_pm u hs₀_dom
      ((hβ₀_cd.contDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith, hη⟩)).differentiableAt one_ne_zero)
      (hβ₀0.trans hq_eq.symm)
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨by linarith, hη⟩) fun t ht ↦ (hβ₀_M t ht).1)
      (hβ₀_M 0 ⟨by linarith, hη⟩).2
    rwa [hβ₀d] at h
  let σ : ℝ := if v = deriv u.α s₀ then 1 else -1
  have hσ_abs : |σ| = 1 := by dsimp [σ]; split_ifs <;> norm_num
  have hσ_ne : σ ≠ 0 := by dsimp [σ]; split_ifs <;> norm_num
  have hmaps : ∀ s ∈ Ioo (-fc.δ) fc.δ, s₀ + σ * s ∈ Ioo (-u.radius) u.radius := fun s hs ↦ by
    have hδp : fc.δ ≤ u.radius / 2 := Finset.inf'_le _ hp_fin
    have h1 := abs_lt.mp (show |σ * s| < fc.δ by rw [abs_mul, hσ_abs, one_mul, abs_lt]; exact hs)
    exact ⟨by linarith [hqV.2.1, h1.1], by linarith [hqV.2.2, h1.2]⟩
  have hβ_d : ∀ s ∈ Ioo (-fc.δ) fc.δ,
      HasDerivAt (fun w ↦ u.α (s₀ + σ * w)) (σ • deriv u.α (s₀ + σ * s)) s := fun s hs ↦
    hasDerivAt_affine ((u.contDiffOn_α.contDiffAt
      (isOpen_Ioo.mem_nhds (hmaps s hs))).differentiableAt one_ne_zero).hasDerivAt
  refine ⟨fun s ↦ u.α (s₀ + σ * s), u.contDiffOn_α.comp
    (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffOn hmaps,
    fun s hs ↦ ⟨u.mem_M (hmaps s hs), by
      rw [(hβ_d s hs).deriv, norm_smul, Real.norm_eq_abs, hσ_abs, one_mul,
        u.norm_deriv_α _ (hmaps s hs)]⟩,
    by simp [hq_eq], ?_, fun s₁ hs₁ s₂ hs₂ heq ↦ mul_left_cancel₀ hσ_ne <| add_left_cancel <| by
      dsimp only at heq
      rw [← u.left_inv _ (hmaps s₁ hs₁), ← u.left_inv _ (hmaps s₂ hs₂), heq]⟩
  rw [(hβ_d 0 ⟨by linarith [fc.δ_pos], fc.δ_pos⟩).deriv]; simp only [mul_zero, add_zero, σ]
  split_ifs with hv' <;> [rw [one_smul, hv']; rw [neg_one_smul, (hpm.resolve_left hv').symm]]

private lemma exists_global_unitSpeed {M : Set E}
    (hM : IsCkSubmanifold 1 (Set.univ : Set E) M 1) (fc : FiniteUnitCover M) :
    ∃ γ : ℝ → E, ContDiff ℝ 1 γ ∧ (∀ t : ℝ, γ t ∈ M ∧ ‖deriv γ t‖ = 1) ∧
      (∀ L : ℝ, 0 < L → L < fc.δ / 2 → γ L ≠ γ 0) := by
  classical
  let δ := fc.δ
  have hδ : 0 < δ := fc.δ_pos
  let State := {qv : E × E // qv.1 ∈ M ∧ IsUnitTangent M qv.1 qv.2}
  let sc : State → ℝ → E :=
      fun s ↦ Classical.choose (exists_local_unitSpeed_step fc s.property.1 s.property.2)
  have hsc : ∀ s : State, ContDiffOn ℝ 1 (sc s) (Ioo (-δ) δ) ∧
      (∀ t ∈ Ioo (-δ) δ, sc s t ∈ M ∧ ‖deriv (sc s) t‖ = 1) ∧
      sc s 0 = s.val.1 ∧ deriv (sc s) 0 = s.val.2 ∧ InjOn (sc s) (Ioo (-δ) δ) := fun s ↦
    Classical.choose_spec (exists_local_unitSpeed_step fc s.property.1 s.property.2)
  have hderiv_shift : ∀ (s : State) (c t : ℝ), t - c ∈ Ioo (-δ) δ →
      HasDerivAt (fun w ↦ sc s (w - c)) (deriv (sc s) (t - c)) t := fun s c t htc ↦ by
    have h1 := (((hsc s).1.contDiffAt (isOpen_Ioo.mem_nhds htc)).differentiableAt
      one_ne_zero).hasDerivAt
    have h2 := h1.scomp t ((hasDerivAt_id t).sub_const c); rwa [one_smul] at h2
  let shiftState : ∀ (s : State) (a : ℝ), a ∈ Icc (-δ / 2) (δ / 2) → State := fun s a ha ↦
    ⟨(sc s a, deriv (sc s) a), ((hsc s).2.1 a ⟨by linarith [ha.1], by linarith [ha.2]⟩).1,
      ⟨fun t ↦ sc s (a + t), δ / 2, half_pos hδ,
       (hsc s).1.comp (contDiff_const.add contDiff_id).contDiffOn fun _ ht ↦
         ⟨by linarith [ha.1, ht.1], by linarith [ha.2, ht.2]⟩,
       fun t ht ↦ by
         have hat : a + t ∈ Ioo (-δ) δ := ⟨by linarith [ha.1, ht.1], by linarith [ha.2, ht.2]⟩
         have hd : HasDerivAt (fun w ↦ sc s (a + w)) (deriv (sc s) (a + t)) t := by
           simpa [sub_neg_eq_add, add_comm] using
             hderiv_shift s (-a) t (by simpa [add_comm] using hat)
         exact ⟨((hsc s).2.1 _ hat).1, by rw [hd.deriv]; exact ((hsc s).2.1 _ hat).2⟩,
       by simp, by
         have hd : HasDerivAt (fun w ↦ sc s (a + w)) (deriv (sc s) a) 0 := by
           simpa [sub_neg_eq_add, add_comm] using
             hderiv_shift s (-a) 0 (by simpa using (⟨by linarith [ha.1], by linarith [ha.2]⟩ :
               a ∈ Ioo (-δ) δ))
         exact hd.deriv⟩⟩
  let stepFwd : State → State := fun s ↦ shiftState s (δ / 2) ⟨by linarith, le_rfl⟩
  let stepBwd : State → State := fun s ↦ shiftState s (-δ / 2) ⟨le_rfl, by linarith⟩
  obtain ⟨p₀, _⟩ := fc.fin_ne; let u₀ := fc.chart p₀
  let st₀ : State := ⟨(p₀.val, deriv u₀.α 0), p₀.property,
    ⟨u₀.α, u₀.radius, u₀.radius_pos, u₀.contDiffOn_α,
      fun s hs ↦ ⟨u₀.mem_M hs, u₀.norm_deriv_α s hs⟩, u₀.α_zero, rfl⟩⟩
  let st : ℤ → State := fun k ↦
    if 0 ≤ k then stepFwd^[k.toNat] st₀ else stepBwd^[(-k).toNat] st₀
  let h : ℝ := δ / 2; have hh_eq : h = δ / 2 := rfl; have hh : 0 < h := half_pos hδ
  have hst_adj : ∀ k : ℤ, ∀ t ∈ Ioo (((k : ℝ) - 1) * h) (((k : ℝ) + 2) * h),
      sc (st k) (t - (k : ℝ) * h) = sc (st (k + 1)) (t - ((k + 1 : ℤ) : ℝ) * h) := by
    intro k
    let J := Ioo (((k : ℝ) - 1) * h) (((k : ℝ) + 2) * h)
    have hk1 : ((k + 1 : ℤ) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
    have hm1 : ∀ t ∈ J, t - (k : ℝ) * h ∈ Ioo (-δ) δ := fun _ ht ↦
      ⟨by linarith [ht.1, hh_eq, hh], by linarith [ht.2, hh_eq, hh]⟩
    have hm2 : ∀ t ∈ J, t - ((k + 1 : ℤ) : ℝ) * h ∈ Ioo (-δ) δ := fun _ ht ↦ by
      rw [hk1]; exact ⟨by linarith [ht.1, hh_eq, hh], by linarith [ht.2, hh_eq, hh]⟩
    have hseg : ∀ (j : ℤ) (hm : ∀ t ∈ J, t - (j : ℝ) * h ∈ Ioo (-δ) δ),
        ContDiffOn ℝ 1 (fun w ↦ sc (st j) (w - (j : ℝ) * h)) J ∧
        ∀ t ∈ J, sc (st j) (t - (j : ℝ) * h) ∈ M ∧
          ‖deriv (fun w ↦ sc (st j) (w - (j : ℝ) * h)) t‖ = 1 := fun j hm ↦
      ⟨(hsc (st j)).1.comp (contDiff_id.sub contDiff_const).contDiffOn hm,
       fun t ht ↦ ⟨((hsc (st j)).2.1 _ (hm t ht)).1, by
         rw [(hderiv_shift (st j) _ t (hm t ht)).deriv]; exact ((hsc (st j)).2.1 _ (hm t ht)).2⟩⟩
    obtain ⟨hcd1, hf1_M⟩ := hseg k hm1; obtain ⟨hcd2, hf2_M⟩ := hseg (k + 1) hm2
    by_cases hk0 : 0 ≤ k
    · have hsucc : st (k + 1) = stepFwd (st k) := by
        have hpos : 0 ≤ k + 1 := by omega
        have hn : (k + 1).toNat = k.toNat + 1 := by omega
        simp only [st, hk0, hpos, ↓reduceIte, hn, Function.iterate_succ_apply']
      let t₀ := ((k + 1 : ℤ) : ℝ) * h
      have ht₀ : t₀ ∈ J := by dsimp [J, t₀]; rw [hk1]; exact ⟨by linarith, by linarith⟩
      have hd : t₀ - (k : ℝ) * h = δ / 2 := by dsimp [t₀, h]; rw [hk1]; ring
      exact unitSpeed_eq_on hM isOpen_Ioo isPreconnected_Ioo hcd1 hcd2 hf1_M hf2_M ht₀
        (by rw [hd, sub_self, (hsc (st (k + 1))).2.2.1, hsucc])
        (by rw [(hderiv_shift (st k) _ t₀ (hm1 t₀ ht₀)).deriv,
              (hderiv_shift (st (k + 1)) _ t₀ (hm2 t₀ ht₀)).deriv,
              hd, sub_self, (hsc (st (k + 1))).2.2.2.1, hsucc])
    · have hpred : st k = stepBwd (st (k + 1)) := by
        by_cases hk_eq : k + 1 = 0
        · rw [show k = -1 by omega]; simp [st]
        · have hneg : ¬ 0 ≤ k + 1 := by omega
          have hn : (-k).toNat = (-(k + 1)).toNat + 1 := by omega
          simp only [st, hk0, hneg, ↓reduceIte, hn, Function.iterate_succ_apply']
      let t₀ := (k : ℝ) * h; have ht₀ : t₀ ∈ J := ⟨by linarith, by linarith⟩
      have hd : t₀ - ((k + 1 : ℤ) : ℝ) * h = -δ / 2 := by dsimp [t₀, h]; rw [hk1]; ring
      exact unitSpeed_eq_on hM isOpen_Ioo isPreconnected_Ioo hcd1 hcd2 hf1_M hf2_M ht₀
        (by rw [sub_self, hd, (hsc (st k)).2.2.1, hpred])
        (by rw [(hderiv_shift (st k) _ t₀ (hm1 t₀ ht₀)).deriv,
              (hderiv_shift (st (k + 1)) _ t₀ (hm2 t₀ ht₀)).deriv,
              sub_self, hd, (hsc (st k)).2.2.2.1, hpred])
  let γ : ℝ → E := fun t ↦ sc (st ⌊t / h⌋) (t - (⌊t / h⌋ : ℝ) * h)
  have hγ_loc : ∀ (k : ℤ) (t : ℝ), t ∈ Ioo (((k : ℝ) - 1) * h) (((k : ℝ) + 1) * h) →
      γ t = sc (st k) (t - (k : ℝ) * h) := fun k t ht ↦ by
    by_cases hle : (k : ℝ) * h ≤ t
    · have hfl : ⌊t / h⌋ = k := by
        rw [Int.floor_eq_iff, le_div_iff₀ hh, div_lt_iff₀ hh]; exact ⟨hle, by linarith [ht.2]⟩
      simp [γ, hfl]
    · have h1 : ((k - 1 : ℤ) : ℝ) = (k : ℝ) - 1 := by push_cast; rfl
      have hfl : ⌊t / h⌋ = k - 1 := by
        rw [Int.floor_eq_iff, le_div_iff₀ hh, div_lt_iff₀ hh, h1]
        exact ⟨by linarith [ht.1], by linarith [lt_of_not_ge hle]⟩
      simp only [γ, hfl]
      simpa [sub_add_cancel] using hst_adj (k - 1) t (by
        rw [h1]; exact ⟨by linarith [ht.1, hh], by linarith [ht.2, hh]⟩)
  have hγ_ev : ∀ t : ℝ, ∃ k : ℤ,
      γ =ᶠ[𝓝 t] (fun w ↦ sc (st k) (w - (k : ℝ) * h)) ∧ t - (k : ℝ) * h ∈ Ioo (-δ) δ := fun t ↦ by
    let k : ℤ := ⌊t / h⌋
    have h1 : (k : ℝ) * h ≤ t := (le_div_iff₀ hh).mp (Int.floor_le (t / h))
    have h2 : t < ((k : ℝ) + 1) * h := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one (t / h))
    exact ⟨k, Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨by linarith, h2⟩) (hγ_loc k),
      ⟨by linarith [hh_eq], by linarith [hh_eq]⟩⟩
  refine ⟨γ, contDiff_iff_contDiffAt.mpr fun t ↦ ?_, fun t ↦ ?_, fun L hL hLh heq ↦ ?_⟩
  · obtain ⟨k, hev, hmem⟩ := hγ_ev t
    exact (((hsc (st k)).1.contDiffAt (isOpen_Ioo.mem_nhds hmem)).comp t
      (contDiff_id.sub contDiff_const).contDiffAt).congr_of_eventuallyEq hev
  · obtain ⟨k, hev, hmem⟩ := hγ_ev t
    rw [hev.self_of_nhds, hev.deriv_eq, (hderiv_shift (st k) _ t hmem).deriv]
    exact (hsc (st k)).2.1 _ hmem
  · have hL_eq : γ L = sc (st 0) L := by
      have hm : L ∈ Ioo ((((0 : ℤ) : ℝ) - 1) * h) ((((0 : ℤ) : ℝ) + 1) * h) := by
        simp only [Int.cast_zero, zero_sub, neg_mul, one_mul, zero_add, mem_Ioo]
        exact ⟨by linarith [hh_eq], hLh⟩
      simpa using hγ_loc 0 L hm
    have h0_eq : γ 0 = sc (st 0) 0 := by
      have hm : (0 : ℝ) ∈ Ioo ((((0 : ℤ) : ℝ) - 1) * h) ((((0 : ℤ) : ℝ) + 1) * h) := by
        simp only [Int.cast_zero, zero_sub, neg_mul, one_mul, zero_add, mem_Ioo]
        exact ⟨by linarith, hh⟩
      simpa using hγ_loc 0 0 hm
    rw [hL_eq, h0_eq] at heq
    have := (hsc (st 0)).2.2.2.2 ⟨by linarith, by linarith⟩ ⟨by linarith, hδ⟩ heq; linarith

private lemma chart_ext_of_global {M : Set E}
    (hM : IsCkSubmanifold 1 (Set.univ : Set E) M 1) (fc : FiniteUnitCover M)
    {γ : ℝ → E} (hγ_cd : ContDiff ℝ 1 γ) (hγ_M : ∀ t : ℝ, γ t ∈ M ∧ ‖deriv γ t‖ = 1)
    {p : M} {t₁ : ℝ} (ht₁V : γ t₁ ∈ fc.V p) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ s ∈ Ioo (-(fc.chart p).radius) (fc.chart p).radius,
        γ (t₁ + σ * (s - (fc.chart p).ψ (γ t₁))) = (fc.chart p).α s := by
  classical
  let u := fc.chart p; let s₁ := u.ψ (γ t₁)
  have hs₁_dom : s₁ ∈ Ioo (-u.radius) u.radius :=
    ⟨by linarith [ht₁V.2.1, u.radius_pos], by linarith [ht₁V.2.2, u.radius_pos]⟩
  have hγ_eq : γ t₁ = u.α s₁ := (u.right_inv (γ t₁) ⟨(hγ_M t₁).1, ht₁V.1⟩).symm
  have hpm := unitSpeed_deriv_eq_pm u hs₁_dom (hγ_cd.differentiable one_ne_zero t₁)
    hγ_eq (Eventually.of_forall fun t ↦ (hγ_M t).1) (hγ_M t₁).2
  let σ : ℝ := if deriv γ t₁ = deriv u.α s₁ then 1 else -1
  have hσ_or : σ = 1 ∨ σ = -1 := by dsimp [σ]; split_ifs <;> simp
  have hσ_abs : |σ| = 1 := by rcases hσ_or with h | h <;> rw [h] <;> norm_num
  have hσ_der : σ • deriv γ t₁ = deriv u.α s₁ := by
    dsimp [σ]; split_ifs with hd
    · rw [one_smul, hd]
    · rw [neg_one_smul, hpm.resolve_left hd, neg_neg]
  let g : ℝ → E := fun s ↦ γ (t₁ + σ * (s - s₁))
  have hg_cd : ContDiffOn ℝ 1 g (Ioo (-u.radius) u.radius) :=
    (hγ_cd.comp (contDiff_const.add
      (contDiff_const.mul (contDiff_id.sub contDiff_const)))).contDiffOn
  have hg_d : ∀ s : ℝ, HasDerivAt g (σ • deriv γ (t₁ + σ * (s - s₁))) s := fun s ↦ by
    have hl : HasDerivAt (fun w : ℝ ↦ t₁ + σ * (w - s₁)) σ s := by
      simpa using (((hasDerivAt_id s).sub_const s₁).const_mul σ).const_add t₁
    exact (hγ_cd.differentiable one_ne_zero _).hasDerivAt.scomp s hl
  have heq := unitSpeed_eq_on hM isOpen_Ioo isPreconnected_Ioo hg_cd u.contDiffOn_α
    (fun s _ ↦ ⟨(hγ_M _).1, by
      rw [(hg_d s).deriv, norm_smul, Real.norm_eq_abs, hσ_abs, one_mul, (hγ_M _).2]⟩)
    (fun s hs ↦ ⟨u.mem_M hs, u.norm_deriv_α s hs⟩) hs₁_dom
    (by simp [g, hγ_eq]) (by rw [(hg_d s₁).deriv]; simpa using hσ_der)
  exact ⟨σ, hσ_or, heq⟩

private lemma range_eq_of_global {M : Set E}
    (hC : IsConnected M) (hM : IsCkSubmanifold 1 (Set.univ : Set E) M 1) (fc : FiniteUnitCover M)
    {γ : ℝ → E} (hγ_cd : ContDiff ℝ 1 γ) (hγ_M : ∀ t : ℝ, γ t ∈ M ∧ ‖deriv γ t‖ = 1) :
    Set.range γ = M := by
  classical
  refine Subset.antisymm (fun _ ⟨t, ht⟩ ↦ ht ▸ (hγ_M t).1) ?_
  let U : Set E := ⋃ p ∈ fc.fin, if (fc.V p ∩ Set.range γ).Nonempty then fc.V p else ∅
  let W : Set E := ⋃ p ∈ fc.fin, if (fc.V p ∩ Set.range γ).Nonempty then ∅ else fc.V p
  have hU_open : IsOpen U := isOpen_biUnion fun p _ ↦ by
    split_ifs <;> [exact fc.isOpen_V p; exact isOpen_empty]
  have hW_open : IsOpen W := isOpen_biUnion fun p _ ↦ by
    split_ifs <;> [exact isOpen_empty; exact fc.isOpen_V p]
  have hsub : M ⊆ U ∪ W := fun x hx ↦ by
    obtain ⟨p, hp, hxV⟩ := mem_iUnion₂.mp (fc.cov hx)
    change x ∈ fc.V p at hxV
    by_cases hne : (fc.V p ∩ Set.range γ).Nonempty
    · exact Or.inl (mem_biUnion hp (by simp only [hne, ↓reduceIte]; exact hxV))
    · exact Or.inr (mem_biUnion hp (by simp only [hne, ↓reduceIte]; exact hxV))
  have hMU_sub : M ∩ U ⊆ Set.range γ := by
    rintro x ⟨hxM, hxU⟩
    obtain ⟨p, _, hx_if⟩ := mem_iUnion₂.mp hxU
    by_cases hne : (fc.V p ∩ Set.range γ).Nonempty
    · simp only [hne, ↓reduceIte] at hx_if
      obtain ⟨_, hyV, t₁, rfl⟩ := hne
      obtain ⟨σ, -, hσ⟩ := chart_ext_of_global hM fc hγ_cd hγ_M hyV
      refine ⟨t₁ + σ * ((fc.chart p).ψ x - (fc.chart p).ψ (γ t₁)), ?_⟩
      rw [hσ _ ((fc.chart p).mem_domain_of_mem ⟨hxM, hx_if.1⟩),
        (fc.chart p).right_inv x ⟨hxM, hx_if.1⟩]
    · simp only [hne, ↓reduceIte] at hx_if; exact hx_if.elim
  have hMU_ne : (M ∩ U).Nonempty := by
    obtain ⟨p, hp, h0V⟩ := mem_iUnion₂.mp (fc.cov (hγ_M 0).1)
    change γ 0 ∈ fc.V p at h0V
    have hne : (fc.V p ∩ Set.range γ).Nonempty := ⟨γ 0, h0V, 0, rfl⟩
    exact ⟨γ 0, (hγ_M 0).1, mem_biUnion hp (by simp only [hne, ↓reduceIte]; exact h0V)⟩
  have hMW_empty : ¬ (M ∩ W).Nonempty := fun hne ↦ by
    obtain ⟨x, hxM, hxU, hxW⟩ := hC.isPreconnected U W hU_open hW_open hsub hMU_ne hne
    obtain ⟨p, _, hx_if⟩ := mem_iUnion₂.mp hxW
    by_cases hpne : (fc.V p ∩ Set.range γ).Nonempty
    · simp only [hpne, ↓reduceIte] at hx_if; exact hx_if
    · simp only [hpne, ↓reduceIte] at hx_if; exact hpne ⟨x, hx_if, hMU_sub ⟨hxM, hxU⟩⟩
  exact fun x hxM ↦ (hsub hxM).elim (fun hxU ↦ hMU_sub ⟨hxM, hxU⟩)
    fun hxW ↦ (hMW_empty ⟨x, hxM, hxW⟩).elim

private lemma periodic_of_eq_global {M : Set E}
    (hM : IsCkSubmanifold 1 (Set.univ : Set E) M 1)
    {γ : ℝ → E} (hγ_cd : ContDiff ℝ 1 γ) (hγ_M : ∀ t : ℝ, γ t ∈ M ∧ ‖deriv γ t‖ = 1)
    {a b : ℝ} (hab : γ a = γ b) : Function.Periodic γ (b - a) := by
  obtain ⟨c⟩ := hM.2.2 (γ a) (hγ_M a).1; obtain ⟨u⟩ := exists_unitSpeedChart c
  have h0 : (0 : ℝ) ∈ Ioo (-u.radius) u.radius := ⟨by linarith [u.radius_pos], u.radius_pos⟩
  have hpma := unitSpeed_deriv_eq_pm u h0 (hγ_cd.differentiable one_ne_zero a) u.α_zero.symm
    (Eventually.of_forall fun t ↦ (hγ_M t).1) (hγ_M a).2
  have hpmb := unitSpeed_deriv_eq_pm u h0 (hγ_cd.differentiable one_ne_zero b)
    (hab.symm.trans u.α_zero.symm) (Eventually.of_forall fun t ↦ (hγ_M t).1) (hγ_M b).2
  have hno_rev : deriv γ b = -deriv γ a → False := fun hrev ↦ by
    let ρ : ℝ → E := fun t ↦ γ (a + b - t)
    have hρ_cd : ContDiffOn ℝ 1 ρ univ := (hγ_cd.comp (contDiff_const.sub contDiff_id)).contDiffOn
    have hρ_d : ∀ t : ℝ, HasDerivAt ρ (-deriv γ (a + b - t)) t := fun t ↦ by
      have hl : HasDerivAt (fun w : ℝ ↦ a + b - w) (-1) t := by
        simpa [sub_eq_add_neg] using (hasDerivAt_id t).neg.const_add (a + b)
      have h := (hγ_cd.differentiable one_ne_zero (a + b - t)).hasDerivAt.scomp t hl
      rwa [neg_one_smul] at h
    have hEq := unitSpeed_eq_on hM isOpen_univ isPreconnected_univ hρ_cd hγ_cd.contDiffOn
      (fun t _ ↦ ⟨(hγ_M _).1, by rw [(hρ_d t).deriv, norm_neg, (hγ_M _).2]⟩)
      (fun t _ ↦ hγ_M t) (mem_univ a) (by simp [ρ, hab]) (by rw [(hρ_d a).deriv]; simp [hrev])
    let m : ℝ := (a + b) / 2
    have hdm : -deriv γ m = deriv γ m := by
      have h1 := (hρ_d m).deriv
      rw [show ρ = γ from funext fun t ↦ hEq t (mem_univ t), show a + b - m = m by ring] at h1
      exact h1.symm
    have hzero : deriv γ m = 0 := (smul_eq_zero.mp (show (2 : ℝ) • deriv γ m = 0 by
      rw [two_smul, ← add_neg_cancel (deriv γ m), hdm])).resolve_left (by norm_num)
    have := (hγ_M m).2; rw [hzero, norm_zero] at this; norm_num at this
  have hder_eq : deriv γ b = deriv γ a := by
    rcases hpma with ha | ha <;> rcases hpmb with hb | hb
    · exact hb.trans ha.symm
    · exact (hno_rev (by rw [hb, ha])).elim
    · exact (hno_rev (by rw [hb, ha, neg_neg])).elim
    · exact hb.trans ha.symm
  let γs : ℝ → E := fun t ↦ γ (t + (b - a))
  have hγs_cd : ContDiffOn ℝ 1 γs univ := (hγ_cd.comp (contDiff_id.add contDiff_const)).contDiffOn
  have hγs_d : ∀ t : ℝ, HasDerivAt γs (deriv γ (t + (b - a))) t := fun t ↦ by
    have h := (hγ_cd.differentiable one_ne_zero (t + (b - a))).hasDerivAt.scomp t
      ((hasDerivAt_id t).add_const (b - a))
    rwa [one_smul] at h
  intro t
  exact unitSpeed_eq_on hM isOpen_univ isPreconnected_univ hγs_cd hγ_cd.contDiffOn
    (fun w _ ↦ ⟨(hγ_M _).1, by rw [(hγs_d w).deriv]; exact (hγ_M _).2⟩) (fun w _ ↦ hγ_M w)
    (mem_univ a) (by simp [γs, hab]) (by rw [(hγs_d a).deriv]; simp [hder_eq]) t (mem_univ t)

private lemma exists_pos_period_of_global {M : Set E}
    (hM : IsCkSubmanifold 1 (Set.univ : Set E) M 1) (fc : FiniteUnitCover M)
    {γ : ℝ → E} (hγ_cd : ContDiff ℝ 1 γ) (hγ_M : ∀ t : ℝ, γ t ∈ M ∧ ‖deriv γ t‖ = 1) :
    ∃ L : ℝ, 0 < L ∧ γ L = γ 0 := by
  classical
  let R : ℝ := 2 * fc.fin.sup' fc.fin_ne (fun p ↦ (fc.chart p).radius) + 1
  let pick : Fin (fc.fin.card + 1) → {p : M // p ∈ fc.fin} := fun i ↦
    let h := mem_iUnion₂.mp (fc.cov (hγ_M ((i : ℝ) * R)).1)
    ⟨Classical.choose h, (Classical.choose_spec h).1⟩
  have hcard : Fintype.card {p : M // p ∈ fc.fin} < Fintype.card (Fin (fc.fin.card + 1)) := by
    rw [Fintype.card_coe, Fintype.card_fin]; exact Nat.lt_succ_self _
  obtain ⟨i₁, i₂, hi_ne, hi_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt pick hcard
  suffices h : ∀ a b : Fin (fc.fin.card + 1), (a : ℕ) < b → pick a = pick b →
      ∃ L : ℝ, 0 < L ∧ γ L = γ 0 by
    rcases lt_or_gt_of_ne (fun h ↦ hi_ne (Fin.ext h)) with hlt | hlt
    · exact h i₁ i₂ hlt hi_eq
    · exact h i₂ i₁ hlt hi_eq.symm
  intro a b hab heq
  let p : M := (pick a).val
  have hVa : γ ((a : ℝ) * R) ∈ fc.V p :=
    (Classical.choose_spec (mem_iUnion₂.mp (fc.cov (hγ_M ((a : ℝ) * R)).1))).2
  have hVb : γ ((b : ℝ) * R) ∈ fc.V p := by
    have hspec := (Classical.choose_spec (mem_iUnion₂.mp (fc.cov (hγ_M ((b : ℝ) * R)).1))).2
    rwa [show Classical.choose (mem_iUnion₂.mp (fc.cov (hγ_M ((b : ℝ) * R)).1)) = p from
      congr_arg Subtype.val heq.symm] at hspec
  obtain ⟨σ, hσ_or, hσ⟩ := chart_ext_of_global hM fc hγ_cd hγ_M hVa
  let s₁ := (fc.chart p).ψ (γ ((a : ℝ) * R)); let s₂ := (fc.chart p).ψ (γ ((b : ℝ) * R))
  have hs₂_dom : s₂ ∈ Ioo (-(fc.chart p).radius) (fc.chart p).radius :=
    ⟨by linarith [hVb.2.1, (fc.chart p).radius_pos], by linarith [hVb.2.2, (fc.chart p).radius_pos]⟩
  let t₁' : ℝ := (a : ℝ) * R + σ * (s₂ - s₁)
  have hγ_eq : γ t₁' = γ ((b : ℝ) * R) := by
    rw [hσ s₂ hs₂_dom, (fc.chart p).right_inv _ ⟨(hγ_M _).1, hVb.1⟩]
  have hr_le : (fc.chart p).radius ≤ fc.fin.sup' fc.fin_ne (fun q ↦ (fc.chart q).radius) :=
    Finset.le_sup' (fun q ↦ (fc.chart q).radius) (pick a).property
  have hR_pos : 0 < R := by linarith [(fc.chart p).radius_pos]
  have hab_r : (1 : ℝ) ≤ (b : ℝ) - (a : ℝ) := by
    have : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast (hab : (a : ℕ) + 1 ≤ b)
    linarith
  have hσ_abs : |σ| = 1 := by rcases hσ_or with h | h <;> rw [h] <;> norm_num
  have hdiff : |σ * (s₂ - s₁)| < (fc.chart p).radius := by
    rw [abs_mul, hσ_abs, one_mul, abs_lt]
    exact ⟨by linarith [hVa.2.2, hVb.2.1], by linarith [hVa.2.1, hVb.2.2]⟩
  have hL_pos : 0 < (b : ℝ) * R - t₁' := by
    have h1 : R ≤ (b : ℝ) * R - (a : ℝ) * R := by nlinarith
    have h2 := (abs_lt.mp hdiff).2; dsimp [t₁', R] at *; linarith
  exact ⟨(b : ℝ) * R - t₁', hL_pos, by simpa using periodic_of_eq_global hM hγ_cd hγ_M hγ_eq 0⟩

/-- **Milnor's Classification of Compact Connected $1$-Dimensional $C^1$-Submanifolds.**
For any real normed vector space $E$ (in particular any finite-dimensional real inner product space)
and any subset $M \subseteq E$, $M$ admits a circle $C^1$-diffeomorphism `CircleC1Diffeomorph M`
if and only if $M$ is compact, connected, and a $1$-dimensional $C^1$-submanifold of $E$. -/
theorem nonempty_circleC1Diffeomorph_iff (M : Set E) :
    Nonempty (CircleC1Diffeomorph M) ↔
      IsCompact M ∧ IsConnected M ∧ IsCkSubmanifold 1 (Set.univ : Set E) M 1 := by
  refine ⟨fun ⟨d⟩ ↦ ⟨d.isCompact, d.isConnected, d.isCkSubmanifold⟩, fun ⟨hK, hC, hM⟩ ↦ ?_⟩
  classical
  let chart : (p : M) → UnitSpeedChart M p.val := fun p ↦
    Classical.choice (let ⟨c⟩ := hM.2.2 p.val p.property; exists_unitSpeedChart c)
  let V : M → Set E := fun p ↦
    (chart p).W ∩ (chart p).ψ ⁻¹' Ioo (-(chart p).radius / 2) ((chart p).radius / 2)
  have hV_open : ∀ p : M, IsOpen (V p) := fun p ↦
    (chart p).contDiffOn_ψ.continuousOn.isOpen_inter_preimage (chart p).isOpen_W isOpen_Ioo
  have hcov : M ⊆ ⋃ p : M, V p := fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, (chart ⟨x, hx⟩).mem_W, by
    have h0 : (chart ⟨x, hx⟩).ψ x = 0 := by
      have := (chart ⟨x, hx⟩).left_inv 0
        ⟨by linarith [(chart ⟨x, hx⟩).radius_pos], (chart ⟨x, hx⟩).radius_pos⟩
      rwa [(chart ⟨x, hx⟩).α_zero] at this
    exact ⟨by linarith [(chart ⟨x, hx⟩).radius_pos, h0],
      by linarith [(chart ⟨x, hx⟩).radius_pos, h0]⟩⟩
  obtain ⟨fin, hfin_cov⟩ := hK.elim_finite_subcover V hV_open hcov
  obtain ⟨p₀, hp₀⟩ := hC.nonempty
  let fc : FiniteUnitCover M :=
    ⟨chart, fin, (let ⟨p, hp⟩ := mem_iUnion₂.mp (hfin_cov hp₀); ⟨p, hp.1⟩), hfin_cov⟩
  obtain ⟨γ, hγ_cd, hγ_M, hγ_lower⟩ := exists_global_unitSpeed hM fc
  have hrange : Set.range γ = M := range_eq_of_global hC hM fc hγ_cd hγ_M
  let h := fc.δ / 2; have hh : 0 < h := half_pos fc.δ_pos
  have hlower : ∀ L : ℝ, 0 < L → γ L = γ 0 → h ≤ L := fun L hL heq ↦
    by_contra fun hlt ↦ hγ_lower L hL (lt_of_not_ge hlt) heq
  let P_pos : Set ℝ := {L : ℝ | γ L = γ 0} ∩ Ici h
  have hP_bdd : BddBelow P_pos := ⟨h, fun _ hx ↦ hx.2⟩
  let T : ℝ := sInf P_pos
  have hT_mem : T ∈ P_pos := ((isClosed_singleton.preimage hγ_cd.continuous).inter
    isClosed_Ici).csInf_mem
    (let ⟨L, hL, hγL⟩ := exists_pos_period_of_global hM fc hγ_cd hγ_M; ⟨L, hγL, hlower L hL hγL⟩)
    hP_bdd
  have hT_pos : 0 < T := lt_of_lt_of_le hh hT_mem.2
  have hT_per : Function.Periodic γ T := by
    simpa using periodic_of_eq_global hM hγ_cd hγ_M hT_mem.1.symm
  let lift : ℝ → E := fun t ↦ γ (T * t)
  refine ⟨mkCircleC1Diffeomorph lift
    (fun t ↦ by dsimp [lift]; rw [mul_add, mul_one, hT_per])
    (hγ_cd.comp (contDiff_const.mul contDiff_id))
    (fun t ↦ by
      have hd : HasDerivAt lift (T • deriv γ (T * t)) t :=
        (hγ_cd.differentiable one_ne_zero (T * t)).hasDerivAt.scomp t
          (by simpa using (hasDerivAt_id t).const_mul T)
      rw [hd.deriv]; intro h0
      have hz := (smul_eq_zero.mp h0).resolve_left hT_pos.ne'
      have hn := (hγ_M (T * t)).2; rw [hz, norm_zero] at hn; norm_num at hn)
    (fun t ↦ (hγ_M (T * t)).1)
    (fun t s hval ↦ by
      let L : ℝ := T * s - T * t; let k : ℤ := ⌊L / T⌋; let r : ℝ := L - k * T
      have hL_P : γ L = γ 0 := by simpa [L] using periodic_of_eq_global hM hγ_cd hγ_M hval 0
      have hr_nn : 0 ≤ r := by linarith [(le_div_iff₀ hT_pos).mp (Int.floor_le (L / T))]
      have hr_lt : r < T := by linarith [(div_lt_iff₀ hT_pos).mp (Int.lt_floor_add_one (L / T))]
      have hr_P : γ r = γ 0 := by
        have h1 := hT_per.int_mul k r
        rw [show r + k * T = L by dsimp [r]; ring] at h1; exact h1.symm.trans hL_P
      have hr0 : r = 0 := by_contra fun hne ↦ by
        have := csInf_le hP_bdd
          (show r ∈ P_pos from ⟨hr_P, hlower r (lt_of_le_of_ne hr_nn (Ne.symm hne)) hr_P⟩)
        linarith
      have hst : s - t = k := by
        have h1 : T * (s - t - k) = 0 := by dsimp [r, L] at hr0; linarith
        linarith [(mul_eq_zero.mp h1).resolve_left hT_pos.ne']
      rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
      exact ⟨k, by simp [zsmul_eq_mul]; linarith⟩)
    (fun y hy ↦ by
      have hyr : y ∈ Set.range γ := by rw [hrange]; exact hy
      obtain ⟨s, hs⟩ := hyr; exact ⟨s / T, by dsimp [lift]; rw [mul_div_cancel₀ _ hT_pos.ne', hs]⟩)⟩

/-- Every compact, connected $1$-dimensional $C^1$-submanifold of a real normed vector space is
subspace $C^1$-diffeomorphic to the Euclidean unit circle
`Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1`. -/
theorem IsCkSubmanifold.nonempty_subspaceC1Diffeomorph_unitCircle {M : Set E}
    (hK : IsCompact M) (hC : IsConnected M)
    (hM : IsCkSubmanifold 1 (Set.univ : Set E) M 1) :
    Nonempty (SubspaceC1Diffeomorph M (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) := by
  obtain ⟨d⟩ := (nonempty_circleC1Diffeomorph_iff M).mpr ⟨hK, hC, hM⟩
  exact ⟨d.toSubspaceC1Diffeomorph unitCircleC1Diffeomorph⟩

end MilnorClassification

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive `[Nontrivial]` witness: the planar Euclidean unit circle admits a
`CircleC1Diffeomorph`. -/
theorem nonempty_circleC1Diffeomorph_unitCircle :
    Nonempty (CircleC1Diffeomorph (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) :=
  ⟨unitCircleC1Diffeomorph⟩

/-- The planar Euclidean unit circle is a $1$-dimensional $C^1$-submanifold of $\mathbb{R}^2$. -/
theorem isCkSubmanifold_unitCircle :
    IsCkSubmanifold 1 (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) 1 :=
  unitCircleC1Diffeomorph.isCkSubmanifold

/-- Negative witness: the empty subset admits no `CircleC1Diffeomorph`. -/
theorem not_nonempty_circleC1Diffeomorph_empty {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] : ¬ Nonempty (CircleC1Diffeomorph (∅ : Set E)) :=
  fun ⟨d⟩ ↦ d.lift_mem 0

/-- Sharpness witness for connectedness: a two-point set $\{x, y\}$ ($x \neq y$) is compact but
disconnected, hence admits no `CircleC1Diffeomorph`. -/
theorem not_nonempty_circleC1Diffeomorph_pair {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {x y : E} (hxy : x ≠ y) :
    ¬ Nonempty (CircleC1Diffeomorph ({x, y} : Set E)) := by
  rintro ⟨d⟩
  have hsub : ({x, y} : Set E) ⊆ ({y}ᶜ : Set E) ∪ ({x}ᶜ : Set E) := fun z hz ↦ by
    rcases hz with rfl | rfl <;> [exact Or.inl hxy; exact Or.inr hxy.symm]
  obtain ⟨z, hz, hzy, hzx⟩ := d.isConnected.isPreconnected {y}ᶜ {x}ᶜ
    isClosed_singleton.isOpen_compl isClosed_singleton.isOpen_compl hsub
    ⟨x, Or.inl rfl, hxy⟩ ⟨y, Or.inr rfl, hxy.symm⟩
  rcases hz with rfl | rfl <;> [exact hzx rfl; exact hzy rfl]

/-- Sharpness witness for the $1$-dimensional submanifold hypothesis: a singleton $\{x\}$ is
compact and connected, yet admits no `CircleC1Diffeomorph`. -/
theorem not_nonempty_circleC1Diffeomorph_singleton {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (x : E) : ¬ Nonempty (CircleC1Diffeomorph ({x} : Set E)) := by
  rintro ⟨d⟩
  have hconst : d.lift = fun _ ↦ x := funext fun t ↦ d.lift_mem t
  exact d.deriv_ne_zero 0 (by rw [hconst, deriv_const])

/-- Sharpness witness for compactness: the horizontal axis $\Gamma(0) \subseteq \mathbb{R}^2$ is
connected and a $1$-dimensional $C^1$-submanifold, yet noncompact and hence admits no
`CircleC1Diffeomorph`. -/
theorem not_nonempty_circleC1Diffeomorph_zero_axis :
    ¬ Nonempty (CircleC1Diffeomorph (graphSet (fun _ : ℝ ↦ (0 : ℝ)))) := by
  rintro ⟨d⟩
  obtain ⟨C, hC⟩ := d.isCompact.isBounded.subset_closedBall (0 : ℝ × ℝ)
  have hle := mem_closedBall_zero_iff.mp (hC (show (C + 1, (0 : ℝ)) ∈ graphSet _ from rfl))
  have hnorm : C + 1 ≤ ‖(C + 1, (0 : ℝ))‖ :=
    (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (le_max_left _ _))
  linarith

end Witnesses

end Dynamics
