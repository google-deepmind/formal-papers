module

public import PaperLib.Geometry.Diffeology.DeRham
public import Mathlib.Analysis.Convex.Star
public import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Specializations

import TauCeti.Analysis.Calculus.DifferentialForm.Poincare
import TauCeti.Analysis.Calculus.DifferentialForm.Regularity
import TauCeti.Analysis.Calculus.DifferentialForm.Wedge

/-!
# Exterior Product, Cup Product, and Poincaré Lemma for Diffeological Forms

This module develops the graded-commutative exterior algebra of real-valued differential forms on
diffeological spaces, the induced cup product on diffeological De Rham cohomology, and the
diffeological Poincaré lemma on star-convex open subsets of Euclidean spaces (Iglesias-Zemmour,
*Diffeology*, Chapter 6, Articles 6.31–6.38):

1. **Degree transport (`castDeg`)**: canonical $\mathbb{R}$-linear equivalences
   `DifferentialForm.castDeg` and `DeRhamCohomology.castDeg` transporting forms and cohomology
   classes across equalities of degrees, compatible with pullback, exterior differentiation, and
   closed/exact submodules.
2. **Exterior (wedge) product on real diffeological forms**: plotwise wedge product
   $\wedge : \Omega^r(X) \times \Omega^s(X) \to \Omega^{r+s}(X)$ (`DifferentialForm.wedge`),
   naturality under pullback, graded Leibniz rule, graded commutativity, associativity, the unit
   constant $0$-form $1_X$ (`DifferentialForm.one`), and closure properties on closed and exact
   forms.
3. **Cup product in diffeological De Rham cohomology**: bilinear cup product
   $\smile : H^r_{\mathrm{dR}}(X) \times H^s_{\mathrm{dR}}(X) \to H^{r+s}_{\mathrm{dR}}(X)$
   (`DeRhamCohomology.cup`), contravariant naturality, graded commutativity, associativity, and
   cohomological unit $1_X \in H^0_{\mathrm{dR}}(X)$.
4. **Poincaré lemma on star-convex open subsets of $\mathbb{R}^n$**: every closed $V$-valued
   diffeological $(k + 1)$-form on a star-convex open subset $U \subseteq \mathbb{R}^n$ (with the
   subspace diffeology) into a real Banach space $V$ is exact, yielding vanishing of
   $H^{k+1}_{\mathrm{dR}}(U; V)$, $H^{k+1}_{\mathrm{dR}}(\mathbb{R}^n; V)$, and
   $H^{k+1}_{\mathrm{dR}}(\mathbb{R}; V)$, together with explicit non-vacuity witnesses for the
   wedge and cup products.

## Main declarations

- `Diffeology.DifferentialForm.castDeg`, `Diffeology.DeRhamCohomology.castDeg`: degree transport
  equivalences on differential forms and De Rham cohomology.
- `Diffeology.DifferentialForm.wedge`, `Diffeology.DifferentialForm.pullback_wedge`,
  `Diffeology.DifferentialForm.extDeriv_wedge`, `Diffeology.DifferentialForm.wedge_comm`,
  `Diffeology.DifferentialForm.wedge_assoc`, `Diffeology.DifferentialForm.one`: exterior product
  algebra on real diffeological forms.
- `Diffeology.DifferentialForm.wedge_mem_closedForms`,
  `Diffeology.DifferentialForm.wedge_mem_exactForms_left`,
  `Diffeology.DifferentialForm.wedge_mem_exactForms_right`: ideal properties of exact forms inside
  closed forms.
- `Diffeology.DeRhamCohomology.cup`, `Diffeology.DeRhamCohomology.map_cup`,
  `Diffeology.DeRhamCohomology.cup_comm`, `Diffeology.DeRhamCohomology.cup_assoc`,
  `Diffeology.DeRhamCohomology.one`: cup product on diffeological De Rham cohomology.
- `Diffeology.DifferentialForm.ofOpenContDiffOn`,
  `Diffeology.DifferentialForm.mem_exactForms_of_starConvex`,
  `Diffeology.DeRhamCohomology.subsingleton_of_starConvex`,
  `Diffeology.DeRhamCohomology.subsingleton_euclidean`,
  `Diffeology.DeRhamCohomology.subsingleton_real`: Poincaré lemma on star-convex open sets and
  Euclidean spaces.
- `Diffeology.DifferentialForm.wedge_coord_ne_zero_fin_two`,
  `Diffeology.DeRhamCohomology.cup_one_one_ne_zero_real`: non-vacuity witnesses.

## References

* Enrique Macías-Virgós, Reihaneh Mehrabi, *Relative De Rham cohomology in diffeological
  spaces*, arXiv:2306.06478 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace Diffeology

open Function Set ContDiff
open scoped Topology

/-! ### 1. Degree transport (`castDeg`) -/

namespace DifferentialForm

section CastDeg

variable {X V : Type*} [DiffeologicalSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Canonical $\mathbb{R}$-linear equivalence transporting differential `k`-forms to `l`-forms
along a degree equality `h : k = l`. -/
def castDeg {k l : ℕ} (h : k = l) :
    DifferentialForm k X V ≃ₗ[ℝ] DifferentialForm l X V :=
  h ▸ LinearEquiv.refl ℝ (DifferentialForm k X V)

/-- Pointwise plot evaluation of `castDeg h α` reindexes the tangent vector tuple by
`Fin.cast h`. -/
@[simp, grind =]
theorem castDeg_evalPlot_apply {k l : ℕ} (h : k = l) (α : DifferentialForm k X V)
    {n : ℕ} (p : EuclideanSpace ℝ (Fin n) → X) (hp : IsPlot p) (z : EuclideanSpace ℝ (Fin n))
    (v : Fin l → EuclideanSpace ℝ (Fin n)) :
    (castDeg h α).evalPlot p hp z v = α.evalPlot p hp z (v ∘ Fin.cast h) := by
  subst h
  rfl

/-- Degree transport along `rfl` is the identity linear equivalence. -/
@[simp]
theorem castDeg_refl (k : ℕ) :
    (castDeg (rfl : k = k) : DifferentialForm k X V ≃ₗ[ℝ] DifferentialForm k X V) =
      LinearEquiv.refl ℝ (DifferentialForm k X V) :=
  rfl

/-- The inverse of `castDeg h` is `castDeg h.symm`. -/
@[simp]
theorem castDeg_symm {k l : ℕ} (h : k = l) :
    (castDeg (X := X) (V := V) h).symm = castDeg h.symm := by
  subst h
  rfl

/-- Composition of degree transports along `h₁` and `h₂` equals transport along `h₁.trans h₂`. -/
@[simp]
theorem castDeg_trans {k l m : ℕ} (h₁ : k = l) (h₂ : l = m) :
    (castDeg (X := X) (V := V) h₁).trans (castDeg h₂) = castDeg (h₁.trans h₂) := by
  subst h₁ h₂
  rfl

/-- Applying `castDeg h₂` after `castDeg h₁` equals `castDeg (h₁.trans h₂)`. -/
@[simp]
theorem castDeg_castDeg {k l m : ℕ} (h₁ : k = l) (h₂ : l = m) (α : DifferentialForm k X V) :
    castDeg h₂ (castDeg h₁ α) = castDeg (h₁.trans h₂) α := by
  subst h₁ h₂
  rfl

/-- Exterior differentiation commutes with degree transport. -/
theorem extDeriv_castDeg {k l : ℕ} (h : k = l) (α : DifferentialForm k X V) :
    extDeriv (castDeg h α) = castDeg (congrArg (· + 1) h) (extDeriv α) := by
  subst h
  rfl

/-- Degree transport preserves membership in `closedForms`. -/
theorem castDeg_mem_closedForms {k l : ℕ} (h : k = l) {α : DifferentialForm k X V} :
    castDeg h α ∈ closedForms l X V ↔ α ∈ closedForms k X V := by
  subst h
  exact Iff.rfl

/-- Degree transport preserves membership in `exactForms`. -/
@[simp]
theorem castDeg_mem_exactForms {k l : ℕ} (h : k = l) {α : DifferentialForm k X V} :
    castDeg h α ∈ exactForms l X V ↔ α ∈ exactForms k X V := by
  subst h
  exact Iff.rfl

end CastDeg

section CastDegPullback

variable {X Y V : Type*} [DiffeologicalSpace X] [DiffeologicalSpace Y]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Pullback along a smooth map commutes with degree transport. -/
theorem pullback_castDeg {k l : ℕ} (h : k = l) {f : X → Y} (hf : DSmooth f)
    (α : DifferentialForm k Y V) :
    pullback hf (castDeg h α) = castDeg h (pullback hf α) := by
  subst h
  rfl

end CastDegPullback

end DifferentialForm

namespace DeRhamCohomology

section CastDeg

variable {X V : Type*} [DiffeologicalSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Canonical $\mathbb{R}$-linear equivalence transporting De Rham cohomology classes across a
degree equality `h : k = l`, induced by `DifferentialForm.castDeg`. -/
def castDeg {k l : ℕ} (h : k = l) :
    DeRhamCohomology k X V ≃ₗ[ℝ] DeRhamCohomology l X V :=
  h ▸ LinearEquiv.refl ℝ (DeRhamCohomology k X V)

/-- Action of `DeRhamCohomology.castDeg h` on the cohomology class of a closed `k`-form. -/
@[simp, grind =]
theorem castDeg_mk {k l : ℕ} (h : k = l) (α : DifferentialForm.closedForms k X V) :
    castDeg h (mk α) =
      mk ⟨DifferentialForm.castDeg h α,
        (DifferentialForm.castDeg_mem_closedForms h).mpr α.property⟩ := by
  subst h
  rfl

/-- Degree transport in De Rham cohomology along `rfl` is the identity linear equivalence. -/
@[simp]
theorem castDeg_refl (k : ℕ) :
    (castDeg (rfl : k = k) : DeRhamCohomology k X V ≃ₗ[ℝ] DeRhamCohomology k X V) =
      LinearEquiv.refl ℝ (DeRhamCohomology k X V) :=
  rfl

/-- The inverse of `DeRhamCohomology.castDeg h` is `DeRhamCohomology.castDeg h.symm`. -/
@[simp]
theorem castDeg_symm {k l : ℕ} (h : k = l) :
    (castDeg (X := X) (V := V) h).symm = castDeg h.symm := by
  subst h
  rfl

/-- Composition of degree transports in De Rham cohomology along `h₁` and `h₂` equals transport
along `h₁.trans h₂`. -/
@[simp]
theorem castDeg_trans {k l m : ℕ} (h₁ : k = l) (h₂ : l = m) :
    (castDeg (X := X) (V := V) h₁).trans (castDeg h₂) = castDeg (h₁.trans h₂) := by
  subst h₁ h₂
  rfl

/-- Applying `castDeg h₂` after `castDeg h₁` in De Rham cohomology equals
`castDeg (h₁.trans h₂)`. -/
@[simp]
theorem castDeg_castDeg {k l m : ℕ} (h₁ : k = l) (h₂ : l = m) (c : DeRhamCohomology k X V) :
    castDeg h₂ (castDeg h₁ c) = castDeg (h₁.trans h₂) c := by
  subst h₁ h₂
  rfl

end CastDeg

section CastDegMap

variable {X Y V : Type*} [DiffeologicalSpace X] [DiffeologicalSpace Y]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Induced pullback in De Rham cohomology commutes with degree transport. -/
theorem map_castDeg {k l : ℕ} (h : k = l) {f : X → Y} (hf : DSmooth f)
    (c : DeRhamCohomology k Y V) :
    map hf (castDeg h c) = castDeg h (map hf c) := by
  subst h
  rfl

end CastDegMap

end DeRhamCohomology

/-! ### 2. Exterior (wedge) product on real diffeological forms -/

namespace DifferentialForm

section Wedge

variable {X : Type*} [DiffeologicalSpace X]

/-- The exterior (wedge) product
$\wedge : \Omega^r(X) \to_{\mathbb{R}} \Omega^s(X) \to_{\mathbb{R}} \Omega^{r+s}(X)$ of real-valued
differential forms on a diffeological space `X`, defined plotwise via
`ContinuousAlternatingMap.wedge`. -/
def wedge {r s : ℕ} :
    RealDifferentialForm r X →ₗ[ℝ] RealDifferentialForm s X →ₗ[ℝ]
      RealDifferentialForm (r + s) X where
  toFun α :=
    { toFun := fun β ↦
        { evalPlot := fun p hp z ↦
            ContinuousAlternatingMap.wedge (α.evalPlot p hp z) (β.evalPlot p hp z)
          contDiff_evalPlot := fun p hp ↦ by
            exact ContDiff.wedge (α.contDiff_evalPlot p hp) (β.contDiff_evalPlot p hp)
          evalPlot_reparam := fun p hp f hf z ↦ by
            rw [α.evalPlot_reparam p hp f hf z, β.evalPlot_reparam p hp f hf z,
              ContinuousAlternatingMap.wedge_compContinuousLinearMap] }
      map_add' := fun β₁ β₂ ↦ by
        ext n p hp z v
        simp only [add_evalPlot, Pi.add_apply, ContinuousAlternatingMap.wedge_add_right,
          add_apply]
      map_smul' := fun c β ↦ by
        ext n p hp z v
        simp only [smul_evalPlot, Pi.smul_apply, ContinuousAlternatingMap.wedge_smul_right,
          RingHom.id_apply, smul_apply] }
  map_add' α₁ α₂ := by
    ext β n p hp z v
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, add_evalPlot, Pi.add_apply,
      ContinuousAlternatingMap.wedge_add_left, add_apply]
  map_smul' c α := by
    ext β n p hp z v
    simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply,
      smul_evalPlot, Pi.smul_apply, ContinuousAlternatingMap.wedge_smul_left, smul_apply]

/-- Definitional formula for `(wedge α β).evalPlot p hp`. -/
theorem wedge_def {r s : ℕ} (α : RealDifferentialForm r X) (β : RealDifferentialForm s X)
    {n : ℕ} (p : EuclideanSpace ℝ (Fin n) → X) (hp : IsPlot p) :
    (wedge α β).evalPlot p hp =
      fun z ↦ ContinuousAlternatingMap.wedge (α.evalPlot p hp z) (β.evalPlot p hp z) :=
  rfl

/-- Pointwise plot evaluation of the wedge product `wedge α β`. -/
@[simp, grind =]
theorem wedge_evalPlot {r s : ℕ} (α : RealDifferentialForm r X) (β : RealDifferentialForm s X)
    {n : ℕ} (p : EuclideanSpace ℝ (Fin n) → X) (hp : IsPlot p) (z : EuclideanSpace ℝ (Fin n)) :
    (wedge α β).evalPlot p hp z =
      ContinuousAlternatingMap.wedge (α.evalPlot p hp z) (β.evalPlot p hp z) :=
  rfl

/-- Degree transport in the left factor of a wedge product pulls outside the wedge. -/
theorem wedge_castDeg_left {r r' s : ℕ} (h : r = r')
    (α : RealDifferentialForm r X) (β : RealDifferentialForm s X) :
    wedge (castDeg h α) β = castDeg (congrArg (· + s) h) (wedge α β) := by
  subst h
  rfl

/-- Degree transport in the right factor of a wedge product pulls outside the wedge. -/
theorem wedge_castDeg_right {r s s' : ℕ} (h : s = s')
    (α : RealDifferentialForm r X) (β : RealDifferentialForm s X) :
    wedge α (castDeg h β) = castDeg (congrArg (r + ·) h) (wedge α β) := by
  subst h
  rfl

/-- **Graded Leibniz rule for the exterior derivative**:
$d(\alpha \wedge \beta) = d\alpha \wedge \beta + (-1)^r\,\alpha \wedge d\beta$ for
$\alpha \in \Omega^r(X)$ and $\beta \in \Omega^s(X)$. -/
theorem extDeriv_wedge {r s : ℕ} (α : RealDifferentialForm r X) (β : RealDifferentialForm s X) :
    extDeriv (wedge α β) =
      castDeg (show r + 1 + s = r + s + 1 by omega) (wedge (extDeriv α) β) +
        (-1 : ℝ) ^ r •
          castDeg (show r + (s + 1) = r + s + 1 by omega) (wedge α (extDeriv β)) := by
  ext n p hp z v
  have hα : DifferentiableAt ℝ (α.evalPlot p hp) z :=
    (α.contDiff_evalPlot p hp).differentiable (by simp) z
  have hβ : DifferentiableAt ℝ (β.evalPlot p hp) z :=
    (β.contDiff_evalPlot p hp).differentiable (by simp) z
  have hw : (wedge α β).evalPlot p hp =
      fun y ↦ ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (α.evalPlot p hp y) (β.evalPlot p hp y) := by
    funext y
    exact ContinuousAlternatingMap.wedge_def _ _
  simp only [extDeriv_evalPlot, add_evalPlot, smul_evalPlot, Pi.add_apply, Pi.smul_apply,
    add_apply, smul_apply, castDeg_evalPlot_apply, wedge_evalPlot]
  rw [hw, TauCeti.extDeriv_pairedWedge (ContinuousLinearMap.mul ℝ ℝ) hα hβ v]
  simp only [← ContinuousAlternatingMap.wedge_def]

/-- **Graded commutativity of the exterior product**:
$\alpha \wedge \beta = (-1)^{rs}\,\beta \wedge \alpha$ for $\alpha \in \Omega^r(X)$ and
$\beta \in \Omega^s(X)$. -/
theorem wedge_comm {r s : ℕ} (α : RealDifferentialForm r X) (β : RealDifferentialForm s X) :
    wedge α β = (-1 : ℝ) ^ (r * s) • castDeg (Nat.add_comm s r) (wedge β α) := by
  ext n p hp z v
  simp only [wedge_evalPlot, smul_evalPlot, Pi.smul_apply, smul_apply, castDeg_evalPlot_apply]
  exact ContinuousAlternatingMap.wedge_comm (α.evalPlot p hp z) (β.evalPlot p hp z) v

/-- **Associativity of the exterior product**:
$(\alpha \wedge \beta) \wedge \gamma = \alpha \wedge (\beta \wedge \gamma)$ up to degree
reassociation. -/
theorem wedge_assoc {r s t : ℕ} (α : RealDifferentialForm r X)
    (β : RealDifferentialForm s X) (γ : RealDifferentialForm t X) :
    wedge (wedge α β) γ = castDeg (Nat.add_assoc r s t).symm (wedge α (wedge β γ)) := by
  ext n p hp z v
  simp only [wedge_evalPlot, castDeg_evalPlot_apply]
  exact ContinuousAlternatingMap.wedge_assoc
    (α.evalPlot p hp z) (β.evalPlot p hp z) (γ.evalPlot p hp z) v

variable (X) in
/-- The constant unit differential $0$-form $1_X \in \Omega^0(X)$ corresponding to the constant
smooth map $x \mapsto 1$. -/
def one : RealDifferentialForm 0 X :=
  ofDSmoothMap (DSmoothMap.const X (1 : ℝ))

/-- Definitional unfolding of `DifferentialForm.one X`. -/
theorem one_def : one X = ofDSmoothMap (DSmoothMap.const X (1 : ℝ)) :=
  rfl

/-- Pointwise plot evaluation of the unit $0$-form `one X`. -/
@[simp, grind =]
theorem one_evalPlot {n : ℕ} (p : EuclideanSpace ℝ (Fin n) → X) (hp : IsPlot p)
    (z : EuclideanSpace ℝ (Fin n)) :
    (one X).evalPlot p hp z =
      ContinuousAlternatingMap.constOfIsEmpty ℝ (EuclideanSpace ℝ (Fin n)) (Fin 0) (1 : ℝ) :=
  rfl

/-- The exterior derivative of the unit $0$-form `one X` vanishes. -/
@[simp]
theorem extDeriv_one : extDeriv (one X) = 0 :=
  extDeriv_zeroFormLinearEquiv_symm_const (1 : ℝ)

/-- The unit $0$-form `one X` is closed. -/
theorem one_mem_closedForms : one X ∈ closedForms 0 X ℝ := by
  rw [mem_closedForms_iff, extDeriv_one]

/-- Right unit law for the exterior product: $\alpha \wedge 1_X = \alpha$. -/
@[simp]
theorem wedge_one_right {r : ℕ} (α : RealDifferentialForm r X) :
    wedge α (one X) = α := by
  ext n p hp z v
  simp only [wedge_evalPlot, one_evalPlot, ContinuousAlternatingMap.wedge_def,
    ContinuousAlternatingMap.pairedWedge_apply_zero_right]
  simp

/-- Left unit law for the exterior product: $1_X \wedge \alpha = \alpha$ up to the canonical degree
identification $r = 0 + r$. -/
@[simp]
theorem wedge_one_left {r : ℕ} (α : RealDifferentialForm r X) :
    wedge (one X) α = castDeg (Nat.zero_add r).symm α := by
  rw [wedge_comm, zero_mul, pow_zero, one_smul, wedge_one_right]

/-- The wedge product of two closed real differential forms is closed. -/
theorem wedge_mem_closedForms {r s : ℕ} {α : RealDifferentialForm r X}
    {β : RealDifferentialForm s X} (hα : α ∈ closedForms r X ℝ) (hβ : β ∈ closedForms s X ℝ) :
    wedge α β ∈ closedForms (r + s) X ℝ := by
  rw [mem_closedForms_iff] at hα hβ ⊢
  rw [extDeriv_wedge, hα, hβ, map_zero, LinearMap.zero_apply, map_zero, map_zero, map_zero,
    smul_zero, add_zero]

/-- The wedge product of an exact form on the left with a closed form on the right is exact. -/
theorem wedge_mem_exactForms_left {r s : ℕ} {α : RealDifferentialForm r X}
    {β : RealDifferentialForm s X} (hα : α ∈ exactForms r X ℝ) (hβ : β ∈ closedForms s X ℝ) :
    wedge α β ∈ exactForms (r + s) X ℝ := by
  cases r with
  | zero =>
    rw [mem_exactForms_zero_iff] at hα
    rw [hα, map_zero, LinearMap.zero_apply]
    exact Submodule.zero_mem _
  | succ k =>
    rw [mem_exactForms_succ_iff] at hα
    rw [mem_closedForms_iff] at hβ
    obtain ⟨η, rfl⟩ := hα
    have hdeg : k + s + 1 = k + 1 + s := by omega
    have hderiv : extDeriv (wedge η β) = castDeg hdeg.symm (wedge (extDeriv η) β) := by
      rw [extDeriv_wedge, hβ, map_zero, map_zero, smul_zero, add_zero]
    have hmem : castDeg hdeg (extDeriv (wedge η β)) ∈ exactForms (k + 1 + s) X ℝ :=
      (castDeg_mem_exactForms hdeg).mpr (extDeriv_mem_exactForms (wedge η β))
    simpa [hderiv] using hmem

/-- The wedge product of a closed form on the left with an exact form on the right is exact. -/
theorem wedge_mem_exactForms_right {r s : ℕ} {α : RealDifferentialForm r X}
    {β : RealDifferentialForm s X} (hα : α ∈ closedForms r X ℝ) (hβ : β ∈ exactForms s X ℝ) :
    wedge α β ∈ exactForms (r + s) X ℝ := by
  rw [wedge_comm]
  exact Submodule.smul_mem _ _
    ((castDeg_mem_exactForms (Nat.add_comm s r)).mpr (wedge_mem_exactForms_left hβ hα))

end Wedge

section WedgePullback

variable {X Y : Type*} [DiffeologicalSpace X] [DiffeologicalSpace Y]

/-- **Naturality of the exterior product under pullback**:
$f^*(\alpha \wedge \beta) = f^*\alpha \wedge f^*\beta$ for every smooth map $f : X \to Y$. -/
theorem pullback_wedge {r s : ℕ} {f : X → Y} (hf : DSmooth f)
    (α : RealDifferentialForm r Y) (β : RealDifferentialForm s Y) :
    pullback hf (wedge α β) = wedge (pullback hf α) (pullback hf β) := by
  ext n p hp z v
  rfl

/-- Pullback of the unit $0$-form `one Y` along any smooth map is `one X`. -/
@[simp]
theorem pullback_one {f : X → Y} (hf : DSmooth f) :
    pullback hf (one Y) = one X :=
  rfl

end WedgePullback

end DifferentialForm

/-! ### 3. Absolute cup product on diffeological De Rham cohomology -/

namespace DeRhamCohomology

section Cup

variable {X : Type*} [DiffeologicalSpace X]

/-- The **cup product**
$\smile : H^r_{\mathrm{dR}}(X) \to_{\mathbb{R}} H^s_{\mathrm{dR}}(X) \to_{\mathbb{R}}
H^{r+s}_{\mathrm{dR}}(X)$ on real-valued diffeological De Rham cohomology, induced by the exterior
product of closed differential forms. -/
def cup {r s : ℕ} :
    RealDeRhamCohomology r X →ₗ[ℝ] RealDeRhamCohomology s X →ₗ[ℝ]
      RealDeRhamCohomology (r + s) X :=
  Submodule.liftQ
    ((DifferentialForm.exactForms r X ℝ).comap (DifferentialForm.closedForms r X ℝ).subtype)
    { toFun := fun α ↦
        Submodule.liftQ
          ((DifferentialForm.exactForms s X ℝ).comap (DifferentialForm.closedForms s X ℝ).subtype)
          (mk.comp (LinearMap.codRestrict (DifferentialForm.closedForms (r + s) X ℝ)
            ((DifferentialForm.wedge α.val).comp (DifferentialForm.closedForms s X ℝ).subtype)
            fun β ↦ DifferentialForm.wedge_mem_closedForms α.property β.property))
          (fun _ hβ ↦ by
            rw [LinearMap.mem_ker, LinearMap.comp_apply, mk_eq_zero_iff]
            exact DifferentialForm.wedge_mem_exactForms_right α.property hβ)
      map_add' := fun α₁ α₂ ↦ by
        apply LinearMap.ext
        refine mk_surjective.forall.mpr fun β ↦ ?_
        change mk ⟨DifferentialForm.wedge (α₁.val + α₂.val) β.val, _⟩ =
          mk ⟨DifferentialForm.wedge α₁.val β.val, _⟩ +
            mk ⟨DifferentialForm.wedge α₂.val β.val, _⟩
        rw [← map_add]
        congr 1
        ext1
        simp only [Submodule.coe_add, map_add, LinearMap.add_apply]
      map_smul' := fun c α ↦ by
        apply LinearMap.ext
        refine mk_surjective.forall.mpr fun β ↦ ?_
        change mk ⟨DifferentialForm.wedge (c • α.val) β.val, _⟩ =
          c • mk ⟨DifferentialForm.wedge α.val β.val, _⟩
        rw [← map_smul]
        congr 1
        ext1
        simp only [SetLike.val_smul, map_smul, LinearMap.smul_apply] }
    (fun α hα ↦ by
      rw [LinearMap.mem_ker]
      apply LinearMap.ext
      refine mk_surjective.forall.mpr fun β ↦ ?_
      change mk ⟨DifferentialForm.wedge α.val β.val, _⟩ = 0
      rw [mk_eq_zero_iff]
      exact DifferentialForm.wedge_mem_exactForms_left hα β.property)

/-- The cup product of the cohomology classes of two closed forms is represented by their wedge
product. -/
@[simp, grind =]
theorem cup_mk {r s : ℕ} (α : DifferentialForm.closedForms r X ℝ)
    (β : DifferentialForm.closedForms s X ℝ) :
    cup (mk α) (mk β) =
      mk ⟨DifferentialForm.wedge α.val β.val,
        DifferentialForm.wedge_mem_closedForms α.property β.property⟩ :=
  rfl

/-- Degree transport in the left factor of a cup product pulls outside the cup product. -/
theorem cup_castDeg_left {r r' s : ℕ} (h : r = r')
    (a : RealDeRhamCohomology r X) (b : RealDeRhamCohomology s X) :
    cup (castDeg h a) b = castDeg (congrArg (· + s) h) (cup a b) := by
  subst h
  rfl

/-- Degree transport in the right factor of a cup product pulls outside the cup product. -/
theorem cup_castDeg_right {r s s' : ℕ} (h : s = s')
    (a : RealDeRhamCohomology r X) (b : RealDeRhamCohomology s X) :
    cup a (castDeg h b) = castDeg (congrArg (r + ·) h) (cup a b) := by
  subst h
  rfl

/-- **Graded commutativity of the cup product**:
$a \smile b = (-1)^{rs}\,b \smile a$ for $a \in H^r_{\mathrm{dR}}(X)$ and
$b \in H^s_{\mathrm{dR}}(X)$. -/
theorem cup_comm {r s : ℕ} (a : RealDeRhamCohomology r X) (b : RealDeRhamCohomology s X) :
    cup a b = (-1 : ℝ) ^ (r * s) • castDeg (Nat.add_comm s r) (cup b a) := by
  obtain ⟨α, rfl⟩ := mk_surjective a
  obtain ⟨β, rfl⟩ := mk_surjective b
  simp only [cup_mk, castDeg_mk, ← map_smul]
  congr 1
  ext1
  exact DifferentialForm.wedge_comm α.val β.val

/-- **Associativity of the cup product**:
$(a \smile b) \smile c = a \smile (b \smile c)$ up to degree reassociation. -/
theorem cup_assoc {r s t : ℕ} (a : RealDeRhamCohomology r X)
    (b : RealDeRhamCohomology s X) (c : RealDeRhamCohomology t X) :
    cup (cup a b) c = castDeg (Nat.add_assoc r s t).symm (cup a (cup b c)) := by
  obtain ⟨α, rfl⟩ := mk_surjective a
  obtain ⟨β, rfl⟩ := mk_surjective b
  obtain ⟨γ, rfl⟩ := mk_surjective c
  simp only [cup_mk, castDeg_mk]
  congr 1
  ext1
  exact DifferentialForm.wedge_assoc α.val β.val γ.val

variable (X) in
/-- The cohomological unit $1_X = [1_X] \in H^0_{\mathrm{dR}}(X)$ represented by the constant
$0$-form `DifferentialForm.one X`. -/
def one : RealDeRhamCohomology 0 X :=
  mk ⟨DifferentialForm.one X, DifferentialForm.one_mem_closedForms⟩

/-- Definitional unfolding of `DeRhamCohomology.one X`. -/
theorem one_def : one X = mk ⟨DifferentialForm.one X, DifferentialForm.one_mem_closedForms⟩ :=
  rfl

/-- Right unit law for the cup product: $a \smile 1_X = a$. -/
@[simp]
theorem cup_one_right {r : ℕ} (a : RealDeRhamCohomology r X) :
    cup a (one X) = a := by
  obtain ⟨α, rfl⟩ := mk_surjective a
  simp only [one_def, cup_mk]
  congr 1
  ext1
  exact DifferentialForm.wedge_one_right α.val

/-- Left unit law for the cup product: $1_X \smile a = a$ up to $r = 0 + r$. -/
@[simp]
theorem cup_one_left {r : ℕ} (a : RealDeRhamCohomology r X) :
    cup (one X) a = castDeg (Nat.zero_add r).symm a := by
  rw [cup_comm, zero_mul, pow_zero, one_smul, cup_one_right]

end Cup

section CupMap

variable {X Y : Type*} [DiffeologicalSpace X] [DiffeologicalSpace Y]

/-- **Naturality of the cup product**: smooth maps induce graded ring homomorphisms on real
De Rham cohomology, $H^*(f)(a \smile b) = H^*(f)(a) \smile H^*(f)(b)$. -/
theorem map_cup {r s : ℕ} {f : X → Y} (hf : DSmooth f)
    (a : RealDeRhamCohomology r Y) (b : RealDeRhamCohomology s Y) :
    map hf (cup a b) = cup (map hf a) (map hf b) := by
  obtain ⟨α, rfl⟩ := mk_surjective a
  obtain ⟨β, rfl⟩ := mk_surjective b
  rfl

/-- Induced pullback in De Rham cohomology preserves the cohomological unit. -/
@[simp]
theorem map_one {f : X → Y} (hf : DSmooth f) :
    map hf (one Y) = one X :=
  rfl

end CupMap

end DeRhamCohomology

/-! ### 4. Poincaré lemma on star-convex open subsets of `EuclideanSpace ℝ (Fin n)` -/

namespace DifferentialForm

section OpenForms

variable {n k : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} {V : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Construct a diffeological `k`-form on an open subset `U ⊆ EuclideanSpace ℝ (Fin n)`
(carrying the subspace diffeology) from a classical smooth `k`-form
`α : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n)) [⋀^Fin k]→L[ℝ] V` on `U` by pulling
back `α` along `Subtype.val ∘ p` for each plot `p : EuclideanSpace ℝ (Fin m) → U`. -/
def ofOpenContDiffOn (hU : IsOpen U)
    {α : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n)) [⋀^Fin k]→L[ℝ] V}
    (hα : ContDiffOn ℝ ∞ α U) : DifferentialForm k U V where
  evalPlot p _ z := (α (p z).val).compContinuousLinearMap (fderiv ℝ (Subtype.val ∘ p) z)
  contDiff_evalPlot p hp := by
    rw [contDiff_iff_contDiffAt]
    intro z
    have hp_smooth : ContDiff ℝ ∞ (Subtype.val ∘ p) :=
      (TauCeti.Diffeology.isPlot_subtype_iff.mp hp).contDiff
    exact ((hp_smooth.of_le
      (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).contDiffAt).differentialForm_pullback
      (hα.contDiffAt (hU.mem_nhds (p z).property))
  evalPlot_reparam p hp f hf z := by
    have hp_diff : DifferentiableAt ℝ (Subtype.val ∘ p) (f z) :=
      (TauCeti.Diffeology.isPlot_subtype_iff.mp hp).contDiff.differentiable (by simp) (f z)
    have hf_diff : DifferentiableAt ℝ f z := hf.differentiable (by simp) z
    have hcomp : Subtype.val ∘ (p ∘ f) = (Subtype.val ∘ p) ∘ f := rfl
    rw [hcomp, Function.comp_apply, fderiv_comp z hp_diff hf_diff,
      ← ContinuousAlternatingMap.compContinuousLinearMap_compContinuousLinearMap]

/-- Definitional formula for `(ofOpenContDiffOn hU hα).evalPlot p hp`. -/
theorem ofOpenContDiffOn_def (hU : IsOpen U)
    {α : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n)) [⋀^Fin k]→L[ℝ] V}
    (hα : ContDiffOn ℝ ∞ α U) {m : ℕ} (p : EuclideanSpace ℝ (Fin m) → U) (hp : IsPlot p) :
    (ofOpenContDiffOn hU hα).evalPlot p hp =
      fun z ↦ (α (p z).val).compContinuousLinearMap (fderiv ℝ (Subtype.val ∘ p) z) :=
  rfl

/-- Pointwise plot evaluation of `ofOpenContDiffOn hU hα`. -/
@[simp, grind =]
theorem ofOpenContDiffOn_evalPlot (hU : IsOpen U)
    {α : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n)) [⋀^Fin k]→L[ℝ] V}
    (hα : ContDiffOn ℝ ∞ α U) {m : ℕ} (p : EuclideanSpace ℝ (Fin m) → U) (hp : IsPlot p)
    (z : EuclideanSpace ℝ (Fin m)) :
    (ofOpenContDiffOn hU hα).evalPlot p hp z =
      (α (p z).val).compContinuousLinearMap (fderiv ℝ (Subtype.val ∘ p) z) :=
  rfl

/-- Plotwise evaluation of the exterior derivative of `ofOpenContDiffOn hU hα` agrees with pulling
back the classical exterior derivative `_root_.extDeriv α` along `Subtype.val ∘ p`. -/
theorem extDeriv_ofOpenContDiffOn_evalPlot (hU : IsOpen U)
    {α : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n)) [⋀^Fin k]→L[ℝ] V}
    (hα : ContDiffOn ℝ ∞ α U) {m : ℕ} (p : EuclideanSpace ℝ (Fin m) → U) (hp : IsPlot p)
    (z : EuclideanSpace ℝ (Fin m)) :
    (extDeriv (ofOpenContDiffOn hU hα)).evalPlot p hp z =
      (_root_.extDeriv α (p z).val).compContinuousLinearMap (fderiv ℝ (Subtype.val ∘ p) z) := by
  have hp_smooth : ContDiff ℝ ∞ (Subtype.val ∘ p) :=
    (TauCeti.Diffeology.isPlot_subtype_iff.mp hp).contDiff
  have hα_diff : DifferentiableAt ℝ α (p z).val :=
    (hα.contDiffAt (hU.mem_nhds (p z).property)).differentiableAt (by simp)
  exact _root_.extDeriv_pullback hα_diff hp_smooth.contDiffAt
    (by simp : minSmoothness ℝ 2 ≤ (∞ : WithTop ℕ∞))

private lemma fderiv_univBall_comp_symm_open {m : ℕ} (z : EuclideanSpace ℝ (Fin m)) {r : ℝ}
    (hr : 0 < r) {w : EuclideanSpace ℝ (Fin m)} (hw : w ∈ Metric.ball z r) :
    (fderiv ℝ (OpenPartialHomeomorph.univBall z r)
      ((OpenPartialHomeomorph.univBall z r).symm w)).comp
      (fderiv ℝ (OpenPartialHomeomorph.univBall z r).symm w) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)) := by
  let φ := OpenPartialHomeomorph.univBall z r
  have hwt : w ∈ φ.target := (OpenPartialHomeomorph.univBall_target z hr).symm ▸ hw
  have hφ_diff : DifferentiableAt ℝ φ (φ.symm w) :=
    (OpenPartialHomeomorph.contDiff_univBall : ContDiff ℝ ∞ φ).differentiable
      (by simp) (φ.symm w)
  have hsymm_diff : DifferentiableAt ℝ φ.symm w :=
    ((OpenPartialHomeomorph.contDiffOn_univBall_symm :
      ContDiffOn ℝ ∞ φ.symm (Metric.ball z r)).contDiffAt
      (Metric.isOpen_ball.mem_nhds hw)).differentiableAt (by simp)
  have hcomp : (φ ∘ φ.symm) =ᶠ[𝓝 w] id := by
    filter_upwards [φ.open_target.mem_nhds hwt] with y hy
    exact φ.right_inv hy
  rw [← fderiv_comp w hφ_diff hsymm_diff, hcomp.fderiv_eq, fderiv_id]

private def openBallPlot {x : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball x r ⊆ U) : EuclideanSpace ℝ (Fin n) → U :=
  fun y ↦
    ⟨OpenPartialHomeomorph.univBall x r y,
      hball ((OpenPartialHomeomorph.univBall_target x hr) ▸
        (OpenPartialHomeomorph.univBall x r).map_source (by simp))⟩

private lemma isPlot_openBallPlot {x : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball x r ⊆ U) :
    IsPlot (openBallPlot hr hball) :=
  TauCeti.Diffeology.isPlot_subtype_iff.mpr OpenPartialHomeomorph.contDiff_univBall.isPlot

private def localOpenForm (α : DifferentialForm k U V) {x : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hr : 0 < r) (hball : Metric.ball x r ⊆ U) (w : EuclideanSpace ℝ (Fin n)) :
    (EuclideanSpace ℝ (Fin n)) [⋀^Fin k]→L[ℝ] V :=
  (α.evalPlot (openBallPlot hr hball) (isPlot_openBallPlot hr hball)
    ((OpenPartialHomeomorph.univBall x r).symm w)).compContinuousLinearMap
    (fderiv ℝ (OpenPartialHomeomorph.univBall x r).symm w)

private lemma evalPlot_eq_localOpenForm_pullback (α : DifferentialForm k U V)
    {x : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r) (hball : Metric.ball x r ⊆ U)
    {m : ℕ} (q : EuclideanSpace ℝ (Fin m) → U) (hq : IsPlot q)
    {z : EuclideanSpace ℝ (Fin m)} (hz : (q z).val ∈ Metric.ball x r) :
    α.evalPlot q hq z =
      (localOpenForm α hr hball (q z).val).compContinuousLinearMap
        (fderiv ℝ (Subtype.val ∘ q) z) := by
  let φ := OpenPartialHomeomorph.univBall x r
  let h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) := Subtype.val ∘ q
  have hh : ContDiff ℝ ∞ h := (TauCeti.Diffeology.isPlot_subtype_iff.mp hq).contDiff
  have hpre : IsOpen (h ⁻¹' Metric.ball x r) := Metric.isOpen_ball.preimage hh.continuous
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp hpre z hz
  let ψ := OpenPartialHomeomorph.univBall z δ
  have hψ_target : ψ.target = Metric.ball z δ := OpenPartialHomeomorph.univBall_target z hδ
  have hmaps : ∀ y, h (ψ y) ∈ Metric.ball x r := fun y ↦
    hδ_sub (hψ_target ▸ ψ.map_source (by simp [ψ]))
  have hg : ContDiff ℝ ∞ (φ.symm ∘ (h ∘ ψ)) :=
    OpenPartialHomeomorph.contDiffOn_univBall_symm.comp_contDiff
      (hh.comp OpenPartialHomeomorph.contDiff_univBall) hmaps
  have hplot_eq : q ∘ ψ = openBallPlot hr hball ∘ (φ.symm ∘ (h ∘ ψ)) := by
    funext y
    apply Subtype.ext
    have hy : h (ψ y) ∈ φ.target := (OpenPartialHomeomorph.univBall_target x hr).symm ▸ hmaps y
    exact (φ.right_inv hy).symm
  have hz_ball : z ∈ Metric.ball z δ := Metric.mem_ball_self hδ
  have hzt : z ∈ ψ.target := hψ_target.symm ▸ hz_ball
  have hψ_right : ψ (ψ.symm z) = z := ψ.right_inv hzt
  have hψ_diff : DifferentiableAt ℝ ψ (ψ.symm z) :=
    (OpenPartialHomeomorph.contDiff_univBall : ContDiff ℝ ∞ ψ).differentiable
      (by simp) (ψ.symm z)
  have hh_diff : DifferentiableAt ℝ h (ψ (ψ.symm z)) := hh.differentiable (by simp) (ψ (ψ.symm z))
  have hsymm_diff : DifferentiableAt ℝ φ.symm (h (ψ (ψ.symm z))) := by
    rw [hψ_right]
    exact ((OpenPartialHomeomorph.contDiffOn_univBall_symm :
      ContDiffOn ℝ ∞ φ.symm (Metric.ball x r)).contDiffAt
      (Metric.isOpen_ball.mem_nhds hz)).differentiableAt (by simp)
  have hstep₁ : (α.evalPlot (q ∘ ψ) (isPlot_reparam hq OpenPartialHomeomorph.contDiff_univBall)
      (ψ.symm z)).compContinuousLinearMap (fderiv ℝ ψ.symm z) = α.evalPlot q hq z := by
    rw [α.evalPlot_reparam q hq ψ OpenPartialHomeomorph.contDiff_univBall (ψ.symm z),
      ContinuousAlternatingMap.compContinuousLinearMap_compContinuousLinearMap,
      hψ_right, fderiv_univBall_comp_symm_open z hδ hz_ball]
    rfl
  rw [← hstep₁, α.evalPlot_congr (hp₂ := isPlot_reparam (isPlot_openBallPlot hr hball) hg) hplot_eq,
    α.evalPlot_reparam (openBallPlot hr hball) (isPlot_openBallPlot hr hball)
      (φ.symm ∘ (h ∘ ψ)) hg (ψ.symm z),
    fderiv_comp (ψ.symm z) hsymm_diff (hh_diff.comp (ψ.symm z) hψ_diff),
    fderiv_comp (ψ.symm z) hh_diff hψ_diff]
  simp only [Function.comp_apply, hψ_right, localOpenForm]
  rw [ContinuousAlternatingMap.compContinuousLinearMap_compContinuousLinearMap,
    ContinuousAlternatingMap.compContinuousLinearMap_compContinuousLinearMap,
    ← ContinuousLinearMap.comp_assoc,
    ContinuousLinearMap.comp_assoc _ (fderiv ℝ ψ (ψ.symm z)) (fderiv ℝ ψ.symm z),
    fderiv_univBall_comp_symm_open z hδ hz_ball, ContinuousLinearMap.comp_id]
  rfl

private lemma localOpenForm_eq_on_inter (α : DifferentialForm k U V)
    {x₁ x₂ : EuclideanSpace ℝ (Fin n)} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hball₁ : Metric.ball x₁ r₁ ⊆ U) (hball₂ : Metric.ball x₂ r₂ ⊆ U)
    {w : EuclideanSpace ℝ (Fin n)} (hw₁ : w ∈ Metric.ball x₁ r₁)
    (hw₂ : w ∈ Metric.ball x₂ r₂) :
    localOpenForm α hr₁ hball₁ w = localOpenForm α hr₂ hball₂ w := by
  let φ₂ := OpenPartialHomeomorph.univBall x₂ r₂
  have hwt₂ : w ∈ φ₂.target := (OpenPartialHomeomorph.univBall_target x₂ hr₂).symm ▸ hw₂
  have hright₂ : φ₂ (φ₂.symm w) = w := φ₂.right_inv hwt₂
  have hval : (openBallPlot hr₂ hball₂ (φ₂.symm w)).val = w := hright₂
  have hkey := evalPlot_eq_localOpenForm_pullback α hr₁ hball₁
    (openBallPlot hr₂ hball₂) (isPlot_openBallPlot hr₂ hball₂) (hval.symm ▸ hw₁)
  have hsub : Subtype.val ∘ openBallPlot hr₂ hball₂ = φ₂ := rfl
  rw [hval, hsub] at hkey
  unfold localOpenForm
  rw [hkey, ContinuousAlternatingMap.compContinuousLinearMap_compContinuousLinearMap,
    fderiv_univBall_comp_symm_open x₂ hr₂ hw₂]
  rfl

private def toOpenForm (hU : IsOpen U) (α : DifferentialForm k U V)
    (x : EuclideanSpace ℝ (Fin n)) :
    (EuclideanSpace ℝ (Fin n)) [⋀^Fin k]→L[ℝ] V := by
  classical
  exact if hx : x ∈ U then
    let h := Metric.isOpen_iff.mp hU x hx
    localOpenForm α h.choose_spec.1 h.choose_spec.2 x
  else 0

private lemma toOpenForm_eq_localOpenForm (hU : IsOpen U) (α : DifferentialForm k U V)
    {x₀ : EuclideanSpace ℝ (Fin n)} {r₀ : ℝ} (hr₀ : 0 < r₀) (hball₀ : Metric.ball x₀ r₀ ⊆ U)
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ Metric.ball x₀ r₀) :
    toOpenForm hU α w = localOpenForm α hr₀ hball₀ w := by
  have hwU : w ∈ U := hball₀ hw
  unfold toOpenForm
  simp only [hwU, ↓reduceDIte]
  let h := Metric.isOpen_iff.mp hU w hwU
  exact localOpenForm_eq_on_inter α h.choose_spec.1 hr₀ h.choose_spec.2 hball₀
    (Metric.mem_ball_self h.choose_spec.1) hw

private lemma contDiffOn_toOpenForm (hU : IsOpen U) (α : DifferentialForm k U V) :
    ContDiffOn ℝ ∞ (toOpenForm hU α) U := by
  intro x₀ hx₀
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  let φ₀ := OpenPartialHomeomorph.univBall x₀ r₀
  have hlocal : ContDiffAt ℝ ∞ (localOpenForm α hr₀ hball₀) x₀ := by
    have hsymm : ContDiffAt ℝ ((∞ : WithTop ℕ∞) + 1) φ₀.symm x₀ :=
      ((OpenPartialHomeomorph.contDiffOn_univBall_symm :
        ContDiffOn ℝ ∞ φ₀.symm (Metric.ball x₀ r₀)).contDiffAt
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₀))).of_le
        (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)
    exact hsymm.differentialForm_pullback
      ((α.contDiff_evalPlot (openBallPlot hr₀ hball₀)
        (isPlot_openBallPlot hr₀ hball₀)).contDiffAt (x := φ₀.symm x₀))
  refine (hlocal.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₀)] with w hw
  exact toOpenForm_eq_localOpenForm hU α hr₀ hball₀ hw

private lemma extDeriv_toOpenForm_eq_zero (hU : IsOpen U) {α : DifferentialForm k U V}
    (hclosed : α ∈ closedForms k U V) {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ U) :
    _root_.extDeriv (toOpenForm hU α) x₀ = 0 := by
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  let φ₀ := OpenPartialHomeomorph.univBall x₀ r₀
  have heq : toOpenForm hU α =ᶠ[𝓝 x₀] localOpenForm α hr₀ hball₀ := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₀)] with w hw
    exact toOpenForm_eq_localOpenForm hU α hr₀ hball₀ hw
  have hα_diff : DifferentiableAt ℝ
      (α.evalPlot (openBallPlot hr₀ hball₀) (isPlot_openBallPlot hr₀ hball₀)) (φ₀.symm x₀) :=
    (α.contDiff_evalPlot (openBallPlot hr₀ hball₀)
      (isPlot_openBallPlot hr₀ hball₀)).differentiable (by simp) (φ₀.symm x₀)
  have hsymm_smooth : ContDiffAt ℝ ∞ φ₀.symm x₀ :=
    (OpenPartialHomeomorph.contDiffOn_univBall_symm :
      ContDiffOn ℝ ∞ φ₀.symm (Metric.ball x₀ r₀)).contDiffAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₀))
  rw [heq.extDeriv_eq]
  change _root_.extDeriv (fun w ↦
    (α.evalPlot (openBallPlot hr₀ hball₀) (isPlot_openBallPlot hr₀ hball₀)
      (φ₀.symm w)).compContinuousLinearMap (fderiv ℝ φ₀.symm w)) x₀ = 0
  rw [_root_.extDeriv_pullback hα_diff hsymm_smooth
    (by simp : minSmoothness ℝ 2 ≤ (∞ : WithTop ℕ∞))]
  have hd : _root_.extDeriv
      (α.evalPlot (openBallPlot hr₀ hball₀) (isPlot_openBallPlot hr₀ hball₀)) = 0 := by
    rw [← extDeriv_evalPlot, mem_closedForms_iff.mp hclosed, zero_evalPlot]
  rw [hd, Pi.zero_apply]
  ext v
  simp

private lemma evalPlot_eq_toOpenForm_pullback (hU : IsOpen U) (α : DifferentialForm k U V)
    {m : ℕ} (q : EuclideanSpace ℝ (Fin m) → U) (hq : IsPlot q) (z : EuclideanSpace ℝ (Fin m)) :
    α.evalPlot q hq z =
      (toOpenForm hU α (q z).val).compContinuousLinearMap (fderiv ℝ (Subtype.val ∘ q) z) := by
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.mp hU (q z).val (q z).property
  rw [toOpenForm_eq_localOpenForm hU α hr₀ hball₀ (Metric.mem_ball_self hr₀)]
  exact evalPlot_eq_localOpenForm_pullback α hr₀ hball₀ q hq (Metric.mem_ball_self hr₀)

/-- **Diffeological Poincaré lemma on star-convex open subsets of $\mathbb{R}^n$**: every closed
differential $(k + 1)$-form on a star-convex open subset $U \subseteq \mathbb{R}^n$ (equipped with
the subspace diffeology) with values in a real Banach space `V` is exact. -/
theorem mem_exactForms_of_starConvex [CompleteSpace V] (hU : IsOpen U)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hstar : StarConvex ℝ x₀ U)
    {α : DifferentialForm (k + 1) U V} (hα : α ∈ closedForms (k + 1) U V) :
    α ∈ exactForms (k + 1) U V := by
  have hsmooth : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (toOpenForm hU α) U :=
    contDiffOn_toOpenForm hU α
  have hclosed : ∀ y ∈ U, _root_.extDeriv (toOpenForm hU α) y = 0 := fun _ hy ↦
    extDeriv_toOpenForm_eq_zero hU hα hy
  obtain ⟨β, hβ_smooth, -, hβ_deriv⟩ :=
    hstar.exists_contDiffOn_forall_extDeriv_eq hU (r := (⊤ : ℕ∞)) le_top hsmooth hclosed
  refine (mem_exactForms_succ_iff).mpr ⟨ofOpenContDiffOn hU hβ_smooth, ?_⟩
  ext m p hp z v
  rw [extDeriv_ofOpenContDiffOn_evalPlot hU hβ_smooth p hp z, hβ_deriv (p z).val (p z).property,
    evalPlot_eq_toOpenForm_pullback hU α p hp z]

end OpenForms

end DifferentialForm

namespace DeRhamCohomology

section Poincare

/-- **Poincaré lemma in De Rham cohomology**: for any star-convex open subset
$U \subseteq \mathbb{R}^n$ and any real Banach space `V`, $H^{k+1}_{\mathrm{dR}}(U; V)$ is
trivial (`Subsingleton`). -/
theorem subsingleton_of_starConvex {n k : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hstar : StarConvex ℝ x₀ U) {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] :
    Subsingleton (DeRhamCohomology (k + 1) U V) :=
  ⟨fun a b ↦ by
    obtain ⟨α, rfl⟩ := mk_surjective a
    obtain ⟨β, rfl⟩ := mk_surjective b
    rw [mk_eq_mk_iff]
    exact DifferentialForm.mem_exactForms_of_starConvex hU hstar
      (Submodule.sub_mem _ α.property β.property)⟩

private def univSubtypeDDiffeomorph (n : ℕ) :
    DDiffeomorph (univ : Set (EuclideanSpace ℝ (Fin n))) (EuclideanSpace ℝ (Fin n)) where
  toFun := Subtype.val
  invFun x := ⟨x, mem_univ x⟩
  left_inv _ := rfl
  right_inv _ := rfl
  dSmooth_toFun := TauCeti.Diffeology.dSmooth_subtype_val
  dSmooth_invFun := dSmooth_id.subtype_mk fun _ ↦ mem_univ _

/-- Positive-degree De Rham cohomology of $\mathbb{R}^n$ with coefficients in a real Banach space
`V` is trivial (`Subsingleton`). -/
theorem subsingleton_euclidean (n k : ℕ) (V : Type*)
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] :
    Subsingleton (DeRhamCohomology (k + 1) (EuclideanSpace ℝ (Fin n)) V) := by
  have hsub : Subsingleton (DeRhamCohomology (k + 1) (univ : Set (EuclideanSpace ℝ (Fin n))) V) :=
    subsingleton_of_starConvex isOpen_univ (starConvex_univ (0 : EuclideanSpace ℝ (Fin n)))
  exact (univSubtypeDDiffeomorph n).deRhamCohomologyLinearEquiv.toEquiv.subsingleton

private def realEuclideanOneDDiffeomorph : DDiffeomorph ℝ (EuclideanSpace ℝ (Fin 1)) where
  toFun t := EuclideanSpace.single (0 : Fin 1) t
  invFun x := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) x
  left_inv t := by simp
  right_inv x := by
    ext i
    rw [Fin.fin_one_eq_zero i]
    simp
  dSmooth_toFun := by
    let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
        (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
    have hfun : (fun t : ℝ ↦ EuclideanSpace.single (0 : Fin 1) t) = ⇑L := by
      funext t
      ext i
      rw [Fin.fin_one_eq_zero i]
      simp [L]
    rw [hfun]
    exact L.contDiff.dSmooth
  dSmooth_invFun := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.dSmooth

/-- Positive-degree De Rham cohomology of $\mathbb{R}$ with coefficients in a real Banach space `V`
is trivial (`Subsingleton`). -/
theorem subsingleton_real (k : ℕ) (V : Type*)
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] :
    Subsingleton (DeRhamCohomology (k + 1) ℝ V) := by
  have hsub : Subsingleton (DeRhamCohomology (k + 1) (EuclideanSpace ℝ (Fin 1)) V) :=
    subsingleton_euclidean 1 k V
  exact realEuclideanOneDDiffeomorph.symm.deRhamCohomologyLinearEquiv.toEquiv.subsingleton

end Poincare

end DeRhamCohomology

/-! ### 5. Non-vacuity witnesses -/

section NonVacuity

namespace DifferentialForm

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: the exterior product $dx_0 \wedge dx_1$ of
the two coordinate $1$-forms on $\mathbb{R}^2$ is nonzero. -/
theorem wedge_coord_ne_zero_fin_two :
    wedge
      (pullback (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.dSmooth dx)
      (pullback (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.dSmooth dx) ≠ 0 := by
  intro h
  let proj₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let proj₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hval := DFunLike.congr_fun
    (congr_fun (congr_arg
      (fun α : RealDifferentialForm 2 (EuclideanSpace ℝ (Fin 2)) ↦ α.evalPlot id isPlot_id) h) 0)
    ![e₀, e₁]
  rw [wedge_evalPlot, ContinuousAlternatingMap.wedge_apply_one_one, pullback_evalPlot,
    pullback_evalPlot, dx_evalPlot_apply, dx_evalPlot_apply, dx_evalPlot_apply, dx_evalPlot_apply,
    zero_evalPlot] at hval
  change fderiv ℝ (⇑proj₀) 0 e₀ * fderiv ℝ (⇑proj₁) 0 e₁ -
      fderiv ℝ (⇑proj₀) 0 e₁ * fderiv ℝ (⇑proj₁) 0 e₀ = 0 at hval
  rw [proj₀.fderiv, proj₁.fderiv] at hval
  simp [proj₀, proj₁, e₀, e₁] at hval

end DifferentialForm

namespace DeRhamCohomology

/-- Non-vacuity witness on `ℝ`: the cup product $1_{\mathbb{R}} \smile 1_{\mathbb{R}}$ in
$H^0_{\mathrm{dR}}(\mathbb{R})$ is nonzero. -/
theorem cup_one_one_ne_zero_real :
    cup (one ℝ) (one ℝ) ≠ 0 := by
  rw [cup_one_right, one_def, ne_eq, mk_eq_zero_iff]
  exact DifferentialForm.zeroFormLinearEquiv_symm_const_one_not_mem_exactForms

end DeRhamCohomology

end NonVacuity

end Diffeology
