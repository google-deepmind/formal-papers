module

public import PaperLib.AlgebraicGeometry.Birational.Morphism
public import PaperLib.AlgebraicGeometry.Morphisms.ProjectiveBundle
public import TauCeti.AlgebraicGeometry.Blowup.ExceptionalDivisor

import PaperLib.AlgebraicGeometry.EffectiveCartierDivisor.Divisibility
import PaperLib.AlgebraicGeometry.Morphisms.Projective
import TauCeti.Algebra.Regular.SMul
import TauCeti.AlgebraicGeometry.Blowup.BaseChange
import TauCeti.AlgebraicGeometry.Blowup.Pullback

/-!
# The Universal Property of Blowups Along Quasi-Coherent Ideal Sheaves

Given a scheme $X$ and a quasi-coherent ideal sheaf $\mathcal{I} \subseteq \mathcal{O}_X$
(represented by `I : X.IdealSheafData`), a morphism $\pi : B \to X$ satisfies the universal
property of the blowup of $X$ along $\mathcal{I}$ (`AlgebraicGeometry.IsBlowupAlong I π`) if
the inverse image ideal sheaf `I.comap π` cuts out an effective Cartier divisor on $B$ and every
morphism $f : T \to X$ for which `I.comap f` is effective Cartier on $T$ factors uniquely through
$\pi$. No Noetherianity, finite-type, properness, or affine hypothesis is baked into
`IsBlowupAlong`.

This module develops the universal-property interface, canonical realizations (`I.blowupToBase`
and the affine Rees `Proj` projections), canonical uniqueness up to a unique $X$-isomorphism,
boundary regimes (effective Cartier centers, the unit ideal sheaf $\top$, and the zero ideal sheaf
$\bot$), unconditional separatedness, finite-type projectivity and properness, isomorphism away
from the center and birationality, stability under flat base change and Zariski open restriction,
permanence of reducedness and integrality (Stacks Project Tag `085S`), and concrete arithmetic and
degenerate witnesses over $\mathrm{Spec}\,\mathbb{Z}$.

## Main declarations

* `AlgebraicGeometry.IsBlowupAlong`: proposition-valued universal-property mixin class for a
  blowup $\pi : B \to X$ along `I : X.IdealSheafData`, with universal lift
  `AlgebraicGeometry.IsBlowupAlong.lift` and uniqueness theorem
  `AlgebraicGeometry.IsBlowupAlong.hom_ext`.
* `AlgebraicGeometry.Scheme.IdealSheafData.instIsBlowupAlongBlowupToBase`,
  `AlgebraicGeometry.instIsBlowupAlongToSpecCoeffReesAlgebra`,
  `AlgebraicGeometry.instIsBlowupAlongToSpecZeroReesAlgebra`: canonical unconditional instances
  for global relative-`Proj` blowups and affine Rees `Proj` blowups.
* `AlgebraicGeometry.IsBlowupAlong.isoOfIsBlowupAlong`,
  `AlgebraicGeometry.IsBlowupAlong.isoBlowup`,
  `AlgebraicGeometry.isBlowupAlong_iff_exists_iso_blowup`: canonical uniqueness up to a unique
  $X$-isomorphism and full characterization via `I.blowupToBase`.
* `AlgebraicGeometry.isBlowupAlong_id_iff`, `AlgebraicGeometry.IsBlowupAlong.isIso_iff`,
  `AlgebraicGeometry.isBlowupAlong_bot_iff_isEmpty`: boundary characterizations for effective
  Cartier centers and the zero ideal sheaf.
* `AlgebraicGeometry.IsBlowupAlong.isSeparated`, `AlgebraicGeometry.IsBlowupAlong.isProjective`,
  `AlgebraicGeometry.IsBlowupAlong.isProper`, `AlgebraicGeometry.IsBlowupAlong.isBirational`,
  `AlgebraicGeometry.IsBlowupAlong.pullback_fst_of_flat`,
  `AlgebraicGeometry.IsBlowupAlong.morphismRestrict`: separatedness, finite-type projectivity and
  properness, birationality, flat base change, and open restriction.
* `AlgebraicGeometry.Scheme.IdealSheafData.isReduced_blowup`,
  `AlgebraicGeometry.IsBlowupAlong.isReduced`,
  `AlgebraicGeometry.Scheme.IdealSheafData.nonempty_blowup_iff_ne_bot`,
  `AlgebraicGeometry.Scheme.IdealSheafData.isIntegral_blowup`,
  `AlgebraicGeometry.IsBlowupAlong.isIntegral`: reduced and integral permanence (Stacks Lemma
  `085S`).
* `AlgebraicGeometry.specIntSpanTwoIdeal`,
  `AlgebraicGeometry.isBlowupAlong_specIntSpanTwoIdeal_id`,
  `AlgebraicGeometry.nontrivial_blowup_specIntSpanTwoIdeal`,
  `AlgebraicGeometry.isEmpty_blowup_bot_specInt`,
  `AlgebraicGeometry.not_isBlowupAlong_bot_id_specInt`: arithmetic and degenerate witnesses on
  $\mathrm{Spec}\,\mathbb{Z}$.

## References

* A. Mayeux, *Projective blowups: a formal and multicentered proof*, arXiv:2609.28489 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open CategoryTheory Limits TopologicalSpace
open TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry

/-! ### 1. Universal-property mixin class and universal lift API -/

/-- Universal-property predicate for a blowup along a quasi-coherent ideal sheaf: a scheme
morphism `π : B ⟶ X` satisfies `IsBlowupAlong I π` if the inverse image ideal sheaf `I.comap π`
defines an effective Cartier divisor on `B` and every morphism `f : T ⟶ X` along which `I.comap f`
is effective Cartier factors uniquely through `π`. -/
@[mk_iff]
class IsBlowupAlong {X B : Scheme.{u}} (I : X.IdealSheafData) (π : B ⟶ X) : Prop where
  /-- The inverse image ideal sheaf `I.comap π` cuts out an effective Cartier divisor on `B`. -/
  isEffectiveCartier_comap : (I.comap π).IsEffectiveCartier
  /-- Every morphism `f : T ⟶ X` pulling `I` back to an effective Cartier divisor on `T` factors
  uniquely through `π`. -/
  existsUnique_lift :
    ∀ ⦃T : Scheme.{u}⦄ (f : T ⟶ X), (I.comap f).IsEffectiveCartier → ∃! g : T ⟶ B, g ≫ π = f

namespace IsBlowupAlong

section Lift

variable {X B T : Scheme.{u}} {I : X.IdealSheafData}

/-- Universal lift `T ⟶ B` of a morphism `f : T ⟶ X` along a blowup `π : B ⟶ X` when `I.comap f`
is an effective Cartier divisor on `T`. -/
noncomputable def lift (I : X.IdealSheafData) (π : B ⟶ X) [IsBlowupAlong I π]
    (f : T ⟶ X) (hf : (I.comap f).IsEffectiveCartier) : T ⟶ B :=
  (IsBlowupAlong.existsUnique_lift (I := I) (π := π) f hf).choose

/-- Composing the universal lift `IsBlowupAlong.lift I π f hf` with `π` recovers `f`. -/
@[reassoc (attr := simp), grind =]
theorem lift_comp (I : X.IdealSheafData) (π : B ⟶ X) [IsBlowupAlong I π]
    (f : T ⟶ X) (hf : (I.comap f).IsEffectiveCartier) :
    lift I π f hf ≫ π = f :=
  (IsBlowupAlong.existsUnique_lift (I := I) (π := π) f hf).choose_spec.1

/-- Any morphism `g : T ⟶ B` satisfying `g ≫ π = f` when `I.comap f` is effective Cartier equals
`IsBlowupAlong.lift I π f hf`. -/
theorem eq_lift {π : B ⟶ X} [IsBlowupAlong I π] {f : T ⟶ X}
    (hf : (I.comap f).IsEffectiveCartier) {g : T ⟶ B} (hg : g ≫ π = f) :
    g = lift I π f hf :=
  (IsBlowupAlong.existsUnique_lift (I := I) (π := π) f hf).choose_spec.2 g hg

/-- Uniqueness of morphisms into a blowup `π : B ⟶ X`: two morphisms `g₁ g₂ : T ⟶ B` with
`g₁ ≫ π = g₂ ≫ π` agree whenever `I.comap (g₁ ≫ π)` is effective Cartier on `T`. -/
theorem hom_ext (I : X.IdealSheafData) (π : B ⟶ X) [IsBlowupAlong I π] {g₁ g₂ : T ⟶ B}
    (h : g₁ ≫ π = g₂ ≫ π) (hf : (I.comap (g₁ ≫ π)).IsEffectiveCartier) :
    g₁ = g₂ :=
  (eq_lift hf rfl).trans (eq_lift hf h.symm).symm

/-- Two morphisms `g₁ g₂ : T ⟶ B` with `g₁ ≫ π = g₂ ≫ π` agree whenever `g₁` is flat, since the
effective Cartier divisor `I.comap π` pulls back along flat morphisms. -/
theorem hom_ext_of_flat (I : X.IdealSheafData) (π : B ⟶ X) [IsBlowupAlong I π] {g₁ g₂ : T ⟶ B}
    [Flat g₁] (h : g₁ ≫ π = g₂ ≫ π) :
    g₁ = g₂ :=
  hom_ext I π h (by
    rw [Scheme.IdealSheafData.comap_comp]
    exact (isEffectiveCartier_comap (I := I) (π := π)).comap g₁)

/-- Lifting the blowup projection `π : B ⟶ X` along itself yields the identity `𝟙 B`. -/
@[simp, grind =]
theorem lift_self (I : X.IdealSheafData) (π : B ⟶ X) [IsBlowupAlong I π]
    (h : (I.comap π).IsEffectiveCartier) :
    lift I π π h = 𝟙 B :=
  (eq_lift h (Category.id_comp π)).symm

/-- Naturality of the universal blowup lift in the source scheme `T`. -/
theorem comp_lift {T' : Scheme.{u}} (I : X.IdealSheafData) (π : B ⟶ X) [IsBlowupAlong I π]
    (h : T' ⟶ T) (f : T ⟶ X) (hf : (I.comap f).IsEffectiveCartier)
    (hhf : (I.comap (h ≫ f)).IsEffectiveCartier) :
    h ≫ lift I π f hf = lift I π (h ≫ f) hhf :=
  eq_lift hhf (by rw [Category.assoc, lift_comp])

/-- Naturality of the universal blowup lift along a flat source morphism `h : T' ⟶ T`. -/
theorem comp_lift_of_flat {T' : Scheme.{u}} (I : X.IdealSheafData) (π : B ⟶ X) [IsBlowupAlong I π]
    (h : T' ⟶ T) [Flat h] (f : T ⟶ X) (hf : (I.comap f).IsEffectiveCartier) :
    h ≫ lift I π f hf =
      lift I π (h ≫ f) (by rw [Scheme.IdealSheafData.comap_comp]; exact hf.comap h) :=
  comp_lift I π h f hf _

end Lift

end IsBlowupAlong

/-! ### 2. Canonical realizations, uniqueness up to unique isomorphism, and boundary regimes -/

namespace Scheme.IdealSheafData

/-- For every scheme `X` and every quasi-coherent ideal sheaf `I : X.IdealSheafData`, the relative
`Proj` blowup projection `I.blowupToBase : I.blowup ⟶ X` unconditionally satisfies
`IsBlowupAlong I I.blowupToBase`. -/
instance instIsBlowupAlongBlowupToBase {X : Scheme.{u}} (I : X.IdealSheafData) :
    IsBlowupAlong I I.blowupToBase where
  isEffectiveCartier_comap := I.isEffectiveCartier_comap_blowupToBase
  existsUnique_lift _ _ hf := I.existsUnique_comp_blowupToBase_eq_of_isEffectiveCartier hf

end Scheme.IdealSheafData

/-- For every commutative ring `R` and ideal `J : Ideal R`, the affine Rees `Proj` degree-zero
projection `Proj (reesAlgebra.grade J) ⟶ Spec (.of R)` satisfies `IsBlowupAlong` for the global
ideal sheaf generated by `J`. -/
instance instIsBlowupAlongToSpecZeroReesAlgebra {R : Type u} [CommRing R] (J : Ideal R) :
    IsBlowupAlong
      (Scheme.IdealSheafData.ofIdealTop (J.map (Scheme.ΓSpecIso (.of R)).inv.hom))
      (Proj.toSpecZero (reesAlgebra.grade J) ≫
        Spec.map (reesAlgebra.gradeZeroEquiv J).toCommRingCatIso.hom) where
  isEffectiveCartier_comap := by
    rw [← affineBlowupExceptionalIdeal_eq_comap_toSpecZero]
    exact isEffectiveCartier_affineBlowupExceptionalIdeal J
  existsUnique_lift _ _ hf := existsUnique_comp_toSpecZero_reesAlgebra_eq_of_isEffectiveCartier hf

/-- For every commutative ring `R` and ideal `J : Ideal R`, the affine Rees `Proj` coefficient
projection `Proj.toSpecCoeff (reesAlgebra.grade J) : Proj (reesAlgebra.grade J) ⟶ Spec (.of R)`
satisfies `IsBlowupAlong` for the global ideal sheaf generated by `J`. -/
instance instIsBlowupAlongToSpecCoeffReesAlgebra {R : Type u} [CommRing R] (J : Ideal R) :
    IsBlowupAlong
      (Scheme.IdealSheafData.ofIdealTop (J.map (Scheme.ΓSpecIso (.of R)).inv.hom))
      (Proj.toSpecCoeff (reesAlgebra.grade J)) := by
  rw [toSpecCoeff_reesAlgebra]
  infer_instance

namespace IsBlowupAlong

section Uniqueness

variable {X B B₁ B₂ : Scheme.{u}} (I : X.IdealSheafData)

/-- Canonical `X`-isomorphism `B₁ ≅ B₂` between any two blowups `π₁ : B₁ ⟶ X` and `π₂ : B₂ ⟶ X`
of `X` along the same ideal sheaf `I`. -/
noncomputable def isoOfIsBlowupAlong (π₁ : B₁ ⟶ X) (π₂ : B₂ ⟶ X)
    [IsBlowupAlong I π₁] [IsBlowupAlong I π₂] : B₁ ≅ B₂ where
  hom := lift I π₂ π₁ (isEffectiveCartier_comap (I := I) (π := π₁))
  inv := lift I π₁ π₂ (isEffectiveCartier_comap (I := I) (π := π₂))
  hom_inv_id := (hom_ext_of_flat I π₁ (by simp)).symm
  inv_hom_id := (hom_ext_of_flat I π₂ (by simp)).symm

/-- Forward morphism of `isoOfIsBlowupAlong` as a universal lift. -/
theorem isoOfIsBlowupAlong_hom_def (π₁ : B₁ ⟶ X) (π₂ : B₂ ⟶ X)
    [IsBlowupAlong I π₁] [IsBlowupAlong I π₂] :
    (isoOfIsBlowupAlong I π₁ π₂).hom =
      lift I π₂ π₁ (isEffectiveCartier_comap (I := I) (π := π₁)) :=
  rfl

/-- Inverse morphism of `isoOfIsBlowupAlong` as a universal lift. -/
theorem isoOfIsBlowupAlong_inv_def (π₁ : B₁ ⟶ X) (π₂ : B₂ ⟶ X)
    [IsBlowupAlong I π₁] [IsBlowupAlong I π₂] :
    (isoOfIsBlowupAlong I π₁ π₂).inv =
      lift I π₁ π₂ (isEffectiveCartier_comap (I := I) (π := π₂)) :=
  rfl

/-- The forward morphism of `isoOfIsBlowupAlong` commutes with the projections to `X`. -/
@[reassoc (attr := simp), grind =]
theorem isoOfIsBlowupAlong_hom_comp (π₁ : B₁ ⟶ X) (π₂ : B₂ ⟶ X)
    [IsBlowupAlong I π₁] [IsBlowupAlong I π₂] :
    (isoOfIsBlowupAlong I π₁ π₂).hom ≫ π₂ = π₁ :=
  lift_comp I π₂ π₁ (isEffectiveCartier_comap (I := I) (π := π₁))

/-- The inverse morphism of `isoOfIsBlowupAlong` commutes with the projections to `X`. -/
@[reassoc (attr := simp), grind =]
theorem isoOfIsBlowupAlong_inv_comp (π₁ : B₁ ⟶ X) (π₂ : B₂ ⟶ X)
    [IsBlowupAlong I π₁] [IsBlowupAlong I π₂] :
    (isoOfIsBlowupAlong I π₁ π₂).inv ≫ π₁ = π₂ :=
  lift_comp I π₁ π₂ (isEffectiveCartier_comap (I := I) (π := π₂))

/-- The canonical comparison isomorphism `isoOfIsBlowupAlong` from a blowup to itself is
`Iso.refl`. -/
@[simp, grind =]
theorem isoOfIsBlowupAlong_refl (π : B ⟶ X) [IsBlowupAlong I π] :
    isoOfIsBlowupAlong I π π = Iso.refl B := by
  ext
  exact lift_self I π (isEffectiveCartier_comap (I := I) (π := π))

/-- Uniqueness of the comparison isomorphism: any `X`-morphism `e : B₁ ⟶ B₂` between two blowups
along `I` equals `(isoOfIsBlowupAlong I π₁ π₂).hom`. -/
theorem eq_isoOfIsBlowupAlong_hom {π₁ : B₁ ⟶ X} {π₂ : B₂ ⟶ X}
    [IsBlowupAlong I π₁] [IsBlowupAlong I π₂] {e : B₁ ⟶ B₂} (he : e ≫ π₂ = π₁) :
    e = (isoOfIsBlowupAlong I π₁ π₂).hom :=
  eq_lift (isEffectiveCartier_comap (I := I) (π := π₁)) he

/-- Any `X`-morphism `e : B₁ ⟶ B₂` between two blowups along `I` is automatically an
isomorphism. -/
theorem isIso_of_comp_eq {π₁ : B₁ ⟶ X} {π₂ : B₂ ⟶ X}
    [IsBlowupAlong I π₁] [IsBlowupAlong I π₂] {e : B₁ ⟶ B₂} (he : e ≫ π₂ = π₁) :
    IsIso e := by
  rw [eq_isoOfIsBlowupAlong_hom I he]
  infer_instance

/-- Canonical `X`-isomorphism `B ≅ I.blowup` between a scheme `B` satisfying `IsBlowupAlong I π`
and the relative-`Proj` blowup `I.blowup`. -/
noncomputable def isoBlowup (π : B ⟶ X) [IsBlowupAlong I π] : B ≅ I.blowup :=
  isoOfIsBlowupAlong I π I.blowupToBase

/-- Definitional expansion of `IsBlowupAlong.isoBlowup`. -/
theorem isoBlowup_def (π : B ⟶ X) [IsBlowupAlong I π] :
    isoBlowup I π = isoOfIsBlowupAlong I π I.blowupToBase :=
  rfl

/-- The forward morphism of `isoBlowup` commutes with the projections to `X`. -/
@[reassoc (attr := simp), grind =]
theorem isoBlowup_hom_blowupToBase (π : B ⟶ X) [IsBlowupAlong I π] :
    (isoBlowup I π).hom ≫ I.blowupToBase = π :=
  isoOfIsBlowupAlong_hom_comp I π I.blowupToBase

/-- The inverse morphism of `isoBlowup` commutes with the projections to `X`. -/
@[reassoc (attr := simp), grind =]
theorem isoBlowup_inv_comp (π : B ⟶ X) [IsBlowupAlong I π] :
    (isoBlowup I π).inv ≫ π = I.blowupToBase :=
  isoOfIsBlowupAlong_inv_comp I π I.blowupToBase

/-- Any `X`-morphism `e : B ⟶ I.blowup` from a blowup `(B, π)` along `I` equals
`(isoBlowup I π).hom`. -/
theorem eq_isoBlowup_hom {π : B ⟶ X} [IsBlowupAlong I π] {e : B ⟶ I.blowup}
    (he : e ≫ I.blowupToBase = π) :
    e = (isoBlowup I π).hom :=
  eq_isoOfIsBlowupAlong_hom I he

/-- Invariance of `IsBlowupAlong` under source isomorphism over `X`. -/
theorem of_iso_source {π₁ : B₁ ⟶ X} {π₂ : B₂ ⟶ X} (e : B₁ ≅ B₂)
    (he : e.hom ≫ π₂ = π₁) [IsBlowupAlong I π₂] : IsBlowupAlong I π₁ where
  isEffectiveCartier_comap := by
    rw [← he, Scheme.IdealSheafData.comap_comp]
    exact (isEffectiveCartier_comap (I := I) (π := π₂)).comap e.hom
  existsUnique_lift T f hf := by
    refine ⟨lift I π₂ f hf ≫ e.inv, ?_, fun g hg ↦ ?_⟩
    · dsimp only
      rw [Category.assoc, e.inv_comp_eq.mpr he.symm, lift_comp]
    · rw [Iso.eq_comp_inv]
      exact eq_lift hf (by rw [Category.assoc, he, hg])

/-- Invariance of `IsBlowupAlong` under target isomorphism carrying one ideal sheaf to another via
inverse image. -/
theorem of_iso_target {X₁ X₂ : Scheme.{u}} {I₁ : X₁.IdealSheafData} {I₂ : X₂.IdealSheafData}
    {π₁ : B ⟶ X₁} {π₂ : B ⟶ X₂} (e : X₁ ≅ X₂) (he : π₁ ≫ e.hom = π₂)
    (hI : I₂.comap e.hom = I₁) [IsBlowupAlong I₂ π₂] : IsBlowupAlong I₁ π₁ where
  isEffectiveCartier_comap := by
    rw [← hI, ← Scheme.IdealSheafData.comap_comp, he]
    exact isEffectiveCartier_comap (I := I₂) (π := π₂)
  existsUnique_lift T f hf := by
    have hf₂ : (I₂.comap (f ≫ e.hom)).IsEffectiveCartier := by
      rwa [Scheme.IdealSheafData.comap_comp, hI]
    refine ⟨lift I₂ π₂ (f ≫ e.hom) hf₂, ?_, fun g hg ↦ ?_⟩
    · dsimp only
      rw [← cancel_mono e.hom, Category.assoc, he, lift_comp]
    · exact eq_lift hf₂ (by rw [← he, ← Category.assoc, hg])

/-- Invariance of `IsBlowupAlong` under equality of ideal sheaves and morphisms. -/
theorem of_eq {I₁ I₂ : X.IdealSheafData} {π₁ π₂ : B ⟶ X} (hI : I₁ = I₂) (hπ : π₁ = π₂)
    [IsBlowupAlong I₁ π₁] : IsBlowupAlong I₂ π₂ := by
  subst hI hπ
  infer_instance

end Uniqueness

end IsBlowupAlong

/-- Congruence equivalence for `IsBlowupAlong` under equality of ideal sheaves and morphisms. -/
theorem isBlowupAlong_congr {X B : Scheme.{u}} {I₁ I₂ : X.IdealSheafData} {π₁ π₂ : B ⟶ X}
    (hI : I₁ = I₂) (hπ : π₁ = π₂) :
    IsBlowupAlong I₁ π₁ ↔ IsBlowupAlong I₂ π₂ := by
  subst hI hπ
  exact Iff.rfl

/-- Full characterization of `IsBlowupAlong` via the canonical relative-`Proj` blowup `I.blowup`:
`π : B ⟶ X` is a blowup along `I` if and only if there exists an isomorphism `e : B ≅ I.blowup`
satisfying `e.hom ≫ I.blowupToBase = π`. -/
theorem isBlowupAlong_iff_exists_iso_blowup {X B : Scheme.{u}} (I : X.IdealSheafData)
    (π : B ⟶ X) :
    IsBlowupAlong I π ↔ ∃ e : B ≅ I.blowup, e.hom ≫ I.blowupToBase = π :=
  ⟨fun _ ↦ ⟨IsBlowupAlong.isoBlowup I π, IsBlowupAlong.isoBlowup_hom_blowupToBase I π⟩,
    fun ⟨e, he⟩ ↦ IsBlowupAlong.of_iso_source I e he⟩

section BoundaryRegimes

variable {X B : Scheme.{u}}

/-- The identity morphism `𝟙 X` satisfies `IsBlowupAlong I (𝟙 X)` if and only if `I` already
defines an effective Cartier divisor on `X`. -/
@[simp, grind =]
theorem isBlowupAlong_id_iff (I : X.IdealSheafData) :
    IsBlowupAlong I (𝟙 X) ↔ I.IsEffectiveCartier := by
  constructor
  · intro h
    have hc := h.isEffectiveCartier_comap
    rwa [Scheme.IdealSheafData.comap_id] at hc
  · intro hI
    refine ⟨by rwa [Scheme.IdealSheafData.comap_id], fun T f _ ↦ ⟨f, Category.comp_id f, ?_⟩⟩
    intro g hg
    rwa [Category.comp_id] at hg

/-- The identity morphism `𝟙 X` is always a blowup of `X` along the unit ideal sheaf `⊤`. -/
instance isBlowupAlong_top_id (X : Scheme.{u}) : IsBlowupAlong (⊤ : X.IdealSheafData) (𝟙 X) :=
  (isBlowupAlong_id_iff (⊤ : X.IdealSheafData)).mpr (Scheme.IdealSheafData.isEffectiveCartier_top X)

/-- A blowup morphism `π : B ⟶ X` along `I` is an isomorphism if and only if `I` already defines
an effective Cartier divisor on `X`. -/
theorem IsBlowupAlong.isIso_iff (I : X.IdealSheafData) (π : B ⟶ X) [IsBlowupAlong I π] :
    IsIso π ↔ I.IsEffectiveCartier := by
  rw [← I.isIso_blowupToBase_iff]
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
  · have heq : I.blowupToBase = (IsBlowupAlong.isoBlowup I π).inv ≫ π :=
      (IsBlowupAlong.isoBlowup_inv_comp I π).symm
    rw [heq]
    infer_instance
  · rw [← IsBlowupAlong.isoBlowup_hom_blowupToBase I π]
    infer_instance

namespace Scheme.IdealSheafData

/-- The relative-`Proj` blowup `(⊥ : X.IdealSheafData).blowup` of any scheme `X` along the zero
ideal sheaf `⊥` is empty. -/
instance instIsEmptyBlowupBot (X : Scheme.{u}) :
    IsEmpty (⊥ : X.IdealSheafData).blowup := by
  have hc := (⊥ : X.IdealSheafData).isEffectiveCartier_comap_blowupToBase
  rw [Scheme.IdealSheafData.comap_bot,
    Scheme.IdealSheafData.isEffectiveCartier_bot_iff] at hc
  exact hc

end Scheme.IdealSheafData

/-- A morphism `π : B ⟶ X` is a blowup along the zero ideal sheaf `⊥ : X.IdealSheafData` if and
only if the source scheme `B` is empty. -/
@[simp, grind =]
theorem isBlowupAlong_bot_iff_isEmpty {π : B ⟶ X} :
    IsBlowupAlong (⊥ : X.IdealSheafData) π ↔ IsEmpty B := by
  constructor
  · intro h
    have hc := h.isEffectiveCartier_comap
    rwa [Scheme.IdealSheafData.comap_bot,
      Scheme.IdealSheafData.isEffectiveCartier_bot_iff] at hc
  · intro hB
    refine ⟨?_, fun T f hf ↦ ?_⟩
    · rw [Scheme.IdealSheafData.comap_bot,
        Scheme.IdealSheafData.isEffectiveCartier_bot_iff]
      exact hB
    · rw [Scheme.IdealSheafData.comap_bot,
        Scheme.IdealSheafData.isEffectiveCartier_bot_iff] at hf
      have : IsEmpty T := hf
      exact ⟨isInitialOfIsEmpty.to B, isInitialOfIsEmpty.hom_ext _ _, fun g _ ↦
        isInitialOfIsEmpty.hom_ext _ _⟩

/-- Every morphism from an empty scheme `B` to `X` is a blowup of `X` along `⊥`. -/
instance instIsBlowupAlongBotOfIsEmpty [IsEmpty B] (π : B ⟶ X) :
    IsBlowupAlong (⊥ : X.IdealSheafData) π :=
  isBlowupAlong_bot_iff_isEmpty.mpr ‹_›

/-- On a nonempty scheme `X`, the identity morphism `𝟙 X` is not a blowup along `⊥`. -/
theorem not_isBlowupAlong_bot_id [Nonempty X] :
    ¬ IsBlowupAlong (⊥ : X.IdealSheafData) (𝟙 X) := by
  rw [isBlowupAlong_bot_iff_isEmpty]
  exact not_isEmpty_of_nonempty X

end BoundaryRegimes

/-! ### 3. Separatedness, projectivity, flat base change, and reduced/integral permanence -/

namespace Scheme.IdealSheafData

/-- For every quasi-coherent ideal sheaf `I : X.IdealSheafData`, the canonical blowup projection
`I.blowupToBase : I.blowup ⟶ X` is separated. -/
instance instIsSeparatedBlowupToBase {X : Scheme.{u}} (I : X.IdealSheafData) :
    IsSeparated I.blowupToBase :=
  CommMon.isSeparated_relativeProjToBase _

/-- For every quasi-coherent ideal sheaf `I : X.IdealSheafData` of finite type
(`[I.sheaf.IsFiniteType]`), the canonical blowup projection `I.blowupToBase : I.blowup ⟶ X` is
proper. -/
instance instIsProperBlowupToBase {X : Scheme.{u}} (I : X.IdealSheafData)
    [I.sheaf.IsFiniteType] : IsProper I.blowupToBase :=
  inferInstance

end Scheme.IdealSheafData

namespace IsBlowupAlong

section MorphismProperties

variable {X B : Scheme.{u}} (I : X.IdealSheafData) (π : B ⟶ X)

/-- Every blowup morphism `π : B ⟶ X` along a quasi-coherent ideal sheaf `I` is unconditionally
separated, with no finiteness assumption on `I` or `X`. -/
theorem isSeparated [IsBlowupAlong I π] : IsSeparated π := by
  rw [← isoBlowup_hom_blowupToBase I π]
  infer_instance

/-- When the quasi-coherent ideal sheaf `I` is of finite type (`[I.sheaf.IsFiniteType]`), every
blowup morphism `π : B ⟶ X` along `I` is projective. -/
theorem isProjective [IsBlowupAlong I π] [I.sheaf.IsFiniteType] : IsProjective π := by
  obtain ⟨E, hE, i, _, hfac⟩ :=
    (inferInstance : IsProjective I.blowupToBase).exists_isClosedImmersion
  exact ⟨⟨E, hE, (isoBlowup I π).hom ≫ i, inferInstance,
    by rw [Category.assoc, hfac, isoBlowup_hom_blowupToBase]⟩⟩

/-- When the quasi-coherent ideal sheaf `I` is of finite type (`[I.sheaf.IsFiniteType]`), every
blowup morphism `π : B ⟶ X` along `I` is proper. -/
theorem isProper [IsBlowupAlong I π] [I.sheaf.IsFiniteType] : IsProper π := by
  have := isProjective I π
  infer_instance

/-- Every blowup morphism `π : B ⟶ X` along `I` restricts to an isomorphism over any open
subscheme `U ⊆ X` disjoint from `I.support`, with no finiteness assumption on `I`. -/
theorem isIso_morphismRestrict_of_disjoint_support [IsBlowupAlong I π] {U : X.Opens}
    (hU : Disjoint (U : Set X) (I.support : Set X)) :
    IsIso (π ∣_ U) := by
  have := I.isIso_blowupToBase_restrict_of_disjoint_support hU
  refine π.isIso_morphismRestrict_of_isIso_comp (isoBlowup I π).inv ?_ ?_
  · rw [Scheme.Hom.opensRange_of_isIso]
    exact le_top
  · rw [isoBlowup_inv_comp]
    infer_instance

/-- Every blowup morphism `π : B ⟶ X` along `I` restricts to an isomorphism over the open
complement `I.support.compl` of the center. -/
instance isIso_morphismRestrict_compl_support [IsBlowupAlong I π] :
    IsIso (π ∣_ I.support.compl) :=
  isIso_morphismRestrict_of_disjoint_support I π disjoint_compl_left

/-- If the complement `I.support.compl` of the center is topologically dense in `X`, then any
blowup `π : B ⟶ X` along `I` is a birational morphism. -/
theorem isBirational [IsBlowupAlong I π] (hd : Dense (I.support.compl : Set X)) :
    IsBirational π := by
  rw [← isoBlowup_hom_blowupToBase I π]
  have := I.isBirational_blowupToBase hd
  infer_instance

/-- Set-complement spelling of `IsBlowupAlong.isBirational` taking `Dense (I.support : Set X)ᶜ`. -/
theorem isBirational' [IsBlowupAlong I π] (hd : Dense (I.support : Set X)ᶜ) : IsBirational π :=
  isBirational I π hd

/-- If `I.support.compl` is topologically dense in `X` and `π : B ⟶ X` is proper, then `π` is a
modification. -/
theorem isModification_of_isProper [IsBlowupAlong I π] [IsProper π]
    (hd : Dense (I.support.compl : Set X)) :
    IsModification π := by
  have := isBirational I π hd
  exact IsBirational.isModification π

/-- If `I` is of finite type (`[I.sheaf.IsFiniteType]`) and `I.support.compl` is topologically
dense in `X`, then any blowup `π : B ⟶ X` along `I` is a modification. -/
theorem isModification [IsBlowupAlong I π] [I.sheaf.IsFiniteType]
    (hd : Dense (I.support.compl : Set X)) :
    IsModification π := by
  have := isProper I π
  exact isModification_of_isProper I π hd

/-- Stability of `IsBlowupAlong` under flat base change (`pullback.fst`): if `g : X' ⟶ X` is flat
and `IsBlowupAlong I π`, then `pullback.fst g π : pullback g π ⟶ X'` is a blowup of `X'` along
`I.comap g`. -/
theorem pullback_fst_of_flat [IsBlowupAlong I π] {X' : Scheme.{u}} (g : X' ⟶ X) [Flat g] :
    IsBlowupAlong (I.comap g) (pullback.fst g π) := by
  have hpb₁ : IsPullback (pullback.fst g π)
      (pullback.snd g π ≫ (isoBlowup I π).hom) g I.blowupToBase :=
    (IsPullback.of_hasPullback g π).of_iso (Iso.refl _) (Iso.refl _) (isoBlowup I π) (Iso.refl _)
      (by simp) (by simp) (by simp) (by simp)
  have hpb₂ := I.isPullback_blowupMap_of_flat g
  let e : pullback g π ≅ (I.comap g).blowup := hpb₁.isoIsPullback _ _ hpb₂
  exact of_iso_source (I.comap g) e (hpb₁.isoIsPullback_hom_fst _ _ hpb₂)

/-- Symmetric flat base change (`pullback.snd`): if `g : X' ⟶ X` is flat and `IsBlowupAlong I π`,
then `pullback.snd π g : pullback π g ⟶ X'` is a blowup of `X'` along `I.comap g`. -/
theorem pullback_snd_of_flat [IsBlowupAlong I π] {X' : Scheme.{u}} (g : X' ⟶ X) [Flat g] :
    IsBlowupAlong (I.comap g) (pullback.snd π g) := by
  have := pullback_fst_of_flat I π g
  exact of_iso_source (I.comap g) (pullbackSymmetry π g) (pullbackSymmetry_hom_comp_fst π g)

/-- Stability of `IsBlowupAlong` under restriction to any Zariski open subscheme `U : X.Opens`. -/
theorem morphismRestrict [IsBlowupAlong I π] (U : X.Opens) :
    IsBlowupAlong (I.comap U.ι) (π ∣_ U) := by
  have hpb₁ := (isPullback_morphismRestrict π U).flip
  have hpb₂ := (IsPullback.of_hasPullback U.ι π).flip
  have := pullback_fst_of_flat I π U.ι
  exact of_iso_source (I.comap U.ι) (hpb₁.isoIsPullback _ _ hpb₂)
    (hpb₁.isoIsPullback_hom_snd _ _ hpb₂)

end MorphismProperties

end IsBlowupAlong

section Permanence

namespace Scheme.IdealSheafData

/-- **Reduced permanence of blowups (Stacks Lemma `085S(1)`)**: if `X` is a reduced scheme, then
the blowup `I.blowup` along any quasi-coherent ideal sheaf `I : X.IdealSheafData` is reduced. -/
instance isReduced_blowup {X : Scheme.{u}} (I : X.IdealSheafData) [IsReduced X] :
    IsReduced I.blowup := by
  have (y : I.blowup) : _root_.IsReduced (I.blowup.presheaf.stalk y) := by
    obtain ⟨U, hU, hyU, -⟩ := exists_isAffineOpen_mem_and_subset
      (show I.blowupToBase y ∈ ⊤ from trivial)
    have hy : y ∈ (I.blowupChart hU).opensRange := by
      rw [I.opensRange_blowupChart hU]
      exact hyU
    obtain ⟨z, rfl⟩ := hy
    have : _root_.IsReduced Γ(X, U) := inferInstance
    have : _root_.IsReduced (Polynomial Γ(X, U)) :=
      ⟨fun p hp ↦ AddMonoidAlgebra.ext <| Finsupp.ext fun m ↦
        ((Polynomial.isNilpotent_iff.mp hp) m).eq_zero⟩
    have : _root_.IsReduced (_root_.reesAlgebra (I.ideal ⟨U, hU⟩)) :=
      isReduced_of_injective (_root_.reesAlgebra (I.ideal ⟨U, hU⟩)).val Subtype.val_injective
    have : IsReduced (Proj (reesAlgebra.grade (I.ideal ⟨U, hU⟩))) :=
      AlgebraicGeometry.Proj.isReduced (reesAlgebra.grade (I.ideal ⟨U, hU⟩))
    exact isReduced_of_injective _
      (asIso ((I.blowupChart hU).stalkMap z)).commRingCatIsoToRingEquiv.injective
  exact isReduced_of_isReduced_stalk I.blowup

/-- On an integral scheme `X`, the blowup `I.blowup` is nonempty if and only if `I ≠ ⊥`. -/
@[simp, grind =]
theorem nonempty_blowup_iff_ne_bot {X : Scheme.{u}} [IsIntegral X] (I : X.IdealSheafData) :
    Nonempty I.blowup ↔ I ≠ ⊥ := by
  constructor
  · rintro ⟨x⟩ rfl
    exact IsEmpty.false x
  · intro hI
    have hsupp_ne : (I.support : Set X) ≠ Set.univ := by
      intro huniv
      exact hI (I.support_eq_top_iff.mp (SetLike.ext' huniv))
    obtain ⟨x, hx⟩ := Set.nonempty_compl.mpr hsupp_ne
    obtain ⟨y, -⟩ := (I.blowupToBase ∣_ I.support.compl).surjective ⟨x, hx⟩
    exact ⟨y.val⟩

/-- **Integral permanence of blowups (Stacks Lemma `085S(2)`)**: if `X` is an integral scheme and
`I : X.IdealSheafData` is nonzero (`I ≠ ⊥`), then `I.blowup` is an integral scheme. -/
theorem isIntegral_blowup {X : Scheme.{u}} [IsIntegral X] (I : X.IdealSheafData) (hI : I ≠ ⊥) :
    IsIntegral I.blowup := by
  have : Nonempty I.blowup := (I.nonempty_blowup_iff_ne_bot).mpr hI
  have hsupp_ne : (I.support : Set X) ≠ Set.univ := fun huniv ↦
    hI (I.support_eq_top_iff.mp (SetLike.ext' huniv))
  have hU_nonempty : (I.support.compl : Set X).Nonempty := Set.nonempty_compl.mpr hsupp_ne
  let U : X.Opens := I.support.compl
  have hd_U : Dense (U : Set X) := U.isOpen.dense hU_nonempty
  have hbir : IsBirational I.blowupToBase := I.isBirational_blowupToBase hd_U
  have hd_pre : Dense (I.blowupToBase ⁻¹ᵁ U : Set I.blowup) :=
    hbir.dense_preimage hd_U
  have : Nonempty U := hU_nonempty.to_subtype
  have : IsIntegral U := isIntegral_of_isOpenImmersion U.ι
  let e : (I.blowupToBase ⁻¹ᵁ U).toScheme ≅ U.toScheme :=
    asIso (I.blowupToBase ∣_ U)
  have : IrreducibleSpace (I.blowupToBase ⁻¹ᵁ U).toScheme :=
    (Scheme.Hom.homeomorph e.inv).surjective.irreducibleSpace
      (Scheme.Hom.homeomorph e.inv).continuous
  have hirr_open : IsIrreducible (I.blowupToBase ⁻¹ᵁ U : Set I.blowup) := by
    rw [← Scheme.Opens.range_ι, ← Set.image_univ]
    exact (@IrreducibleSpace.isIrreducible_univ (I.blowupToBase ⁻¹ᵁ U).toScheme _ _).image _
      (I.blowupToBase ⁻¹ᵁ U).ι.continuous.continuousOn
  have : IrreducibleSpace I.blowup :=
    (irreducibleSpace_def _).mpr (by
      rw [Set.top_eq_univ, ← hd_pre.closure_eq]
      exact hirr_open.closure)
  exact isIntegral_of_irreducibleSpace_of_isReduced I.blowup

end Scheme.IdealSheafData

namespace IsBlowupAlong

variable {X B : Scheme.{u}} (I : X.IdealSheafData) (π : B ⟶ X)

/-- If `X` is reduced and `π : B ⟶ X` is a blowup along `I`, then `B` is reduced. -/
theorem isReduced [IsBlowupAlong I π] [IsReduced X] : IsReduced B :=
  isReduced_of_isOpenImmersion (isoBlowup I π).hom

/-- On an integral scheme `X`, any blowup `B` along `I` is nonempty if and only if `I ≠ ⊥`. -/
theorem nonempty_iff_ne_bot [IsBlowupAlong I π] [IsIntegral X] : Nonempty B ↔ I ≠ ⊥ := by
  rw [← I.nonempty_blowup_iff_ne_bot]
  exact ⟨fun ⟨b⟩ ↦ ⟨(isoBlowup I π).hom b⟩, fun ⟨y⟩ ↦ ⟨(isoBlowup I π).inv y⟩⟩

/-- If `X` is an integral scheme and `I ≠ ⊥`, then any blowup `B` along `I` is an integral
scheme. -/
theorem isIntegral [IsBlowupAlong I π] [IsIntegral X] (hI : I ≠ ⊥) : IsIntegral B := by
  have := I.isIntegral_blowup hI
  have : Nonempty B := (nonempty_iff_ne_bot I π).mpr hI
  exact isIntegral_of_isOpenImmersion (isoBlowup I π).hom

end IsBlowupAlong

end Permanence

/-! ### 4. Concrete arithmetic and degenerate witnesses on `Spec ℤ` -/

section ArithmeticWitnesses

/-- The principal quasi-coherent ideal sheaf on `Spec (.of ℤ)` generated by `(2 : ℤ) ∈ ℤ`. -/
noncomputable def specIntSpanTwoIdeal : (Spec (.of ℤ)).IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop
    ((Ideal.span {(2 : ℤ)}).map (Scheme.ΓSpecIso (.of ℤ)).inv.hom)

/-- Definitional expansion of `specIntSpanTwoIdeal`. -/
theorem specIntSpanTwoIdeal_def :
    specIntSpanTwoIdeal =
      Scheme.IdealSheafData.ofIdealTop
        ((Ideal.span {(2 : ℤ)}).map (Scheme.ΓSpecIso (.of ℤ)).inv.hom) :=
  rfl

/-- On `Spec (.of ℤ)`, the principal ideal sheaf `(2)` defines an effective Cartier divisor. -/
theorem isEffectiveCartier_specIntSpanTwoIdeal :
    specIntSpanTwoIdeal.IsEffectiveCartier := by
  rw [specIntSpanTwoIdeal_def, Ideal.map_span, Set.image_singleton]
  have h2 : IsSMulRegular ℤ (2 : ℤ) := mul_right_injective₀ (by decide)
  have h := Scheme.Hom.isEffectiveCartier_ofIdealTop_span_appTop (𝟙 (Spec (.of ℤ)))
    ((TauCeti.isSMulRegular_map_iff
      (Scheme.ΓSpecIso (.of ℤ)).symm.commRingCatIsoToRingEquiv (2 : ℤ)).mpr h2)
  rwa [Scheme.Hom.id_appTop] at h

/-- On `Spec (.of ℤ)`, the identity morphism `𝟙 (Spec (.of ℤ))` is a blowup along `(2)`. -/
theorem isBlowupAlong_specIntSpanTwoIdeal_id :
    IsBlowupAlong specIntSpanTwoIdeal (𝟙 (Spec (.of ℤ))) :=
  (isBlowupAlong_id_iff specIntSpanTwoIdeal).mpr isEffectiveCartier_specIntSpanTwoIdeal

/-- The canonical blowup projection `specIntSpanTwoIdeal.blowupToBase` over `Spec (.of ℤ)` is an
isomorphism. -/
theorem isIso_blowupToBase_specIntSpanTwoIdeal :
    IsIso specIntSpanTwoIdeal.blowupToBase :=
  (specIntSpanTwoIdeal.isIso_blowupToBase_iff).mpr isEffectiveCartier_specIntSpanTwoIdeal

/-- The principal ideal sheaf `(2)` on `Spec (.of ℤ)` is nonzero (`specIntSpanTwoIdeal ≠ ⊥`). -/
theorem specIntSpanTwoIdeal_ne_bot : specIntSpanTwoIdeal ≠ ⊥ := by
  rw [specIntSpanTwoIdeal_def, Ne, Scheme.IdealSheafData.ofIdealTop_eq_bot_iff]
  intro h
  have hmem : (Scheme.ΓSpecIso (.of ℤ)).inv (2 : ℤ) ∈
      (Ideal.span {(2 : ℤ)}).map (Scheme.ΓSpecIso (.of ℤ)).inv.hom :=
    Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self _)
  rw [h, Submodule.mem_bot] at hmem
  have h2 : (2 : ℤ) = 0 := by
    have := congrArg (Scheme.ΓSpecIso (.of ℤ)).hom hmem
    rwa [← CommRingCat.comp_apply, Iso.inv_hom_id, CommRingCat.id_apply, map_zero] at this
  omega

/-- The blowup `specIntSpanTwoIdeal.blowup` of `Spec (.of ℤ)` along `(2)` is an integral
scheme. -/
theorem isIntegral_blowup_specIntSpanTwoIdeal :
    IsIntegral specIntSpanTwoIdeal.blowup :=
  specIntSpanTwoIdeal.isIntegral_blowup specIntSpanTwoIdeal_ne_bot

/-- The blowup `specIntSpanTwoIdeal.blowup` of `Spec (.of ℤ)` along `(2)` is a nontrivial
scheme (witnessed by the distinct points above `(0)` and `(2)` in `Spec ℤ`). -/
theorem nontrivial_blowup_specIntSpanTwoIdeal :
    Nontrivial specIntSpanTwoIdeal.blowup := by
  have : IsIso specIntSpanTwoIdeal.blowupToBase := isIso_blowupToBase_specIntSpanTwoIdeal
  let e : Spec (.of ℤ) ≅ specIntSpanTwoIdeal.blowup :=
    (asIso specIntSpanTwoIdeal.blowupToBase).symm
  let p₀ : PrimeSpectrum ℤ := ⟨⊥, Ideal.isPrime_bot⟩
  let p₂ : PrimeSpectrum ℤ :=
    ⟨Ideal.span {(2 : ℤ)}, (Ideal.span_singleton_prime (by decide)).mpr Int.prime_two⟩
  refine ⟨e.hom p₀, e.hom p₂, fun h ↦ ?_⟩
  have hp : p₀ = p₂ := by
    have h1 : (e.hom ≫ e.inv) p₀ = p₀ := by rw [e.hom_inv_id]; rfl
    have h2 : (e.hom ≫ e.inv) p₂ = p₂ := by rw [e.hom_inv_id]; rfl
    exact h1.symm.trans ((congrArg e.inv h).trans h2)
  have hmem : (2 : ℤ) ∈ p₀.asIdeal := by
    rw [hp]
    exact Ideal.mem_span_singleton_self _
  rw [Submodule.mem_bot] at hmem
  omega

/-- The blowup `specIntSpanTwoIdeal.blowup` of `Spec (.of ℤ)` along `(2)` is nonempty. -/
theorem nonempty_blowup_specIntSpanTwoIdeal :
    Nonempty specIntSpanTwoIdeal.blowup :=
  have := nontrivial_blowup_specIntSpanTwoIdeal
  inferInstance

/-- The blowup of `Spec (.of ℤ)` along the zero ideal sheaf `⊥` is empty. -/
theorem isEmpty_blowup_bot_specInt :
    IsEmpty (⊥ : (Spec (.of ℤ)).IdealSheafData).blowup :=
  inferInstance

/-- On `Spec (.of ℤ)`, the identity morphism is not a blowup along the zero ideal sheaf `⊥`. -/
theorem not_isBlowupAlong_bot_id_specInt :
    ¬ IsBlowupAlong (⊥ : (Spec (.of ℤ)).IdealSheafData) (𝟙 (Spec (.of ℤ))) :=
  not_isBlowupAlong_bot_id

end ArithmeticWitnesses

end AlgebraicGeometry
