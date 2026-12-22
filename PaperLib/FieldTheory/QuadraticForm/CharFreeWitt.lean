/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.FieldTheory.QuadraticForm.Springer.OddDegree
public import PaperLib.LinearAlgebra.QuadraticForm.PolarNeutral

import TauCeti.LinearAlgebra.BilinearForm.BaseChange
import TauCeti.LinearAlgebra.QuadraticForm.Basic

/-!
# Characteristic-Free Witt Group of Nonsingular Quadratic Spaces

Over a field `K` of characteristic `2`, `TauCeti.WittRing K` is unavailable because
`[Invertible (2 : K)]` fails and nonsingular quadratic spaces are not diagonalizable. Building on
`PaperLib.LinearAlgebra.QuadraticForm.PolarNeutral` and following Baeza (1978) and
Elman–Karpenko–Merkurjev (2008, Ch. II, §§7–8; Ch. III, §18), this module constructs the
characteristic-free quadratic Witt group `QuadraticForm.PolarWittGroup K` of finite-dimensional
polar-regular quadratic spaces, develops Witt class calculus, proves functorial characteristic-free
scalar extension and Springer's odd-degree injectivity theorem, establishes the canonical additive
isomorphism `PolarWittGroup K ≃+ TauCeti.WittRing K` when `[Invertible (2 : K)]`, and proves
`2`-torsion in characteristic `2` together with nontriviality over `ZMod 2`. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `QuadraticForm.PolarWittEquiv`: Witt equivalence of polar-regular quadratic spaces (`Q₁ ⊥ (-Q₂)`
  is neutral).
* `QuadraticForm.PolarRegularPresentation`, `QuadraticForm.PolarWittGroup`,
  `QuadraticForm.polarWittClass`: small coordinate presentations, the characteristic-free Witt
  group `W_q(K)`, and the Witt class map `[Q] ∈ W_q(K)`.
* `QuadraticForm.PolarWittGroup.dimMod2`: dimension-parity homomorphism `W_q(K) →+ ZMod 2`.
* `QuadraticForm.PolarWittGroup.baseChange`: characteristic-free scalar extension
  `W_q(K) →+ W_q(L)` along any field extension `L / K`.
* `QuadraticForm.polarWittToWittRingHom`, `QuadraticForm.polarWittAddEquivWittRing`: canonical
  additive isomorphism `W_q(K) ≃+ W(K)` when `[Invertible (2 : K)]`.
* `QuadraticForm.charTwoNormOnePlane`: anisotropic norm-one binary quadratic form
  `x 0 ^ 2 + x 0 * x 1 + x 1 ^ 2` over `ZMod 2`.

## Main results

* `QuadraticForm.exists_anisotropic_polarWittClass_eq`,
  `QuadraticForm.polarWittClass_eq_iff_equivalent_of_anisotropic`: existence and uniqueness up to
  isometry of anisotropic representatives in `PolarWittGroup K`.
* `QuadraticForm.PolarWittGroup.baseChange_injective_of_odd_finrank`: Springer's odd-degree
  injectivity theorem for `PolarWittGroup.baseChange` in arbitrary characteristic.
* `QuadraticForm.isNeutral_iff_wittClass_eq_zero`: neutrality coincides with vanishing in
  `TauCeti.WittRing K` when `[Invertible (2 : K)]`.
* `QuadraticForm.two_nsmul_polarWittGroup_eq_zero`,
  `QuadraticForm.two_nsmul_polarWittClass_eq_zero_of_charTwo`: `PolarWittGroup K` has exponent `2`
  whenever `[CharP K 2]`.
* `QuadraticForm.isPolarRegular_charTwoNormOnePlane`,
  `QuadraticForm.anisotropic_charTwoNormOnePlane`,
  `QuadraticForm.polarWittClass_charTwoNormOnePlane_ne_zero`,
  `QuadraticForm.nontrivial_polarWittGroup_zmod_two`: nontriviality of `PolarWittGroup (ZMod 2)`.

## References

* R. Baeza, *Quadratic Forms over Semilocal Rings* (1978), Lecture Notes in Mathematics 655,
  Springer-Verlag, Berlin, Ch. I and Ch. V, doi:10.1007/bfb0070341, ISBN 978-3-540-08845-5.
* R. Elman, N. Karpenko, and A. Merkurjev, *The Algebraic and Geometric Theory of Quadratic Forms*
  (2008), AMS Colloquium Publications 56, Ch. II (§§7–8) and Ch. III (§18), doi:10.1090/coll/056,
  ISBN 978-0-8218-4329-1, MR2427530.
* N. Roby, *Lois polynomes et lois formelles en théorie des modules* (1963), Annales scientifiques
  de l'École Normale Supérieure 80, 213–348, doi:10.24033/asens.1124.
* Alexis Marin, *Une remarque sur l'invariant de Arf*, arXiv:2507.00890 (2025) (source licensed
  under CC0 1.0).

## Tags

quadratic form, Witt group, characteristic two, neutral space, Springer's theorem
-/

public section

noncomputable section

open scoped TensorProduct
open QuadraticMap

namespace QuadraticForm

/-! ### 1. Characteristic-Free Witt Equivalence and `PolarWittGroup` -/

section PolarWittGroup

universe u v w

variable {K : Type u} [Field K]

/-- Two polar-regular finite-dimensional quadratic spaces `(V₁, Q₁)` and `(V₂, Q₂)` over `K` are
*Witt equivalent* (`PolarWittEquiv Q₁ Q₂`) when `Q₁ ⊥ (-Q₂)` is neutral. -/
@[expose] def PolarWittEquiv {V₁ : Type v} {V₂ : Type w} [AddCommGroup V₁] [Module K V₁]
    [AddCommGroup V₂] [Module K V₂] (Q₁ : QuadraticForm K V₁) (Q₂ : QuadraticForm K V₂) : Prop :=
  (Q₁.prod (-Q₂)).IsNeutral

/-- Definitional unfolding of `PolarWittEquiv`. -/
theorem polarWittEquiv_def {V₁ : Type v} {V₂ : Type w} [AddCommGroup V₁] [Module K V₁]
    [AddCommGroup V₂] [Module K V₂] (Q₁ : QuadraticForm K V₁) (Q₂ : QuadraticForm K V₂) :
    PolarWittEquiv Q₁ Q₂ = (Q₁.prod (-Q₂)).IsNeutral := rfl

/-- Characterization of `PolarWittEquiv Q₁ Q₂` as neutrality of `Q₁ ⊥ (-Q₂)`. -/
@[simp, grind =]
theorem polarWittEquiv_iff {V₁ : Type v} {V₂ : Type w} [AddCommGroup V₁] [Module K V₁]
    [AddCommGroup V₂] [Module K V₂] {Q₁ : QuadraticForm K V₁} {Q₂ : QuadraticForm K V₂} :
    PolarWittEquiv Q₁ Q₂ ↔ (Q₁.prod (-Q₂)).IsNeutral := Iff.rfl

/-- Reflexivity of `PolarWittEquiv` on polar-regular quadratic spaces. -/
theorem polarWittEquiv_refl {V : Type v} [AddCommGroup V] [Module K V]
    {Q : QuadraticForm K V} (hQ : Q.IsPolarRegular) : PolarWittEquiv Q Q :=
  isNeutral_prod_neg hQ

/-- Symmetry of `PolarWittEquiv`. -/
theorem PolarWittEquiv.symm {V₁ : Type v} {V₂ : Type w} [AddCommGroup V₁] [Module K V₁]
    [AddCommGroup V₂] [Module K V₂] {Q₁ : QuadraticForm K V₁} {Q₂ : QuadraticForm K V₂}
    (h : PolarWittEquiv Q₁ Q₂) : PolarWittEquiv Q₂ Q₁ := by
  have hneg : (-(Q₁.prod (-Q₂))).IsNeutral := IsNeutral.neg h
  rw [QuadraticMap.neg_prod, neg_neg] at hneg
  exact (QuadraticMap.IsometryEquiv.prodComm (-Q₁) Q₂).isNeutral_iff.mp hneg

/-- Transitivity of `PolarWittEquiv` on finite-dimensional quadratic spaces. -/
theorem PolarWittEquiv.trans {V₁ : Type*} {V₂ : Type*} {V₃ : Type*}
    [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    [AddCommGroup V₃] [Module K V₃] [FiniteDimensional K V₃]
    {Q₁ : QuadraticForm K V₁} {Q₂ : QuadraticForm K V₂} {Q₃ : QuadraticForm K V₃}
    (h₁₂ : PolarWittEquiv Q₁ Q₂) (h₂₃ : PolarWittEquiv Q₂ Q₃) :
    PolarWittEquiv Q₁ Q₃ := by
  have hReg₁ : Q₁.IsPolarRegular := (isPolarRegular_prod_iff.mp h₁₂.1).1
  have hReg₂ : Q₂.IsPolarRegular := (isPolarRegular_prod_iff.mp h₂₃.1).1
  have hReg₃ : Q₃.IsPolarRegular := isPolarRegular_neg_iff.mp (isPolarRegular_prod_iff.mp h₂₃.1).2
  have hsum : ((Q₁.prod (-Q₂)).prod (Q₂.prod (-Q₃))).IsNeutral := IsNeutral.prod h₁₂ h₂₃
  have eReassoc :
      (((Q₁.prod (-Q₃)).prod (Q₂.prod (-Q₂)))).Equivalent
        ((Q₁.prod (-Q₂)).prod (Q₂.prod (-Q₃))) := by
    let e1 := QuadraticMap.IsometryEquiv.prodAssoc Q₁ (-Q₃) (Q₂.prod (-Q₂))
    let e2 := (QuadraticMap.IsometryEquiv.refl Q₁).prod
      (QuadraticMap.IsometryEquiv.prodLeftComm (-Q₃) Q₂ (-Q₂))
    let e3 := (QuadraticMap.IsometryEquiv.refl Q₁).prod
      ((QuadraticMap.IsometryEquiv.refl Q₂).prod
        (QuadraticMap.IsometryEquiv.prodComm (-Q₃) (-Q₂)))
    let e4 := (QuadraticMap.IsometryEquiv.prodAssoc Q₁ Q₂ ((-Q₂).prod (-Q₃))).symm
    let e5 := ((QuadraticMap.IsometryEquiv.prodAssoc Q₁ (-Q₂) (Q₂.prod (-Q₃))).trans
      ((QuadraticMap.IsometryEquiv.refl Q₁).prod
        (QuadraticMap.IsometryEquiv.prodLeftComm (-Q₂) Q₂ (-Q₃)))).trans e4
    exact ⟨(((e1.trans e2).trans e3).trans e4).trans e5.symm⟩
  exact (isNeutral_prod_iff_of_isNeutral_right (hReg₁.prod hReg₃.neg)
    (isNeutral_prod_neg hReg₂)).mp (eReassoc.isNeutral_iff.mpr hsum)

/-- Isometric polar-regular spaces are Witt equivalent. -/
theorem polarWittEquiv_of_isometryEquiv {V₁ : Type v} {V₂ : Type w}
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    {Q₁ : QuadraticForm K V₁} {Q₂ : QuadraticForm K V₂}
    (e : Q₁.IsometryEquiv Q₂) (hQ₁ : Q₁.IsPolarRegular) : PolarWittEquiv Q₁ Q₂ :=
  (e.prod (QuadraticMap.IsometryEquiv.refl (-Q₂))).isNeutral_iff.mpr
    (isNeutral_prod_neg (e.isPolarRegular_iff.mp hQ₁))

/-- Compatibility of `PolarWittEquiv` with orthogonal direct sums. -/
theorem PolarWittEquiv.prod {U₁ U₂ V₁ V₂ : Type*}
    [AddCommGroup U₁] [Module K U₁] [AddCommGroup U₂] [Module K U₂]
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    {Q₁ : QuadraticForm K U₁} {Q₂ : QuadraticForm K U₂}
    {R₁ : QuadraticForm K V₁} {R₂ : QuadraticForm K V₂}
    (hQ : PolarWittEquiv Q₁ Q₂) (hR : PolarWittEquiv R₁ R₂) :
    PolarWittEquiv (Q₁.prod R₁) (Q₂.prod R₂) := by
  have hsum : ((Q₁.prod (-Q₂)).prod (R₁.prod (-R₂))).IsNeutral := IsNeutral.prod hQ hR
  have eSwap :
      ((Q₁.prod (-Q₂)).prod (R₁.prod (-R₂))).IsometryEquiv
        ((Q₁.prod R₁).prod ((-Q₂).prod (-R₂))) :=
    QuadraticMap.IsometryEquiv.prodProdProdComm Q₁ (-Q₂) R₁ (-R₂)
  have hEq : (-(Q₂.prod R₂)) = (-Q₂).prod (-R₂) := QuadraticMap.neg_prod Q₂ R₂
  rw [polarWittEquiv_iff, hEq]
  exact eSwap.isNeutral_iff.mp hsum

/-- Compatibility of `PolarWittEquiv` with form negation. -/
theorem PolarWittEquiv.neg {V₁ : Type v} {V₂ : Type w}
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    {Q₁ : QuadraticForm K V₁} {Q₂ : QuadraticForm K V₂}
    (h : PolarWittEquiv Q₁ Q₂) : PolarWittEquiv (-Q₁) (-Q₂) := by
  rw [polarWittEquiv_iff, neg_neg]
  have hneg : (-(Q₁.prod (-Q₂))).IsNeutral := IsNeutral.neg h
  rwa [QuadraticMap.neg_prod, neg_neg] at hneg

end PolarWittGroup

section PolarWittQuotient

universe u v w

/-- Small coordinate model `(n, Q)` of a polar-regular quadratic form on `Fin n → K`. -/
abbrev PolarRegularPresentation (K : Type u) [Field K] : Type u :=
  Σ n : ℕ, { Q : QuadraticForm K (Fin n → K) // Q.IsPolarRegular }

/-- Every finite-dimensional polar-regular quadratic space `(V, Q)` is isometric to a presentation
on `Fin (finrank K V) → K`. -/
theorem exists_polarRegularPresentation_isometryEquiv {K : Type u} [Field K] {V : Type v}
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (Q : QuadraticForm K V)
    (hQ : Q.IsPolarRegular) :
    ∃ p : PolarRegularPresentation K, Nonempty (Q.IsometryEquiv p.2.val) := by
  let b := Module.finBasis K V
  let e : (Fin (Module.finrank K V) → K) ≃ₗ[K] V := b.equivFun.symm
  let Q₀ : QuadraticForm K (Fin (Module.finrank K V) → K) := Q.comp e.toLinearMap
  have iso : Q.IsometryEquiv Q₀ :=
    { toLinearEquiv := e.symm
      map_app' := fun v ↦ by
        change Q (e (e.symm v)) = Q v
        rw [e.apply_symm_apply] }
  exact ⟨⟨Module.finrank K V, ⟨Q₀, iso.isPolarRegular_iff.mp hQ⟩⟩, ⟨iso⟩⟩

/-- Setoid of Witt equivalence on `PolarRegularPresentation K`. -/
instance polarWittSetoid (K : Type u) [Field K] : Setoid (PolarRegularPresentation K) where
  r p q := PolarWittEquiv p.2.val q.2.val
  iseqv :=
    { refl := fun p ↦ polarWittEquiv_refl p.2.property
      symm := fun h ↦ h.symm
      trans := fun h₁ h₂ ↦ h₁.trans h₂ }

/-- Setoid equivalence on `PolarRegularPresentation K` unfolds to `PolarWittEquiv`. -/
@[simp]
theorem polarWittSetoid_rel_iff {K : Type u} [Field K] {p q : PolarRegularPresentation K} :
    p ≈ q ↔ PolarWittEquiv p.2.val q.2.val := Iff.rfl

/-- **The characteristic-free Witt group** `PolarWittGroup K` of finite-dimensional polar-regular
quadratic spaces over an arbitrary field `K` (including `char K = 2`). -/
@[expose] def PolarWittGroup (K : Type u) [Field K] : Type u :=
  Quotient (polarWittSetoid K)

/-- Zero presentation on `Fin 0 → K`. -/
@[expose] def PolarRegularPresentation.zero (K : Type u) [Field K] : PolarRegularPresentation K :=
  ⟨0, ⟨0, isPolarRegular_of_subsingleton _⟩⟩

variable {K : Type u} [Field K]

/-- Negated presentation `(n, -Q)`. -/
@[expose] def PolarRegularPresentation.neg (p : PolarRegularPresentation K) :
    PolarRegularPresentation K :=
  ⟨p.1, ⟨-p.2.val, p.2.property.neg⟩⟩

/-- Direct-sum presentation `(p.1 + q.1, p.2.1 ⊥ q.2.1)`. -/
@[expose] def PolarRegularPresentation.add (p q : PolarRegularPresentation K) :
    PolarRegularPresentation K :=
  let e : ((Fin p.1 → K) × (Fin q.1 → K)) ≃ₗ[K] (Fin (p.1 + q.1) → K) :=
    ((LinearEquiv.funCongrLeft K K (finSumFinEquiv (m := p.1) (n := q.1))).trans
      (LinearEquiv.sumArrowLequivProdArrow (Fin p.1) (Fin q.1) K K)).symm
  let Qsum : QuadraticForm K (Fin (p.1 + q.1) → K) := (p.2.val.prod q.2.val).comp e.symm.toLinearMap
  let iso : (p.2.val.prod q.2.val).IsometryEquiv Qsum :=
    { toLinearEquiv := e
      map_app' := fun x ↦ by
        change (p.2.val.prod q.2.val) (e.symm (e x)) = (p.2.val.prod q.2.val) x
        rw [e.symm_apply_apply] }
  ⟨p.1 + q.1, ⟨Qsum, iso.isPolarRegular_iff.mp (p.2.property.prod q.2.property)⟩⟩

/-- Canonical isometric equivalence `(p.2.1.prod q.2.1) ≃ (p.add q).2.1`. -/
@[expose] def PolarRegularPresentation.addIsometryEquiv (p q : PolarRegularPresentation K) :
    (p.2.val.prod q.2.val).IsometryEquiv (p.add q).2.val where
  toLinearEquiv :=
    ((LinearEquiv.funCongrLeft K K (finSumFinEquiv (m := p.1) (n := q.1))).trans
      (LinearEquiv.sumArrowLequivProdArrow (Fin p.1) (Fin q.1) K K)).symm
  map_app' x := by
    let e := ((LinearEquiv.funCongrLeft K K (finSumFinEquiv (m := p.1) (n := q.1))).trans
      (LinearEquiv.sumArrowLequivProdArrow (Fin p.1) (Fin q.1) K K)).symm
    change (p.2.val.prod q.2.val) (e.symm (e x)) = (p.2.val.prod q.2.val) x
    rw [e.symm_apply_apply]

instance instZeroPolarWittGroup : Zero (PolarWittGroup K) :=
  ⟨Quotient.mk (polarWittSetoid K) (PolarRegularPresentation.zero K)⟩

instance instNegPolarWittGroup : Neg (PolarWittGroup K) :=
  ⟨Quotient.map PolarRegularPresentation.neg fun _ _ h ↦ h.neg⟩

instance instAddPolarWittGroup : Add (PolarWittGroup K) :=
  ⟨Quotient.map₂ PolarRegularPresentation.add fun p p' hp q q' hq ↦ by
    have hprod := hp.prod hq
    have eL := polarWittEquiv_of_isometryEquiv (p.addIsometryEquiv q).symm (p.add q).2.property
    have eR := polarWittEquiv_of_isometryEquiv (p'.addIsometryEquiv q')
        (p'.2.property.prod q'.2.property)
    exact (eL.trans hprod).trans eR⟩

instance instSubPolarWittGroup : Sub (PolarWittGroup K) :=
  ⟨fun a b ↦ a + -b⟩

/-- Canonical quotient projection `PolarRegularPresentation K → PolarWittGroup K`. -/
@[expose] def PolarWittGroup.mk (p : PolarRegularPresentation K) : PolarWittGroup K :=
  Quotient.mk (polarWittSetoid K) p

/-- Zero in `PolarWittGroup K` is the class of `PolarRegularPresentation.zero K`. -/
theorem mk_zero_polarWittGroup :
    (0 : PolarWittGroup K) = PolarWittGroup.mk (PolarRegularPresentation.zero K) := rfl

/-- Negation on `PolarWittGroup.mk` acts by `PolarRegularPresentation.neg`. -/
theorem mk_neg_polarWittGroup (p : PolarRegularPresentation K) :
    -PolarWittGroup.mk p = PolarWittGroup.mk p.neg := rfl

/-- Addition on `PolarWittGroup.mk` acts by `PolarRegularPresentation.add`. -/
theorem mk_add_polarWittGroup (p q : PolarRegularPresentation K) :
    PolarWittGroup.mk p + PolarWittGroup.mk q = PolarWittGroup.mk (p.add q) := rfl

instance instAddCommGroupPolarWittGroup : AddCommGroup (PolarWittGroup K) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  sub_eq_add_neg _ _ := rfl
  add_assoc a b c := Quotient.inductionOn₃ a b c fun p q r ↦ Quotient.sound <| by
    let e1 := ((p.add q).addIsometryEquiv r).symm.trans
      ((p.addIsometryEquiv q).symm.prod (QuadraticMap.IsometryEquiv.refl r.2.val))
    let e2 := (QuadraticMap.IsometryEquiv.prodAssoc p.2.val q.2.val r.2.val).trans
      (((QuadraticMap.IsometryEquiv.refl p.2.val).prod (q.addIsometryEquiv r)).trans
        (p.addIsometryEquiv (q.add r)))
    exact polarWittEquiv_of_isometryEquiv (e1.trans e2) ((p.add q).add r).2.property
  zero_add a := Quotient.inductionOn a fun p ↦ Quotient.sound <| by
    have : Subsingleton (Fin (PolarRegularPresentation.zero K).1 → K) := by
      dsimp [PolarRegularPresentation.zero]; infer_instance
    let e := ((PolarRegularPresentation.zero K).addIsometryEquiv p).symm.trans
      (QuadraticMap.IsometryEquiv.prodSubsingletonLeft _ p.2.val)
    exact polarWittEquiv_of_isometryEquiv e ((PolarRegularPresentation.zero K).add p).2.property
  add_zero a := Quotient.inductionOn a fun p ↦ Quotient.sound <| by
    have : Subsingleton (Fin (PolarRegularPresentation.zero K).1 → K) := by
      dsimp [PolarRegularPresentation.zero]; infer_instance
    let e := (p.addIsometryEquiv (PolarRegularPresentation.zero K)).symm.trans
      (QuadraticMap.IsometryEquiv.prodSubsingletonRight p.2.val _)
    exact polarWittEquiv_of_isometryEquiv e (p.add (PolarRegularPresentation.zero K)).2.property
  neg_add_cancel a := Quotient.inductionOn a fun p ↦ Quotient.sound <| by
    have : Subsingleton (Fin (PolarRegularPresentation.zero K).1 → K) := by
      dsimp [PolarRegularPresentation.zero]; infer_instance
    change PolarWittEquiv (p.neg.add p).2.val (PolarRegularPresentation.zero K).2.val
    rw [polarWittEquiv_iff]
    have hNeut : ((-p.2.val).prod p.2.val).IsNeutral :=
      (QuadraticMap.IsometryEquiv.prodComm p.2.val (-p.2.val)).isNeutral_iff.mp
        (isNeutral_prod_neg p.2.property)
    have h1 := (p.neg.addIsometryEquiv p).isNeutral_iff.mp hNeut
    exact h1.prod (isNeutral_of_subsingleton _)
  add_comm a b := Quotient.inductionOn₂ a b fun p q ↦ Quotient.sound <| by
    let e := (p.addIsometryEquiv q).symm.trans
      ((QuadraticMap.IsometryEquiv.prodComm p.2.val q.2.val).trans (q.addIsometryEquiv p))
    exact polarWittEquiv_of_isometryEquiv e (p.add q).2.property

/-- The Witt class `[Q] ∈ PolarWittGroup K` of any finite-dimensional polar-regular quadratic space
`(V, Q)`. -/
@[expose] def polarWittClass {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (Q : QuadraticForm K V) (hQ : Q.IsPolarRegular) : PolarWittGroup K :=
  Quotient.mk (polarWittSetoid K)
    (exists_polarRegularPresentation_isometryEquiv Q hQ).choose

private theorem polarWittEquiv_choose {V : Type v} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (Q : QuadraticForm K V) (hQ : Q.IsPolarRegular) :
    PolarWittEquiv Q (exists_polarRegularPresentation_isometryEquiv Q hQ).choose.2.val :=
  polarWittEquiv_of_isometryEquiv
    (exists_polarRegularPresentation_isometryEquiv Q hQ).choose_spec.some hQ

/-- The Witt class of a coordinate presentation equals its quotient class. -/
theorem polarWittClass_presentation (p : PolarRegularPresentation K) :
    polarWittClass p.2.val p.2.property =
      (Quotient.mk (polarWittSetoid K) p : PolarWittGroup K) :=
  Quotient.sound (polarWittEquiv_choose p.2.val p.2.property).symm

/-- Two finite-dimensional polar-regular spaces have equal Witt classes if and only if they are
`PolarWittEquiv` (i.e., `Q₁ ⊥ (-Q₂)` is neutral). -/
@[simp]
theorem polarWittClass_eq_iff {V₁ : Type v} {V₂ : Type w}
    [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    {Q₁ : QuadraticForm K V₁} {Q₂ : QuadraticForm K V₂}
    (hQ₁ : Q₁.IsPolarRegular) (hQ₂ : Q₂.IsPolarRegular) :
    polarWittClass Q₁ hQ₁ = polarWittClass Q₂ hQ₂ ↔ PolarWittEquiv Q₁ Q₂ := by
  let p₁ := (exists_polarRegularPresentation_isometryEquiv Q₁ hQ₁).choose
  let e₁ : Q₁.IsometryEquiv p₁.2.val :=
    (exists_polarRegularPresentation_isometryEquiv Q₁ hQ₁).choose_spec.some
  let p₂ := (exists_polarRegularPresentation_isometryEquiv Q₂ hQ₂).choose
  let e₂ : Q₂.IsometryEquiv p₂.2.val :=
    (exists_polarRegularPresentation_isometryEquiv Q₂ hQ₂).choose_spec.some
  have hq : polarWittClass Q₁ hQ₁ = polarWittClass Q₂ hQ₂ ↔ p₁ ≈ p₂ := Quotient.eq
  rw [hq, polarWittSetoid_rel_iff, polarWittEquiv_iff, polarWittEquiv_iff]
  exact (e₁.prod e₂.neg).symm.isNeutral_iff

/-- A finite-dimensional polar-regular quadratic space represents `0` in `PolarWittGroup K` if and
only if it is neutral. -/
@[simp]
theorem polarWittClass_eq_zero_iff {V : Type v} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {Q : QuadraticForm K V} (hQ : Q.IsPolarRegular) :
    polarWittClass Q hQ = 0 ↔ Q.IsNeutral := by
  have : Subsingleton (Fin (PolarRegularPresentation.zero K).1 → K) := by
    dsimp [PolarRegularPresentation.zero]; infer_instance
  have h0 : (0 : PolarWittGroup K) =
      polarWittClass (PolarRegularPresentation.zero K).2.val
        (PolarRegularPresentation.zero K).2.property :=
    mk_zero_polarWittGroup.trans
      (polarWittClass_presentation (PolarRegularPresentation.zero K)).symm
  rw [h0, polarWittClass_eq_iff, polarWittEquiv_iff]
  exact (QuadraticMap.IsometryEquiv.prodSubsingletonRight Q _).isNeutral_iff

/-- Isometric polar-regular spaces have the same Witt class in `PolarWittGroup K`. -/
theorem polarWittClass_eq_of_isometryEquiv {V₁ : Type v} {V₂ : Type w}
    [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    {Q₁ : QuadraticForm K V₁} {Q₂ : QuadraticForm K V₂}
    (e : Q₁.IsometryEquiv Q₂) (hQ₁ : Q₁.IsPolarRegular) :
    polarWittClass Q₁ hQ₁ = polarWittClass Q₂ (e.isPolarRegular_iff.mp hQ₁) :=
  (polarWittClass_eq_iff hQ₁ _).mpr (polarWittEquiv_of_isometryEquiv e hQ₁)

/-- Orthogonal direct sum maps to addition in `PolarWittGroup K`. -/
@[simp]
theorem polarWittClass_prod {V₁ : Type v} {V₂ : Type w}
    [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    {Q₁ : QuadraticForm K V₁} {Q₂ : QuadraticForm K V₂}
    (hQ₁ : Q₁.IsPolarRegular) (hQ₂ : Q₂.IsPolarRegular) :
    polarWittClass (Q₁.prod Q₂) (hQ₁.prod hQ₂) =
      polarWittClass Q₁ hQ₁ + polarWittClass Q₂ hQ₂ := by
  let p₁ := (exists_polarRegularPresentation_isometryEquiv Q₁ hQ₁).choose
  let e₁ : Q₁.IsometryEquiv p₁.2.val :=
    (exists_polarRegularPresentation_isometryEquiv Q₁ hQ₁).choose_spec.some
  let p₂ := (exists_polarRegularPresentation_isometryEquiv Q₂ hQ₂).choose
  let e₂ : Q₂.IsometryEquiv p₂.2.val :=
    (exists_polarRegularPresentation_isometryEquiv Q₂ hQ₂).choose_spec.some
  have hsum : polarWittClass Q₁ hQ₁ + polarWittClass Q₂ hQ₂ =
      polarWittClass (p₁.add p₂).2.val (p₁.add p₂).2.property :=
    (mk_add_polarWittGroup p₁ p₂).trans (polarWittClass_presentation (p₁.add p₂)).symm
  rw [hsum]
  exact polarWittClass_eq_of_isometryEquiv
    ((e₁.prod e₂).trans (p₁.addIsometryEquiv p₂)) (hQ₁.prod hQ₂)

/-- Form negation maps to additive inverse in `PolarWittGroup K`. -/
@[simp]
theorem polarWittClass_neg {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {Q : QuadraticForm K V} (hQ : Q.IsPolarRegular) :
    polarWittClass (-Q) hQ.neg = -polarWittClass Q hQ := by
  let p := (exists_polarRegularPresentation_isometryEquiv Q hQ).choose
  let e : Q.IsometryEquiv p.2.val :=
    (exists_polarRegularPresentation_isometryEquiv Q hQ).choose_spec.some
  have hneg : -polarWittClass Q hQ = polarWittClass p.neg.2.val p.neg.2.property :=
    (mk_neg_polarWittGroup p).trans (polarWittClass_presentation p.neg).symm
  rw [hneg]
  exact polarWittClass_eq_of_isometryEquiv e.neg hQ.neg

/-- The characteristic-free hyperbolic plane represents `0` in `PolarWittGroup K`. -/
@[simp]
theorem polarWittClass_polarHyperbolicPlane :
    polarWittClass (polarHyperbolicPlane K) (isPolarRegular_polarHyperbolicPlane K) = 0 :=
  (polarWittClass_eq_zero_iff _).mpr (isNeutral_polarHyperbolicPlane K)

/-- **Anisotropic representatives in `PolarWittGroup K`**: every Witt class is represented by a
small polar-regular anisotropic space. -/
theorem exists_anisotropic_polarWittClass_eq (w : PolarWittGroup K) :
    ∃ (n : ℕ) (Q : QuadraticForm K (Fin n → K)) (hQ : Q.IsPolarRegular),
      Q.Anisotropic ∧ polarWittClass Q hQ = w := by
  induction w using Quotient.inductionOn with
  | h p =>
    obtain ⟨A, N, _, _, hregA, hAniA, hNeutN, hEq⟩ := exists_anisotropic_prod_neutral p.2.property
    obtain ⟨q, ⟨isoA⟩⟩ := exists_polarRegularPresentation_isometryEquiv (p.2.val.restrict A) hregA
    refine ⟨q.1, q.2.val, q.2.property,
        (QuadraticMap.Equivalent.anisotropic_iff ⟨isoA⟩).mp hAniA, ?_⟩
    rw [← polarWittClass_presentation p, ← polarWittClass_eq_of_isometryEquiv isoA hregA]
    obtain ⟨e⟩ := hEq
    rw [polarWittClass_eq_of_isometryEquiv e p.2.property, polarWittClass_prod hregA hNeutN.1,
      (polarWittClass_eq_zero_iff hNeutN.1).mpr hNeutN, add_zero]

/-- Two finite-dimensional polar-regular anisotropic spaces have equal Witt classes if and only if
they are isometric. -/
theorem polarWittClass_eq_iff_equivalent_of_anisotropic
    {V₁ : Type v} {V₂ : Type w}
    [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    {Q₁ : QuadraticForm K V₁} {Q₂ : QuadraticForm K V₂}
    (hQ₁ : Q₁.IsPolarRegular) (hAni₁ : Q₁.Anisotropic)
    (hQ₂ : Q₂.IsPolarRegular) (hAni₂ : Q₂.Anisotropic) :
    polarWittClass Q₁ hQ₁ = polarWittClass Q₂ hQ₂ ↔ Q₁.Equivalent Q₂ :=
  (polarWittClass_eq_iff hQ₁ hQ₂).trans
    (isNeutral_prod_neg_iff_equivalent_of_anisotropic hQ₂ hAni₁ hAni₂)

/-- Parity homomorphism `dimMod2 : PolarWittGroup K →+ ZMod 2`, well-defined because every neutral
space has even dimension. -/
@[expose] def PolarWittGroup.dimMod2 : PolarWittGroup K →+ ZMod 2 where
  toFun := Quotient.lift (fun p : PolarRegularPresentation K ↦ (p.1 : ZMod 2)) fun p q hpq ↦ by
    obtain ⟨k, hk⟩ := QuadraticForm.IsNeutral.even_finrank hpq
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun] at hk
    have hcast : ((p.1 + q.1 : ℕ) : ZMod 2) = ((k + k : ℕ) : ZMod 2) := congrArg Nat.cast hk
    rw [Nat.cast_add, Nat.cast_add, CharTwo.add_self_eq_zero] at hcast
    exact CharTwo.add_eq_zero.mp hcast
  map_zero' := Nat.cast_zero
  map_add' a b := Quotient.inductionOn₂ a b fun p q ↦ Nat.cast_add p.1 q.1

/-- `PolarWittGroup.dimMod2` evaluates on a Witt class `[Q]` as `Module.finrank K V` modulo `2`. -/
@[simp]
theorem PolarWittGroup.dimMod2_polarWittClass {V : Type v} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (Q : QuadraticForm K V) (hQ : Q.IsPolarRegular) :
    PolarWittGroup.dimMod2 (polarWittClass Q hQ) = (Module.finrank K V : ZMod 2) := by
  let p := (exists_polarRegularPresentation_isometryEquiv Q hQ).choose
  let e : Q.IsometryEquiv p.2.val :=
    (exists_polarRegularPresentation_isometryEquiv Q hQ).choose_spec.some
  have hfin : Module.finrank K V = p.1 := by
    simpa using e.toLinearEquiv.finrank_eq
  rw [hfin]
  rfl

end PolarWittQuotient

/-! ### 2. Characteristic-Free Scalar Extension and Springer's Theorem on `PolarWittGroup` -/

section PolarWittBaseChange

universe u v

/-- The polar bilinear form of `QuadraticForm.charFreeBaseChange A Q` equals
`LinearMap.BilinForm.baseChange A Q.polarBilin`. -/
theorem polarBilin_charFreeBaseChange {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module R M] (Q : QuadraticForm R M) :
    (QuadraticForm.charFreeBaseChange A Q).polarBilin =
      LinearMap.BilinForm.baseChange A Q.polarBilin := by
  apply TensorProduct.AlgebraTensorModule.ext; intro a x
  apply TensorProduct.AlgebraTensorModule.ext; intro b y
  simp [LinearMap.BilinForm.baseChange_tmul]

/-- `QuadraticForm.charFreeBaseChange` commutes with negation of quadratic forms. -/
@[simp]
theorem charFreeBaseChange_neg {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module R M] (Q : QuadraticForm R M) :
    QuadraticForm.charFreeBaseChange A (-Q) = -(QuadraticForm.charFreeBaseChange A Q) :=
  _root_.baseChange_ext fun x ↦ by simp [Algebra.smul_def]

/-- `QuadraticForm.charFreeBaseChange` distributes isometrically over orthogonal direct sums
`Q₁.prod Q₂`. -/
@[expose] def charFreeBaseChangeProd {R A M₁ M₂ : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    (Q₁ : QuadraticForm R M₁) (Q₂ : QuadraticForm R M₂) :
    (QuadraticForm.charFreeBaseChange A (Q₁.prod Q₂)).IsometryEquiv
      ((QuadraticForm.charFreeBaseChange A Q₁).prod
        (QuadraticForm.charFreeBaseChange A Q₂)) where
  toLinearEquiv := TensorProduct.prodRight R A A M₁ M₂
  map_app' z := by
    have h : ((QuadraticForm.charFreeBaseChange A Q₁).prod
        (QuadraticForm.charFreeBaseChange A Q₂)).comp
        (TensorProduct.prodRight R A A M₁ M₂).toLinearMap =
        QuadraticForm.charFreeBaseChange A (Q₁.prod Q₂) :=
      _root_.baseChange_ext fun m ↦ by simp [Algebra.smul_def]
    exact DFunLike.congr_fun h z

/-- Characteristic-free base change of an isometric equivalence of scalar quadratic forms. -/
@[expose] def isometryEquivCharFreeBaseChange {R A M₁ M₂ : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    {Q₁ : QuadraticForm R M₁} {Q₂ : QuadraticForm R M₂}
    (e : Q₁.IsometryEquiv Q₂) :
    (QuadraticForm.charFreeBaseChange A Q₁).IsometryEquiv
      (QuadraticForm.charFreeBaseChange A Q₂) where
  toLinearEquiv := LinearEquiv.baseChange R A M₁ M₂ e.toLinearEquiv
  map_app' z := by
    have h : (QuadraticForm.charFreeBaseChange A Q₂).comp
        (LinearEquiv.baseChange R A M₁ M₂ e.toLinearEquiv).toLinearMap =
        QuadraticForm.charFreeBaseChange A Q₁ :=
      _root_.baseChange_ext fun m ↦ by simp [e.map_app m]
    exact DFunLike.congr_fun h z

/-- Extending `polarHyperbolicPlane K` along `L / K` yields an isometric copy of
`polarHyperbolicPlane L`. -/
theorem equivalent_charFreeBaseChange_polarHyperbolicPlane
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L] :
    (QuadraticForm.charFreeBaseChange L (polarHyperbolicPlane K)).Equivalent
      (polarHyperbolicPlane L) := by
  let b := Pi.basisFun K (Fin 2)
  let bL := b.baseChange L
  let e : (Fin 2 → L) ≃ₗ[L] (L ⊗[K] (Fin 2 → K)) := bL.equivFun.symm
  refine ⟨{
    toLinearEquiv := e.symm
    map_app' := fun z ↦ ?_ }⟩
  suffices ∀ c : Fin 2 → L,
      QuadraticForm.charFreeBaseChange L (polarHyperbolicPlane K) (e c) =
        polarHyperbolicPlane L c by
    simpa [e.apply_symm_apply] using (this (e.symm z)).symm
  intro c
  have hec : e c = c 0 ⊗ₜ[K] ![1, 0] + c 1 ⊗ₜ[K] ![0, 1] := by
    dsimp [e, bL]
    rw [Module.Basis.equivFun_symm_apply, Fin.sum_univ_two, Module.Basis.baseChange_apply,
      Module.Basis.baseChange_apply]
    have hb0 : (b 0 : Fin 2 → K) = ![1, 0] := by ext i; fin_cases i <;> simp [b]
    have hb1 : (b 1 : Fin 2 → K) = ![0, 1] := by ext i; fin_cases i <;> simp [b]
    rw [hb0, hb1, TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul,
      mul_one, mul_one]
  let QL := QuadraticForm.charFreeBaseChange L (polarHyperbolicPlane K)
  change QL (e c) = polarHyperbolicPlane L c
  rw [hec, QuadraticMap.map_add QL]
  simp [QL, charFreeBaseChange_tmul, polar_charFreeBaseChange_tmul]

/-- Scalar extension along any field extension `L / K` preserves polar regularity. -/
theorem isPolarRegular_charFreeBaseChange
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    {V : Type*} [AddCommGroup V] [Module K V] {Q : QuadraticForm K V}
    (hQ : Q.IsPolarRegular) : (QuadraticForm.charFreeBaseChange L Q).IsPolarRegular := by
  rw [isPolarRegular_iff, polarBilin_charFreeBaseChange]
  exact LinearMap.BilinForm.Nondegenerate.baseChange L hQ

/-- Scalar extension along any field extension `L / K` preserves neutrality on finite-dimensional
spaces. -/
theorem isNeutral_charFreeBaseChange
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {Q : QuadraticForm K V} (hN : Q.IsNeutral) :
    (QuadraticForm.charFreeBaseChange L Q).IsNeutral := by
  obtain ⟨m, ⟨e⟩⟩ := isNeutral_iff_exists_pi_polarHyperbolicPlane.mp hN
  refine (isometryEquivCharFreeBaseChange (A := L) e).isNeutral_iff.mpr ?_
  suffices ∀ k : ℕ,
      (QuadraticForm.charFreeBaseChange L
        (QuadraticMap.pi fun _ : Fin k ↦ polarHyperbolicPlane K)).IsNeutral from this m
  intro k
  induction k with
  | zero => exact isNeutral_of_subsingleton _
  | succ k ihk =>
    let eCons := QuadraticMap.IsometryEquiv.consPi
      (fun _ : Fin (k + 1) ↦ polarHyperbolicPlane K)
    have eBC := (isometryEquivCharFreeBaseChange (A := L) eCons).symm.trans
      (charFreeBaseChangeProd (A := L) (polarHyperbolicPlane K)
        (QuadraticMap.pi fun _ : Fin k ↦ polarHyperbolicPlane K))
    refine eBC.isNeutral_iff.mpr ?_
    exact ((equivalent_charFreeBaseChange_polarHyperbolicPlane (K := K) (L := L)).isNeutral_iff.mpr
      (isNeutral_polarHyperbolicPlane L)).prod ihk

/-- Scalar extension along `L / K` preserves `PolarWittEquiv` on finite-dimensional spaces. -/
theorem PolarWittEquiv.charFreeBaseChange
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    {Q₁ : QuadraticForm K V₁} {Q₂ : QuadraticForm K V₂}
    (h : PolarWittEquiv Q₁ Q₂) :
    PolarWittEquiv (QuadraticForm.charFreeBaseChange L Q₁)
      (QuadraticForm.charFreeBaseChange L Q₂) := by
  have hBC := isNeutral_charFreeBaseChange (L := L) h
  have eProd := charFreeBaseChangeProd (A := L) Q₁ (-Q₂)
  have hProd := eProd.isNeutral_iff.mp hBC
  rwa [charFreeBaseChange_neg] at hProd

/-- **Characteristic-free scalar extension** `PolarWittGroup K →+ PolarWittGroup L` along any field
extension `L / K`. -/
@[expose] def PolarWittGroup.baseChange (K : Type u) (L : Type v) [Field K] [Field L]
    [Algebra K L] : PolarWittGroup K →+ PolarWittGroup L where
  toFun := Quotient.lift
    (fun p : PolarRegularPresentation K ↦
      polarWittClass (QuadraticForm.charFreeBaseChange L p.2.val)
        (isPolarRegular_charFreeBaseChange p.2.property))
    fun _ _ h ↦ (polarWittClass_eq_iff _ _).mpr (h.charFreeBaseChange (L := L))
  map_zero' := by
    change polarWittClass
      (QuadraticForm.charFreeBaseChange L (PolarRegularPresentation.zero K).2.val) _ = 0
    have h0 : Module.finrank L (L ⊗[K] (Fin (PolarRegularPresentation.zero K).1 → K)) = 0 := by
      rw [Module.finrank_baseChange, Module.finrank_fin_fun]; rfl
    have : Subsingleton (L ⊗[K] (Fin (PolarRegularPresentation.zero K).1 → K)) :=
      Module.finrank_zero_iff.mp h0
    exact (polarWittClass_eq_zero_iff _).mpr (isNeutral_of_subsingleton _)
  map_add' a b := Quotient.inductionOn₂ a b fun p q ↦ by
    change polarWittClass (QuadraticForm.charFreeBaseChange L (p.add q).2.val) _ =
      polarWittClass (QuadraticForm.charFreeBaseChange L p.2.val) _ +
        polarWittClass (QuadraticForm.charFreeBaseChange L q.2.val) _
    have eAdd := (isometryEquivCharFreeBaseChange (A := L)
      (p.addIsometryEquiv q).symm).trans
      (charFreeBaseChangeProd (A := L) p.2.val q.2.val)
    rw [polarWittClass_eq_of_isometryEquiv eAdd (isPolarRegular_charFreeBaseChange
        (p.add q).2.property),
      polarWittClass_prod]

/-- `PolarWittGroup.baseChange` maps `[Q]` to `[Q_L]`. -/
@[simp]
theorem PolarWittGroup.baseChange_polarWittClass
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (Q : QuadraticForm K V) (hQ : Q.IsPolarRegular) :
    PolarWittGroup.baseChange K L (polarWittClass Q hQ) =
      polarWittClass (QuadraticForm.charFreeBaseChange L Q)
        (isPolarRegular_charFreeBaseChange hQ) := by
  let p := (exists_polarRegularPresentation_isometryEquiv Q hQ).choose
  let e : Q.IsometryEquiv p.2.val :=
    (exists_polarRegularPresentation_isometryEquiv Q hQ).choose_spec.some
  exact polarWittClass_eq_of_isometryEquiv
    (isometryEquivCharFreeBaseChange (A := L) e.symm)
    (isPolarRegular_charFreeBaseChange p.2.property)

/-- Scalar extension along the identity algebra map `K → K` is the identity on
`PolarWittGroup K`. -/
@[simp]
theorem PolarWittGroup.baseChange_id (K : Type u) [Field K] (w : PolarWittGroup K) :
    PolarWittGroup.baseChange K K w = w := by
  induction w using Quotient.inductionOn with
  | h p =>
    rw [← polarWittClass_presentation p, PolarWittGroup.baseChange_polarWittClass]
    let e : (K ⊗[K] (Fin p.1 → K)) ≃ₗ[K] (Fin p.1 → K) := TensorProduct.lid K (Fin p.1 → K)
    have iso : (QuadraticForm.charFreeBaseChange K p.2.val).IsometryEquiv p.2.val :=
      { toLinearEquiv := e
        map_app' := fun z ↦ by
          have h : p.2.val.comp e.toLinearMap = QuadraticForm.charFreeBaseChange K p.2.val :=
            _root_.baseChange_ext fun m ↦ by simp [e]
          exact DFunLike.congr_fun h z }
    exact polarWittClass_eq_of_isometryEquiv iso _

/-- **Springer's odd-degree injectivity theorem for `PolarWittGroup`**: over any field `K`
(including `char K = 2`) and any finite field extension `L / K` of odd degree, scalar extension
`PolarWittGroup.baseChange K L : PolarWittGroup K →+ PolarWittGroup L` is injective. -/
theorem PolarWittGroup.baseChange_injective_of_odd_finrank
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    (hodd : Odd (Module.finrank K L)) :
    Function.Injective (PolarWittGroup.baseChange K L) := by
  refine (injective_iff_map_eq_zero _).mpr fun w hw ↦ ?_
  obtain ⟨n, Q, hQ, hAni, rfl⟩ := exists_anisotropic_polarWittClass_eq w
  rw [PolarWittGroup.baseChange_polarWittClass] at hw
  have hNL : (QuadraticForm.charFreeBaseChange L Q).IsNeutral :=
    (polarWittClass_eq_zero_iff (isPolarRegular_charFreeBaseChange hQ)).mp hw
  have hAniL : (QuadraticForm.charFreeBaseChange L Q).Anisotropic :=
    (QuadraticForm.anisotropic_charFreeBaseChange_iff_of_odd_finrank (L := L) hodd).mpr hAni
  have hdimL : Module.finrank L (L ⊗[K] (Fin n → K)) = 0 :=
    finrank_eq_zero_of_anisotropic_of_isNeutral hAniL hNL
  rw [Module.finrank_baseChange, Module.finrank_fin_fun] at hdimL
  subst hdimL
  exact (polarWittClass_eq_zero_iff hQ).mpr (isNeutral_of_subsingleton Q)

end PolarWittBaseChange

/-! ### 3. Equivalence with `TauCeti.WittRing K` and Characteristic-`2` Torsion -/

section ComparisonAndCharTwo

universe u

private theorem formClass_polarHyperbolicPlane (K : Type u) [Field K] [Invertible (2 : K)] :
    TauCeti.formClass (polarHyperbolicPlane K)
      (isPolarRegular_iff_nondegenerate.mp (isPolarRegular_polarHyperbolicPlane K)) =
      TauCeti.hyperbolicClass K := by
  rw [← TauCeti.formClass_hyperbolicPlane, TauCeti.formClass_eq_iff]
  exact equivalent_polarHyperbolicPlane_hyperbolicPlane

private theorem wittClass_pi_polarHyperbolicPlane (K : Type u) [Field K] [Invertible (2 : K)]
    (k : ℕ) (hReg : (QuadraticMap.pi fun _ : Fin k ↦ polarHyperbolicPlane K).Nondegenerate) :
    TauCeti.wittClass
      (TauCeti.formClass (QuadraticMap.pi fun _ : Fin k ↦ polarHyperbolicPlane K) hReg) = 0 := by
  induction k with
  | zero =>
    have hzero : TauCeti.formClass
        (QuadraticMap.pi fun _ : Fin 0 ↦ polarHyperbolicPlane K) hReg = 0 :=
      (TauCeti.formClass_eq_zero_iff _ _).mpr (Module.finrank_zero_iff.mpr inferInstance)
    rw [hzero, map_zero]
  | succ k ihk =>
    have hRegK : (QuadraticMap.pi fun _ : Fin k ↦ polarHyperbolicPlane K).Nondegenerate :=
      isPolarRegular_iff_nondegenerate.mp
        (isNeutral_iff_exists_pi_polarHyperbolicPlane.mpr ⟨k, QuadraticMap.Equivalent.refl _⟩).1
    let eCons := QuadraticMap.IsometryEquiv.consPi
      (fun _ : Fin (k + 1) ↦ polarHyperbolicPlane K)
    have hfc : TauCeti.formClass
        (QuadraticMap.pi fun _ : Fin (k + 1) ↦ polarHyperbolicPlane K) hReg =
        TauCeti.formClass (polarHyperbolicPlane K)
          (isPolarRegular_iff_nondegenerate.mp (isPolarRegular_polarHyperbolicPlane K)) +
        TauCeti.formClass (QuadraticMap.pi fun _ : Fin k ↦ polarHyperbolicPlane K) hRegK := by
      rw [← TauCeti.formClass_prod, TauCeti.formClass_eq_iff]
      exact ⟨eCons.symm⟩
    rw [hfc, map_add, formClass_polarHyperbolicPlane, TauCeti.wittClass_hyperbolicClass, zero_add,
      ihk hRegK]

private theorem isNeutral_presentedForm_hyperbolicPresentation (K : Type u) [Field K]
    [Invertible (2 : K)] (m : ℕ) :
    (TauCeti.presentedForm (TauCeti.hyperbolicPresentation K m)).IsNeutral := by
  induction m with
  | zero =>
    have hfc0 : TauCeti.formClass (TauCeti.presentedForm (TauCeti.hyperbolicPresentation K 0))
        (TauCeti.nondegenerate_presentedForm _) = 0 := by
      rw [TauCeti.formClass_presentedForm, TauCeti.mk_hyperbolicPresentation, zero_nsmul]
    rw [TauCeti.formClass_eq_zero_iff] at hfc0
    have : Subsingleton (Fin (TauCeti.hyperbolicPresentation K 0).1 → K) :=
      Module.finrank_zero_iff.mp hfc0
    exact isNeutral_of_subsingleton _
  | succ m ihm =>
    let pM := TauCeti.hyperbolicPresentation K m
    let pM1 := TauCeti.hyperbolicPresentation K (m + 1)
    have hndProd : ((polarHyperbolicPlane K).prod (TauCeti.presentedForm pM)).Nondegenerate :=
      isPolarRegular_iff_nondegenerate.mp
        ((isPolarRegular_polarHyperbolicPlane K).prod
          (isPolarRegular_iff_nondegenerate.mpr (TauCeti.nondegenerate_presentedForm pM)))
    have hfc1 : TauCeti.formClass (TauCeti.presentedForm pM1)
        (TauCeti.nondegenerate_presentedForm pM1) =
        TauCeti.formClass
          ((polarHyperbolicPlane K).prod (TauCeti.presentedForm pM)) hndProd := by
      rw [TauCeti.formClass_presentedForm, TauCeti.mk_hyperbolicPresentation, succ_nsmul',
        TauCeti.formClass_prod (polarHyperbolicPlane K)
          (isPolarRegular_iff_nondegenerate.mp (isPolarRegular_polarHyperbolicPlane K))
          (TauCeti.presentedForm pM) (TauCeti.nondegenerate_presentedForm pM),
        formClass_polarHyperbolicPlane, TauCeti.formClass_presentedForm,
        TauCeti.mk_hyperbolicPresentation]
    exact ((TauCeti.formClass_eq_iff _ _ _ _).mp hfc1).isNeutral_iff.mpr
      ((isNeutral_polarHyperbolicPlane K).prod ihm)

/-- When `[Invertible (2 : K)]`, a finite-dimensional regular quadratic form `Q` is neutral if and
only if `TauCeti.wittClass (TauCeti.formClass Q _) = 0` in `TauCeti.WittRing K`. -/
theorem isNeutral_iff_wittClass_eq_zero {K : Type u} [Field K] [Invertible (2 : K)]
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (Q : QuadraticForm K V) (hQ : Q.IsPolarRegular) :
    Q.IsNeutral ↔
      TauCeti.wittClass (TauCeti.formClass Q (isPolarRegular_iff_nondegenerate.mp hQ)) = 0 := by
  let hQ' := isPolarRegular_iff_nondegenerate.mp hQ
  constructor
  · intro hN
    obtain ⟨m, ⟨e⟩⟩ := isNeutral_iff_exists_pi_polarHyperbolicPlane.mp hN
    have hPiReg : (QuadraticMap.pi fun _ : Fin m ↦ polarHyperbolicPlane K).Nondegenerate :=
      isPolarRegular_iff_nondegenerate.mp
        (isNeutral_iff_exists_pi_polarHyperbolicPlane.mpr ⟨m, QuadraticMap.Equivalent.refl _⟩).1
    have hfc_eq : TauCeti.formClass Q hQ' =
        TauCeti.formClass (QuadraticMap.pi fun _ : Fin m ↦ polarHyperbolicPlane K) hPiReg :=
      (TauCeti.formClass_eq_iff _ _ _ _).mpr ⟨e⟩
    rw [hfc_eq, wittClass_pi_polarHyperbolicPlane]
  · intro hw0
    rw [TauCeti.wittClass_eq_zero_iff] at hw0
    have hdecomp := TauCeti.RegularFormClass.wittDecomposition (TauCeti.formClass Q hQ')
    rw [hw0, add_zero] at hdecomp
    let pM0 := TauCeti.hyperbolicPresentation K
      (TauCeti.RegularFormClass.wittIndex (TauCeti.formClass Q hQ'))
    have hpM0 : TauCeti.formClass (TauCeti.presentedForm pM0)
        (TauCeti.nondegenerate_presentedForm pM0) =
        TauCeti.RegularFormClass.wittIndex (TauCeti.formClass Q hQ') •
          TauCeti.hyperbolicClass K := by
      rw [TauCeti.formClass_presentedForm, TauCeti.mk_hyperbolicPresentation]
    have hEqQ : Q.Equivalent (TauCeti.presentedForm pM0) :=
      (TauCeti.formClass_eq_iff _ _ _ _).mp (hdecomp.trans hpM0.symm)
    exact hEqQ.isNeutral_iff.mpr (isNeutral_presentedForm_hyperbolicPresentation K _)

/-- Additive homomorphism `PolarWittGroup K →+ TauCeti.WittRing K` when `[Invertible (2 : K)]`. -/
@[expose] def polarWittToWittRingHom (K : Type u) [Field K] [Invertible (2 : K)] :
    PolarWittGroup K →+ TauCeti.WittRing K where
  toFun := Quotient.lift
    (fun p : PolarRegularPresentation K ↦
      TauCeti.wittClass (TauCeti.formClass p.2.val
          (isPolarRegular_iff_nondegenerate.mp p.2.property)))
    fun p q hpq ↦ by
      have hRegP := isPolarRegular_iff_nondegenerate.mp p.2.property
      have hRegNegQ := isPolarRegular_iff_nondegenerate.mp q.2.property.neg
      have hRegQ := isPolarRegular_iff_nondegenerate.mp q.2.property
      have h0 := (isNeutral_iff_wittClass_eq_zero (p.2.val.prod (-q.2.val)) hpq.1).mp hpq
      rw [TauCeti.formClass_prod p.2.val hRegP (-q.2.val) hRegNegQ, map_add] at h0
      have hneg_q : TauCeti.wittClass (TauCeti.formClass (-q.2.val) hRegNegQ) =
          -TauCeti.wittClass (TauCeti.formClass q.2.val hRegQ) := by
        rw [eq_neg_iff_add_eq_zero, add_comm, ← map_add,
          ← TauCeti.formClass_prod q.2.val hRegQ (-q.2.val) hRegNegQ]
        exact (isNeutral_iff_wittClass_eq_zero (q.2.val.prod (-q.2.val))
            (q.2.property.prod q.2.property.neg)).mp
          (isNeutral_prod_neg q.2.property)
      rw [hneg_q] at h0
      exact sub_eq_zero.mp (by rwa [sub_eq_add_neg])
  map_zero' := by
    change TauCeti.wittClass (TauCeti.formClass (PolarRegularPresentation.zero K).2.val _) = 0
    have hz : TauCeti.formClass (PolarRegularPresentation.zero K).2.val
        (isPolarRegular_iff_nondegenerate.mp (PolarRegularPresentation.zero K).2.property) = 0 :=
      (TauCeti.formClass_eq_zero_iff _ _).mpr (Module.finrank_fin_fun K)
    rw [hz, map_zero]
  map_add' a b := Quotient.inductionOn₂ a b fun p q ↦ by
    change TauCeti.wittClass (TauCeti.formClass (p.add q).2.val _) =
      TauCeti.wittClass (TauCeti.formClass p.2.val _) +
        TauCeti.wittClass (TauCeti.formClass q.2.val _)
    have hfc : TauCeti.formClass (p.add q).2.val
        (isPolarRegular_iff_nondegenerate.mp (p.add q).2.property) =
        TauCeti.formClass p.2.val (isPolarRegular_iff_nondegenerate.mp p.2.property) +
          TauCeti.formClass q.2.val (isPolarRegular_iff_nondegenerate.mp q.2.property) := by
      rw [← TauCeti.formClass_prod, TauCeti.formClass_eq_iff]
      exact ⟨(p.addIsometryEquiv q).symm⟩
    rw [hfc, map_add]

/-- Evaluation of `polarWittToWittRingHom K` on a quotient class. -/
@[simp]
theorem polarWittToWittRingHom_mk {K : Type u} [Field K] [Invertible (2 : K)]
    (p : PolarRegularPresentation K) :
    polarWittToWittRingHom K (Quotient.mk (polarWittSetoid K) p) =
      TauCeti.wittClass (TauCeti.formClass p.2.val
          (isPolarRegular_iff_nondegenerate.mp p.2.property)) :=
  rfl

/-- **Canonical additive isomorphism `PolarWittGroup K ≃+ TauCeti.WittRing K`** when
`[Invertible (2 : K)]`. -/
@[expose] def polarWittAddEquivWittRing (K : Type u) [Field K] [Invertible (2 : K)] :
    PolarWittGroup K ≃+ TauCeti.WittRing K := by
  refine AddEquiv.ofBijective (polarWittToWittRingHom K) ⟨?_, ?_⟩
  · refine (injective_iff_map_eq_zero _).mpr fun w hw ↦ ?_
    induction w using Quotient.inductionOn with
    | h p =>
      rw [← polarWittClass_presentation p, polarWittClass_eq_zero_iff]
      exact (isNeutral_iff_wittClass_eq_zero p.2.val p.2.property).mpr hw
  · intro y
    obtain ⟨c, rfl⟩ := TauCeti.wittClass_surjective y
    induction c using Quotient.inductionOn with
    | h p =>
      let hp : (TauCeti.presentedForm p).IsPolarRegular :=
        isPolarRegular_iff_nondegenerate.mpr (TauCeti.nondegenerate_presentedForm p)
      refine ⟨Quotient.mk (polarWittSetoid K) ⟨p.1, ⟨TauCeti.presentedForm p, hp⟩⟩, ?_⟩
      rw [polarWittToWittRingHom_mk, TauCeti.formClass_presentedForm]

/-- `polarWittAddEquivWittRing K` maps `polarWittClass Q hQ` to its classical Witt class in
`TauCeti.WittRing K`. -/
@[simp]
theorem polarWittAddEquivWittRing_polarWittClass {K : Type u} [Field K] [Invertible (2 : K)]
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (Q : QuadraticForm K V) (hQ : Q.IsPolarRegular) :
    polarWittAddEquivWittRing K (polarWittClass Q hQ) =
      TauCeti.wittClass (TauCeti.formClass Q (isPolarRegular_iff_nondegenerate.mp hQ)) := by
  let p := (exists_polarRegularPresentation_isometryEquiv Q hQ).choose
  let e : Q.IsometryEquiv p.2.val :=
    (exists_polarRegularPresentation_isometryEquiv Q hQ).choose_spec.some
  change polarWittToWittRingHom K (Quotient.mk (polarWittSetoid K) p) = _
  rw [polarWittToWittRingHom_mk, (TauCeti.formClass_eq_iff _ _ _ _).mpr ⟨e.symm⟩]

/-- **Exponent `2` of `PolarWittGroup K` in characteristic `2`** (Baeza / EKM): over any field `K`
of characteristic `2`, every element of `PolarWittGroup K` satisfies `2 • w = 0`, because `-Q = Q`
and `Q ⊥ (-Q)` is unconditionally neutral. -/
theorem two_nsmul_polarWittGroup_eq_zero {K : Type u} [Field K] [CharP K 2]
    (w : PolarWittGroup K) : 2 • w = 0 := by
  induction w using Quotient.inductionOn with
  | h p =>
    rw [← polarWittClass_presentation p, two_nsmul, ← polarWittClass_prod p.2.property p.2.property]
    refine (polarWittClass_eq_zero_iff (p.2.property.prod p.2.property)).mpr ?_
    have hneg : -p.2.val = p.2.val := by ext x; exact CharTwo.neg_eq _
    simpa [hneg] using isNeutral_prod_neg p.2.property

/-- Every Witt class `[Q] ∈ PolarWittGroup K` has order dividing `2` when `[CharP K 2]`. -/
theorem two_nsmul_polarWittClass_eq_zero_of_charTwo {K : Type u} [Field K] [CharP K 2]
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (Q : QuadraticForm K V) (hQ : Q.IsPolarRegular) :
    2 • polarWittClass Q hQ = 0 :=
  two_nsmul_polarWittGroup_eq_zero (polarWittClass Q hQ)

/-- The characteristic-`2` norm-one plane `Q(x) = x 0 ^ 2 + x 0 * x 1 + x 1 ^ 2` on
`Fin 2 → ZMod 2`. -/
@[expose] def charTwoNormOnePlane : QuadraticForm (ZMod 2) (Fin 2 → ZMod 2) :=
  QuadraticMap.ofPolar (fun x ↦ x 0 ^ 2 + x 0 * x 1 + x 1 ^ 2)
    (fun a x ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun x x' y ↦ by simp only [polar, Pi.add_apply]; ring)
    (fun a x y ↦ by simp only [polar, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring)

/-- Evaluation formula for `charTwoNormOnePlane`. -/
@[simp]
theorem charTwoNormOnePlane_apply (x : Fin 2 → ZMod 2) :
    charTwoNormOnePlane x = x 0 ^ 2 + x 0 * x 1 + x 1 ^ 2 := rfl

/-- `charTwoNormOnePlane` is polar-regular over `ZMod 2`. -/
theorem isPolarRegular_charTwoNormOnePlane : charTwoNormOnePlane.IsPolarRegular := by
  have hpol : ∀ x y : Fin 2 → ZMod 2,
      polar charTwoNormOnePlane x y = x 0 * y 1 + y 0 * x 1 := fun x y ↦ by
    have h0 : (x 0 + y 0) ^ 2 - x 0 ^ 2 - y 0 ^ 2 = 0 := by
      have := CharTwo.add_sq (x 0) (y 0); linear_combination this
    have h1 : (x 1 + y 1) ^ 2 - x 1 ^ 2 - y 1 ^ 2 = 0 := by
      have := CharTwo.add_sq (x 1) (y 1); linear_combination this
    simp only [polar, charTwoNormOnePlane_apply, Pi.add_apply]
    linear_combination h0 + h1
  have hsep : charTwoNormOnePlane.polarBilin.SeparatingLeft := by
    intro x hx
    have hx0 : x 0 = 0 := by
      have := hx ![0, 1]
      rw [polarBilin_apply_apply, hpol] at this
      simpa using this
    have hx1 : x 1 = 0 := by
      have := hx ![1, 0]
      rw [polarBilin_apply_apply, hpol] at this
      simpa using this
    ext i; fin_cases i <;> assumption
  exact (LinearMap.IsRefl.nondegenerate_iff_separatingLeft
    charTwoNormOnePlane.isSymm_polarBilin.isRefl).mpr hsep

/-- `charTwoNormOnePlane` is anisotropic over `ZMod 2` (it evaluates to `1` on all three nonzero
vectors of `(ZMod 2)^2`). -/
theorem anisotropic_charTwoNormOnePlane : charTwoNormOnePlane.Anisotropic := by
  have hdec : ∀ a b : ZMod 2, a ^ 2 + a * b + b ^ 2 = 0 → a = 0 ∧ b = 0 := by decide
  intro x hx
  have h01 := hdec (x 0) (x 1) hx
  ext i; fin_cases i
  · exact h01.1
  · exact h01.2

/-- `charTwoNormOnePlane` is not neutral, so its class in `PolarWittGroup (ZMod 2)` is nonzero. -/
theorem polarWittClass_charTwoNormOnePlane_ne_zero :
    polarWittClass charTwoNormOnePlane isPolarRegular_charTwoNormOnePlane ≠ 0 := by
  intro h0
  have hN := (polarWittClass_eq_zero_iff isPolarRegular_charTwoNormOnePlane).mp h0
  have hdim := finrank_eq_zero_of_anisotropic_of_isNeutral anisotropic_charTwoNormOnePlane hN
  rw [Module.finrank_fin_fun] at hdim
  omega

/-- Characteristic-`2` nontriviality: `PolarWittGroup (ZMod 2)` is nontrivial. -/
instance nontrivial_polarWittGroup_zmod_two : Nontrivial (PolarWittGroup (ZMod 2)) :=
  ⟨⟨polarWittClass charTwoNormOnePlane isPolarRegular_charTwoNormOnePlane, 0,
    polarWittClass_charTwoNormOnePlane_ne_zero⟩⟩

end ComparisonAndCharTwo

end QuadraticForm
