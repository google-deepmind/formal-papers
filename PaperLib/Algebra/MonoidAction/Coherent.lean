module

public import PaperLib.Algebra.MonoidAction.Free
public import Mathlib.GroupTheory.Finiteness

/-!
# Coherent Monoids, Annihilator Congruences, and Gould's Characterization

This module develops left and right annihilator congruences of elements in monoid acts
(`MulAction.annihilatorCon`, `MulAction.rightAnnihilatorCon`), finite-presentation permanence under
finitely generated quotients, binary amalgamations, and sub-act unions, left and right coherent
monoids (`Monoid.IsLeftCoherent`, `Monoid.IsRightCoherent`), universe-polymorphic sub-act
elimination, Gould's four-way characterization of coherent monoids (`Monoid.isLeftCoherent_tfae`,
`Monoid.isRightCoherent_tfae`), monoid-isomorphism invariance and commutative left-right symmetry,
coherency of finite monoids and groups (`Monoid.isLeftCoherent_of_finite`,
`Monoid.isRightCoherent_of_finite`, `Group.isLeftCoherent`, `Group.isRightCoherent`), and
`[Nontrivial]` witnesses separating coherent and non-coherent commutative monoids
(`Monoid.AdjoinNilZero`, `Monoid.exists_commMonoid_not_isRightCoherent`).

## Main declarations

- **Annihilator congruences**: `MulAction.annihilatorCon`, `MulAction.annihilatorCon_mk'_rel`,
  `MulAction.quotientAnnihilatorConEquivClosure`,
  `MulAction.finitePresentation_closure_singleton_iff`, `MulAction.rightAnnihilatorCon`,
  `MulAction.rightAnnihilatorCon_mk'_rel`, `MulAction.congr_opMulActionEquiv_rightAnnihilatorCon`,
  `MulAction.quotientRightAnnihilatorConEquivClosure`, `MulAction.rightAnnihilatorCon_fg_iff`,
  `MulAction.finitePresentation_rightClosure_singleton_iff`.
- **Quotient and pushout finite presentation**: `MulAction.FinitePresentation.quotient_of_fg`,
  `MulAction.Amalgam.finitePresentation`, `SubMulAction.infInclLeft`, `SubMulAction.infInclRight`,
  `SubMulAction.amalgamInfEquivSup`, `SubMulAction.finitePresentation_sup_of_fg_inf`.
- **Coherent monoids & Gould's TFAE**: `Monoid.IsLeftCoherent`, `Monoid.IsRightCoherent`,
  `Monoid.isLeftCoherent_iff`, `Monoid.isRightCoherent_iff`,
  `Monoid.IsLeftCoherent.finitePresentation_subact`,
  `Monoid.IsRightCoherent.finitePresentation_subact`,
  `MulAction.forall_fg_subact_finitePresentation_iff`,
  `MulAction.forall_fg_rightSubact_finitePresentation_iff`, `Monoid.isLeftCoherent_tfae`,
  `Monoid.isRightCoherent_tfae`, `Monoid.isLeftCoherent_iff_forall_finite_freeAct`,
  `Monoid.isRightCoherent_iff_forall_finite_freeRightAct`, `MulEquiv.isLeftCoherent_iff`,
  `MulEquiv.isRightCoherent_iff`, `Monoid.isRightCoherent_iff_isLeftCoherent`.
- **Coherent classes & witnesses**: `Monoid.isLeftCoherent_of_finite`,
  `Monoid.isRightCoherent_of_finite`, `Group.smulConOrderIsoSubgroup`, `Group.fg_smulCon_iff`,
  `Group.isLeftCoherent`, `Group.isRightCoherent`, `Monoid.isRightCoherent_zmod_two`,
  `Monoid.isRightCoherent_multiplicative_int`,
  `Monoid.isRightCoherent_and_not_fg_multiplicative_rat`, `Monoid.AdjoinNilZero`,
  `Monoid.AdjoinNilZero.not_isRightCoherent_of_not_fg`,
  `Monoid.not_isRightCoherent_adjoinNilZero_multiplicative_rat`,
  `Monoid.exists_commMonoid_not_isRightCoherent`.

## References

* Yang Dandan, Victoria Gould, *Coherency for monoids and purity for their acts*,
  arXiv:2209.01915 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section
open PaperLib
open scoped PaperLib.MulActionEquiv
universe u v w

/-! ### 1. Left and Right Annihilator Congruences -/

namespace MulAction
section LeftAnnihilator
variable {S A : Type*} [Monoid S] [MulAction S A]

variable (S) in
/-- The **annihilator congruence** of an element `a : A` in a left `S`-act, defined as the kernel
congruence `SMulCon.ker (MulAction.orbitHom S a)` on the regular left `S`-act `S`, relating `u` and
`v` iff `u • a = v • a`. -/
def annihilatorCon (a : A) : SMulCon S S := SMulCon.ker (orbitHom S a)
variable (S) in
/-- Definitional unfolding of `MulAction.annihilatorCon`. -/
theorem annihilatorCon_def (a : A) : annihilatorCon S a = SMulCon.ker (orbitHom S a) := rfl
/-- `MulAction.annihilatorCon S a` relates `u` and `v` iff `u • a = v • a`. -/
@[simp, grind =] theorem annihilatorCon_rel (a : A) (u v : S) :
    annihilatorCon S a u v ↔ u • a = v • a := Iff.rfl
/-- In a quotient act `ρ.Quotient`, `annihilatorCon S (ρ.mk' m)` relates `u` and `v` iff `ρ`
relates `u • m` and `v • m`. -/
theorem annihilatorCon_mk'_rel {M : Type*} [MulAction S M] (ρ : SMulCon S M) (m : M) (u v : S) :
    annihilatorCon S (ρ.mk' m) u v ↔ ρ (u • m) (v • m) := by
  rw [annihilatorCon_rel, ← map_smul, ← map_smul, ρ.eq_iff]
variable (S) in
/-- **Monogenic Orbit-Stabilizer Quotient Equivalence**: `(annihilatorCon S a).Quotient` is
`S`-equivariantly isomorphic to the monogenic sub-act `SubMulAction.closure S {a}` via
`[u] ↦ u • a`. -/
noncomputable def quotientAnnihilatorConEquivClosure (a : A) :
    (annihilatorCon S a).Quotient ≃[S] SubMulAction.closure S ({a} : Set A) :=
  MulActionEquiv.ofBijective
    ((annihilatorCon S a).lift
      (SubMulAction.codRestrict (SubMulAction.closure S {a}) (orbitHom S a) fun s ↦
        SubMulAction.mem_closure_singleton_iff.mpr ⟨s, rfl⟩)
      fun _ _ h ↦ Subtype.ext h)
    ⟨fun q₁ q₂ ↦ SMulCon.Quotient.inductionOn₂ q₁ q₂ fun _ _ h ↦
        (annihilatorCon S a).eq_iff.mpr (congrArg Subtype.val h),
     fun ⟨_, hx⟩ ↦ let ⟨s, hs⟩ := SubMulAction.mem_closure_singleton_iff.mp hx
       ⟨(annihilatorCon S a).mk' s, Subtype.ext hs⟩⟩
variable (S) in
/-- Definitional unfolding of `MulAction.quotientAnnihilatorConEquivClosure`. -/
theorem quotientAnnihilatorConEquivClosure_def (a : A) :
    (quotientAnnihilatorConEquivClosure S a).toMulActionHom =
      (annihilatorCon S a).lift
        (SubMulAction.codRestrict (SubMulAction.closure S {a}) (orbitHom S a) fun s ↦
          SubMulAction.mem_closure_singleton_iff.mpr ⟨s, rfl⟩)
        (fun _ _ h ↦ Subtype.ext h) := rfl
/-- Evaluating `quotientAnnihilatorConEquivClosure S a` on `(annihilatorCon S a).mk' s` yields
`s • a` in `A`. -/
@[simp, grind =] theorem coe_quotientAnnihilatorConEquivClosure_mk' (a : A) (s : S) :
    (quotientAnnihilatorConEquivClosure S a ((annihilatorCon S a).mk' s) : A) = s • a := rfl
/-- A monogenic sub-act `SubMulAction.closure S {a}` is finitely presented over `S` if and only if
its annihilator congruence `annihilatorCon S a` is finitely generated. -/
theorem finitePresentation_closure_singleton_iff (a : A) :
    FinitePresentation S (SubMulAction.closure S ({a} : Set A)) ↔ (annihilatorCon S a).FG := by
  let e := quotientAnnihilatorConEquivClosure S a
  exact ⟨fun h ↦ (finitePresentation_quotient_self_iff (annihilatorCon S a)).mp
      (h.of_equiv e.symm),
    fun h ↦ ((finitePresentation_quotient_self_iff (annihilatorCon S a)).mpr h).of_equiv e⟩

end LeftAnnihilator
section RightAnnihilator
variable {S A : Type*} [Monoid S] [MulAction Sᵐᵒᵖ A]

variable (S) in
/-- The **right annihilator congruence** of an element `a : A` in a right `S`-act
(`[MulAction Sᵐᵒᵖ A]`), defined as `SMulCon.ker (MulAction.rightOrbitHom a)` on the regular right
`S`-act `S`, relating `u` and `v` iff `MulOpposite.op u • a = MulOpposite.op v • a`. -/
def rightAnnihilatorCon (a : A) : SMulCon Sᵐᵒᵖ S := SMulCon.ker (rightOrbitHom a)
variable (S) in
/-- Definitional unfolding of `MulAction.rightAnnihilatorCon`. -/
theorem rightAnnihilatorCon_def (a : A) : rightAnnihilatorCon S a = SMulCon.ker (rightOrbitHom a) :=
  rfl
/-- `MulAction.rightAnnihilatorCon S a` relates `u` and `v` iff
`MulOpposite.op u • a = MulOpposite.op v • a`. -/
@[simp, grind =] theorem rightAnnihilatorCon_rel (a : A) (u v : S) :
    rightAnnihilatorCon S a u v ↔ MulOpposite.op u • a = MulOpposite.op v • a := Iff.rfl
/-- In a quotient right `S`-act `ρ.Quotient`, `rightAnnihilatorCon S (ρ.mk' m)` relates `u` and `v`
iff `ρ` relates `MulOpposite.op u • m` and `MulOpposite.op v • m`. -/
theorem rightAnnihilatorCon_mk'_rel {M : Type*} [MulAction Sᵐᵒᵖ M] (ρ : SMulCon Sᵐᵒᵖ M) (m : M)
    (u v : S) :
    rightAnnihilatorCon S (ρ.mk' m) u v ↔ ρ (MulOpposite.op u • m) (MulOpposite.op v • m) := by
  rw [rightAnnihilatorCon_rel, ← map_smul, ← map_smul, ρ.eq_iff]
variable (S) in
/-- Transporting `rightAnnihilatorCon S a` along `MulOpposite.opMulActionEquiv S : S ≃[Sᵐᵒᵖ] Sᵐᵒᵖ`
recovers `annihilatorCon Sᵐᵒᵖ a`. -/
@[simp, grind =] theorem congr_opMulActionEquiv_rightAnnihilatorCon (a : A) :
    SMulCon.congr (MulOpposite.opMulActionEquiv S) (rightAnnihilatorCon S a) =
      annihilatorCon Sᵐᵒᵖ a := by ext x y; simp
variable (S) in
/-- **Right Monogenic Orbit-Stabilizer Quotient Equivalence**: `(rightAnnihilatorCon S a).Quotient`
is `Sᵐᵒᵖ`-equivariantly isomorphic to `SubMulAction.closure Sᵐᵒᵖ {a}` via
`[u] ↦ MulOpposite.op u • a`. -/
noncomputable def quotientRightAnnihilatorConEquivClosure (a : A) :
    (rightAnnihilatorCon S a).Quotient ≃[Sᵐᵒᵖ] SubMulAction.closure Sᵐᵒᵖ ({a} : Set A) :=
  MulActionEquiv.ofBijective
    ((rightAnnihilatorCon S a).lift
      (SubMulAction.codRestrict (SubMulAction.closure Sᵐᵒᵖ {a}) (rightOrbitHom a) fun s ↦
        SubMulAction.mem_closure_singleton_iff.mpr ⟨MulOpposite.op s, rfl⟩)
      fun _ _ h ↦ Subtype.ext h)
    ⟨fun q₁ q₂ ↦ SMulCon.Quotient.inductionOn₂ q₁ q₂ fun _ _ h ↦
        (rightAnnihilatorCon S a).eq_iff.mpr (congrArg Subtype.val h),
     fun ⟨_, hx⟩ ↦ let ⟨t, ht⟩ := SubMulAction.mem_closure_singleton_iff.mp hx
       ⟨(rightAnnihilatorCon S a).mk' t.unop, Subtype.ext <| by
         change MulOpposite.op t.unop • a = _; simpa using ht⟩⟩
variable (S) in
/-- Definitional unfolding of `MulAction.quotientRightAnnihilatorConEquivClosure`. -/
theorem quotientRightAnnihilatorConEquivClosure_def (a : A) :
    (quotientRightAnnihilatorConEquivClosure S a).toMulActionHom =
      (rightAnnihilatorCon S a).lift
        (SubMulAction.codRestrict (SubMulAction.closure Sᵐᵒᵖ {a}) (rightOrbitHom a) fun s ↦
          SubMulAction.mem_closure_singleton_iff.mpr ⟨MulOpposite.op s, rfl⟩)
        (fun _ _ h ↦ Subtype.ext h) := rfl
/-- Evaluating `quotientRightAnnihilatorConEquivClosure S a` on `(rightAnnihilatorCon S a).mk' s`
yields `MulOpposite.op s • a` in `A`. -/
@[simp, grind =] theorem coe_quotientRightAnnihilatorConEquivClosure_mk' (a : A) (s : S) :
    (quotientRightAnnihilatorConEquivClosure S a ((rightAnnihilatorCon S a).mk' s) : A) =
      MulOpposite.op s • a := rfl
/-- `rightAnnihilatorCon S a` is finitely generated if and only if `annihilatorCon Sᵐᵒᵖ a` is
finitely generated. -/
theorem rightAnnihilatorCon_fg_iff (a : A) :
    (rightAnnihilatorCon S a).FG ↔ (annihilatorCon Sᵐᵒᵖ a).FG := by
  rw [← congr_opMulActionEquiv_rightAnnihilatorCon S a,
    SMulCon.fg_congr_iff (MulOpposite.opMulActionEquiv S)]
/-- A monogenic right sub-act `SubMulAction.closure Sᵐᵒᵖ {a}` is finitely presented as a right
`S`-act if and only if `rightAnnihilatorCon S a` is finitely generated. -/
theorem finitePresentation_rightClosure_singleton_iff (a : A) :
    FinitePresentation Sᵐᵒᵖ (SubMulAction.closure Sᵐᵒᵖ ({a} : Set A)) ↔
      (rightAnnihilatorCon S a).FG := by
  rw [finitePresentation_closure_singleton_iff, rightAnnihilatorCon_fg_iff]

end RightAnnihilator
end MulAction

/-! ### 2. Finite-Presentation Permanence for Quotients, Pushouts, and Sub-Act Unions -/

namespace MulAction

/-- Quotienting a finitely presented `S`-act `P` by a finitely generated scalar congruence `σ`
yields a finitely presented `S`-act `σ.Quotient`. -/
theorem FinitePresentation.quotient_of_fg {S : Type u} {P : Type v} [Monoid S] [MulAction S P]
    (hP : FinitePresentation S P) {σ : SMulCon S P} (hσ : σ.FG) :
    FinitePresentation S σ.Quotient := by
  obtain ⟨X, hX, π, hπ, hkerπ⟩ :=
    finitePresentation_iff_exists_finite_surjective.{u, v, 0}.mp hP
  rcases hσ with ⟨K, hK, hσ_eq⟩
  have _instK : Finite K := hK.to_subtype
  choose u hu using fun p : K ↦ hπ p.val.1
  choose v hv using fun p : K ↦ hπ p.val.2
  let K' : Set (FreeAct S X × FreeAct S X) := Set.range fun p : K ↦ (u p, v p)
  let c : SMulCon S (FreeAct S X) :=
    SMulCon.ker π ⊔ SMulCon.smulConGen fun w₁ w₂ ↦ (w₁, w₂) ∈ K'
  have hc_fg : c.FG := hkerπ.sup (SMulCon.fg_smulConGen_of_finite (Set.finite_range _))
  have hc_eq : SMulCon.ker (σ.mk'.comp π) = c := by
    refine le_antisymm ?_ (sup_le ?_ ?_)
    · let R : SMulCon S P :=
        { r := fun x y ↦ ∃ w₁ w₂ : FreeAct S X, π w₁ = x ∧ π w₂ = y ∧ c w₁ w₂
          iseqv :=
            ⟨fun x ↦ let ⟨w, hw⟩ := hπ x; ⟨w, w, hw, hw, c.refl w⟩,
             fun ⟨w₁, w₂, hw₁, hw₂, hw⟩ ↦ ⟨w₂, w₁, hw₂, hw₁, c.symm hw⟩,
             fun ⟨w₁, w₂, hw₁, hw₂, h₁₂⟩ ⟨w₂', w₃, hw₂', hw₃, h₂₃⟩ ↦
               ⟨w₁, w₃, hw₁, hw₃, c.trans h₁₂
                 (c.trans ((le_sup_left : SMulCon.ker π ≤ c) (hw₂.trans hw₂'.symm)) h₂₃)⟩⟩
          smul := fun s _ _ ⟨w₁, w₂, hw₁, hw₂, hw⟩ ↦
            ⟨s • w₁, s • w₂, by rw [π.map_smul, hw₁], by rw [π.map_smul, hw₂], c.smul_rel s hw⟩ }
      have hσR : σ ≤ R := by
        rw [hσ_eq]
        exact SMulCon.smulConGen_le.mpr fun x y hxy ↦
          let p : K := ⟨(x, y), hxy⟩
          ⟨u p, v p, hu p, hv p, (le_sup_right : _ ≤ c) (SMulCon.rel_smulConGen_of ⟨p, rfl⟩)⟩
      intro z₁ z₂ hz
      obtain ⟨w₁, w₂, hw₁, hw₂, hcw⟩ := hσR (σ.eq_iff.mp hz)
      exact c.trans ((le_sup_left : SMulCon.ker π ≤ c) hw₁.symm)
        (c.trans hcw ((le_sup_left : SMulCon.ker π ≤ c) hw₂))
    · intro z₁ z₂ hz; change σ.mk' (π z₁) = σ.mk' (π z₂); rw [show π z₁ = π z₂ from hz]
    · refine SMulCon.smulConGen_le.mpr fun _ _ ⟨p, hp⟩ ↦ ?_
      injection hp with hw₁ hw₂; subst hw₁ hw₂
      change σ.mk' (π (u p)) = σ.mk' (π (v p))
      rw [hu p, hv p, σ.eq_iff, hσ_eq]; exact SMulCon.rel_smulConGen_of p.property
  refine finitePresentation_iff_exists_finite_surjective.{u, v, 0}.mpr
    ⟨X, hX, σ.mk'.comp π, σ.mk'_surjective.comp hπ, ?_⟩
  rwa [hc_eq]

private theorem amalgamCon_fg_of_fg {S U A B : Type*} [Monoid S] [MulAction S U] [MulAction S A]
    [MulAction S B] (hU : FG S U) (f : U →[S] A) (g : U →[S] B) :
    (amalgamCon f g).FG := by
  obtain ⟨G₀, hG₀, hgen⟩ := fg_iff_exists_finite_generating_set.mp hU
  let H : Set ((A ⊕ B) × (A ⊕ B)) := (fun u : U ↦ (Sum.inl (f u), Sum.inr (g u))) '' G₀
  refine ⟨H, hG₀.image _, le_antisymm ?_ ?_⟩
  · refine SMulCon.smulConGen_le.mpr fun _ _ ⟨u, hx, hy⟩ ↦ ?_
    subst hx hy
    obtain ⟨u₀, hu₀, s, rfl⟩ := hgen u
    simpa [f.map_smul, g.map_smul] using
      (SMulCon.smulConGen (S := S) fun x y ↦ (x, y) ∈ H).smul_rel s
        (SMulCon.rel_smulConGen_of ⟨u₀, hu₀, rfl⟩)
  · refine SMulCon.smulConGen_le.mpr fun _ _ ⟨u₀, _, hp⟩ ↦ ?_
    injection hp with hx hy; exact SMulCon.rel_smulConGen_of ⟨u₀, hx.symm, hy.symm⟩

/-- **Finite Presentation of Binary Amalgamated Coproducts**: if `A` and `B` are finitely presented
`S`-acts and `U` is a finitely generated `S`-act, then the pushout `Amalgam f g` along any
`f : U →[S] A` and `g : U →[S] B` is finitely presented. -/
theorem Amalgam.finitePresentation {S U A B : Type*} [Monoid S] [MulAction S U] [MulAction S A]
    [MulAction S B] (hA : FinitePresentation S A) (hB : FinitePresentation S B) (hU : FG S U)
    (f : U →[S] A) (g : U →[S] B) : FinitePresentation S (Amalgam f g) :=
  (hA.sum hB).quotient_of_fg (amalgamCon_fg_of_fg hU f g)

end MulAction
namespace SubMulAction
section Pushout
variable {S M : Type*}

/-- Canonical equivariant inclusion `(p ⊓ q : SubMulAction S M) →[S] p`. -/
def infInclLeft [SMul S M] (p q : SubMulAction S M) : (p ⊓ q : SubMulAction S M) →[S] p :=
  ⟨fun x ↦ ⟨x.val, x.property.1⟩, fun _ _ ↦ rfl⟩
/-- Definitional unfolding of `SubMulAction.infInclLeft`. -/
theorem infInclLeft_def [SMul S M] (p q : SubMulAction S M) :
    infInclLeft p q = ⟨fun x ↦ ⟨x.val, x.property.1⟩, fun _ _ ↦ rfl⟩ := rfl
/-- Coercing `infInclLeft p q x` to `M` yields `x.1`. -/
@[simp, grind =] theorem coe_infInclLeft_apply [SMul S M] (p q : SubMulAction S M)
    (x : (p ⊓ q : SubMulAction S M)) : (infInclLeft p q x : M) = x.val := rfl
/-- Canonical equivariant inclusion `(p ⊓ q : SubMulAction S M) →[S] q`. -/
def infInclRight [SMul S M] (p q : SubMulAction S M) : (p ⊓ q : SubMulAction S M) →[S] q :=
  ⟨fun x ↦ ⟨x.val, x.property.2⟩, fun _ _ ↦ rfl⟩
/-- Definitional unfolding of `SubMulAction.infInclRight`. -/
theorem infInclRight_def [SMul S M] (p q : SubMulAction S M) :
    infInclRight p q = ⟨fun x ↦ ⟨x.val, x.property.2⟩, fun _ _ ↦ rfl⟩ := rfl
/-- Coercing `infInclRight p q x` to `M` yields `x.1`. -/
@[simp, grind =] theorem coe_infInclRight_apply [SMul S M] (p q : SubMulAction S M)
    (x : (p ⊓ q : SubMulAction S M)) : (infInclRight p q x : M) = x.val := rfl
/-- **Mayer-Vietoris Pushout Equivalence for Sub-Acts**: for any two sub-acts `p, q` of `M`, the
amalgamated coproduct of `p` and `q` over their intersection `p ⊓ q` is `S`-equivariantly
isomorphic to their union `p ⊔ q`. -/
noncomputable def amalgamInfEquivSup [SMul S M] (p q : SubMulAction S M) :
    MulAction.Amalgam (infInclLeft p q) (infInclRight p q) ≃[S] (p ⊔ q : SubMulAction S M) :=
  MulActionEquiv.ofBijective
    (MulAction.Amalgam.desc
      ⟨fun x ↦ ⟨x.val, Or.inl x.property⟩, fun _ _ ↦ rfl⟩
      ⟨fun y ↦ ⟨y.val, Or.inr y.property⟩, fun _ _ ↦ rfl⟩ rfl)
    ⟨fun w₁ w₂ ↦ w₁.inductionOn
        (fun a₁ ↦ w₂.inductionOn
          (fun a₂ h ↦
            congrArg _ (Subtype.ext (congrArg (Subtype.val : (p ⊔ q : SubMulAction S M) → M) h)))
          (fun b₂ h ↦ by
            have heq : a₁.val = b₂.val := congrArg (Subtype.val : (p ⊔ q : SubMulAction S M) → M) h
            let u : (p ⊓ q : SubMulAction S M) := ⟨a₁.val, a₁.property, heq ▸ b₂.property⟩
            exact (congrArg _ (rfl : infInclLeft p q u = a₁)).symm.trans
              ((MulAction.Amalgam.inl_apply_eq_inr_apply _ _ u).trans
                (congrArg _ (Subtype.ext heq : infInclRight p q u = b₂)))))
        (fun b₁ ↦ w₂.inductionOn
          (fun a₂ h ↦ by
            have heq : b₁.val = a₂.val := congrArg (Subtype.val : (p ⊔ q : SubMulAction S M) → M) h
            let u : (p ⊓ q : SubMulAction S M) := ⟨a₂.val, a₂.property, heq.symm ▸ b₁.property⟩
            exact (congrArg _ (Subtype.ext heq.symm : infInclRight p q u = b₁)).symm.trans
              ((MulAction.Amalgam.inl_apply_eq_inr_apply _ _ u).symm.trans
                (congrArg _ (rfl : infInclLeft p q u = a₂))))
          (fun b₂ h ↦
            congrArg _ (Subtype.ext (congrArg (Subtype.val : (p ⊔ q : SubMulAction S M) → M) h)))),
     fun ⟨z, hz⟩ ↦ hz.elim
       (fun hzp ↦ ⟨MulAction.Amalgam.inl (infInclLeft p q) (infInclRight p q) ⟨z, hzp⟩, rfl⟩)
       (fun hzq ↦ ⟨MulAction.Amalgam.inr (infInclLeft p q) (infInclRight p q) ⟨z, hzq⟩, rfl⟩)⟩
/-- Definitional unfolding of `SubMulAction.amalgamInfEquivSup`. -/
theorem amalgamInfEquivSup_def [SMul S M] (p q : SubMulAction S M) :
    (amalgamInfEquivSup p q).toMulActionHom = MulAction.Amalgam.desc
      ⟨fun x ↦ ⟨x.val, Or.inl x.property⟩, fun _ _ ↦ rfl⟩ ⟨fun y ↦ ⟨y.val, Or.inr y.property⟩, fun
          _ _ ↦ rfl⟩ rfl :=
  rfl
/-- Evaluating `amalgamInfEquivSup p q` on the left pushout leg yields the underlying element. -/
@[simp, grind =] theorem coe_amalgamInfEquivSup_inl [SMul S M] (p q : SubMulAction S M) (x : p) :
    (amalgamInfEquivSup p q (MulAction.Amalgam.inl _ _ x) : M) = x.val := rfl
/-- Evaluating `amalgamInfEquivSup p q` on the right pushout leg yields the underlying element. -/
@[simp, grind =] theorem coe_amalgamInfEquivSup_inr [SMul S M] (p q : SubMulAction S M) (y : q) :
    (amalgamInfEquivSup p q (MulAction.Amalgam.inr _ _ y) : M) = y.val := rfl
/-- If two sub-acts `p, q : SubMulAction S M` are finitely presented and their intersection `p ⊓ q`
is finitely generated, then their union `p ⊔ q` is finitely presented. -/
theorem finitePresentation_sup_of_fg_inf [Monoid S] [MulAction S M] {p q : SubMulAction S M}
    (hp : MulAction.FinitePresentation S p) (hq : MulAction.FinitePresentation S q)
    (hinf : (p ⊓ q).FG) : MulAction.FinitePresentation S (p ⊔ q : SubMulAction S M) :=
  (MulAction.Amalgam.finitePresentation hp hq (fg_iff_mulAction_fg.mp hinf)
    (infInclLeft p q) (infInclRight p q)).of_equiv (amalgamInfEquivSup p q)

end Pushout
end SubMulAction

/-! ### 3. Left and Right Coherent Monoids -/

private def subMulActionMapEquiv {S M N : Type*} [SMul S M] [SMul S N]
    (f : N ≃[S] M) (B : SubMulAction S N) :
    B.map f.toMulActionHom ≃[S] B where
  toFun x := ⟨f.symm x.val, by
    rcases x.property with ⟨b, hb, hbx⟩
    have hex : f.symm x.val = b := by rw [← hbx]; exact f.symm_apply_apply b
    exact hex ▸ hb⟩
  invFun y := ⟨f y.val, y.val, y.property, rfl⟩
  left_inv x := Subtype.ext (f.apply_symm_apply x.val)
  right_inv y := Subtype.ext (f.symm_apply_apply y.val)
  map_smul' s x := Subtype.ext (map_smul f.symm s x.val)

namespace Monoid

/-- A monoid `S` is **left coherent** if every finitely generated sub-act of every finitely
presented left `S`-act is finitely presented. Quantifying over `A : Type u` keeps `IsLeftCoherent`
free of auxiliary universe parameters; see `Monoid.IsLeftCoherent.finitePresentation_subact` for
universe-polymorphic elimination to acts `A : Type v` in any universe. -/
class IsLeftCoherent (S : Type u) [Monoid S] : Prop where
  /-- Every finitely generated sub-act of a finitely presented left `S`-act in `Type u` is
  finitely presented. -/
  finitePresentation_of_fg :
    ∀ {A : Type u} [MulAction S A], MulAction.FinitePresentation S A →
      ∀ ⦃B : SubMulAction S A⦄, B.FG → MulAction.FinitePresentation S B

/-- A monoid `S` is **right coherent** if `Sᵐᵒᵖ` is left coherent, i.e., every finitely generated
sub-act of every finitely presented right `S`-act (`[MulAction Sᵐᵒᵖ A]`) is finitely presented. -/
abbrev IsRightCoherent (S : Type u) [Monoid S] : Prop := IsLeftCoherent Sᵐᵒᵖ

/-- Characterization of `Monoid.IsLeftCoherent S` via sub-acts of finitely presented left `S`-acts
in `Type u`. -/
theorem isLeftCoherent_iff (S : Type u) [Monoid S] :
    IsLeftCoherent S ↔
      ∀ {A : Type u} [MulAction S A], MulAction.FinitePresentation S A →
        ∀ ⦃B : SubMulAction S A⦄, B.FG → MulAction.FinitePresentation S B :=
  ⟨fun h ↦ h.finitePresentation_of_fg, fun h ↦ ⟨h⟩⟩

/-- Characterization of `Monoid.IsRightCoherent S` via sub-acts of finitely presented right `S`-acts
in `Type u`. -/
theorem isRightCoherent_iff (S : Type u) [Monoid S] :
    IsRightCoherent S ↔
      ∀ {A : Type u} [MulAction Sᵐᵒᵖ A], MulAction.FinitePresentation Sᵐᵒᵖ A →
        ∀ ⦃B : SubMulAction Sᵐᵒᵖ A⦄, B.FG → MulAction.FinitePresentation Sᵐᵒᵖ B :=
  isLeftCoherent_iff Sᵐᵒᵖ

/-- **Universe-Polymorphic Sub-Act Elimination (`IsLeftCoherent`)**: over a left coherent monoid
`S : Type u`, every finitely generated sub-act `B` of any finitely presented left `S`-act
`A : Type v` (in an arbitrary universe `v`) is finitely presented. -/
theorem IsLeftCoherent.finitePresentation_subact {S : Type u} {A : Type v} [Monoid S]
    [IsLeftCoherent S] [MulAction S A] (hA : MulAction.FinitePresentation S A)
    {B : SubMulAction S A} (hB : B.FG) : MulAction.FinitePresentation S B := by
  rcases hA with ⟨n, ρ, hρ, ⟨e⟩⟩
  have hQ : MulAction.FinitePresentation S ρ.Quotient := ⟨n, ρ, hρ, ⟨MulActionEquiv.refl S _⟩⟩
  exact (IsLeftCoherent.finitePresentation_of_fg hQ (hB.map e.symm.toMulActionHom)).of_equiv
    (subMulActionMapEquiv e.symm B)

/-- **Universe-Polymorphic Sub-Act Elimination (`IsRightCoherent`)**: over a right coherent monoid
`S : Type u`, every finitely generated sub-act `B` of any finitely presented right `S`-act
`A : Type v` (in an arbitrary universe `v`) is finitely presented. -/
theorem IsRightCoherent.finitePresentation_subact {S : Type u} {A : Type v} [Monoid S]
    [IsRightCoherent S] [MulAction Sᵐᵒᵖ A] (hA : MulAction.FinitePresentation Sᵐᵒᵖ A)
    {B : SubMulAction Sᵐᵒᵖ A} (hB : B.FG) : MulAction.FinitePresentation Sᵐᵒᵖ B :=
  IsLeftCoherent.finitePresentation_subact (S := Sᵐᵒᵖ) hA hB

end Monoid

/-! ### 4. Gould's Orbit-Intersection and Four-Way Coherency Characterizations -/

namespace MulAction
section ActLevelEquivalence

private theorem exists_bool_step :
    ∀ (n : ℕ) (c d : Fin (n + 1) → Bool),
      c 0 = true → (∀ i : Fin n, d i.castSucc = c i.succ) → d (.last n) = false →
      ∃ r : Fin (n + 1), c r = true ∧ d r = false
  | 0, _, _, hc0, _, hd0 => ⟨0, hc0, hd0⟩
  | n + 1, c, d, hc0, hstep, hdn => by
    cases hd0 : d 0 with
    | false => exact ⟨0, hc0, hd0⟩
    | true =>
      have hc1 : (c ∘ Fin.succ) 0 = true := by
        change c (Fin.succ 0) = true; rw [← hstep 0]; exact hd0
      obtain ⟨r, hcr, hdr⟩ := exists_bool_step n (c ∘ Fin.succ) (d ∘ Fin.succ) hc1
        (fun i ↦ hstep i.succ) hdn
      exact ⟨r.succ, hcr, hdr⟩

private theorem map_chain_const {S B : Type*} [Monoid S] [MulAction S B]
    (π : FreeAct S Bool →[S] B) :
    ∀ {n : ℕ} (c d : Fin (n + 1) → FreeAct S Bool) (t : Fin (n + 1) → S),
      (∀ i, π (c i) = π (d i)) →
      (∀ i : Fin n, t i.castSucc • d i.castSucc = t i.succ • c i.succ) →
      ∀ r : Fin (n + 1), π (t r • c r) = π (t 0 • c 0)
  | 0, _, _, _, _, _, r => by rw [Fin.eq_zero r]
  | n + 1, c, d, t, hπ, hstep, r => by
    refine Fin.cases rfl (fun j ↦ ?_) r
    have ih := map_chain_const π (c ∘ Fin.castSucc) (d ∘ Fin.castSucc) (t ∘ Fin.castSucc)
      (fun i ↦ hπ i.castSucc) (fun i ↦ hstep i.castSucc) j
    dsimp only [Function.comp_apply] at ih
    rw [Fin.castSucc_zero] at ih
    rw [← ih, ← hstep j, π.map_smul, ← hπ j.castSucc, ← π.map_smul]

private theorem fg_inf_closure_finset_singleton {S M : Type*} [Monoid S] [MulAction S M]
    (hInt : ∀ m₁ m₂ : M,
      (SubMulAction.closure S ({m₁} : Set M) ⊓ SubMulAction.closure S ({m₂} : Set M)).FG)
    (s : Finset M) (m : M) :
    (SubMulAction.closure S (s : Set M) ⊓ SubMulAction.closure S ({m} : Set M)).FG := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s₀ _ ih =>
    have hsup : SubMulAction.closure S (↑(insert a s₀) : Set M) ⊓
        SubMulAction.closure S ({m} : Set M) =
        (SubMulAction.closure S ({a} : Set M) ⊓ SubMulAction.closure S ({m} : Set M)) ⊔
          (SubMulAction.closure S (s₀ : Set M) ⊓ SubMulAction.closure S ({m} : Set M)) := by
      rw [Finset.coe_insert, Set.insert_eq, SubMulAction.closure_union]
      exact SetLike.coe_injective (Set.union_inter_distrib_right _ _ _)
    rw [hsup]; exact (hInt a m).sup ih

private theorem fg_inf_of_orbit_inf_fg {S M : Type*} [Monoid S] [MulAction S M]
    (hInt : ∀ m₁ m₂ : M,
      (SubMulAction.closure S ({m₁} : Set M) ⊓ SubMulAction.closure S ({m₂} : Set M)).FG)
    {P Q : SubMulAction S M} (hP : P.FG) (hQ : Q.FG) : (P ⊓ Q).FG := by
  classical
  obtain ⟨s, rfl⟩ := SubMulAction.fg_iff.mp hP
  obtain ⟨t, rfl⟩ := SubMulAction.fg_iff.mp hQ
  clear hP hQ
  induction t using Finset.induction_on with
  | empty => simp
  | insert b t₀ _ ih =>
    have hsup : SubMulAction.closure S (s : Set M) ⊓
        SubMulAction.closure S (↑(insert b t₀) : Set M) =
        (SubMulAction.closure S (s : Set M) ⊓ SubMulAction.closure S ({b} : Set M)) ⊔
          (SubMulAction.closure S (s : Set M) ⊓ SubMulAction.closure S (t₀ : Set M)) := by
      rw [Finset.coe_insert, Set.insert_eq, SubMulAction.closure_union]
      exact SetLike.coe_injective (Set.inter_union_distrib_left _ _ _)
    rw [hsup]; exact (fg_inf_closure_finset_singleton hInt s b).sup ih

/-- **Orbit-Intersection and Annihilator Criterion for Sub-Act Finite Presentation**: for any left
`S`-act `M`, every finitely generated sub-act of `M` is finitely presented if and only if for all
`m₁, m₂ : M`, the orbit intersection `closure S {m₁} ⊓ closure S {m₂}` is finitely generated and the
annihilator congruence `annihilatorCon S m₁` is finitely generated. -/
theorem forall_fg_subact_finitePresentation_iff {S M : Type*} [Monoid S] [MulAction S M] :
    (∀ ⦃B : SubMulAction S M⦄, B.FG → FinitePresentation S B) ↔
      ∀ m₁ m₂ : M,
        (SubMulAction.closure S ({m₁} : Set M) ⊓ SubMulAction.closure S ({m₂} : Set M)).FG ∧
          (annihilatorCon S m₁).FG := by
  refine ⟨fun hM m₁ m₂ ↦ ⟨?_, ?_⟩, fun h B hB ↦ ?_⟩
  · let B : SubMulAction S M :=
      SubMulAction.closure S ({m₁} : Set M) ⊔ SubMulAction.closure S ({m₂} : Set M)
    have hB_fp : FinitePresentation S B :=
      hM ((SubMulAction.fg_singleton m₁).sup (SubMulAction.fg_singleton m₂))
    let g : Bool → B
      | true => ⟨m₁, Or.inl (SubMulAction.mem_closure_of_mem rfl)⟩
      | false => ⟨m₂, Or.inr (SubMulAction.mem_closure_of_mem rfl)⟩
    let π : FreeAct S Bool →[S] B := FreeAct.lift g
    have hπ_surj : Function.Surjective π := by
      rintro ⟨x, hx₁ | hx₂⟩
      · obtain ⟨s, rfl⟩ := SubMulAction.mem_closure_singleton_iff.mp hx₁
        exact ⟨⟨true, s⟩, Subtype.ext rfl⟩
      · obtain ⟨s, rfl⟩ := SubMulAction.mem_closure_singleton_iff.mp hx₂
        exact ⟨⟨false, s⟩, Subtype.ext rfl⟩
    obtain ⟨H, hH, hker⟩ := hB_fp.ker_fg π hπ_surj
    let Hsym : Set (FreeAct S Bool × FreeAct S Bool) := H ∪ Prod.swap '' H
    have hHsym_fin : Hsym.Finite := hH.union (hH.image Prod.swap)
    have hHsym_ker : ∀ p ∈ Hsym, π p.1 = π p.2 := by
      rintro ⟨u, v⟩ (huv | ⟨⟨u', v'⟩, hu'v', heq⟩)
      · have hrel : (SMulCon.ker π) u v := by rw [hker]; exact SMulCon.rel_smulConGen_of huv
        exact hrel
      · injection heq with hv hu; subst hv hu
        have hrel : (SMulCon.ker π) u' v' := by rw [hker]; exact SMulCon.rel_smulConGen_of hu'v'
        exact hrel.symm
    let Hcross : Set (FreeAct S Bool × FreeAct S Bool) :=
      {p ∈ Hsym | p.1.var = true ∧ p.2.var = false}
    let G₀ : Set M := (fun p : FreeAct S Bool × FreeAct S Bool ↦ p.1.scalar • m₁) '' Hcross
    refine ⟨G₀, (hHsym_fin.subset (Set.sep_subset _ _)).image _, le_antisymm ?_ ?_⟩
    · intro x ⟨hx₁, hx₂⟩
      obtain ⟨u, rfl⟩ := SubMulAction.mem_closure_singleton_iff.mp hx₁
      obtain ⟨v, hv⟩ := SubMulAction.mem_closure_singleton_iff.mp hx₂
      let w₁ : FreeAct S Bool := ⟨true, u⟩
      let w₂ : FreeAct S Bool := ⟨false, v⟩
      have hw_ker : (SMulCon.ker π) w₁ w₂ := Subtype.ext hv.symm
      rw [hker, SMulCon.smulConGen_rel_iff_exists_chain] at hw_ker
      rcases hw_ker with heq | ⟨n, c, d, t, hrel, hw₁, hstep, hw₂⟩
      · cases congrArg FreeAct.var heq
      · have hc0 : (c 0).var = true := by
          have h := congrArg FreeAct.var hw₁; simpa [w₁] using h.symm
        have hdn : (d (.last n)).var = false := by
          have h := congrArg FreeAct.var hw₂; simpa [w₂] using h
        have hvar_step : ∀ i : Fin n, (d i.castSucc).var = (c i.succ).var :=
          fun i ↦ by simpa using congrArg FreeAct.var (hstep i)
        obtain ⟨r, hcr, hdr⟩ := exists_bool_step n (fun i ↦ (c i).var) (fun i ↦ (d i).var)
          hc0 hvar_step hdn
        have hcr_mem : (c r, d r) ∈ Hcross :=
          ⟨(hrel r).elim Or.inl fun hr ↦ Or.inr ⟨(d r, c r), hr, rfl⟩, hcr, hdr⟩
        have hconst := map_chain_const π c d t
          (fun i ↦ hHsym_ker (c i, d i) ((hrel i).elim Or.inl fun hr ↦ Or.inr ⟨_, hr, rfl⟩))
          hstep r
        rw [← hw₁, π.map_smul] at hconst
        have hval : t r • ((c r).scalar • (g (c r).var).val) = u • m₁ :=
          congrArg Subtype.val hconst
        rw [hcr] at hval
        exact SubMulAction.mem_closure_iff.mpr
          ⟨(c r).scalar • m₁, ⟨(c r, d r), hcr_mem, rfl⟩, t r, hval⟩
    · refine SubMulAction.closure_le.mpr ?_
      rintro _ ⟨⟨u, v⟩, ⟨huv_sym, hu_var, hv_var⟩, rfl⟩
      have heq_val : u.scalar • (g u.var).val = v.scalar • (g v.var).val :=
        congrArg Subtype.val (hHsym_ker (u, v) huv_sym)
      rw [hu_var, hv_var] at heq_val
      exact ⟨SubMulAction.mem_closure_singleton_iff.mpr ⟨u.scalar, rfl⟩,
        SubMulAction.mem_closure_singleton_iff.mpr ⟨v.scalar, heq_val.symm⟩⟩
  · exact (finitePresentation_closure_singleton_iff m₁).mp (hM (SubMulAction.fg_singleton m₁))
  · classical
    obtain ⟨s, rfl⟩ := SubMulAction.fg_iff.mp hB
    clear hB
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.coe_empty, SubMulAction.closure_empty]
      have _instEmpty : IsEmpty (⊥ : SubMulAction S M) := ⟨fun x ↦ x.property⟩
      exact FinitePresentation.of_isEmpty
    | insert a s₀ _ ih =>
      rw [Finset.coe_insert, Set.insert_eq, SubMulAction.closure_union]
      have ha_fp : FinitePresentation S (SubMulAction.closure S ({a} : Set M)) :=
        (finitePresentation_closure_singleton_iff a).mpr (h a a).2
      have hinf_fg :
          (SubMulAction.closure S ({a} : Set M) ⊓ SubMulAction.closure S (s₀ : Set M)).FG := by
        rw [inf_comm]; exact fg_inf_closure_finset_singleton (fun x y ↦ (h x y).1) s₀ a
      exact SubMulAction.finitePresentation_sup_of_fg_inf ha_fp ih hinf_fg

/-- Right-act specialization of `MulAction.forall_fg_subact_finitePresentation_iff`: every finitely
generated sub-act of a right `S`-act `M` is finitely presented iff all binary orbit intersections
and right annihilator congruences in `M` are finitely generated. -/
theorem forall_fg_rightSubact_finitePresentation_iff {S M : Type*} [Monoid S]
    [MulAction Sᵐᵒᵖ M] :
    (∀ ⦃B : SubMulAction Sᵐᵒᵖ M⦄, B.FG → FinitePresentation Sᵐᵒᵖ B) ↔
      ∀ m₁ m₂ : M,
        (SubMulAction.closure Sᵐᵒᵖ ({m₁} : Set M) ⊓
          SubMulAction.closure Sᵐᵒᵖ ({m₂} : Set M)).FG ∧
          (rightAnnihilatorCon S m₁).FG := by
  rw [forall_fg_subact_finitePresentation_iff]
  exact forall₂_congr fun m₁ _ ↦ and_congr_right fun _ ↦ (rightAnnihilatorCon_fg_iff m₁).symm

end ActLevelEquivalence
end MulAction
namespace Monoid
section GouldTFAE

private def HasCoherentOrbits (S M : Type*) [Monoid S] [MulAction S M] : Prop :=
  ∀ m₁ m₂ : M,
    (SubMulAction.closure S ({m₁} : Set M) ⊓ SubMulAction.closure S ({m₂} : Set M)).FG ∧
      (MulAction.annihilatorCon S m₁).FG

private theorem hasCoherentOrbits_of_equiv {S M N : Type*} [Monoid S] [MulAction S M]
    [MulAction S N] (hM : HasCoherentOrbits S M) (e : M ≃[S] N) : HasCoherentOrbits S N := by
  rw [HasCoherentOrbits, ← MulAction.forall_fg_subact_finitePresentation_iff] at hM ⊢
  exact fun B hB ↦ (hM (hB.map e.symm.toMulActionHom)).of_equiv (subMulActionMapEquiv e.symm B)

private theorem hasCoherentOrbits_freeAct {S X : Type*} [Monoid S] (hS : HasCoherentOrbits S S) :
    HasCoherentOrbits S (MulAction.FreeAct S X) := by
  rintro ⟨x, s₁⟩ ⟨y, s₂⟩
  refine ⟨?_, ?_⟩
  · by_cases hxy : x = y
    · subst hxy
      let fx : S →[S] MulAction.FreeAct S X := ⟨fun s ↦ ⟨x, s⟩, fun _ _ ↦ rfl⟩
      have heq : SubMulAction.closure S ({(⟨x, s₁⟩ : MulAction.FreeAct S X)} : Set _) ⊓
          SubMulAction.closure S ({(⟨x, s₂⟩ : MulAction.FreeAct S X)} : Set _) =
          (SubMulAction.closure S ({s₁} : Set S) ⊓
            SubMulAction.closure S ({s₂} : Set S)).map fx := by
        ext ⟨z, r⟩
        change ((⟨z, r⟩ : MulAction.FreeAct S X) ∈ SubMulAction.closure S {(⟨x, s₁⟩ : _)} ∧
          (⟨z, r⟩ : MulAction.FreeAct S X) ∈ SubMulAction.closure S {(⟨x, s₂⟩ : _)}) ↔
          (⟨z, r⟩ : MulAction.FreeAct S X) ∈ SubMulAction.map fx _
        simp only [SubMulAction.mem_closure_singleton_iff, SubMulAction.mem_map,
          MulAction.FreeAct.mk_smul, MulAction.FreeAct.mk.injEq]
        refine ⟨fun ⟨⟨u, hzx, hur⟩, ⟨v, _, hvr⟩⟩ ↦ ?_, fun ⟨w, hmem, hwx⟩ ↦ ?_⟩
        · subst hzx
          exact ⟨r, ⟨SubMulAction.mem_closure_singleton_iff.mpr ⟨u, hur⟩,
            SubMulAction.mem_closure_singleton_iff.mpr ⟨v, hvr⟩⟩, rfl⟩
        · injection hwx with hxz hwr; subst hxz hwr
          obtain ⟨u, huw⟩ := SubMulAction.mem_closure_singleton_iff.mp hmem.1
          obtain ⟨v, hvw⟩ := SubMulAction.mem_closure_singleton_iff.mp hmem.2
          exact ⟨⟨u, rfl, huw⟩, ⟨v, rfl, hvw⟩⟩
      rw [heq]; exact ((hS s₁ s₂).1).map fx
    · have hbot : SubMulAction.closure S ({(⟨x, s₁⟩ : MulAction.FreeAct S X)} : Set _) ⊓
          SubMulAction.closure S ({(⟨y, s₂⟩ : MulAction.FreeAct S X)} : Set _) = ⊥ := by
        ext ⟨z, r⟩
        change ((⟨z, r⟩ : MulAction.FreeAct S X) ∈ SubMulAction.closure S {(⟨x, s₁⟩ : _)} ∧
          (⟨z, r⟩ : MulAction.FreeAct S X) ∈ SubMulAction.closure S {(⟨y, s₂⟩ : _)}) ↔ False
        simp only [SubMulAction.mem_closure_singleton_iff, MulAction.FreeAct.mk_smul,
          MulAction.FreeAct.mk.injEq]
        exact ⟨fun ⟨⟨_, hzx, _⟩, ⟨_, hzy, _⟩⟩ ↦ hxy (hzx.trans hzy.symm), False.elim⟩
      rw [hbot]; exact SubMulAction.fg_bot
  · have hann : MulAction.annihilatorCon S (⟨x, s₁⟩ : MulAction.FreeAct S X) =
        MulAction.annihilatorCon S s₁ := by ext u v; simp [MulAction.FreeAct.ext_iff]
    rw [hann]; exact (hS s₁ s₁).2

private theorem singlePairCon_eq_subact {S N : Type*} [Monoid S] [MulAction S N] (p q : N) :
    let C : SubMulAction S N :=
      SubMulAction.closure S ({p} : Set N) ⊔ SubMulAction.closure S ({q} : Set N)
    let hpC : p ∈ C := Or.inl (SubMulAction.mem_closure_of_mem rfl)
    let hqC : q ∈ C := Or.inr (SubMulAction.mem_closure_of_mem rfl)
    let σC : SMulCon S C := SMulCon.smulConGen fun x y : C ↦ x = ⟨p, hpC⟩ ∧ y = ⟨q, hqC⟩
    ∀ x y : N,
      (SMulCon.smulConGen (S := S) fun a b : N ↦ a = p ∧ b = q) x y ↔
        x = y ∨ ∃ (hx : x ∈ C) (hy : y ∈ C), σC ⟨x, hx⟩ ⟨y, hy⟩ := by
  intro C hpC hqC σC
  let σ : SMulCon S N := SMulCon.smulConGen fun a b : N ↦ a = p ∧ b = q
  let R : SMulCon S N :=
    { r := fun x y ↦ x = y ∨ ∃ (hx : x ∈ C) (hy : y ∈ C), σC ⟨x, hx⟩ ⟨y, hy⟩
      iseqv :=
        ⟨fun _ ↦ Or.inl rfl,
         fun h ↦ h.elim (Or.inl ∘ Eq.symm) fun ⟨hx, hy, hxy⟩ ↦ Or.inr ⟨hy, hx, σC.symm hxy⟩,
         fun h₁ h₂ ↦ h₁.elim (fun e ↦ e ▸ h₂) fun ⟨hx, _, hxy⟩ ↦
           h₂.elim (fun e ↦ e ▸ h₁) fun ⟨_, hz, hyz⟩ ↦ Or.inr ⟨hx, hz, σC.trans hxy hyz⟩⟩
      smul := fun s _ _ h ↦ h.elim (fun e ↦ Or.inl (congrArg (s • ·) e))
        fun ⟨hx, hy, hxy⟩ ↦ Or.inr ⟨C.smul_mem s hx, C.smul_mem s hy, σC.smul_rel s hxy⟩ }
  have hσR : σ = R := le_antisymm
    (SMulCon.smulConGen_le.mpr fun _ _ ⟨hx, hy⟩ ↦ by
      subst hx hy; exact Or.inr ⟨hpC, hqC, SMulCon.rel_smulConGen_of ⟨rfl, rfl⟩⟩)
    (fun x y hxy ↦ hxy.elim (fun e ↦ e ▸ σ.refl x) fun ⟨_, _, hC⟩ ↦
      (SMulCon.smulConGen_le.mpr fun _ _ ⟨hu, hv⟩ ↦ by
        subst hu hv; exact SMulCon.rel_smulConGen_of ⟨rfl, rfl⟩ :
          σC ≤ SMulCon.comap C.subtype σ) hC)
  exact fun x y ↦ SMulCon.ext_iff.mp hσR x y

private theorem singlePairQuotient_inf_eq {S N : Type u} [Monoid S] [MulAction S N]
    {σ : SMulCon S N} {C : SubMulAction S N}
    (hsat_mem : ∀ x : N, σ.mk' x ∈ C.map σ.mk' ↔ x ∈ C)
    (hnotC_eq : ∀ {x y : N}, x ∉ C → (σ x y ↔ x = y)) (a b : N) :
    SubMulAction.closure S ({σ.mk' a} : Set σ.Quotient) ⊓
        SubMulAction.closure S ({σ.mk' b} : Set σ.Quotient) =
      (SubMulAction.closure S ({a} : Set N) ⊓ SubMulAction.closure S ({b} : Set N)).map σ.mk' ⊔
        (SubMulAction.range
            (⟨fun d ↦ ⟨σ.mk' d.val, d.val, d.property.2, rfl⟩, fun _ _ ↦ rfl⟩ :
              ↥(SubMulAction.closure S ({a} : Set N) ⊓ C) →[S] C.map σ.mk') ⊓
          SubMulAction.range
            (⟨fun d ↦ ⟨σ.mk' d.val, d.val, d.property.2, rfl⟩, fun _ _ ↦ rfl⟩ :
              ↥(SubMulAction.closure S ({b} : Set N) ⊓ C) →[S] C.map σ.mk')).map
          (C.map σ.mk').subtype := by
  ext z
  change (z ∈ SubMulAction.closure S {σ.mk' a} ∧ z ∈ SubMulAction.closure S {σ.mk' b}) ↔
    (z ∈ (SubMulAction.closure S {a} ⊓ SubMulAction.closure S {b}).map σ.mk' ∨
      z ∈ (SubMulAction.range
          (⟨fun d ↦ ⟨σ.mk' d.val, d.val, d.property.2, rfl⟩, fun _ _ ↦ rfl⟩ :
            ↥(SubMulAction.closure S {a} ⊓ C) →[S] C.map σ.mk') ⊓
        SubMulAction.range
          (⟨fun d ↦ ⟨σ.mk' d.val, d.val, d.property.2, rfl⟩, fun _ _ ↦ rfl⟩ :
            ↥(SubMulAction.closure S {b} ⊓ C) →[S] C.map σ.mk')).map
        (C.map σ.mk').subtype)
  simp only [SubMulAction.mem_closure_singleton_iff, SubMulAction.mem_map]
  refine ⟨fun ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ ↦ ?_, fun h ↦ ?_⟩
  · rw [← map_smul] at hu hv
    by_cases huaC : u • a ∈ C
    · have hvbC : v • b ∈ C :=
        (hsat_mem (v • b)).mp (by rw [hv, ← hu]; exact (hsat_mem (u • a)).mpr huaC)
      exact Or.inr ⟨⟨z, hu ▸ ⟨u • a, huaC, rfl⟩⟩,
        ⟨⟨⟨u • a, SubMulAction.mem_closure_singleton_iff.mpr ⟨u, rfl⟩, huaC⟩, Subtype.ext hu⟩,
         ⟨⟨v • b, SubMulAction.mem_closure_singleton_iff.mpr ⟨v, rfl⟩, hvbC⟩, Subtype.ext hv⟩⟩,
        rfl⟩
    · have huv_eq : u • a = v • b := (hnotC_eq huaC).mp (σ.eq_iff.mp (hu.trans hv.symm))
      exact Or.inl ⟨u • a, ⟨SubMulAction.mem_closure_singleton_iff.mpr ⟨u, rfl⟩,
        SubMulAction.mem_closure_singleton_iff.mpr ⟨v, huv_eq.symm⟩⟩, hu⟩
  · rcases h with ⟨w, hmemAB, rfl⟩ | ⟨w, ⟨⟨dA, hdA⟩, ⟨dB, hdB⟩⟩, rfl⟩
    · obtain ⟨u, rfl⟩ := SubMulAction.mem_closure_singleton_iff.mp hmemAB.1
      obtain ⟨v, hvw⟩ := SubMulAction.mem_closure_singleton_iff.mp hmemAB.2
      exact ⟨⟨u, map_smul σ.mk' u a⟩, ⟨v, by rw [← map_smul, hvw]⟩⟩
    · obtain ⟨u, hu⟩ := SubMulAction.mem_closure_singleton_iff.mp dA.property.1
      obtain ⟨v, hv⟩ := SubMulAction.mem_closure_singleton_iff.mp dB.property.1
      exact ⟨⟨u, by rw [← map_smul, hu]; exact congrArg Subtype.val hdA⟩,
        ⟨v, by rw [← map_smul, hv]; exact congrArg Subtype.val hdB⟩⟩

private theorem hasCoherentOrbits_singlePairQuotient {S N : Type u} [Monoid S] [MulAction S N]
    (hS : ∀ ⦃τ : SMulCon S S⦄, τ.FG →
      ∀ ⦃B : SubMulAction S τ.Quotient⦄, B.FG → MulAction.FinitePresentation S B)
    (hN : HasCoherentOrbits S N) (p q : N) :
    HasCoherentOrbits S
      (SMulCon.smulConGen (S := S) fun x y : N ↦ x = p ∧ y = q).Quotient := by
  let σ : SMulCon S N := SMulCon.smulConGen fun x y : N ↦ x = p ∧ y = q
  let C : SubMulAction S N :=
    SubMulAction.closure S ({p} : Set N) ⊔ SubMulAction.closure S ({q} : Set N)
  have hpC : p ∈ C := Or.inl (SubMulAction.mem_closure_of_mem rfl)
  have hqC : q ∈ C := Or.inr (SubMulAction.mem_closure_of_mem rfl)
  let σC : SMulCon S C := SMulCon.smulConGen fun x y : C ↦ x = ⟨p, hpC⟩ ∧ y = ⟨q, hqC⟩
  have hσ_iff := singlePairCon_eq_subact (S := S) p q
  have hcomap_eq : SMulCon.comap C.subtype σ = σC := by
    ext ⟨x, hx⟩ ⟨y, hy⟩; change σ x y ↔ σC ⟨x, hx⟩ ⟨y, hy⟩; rw [hσ_iff]
    exact ⟨fun h ↦ h.elim (fun heq ↦ by subst heq; exact σC.refl _) fun ⟨_, _, hxy⟩ ↦ hxy,
      fun h ↦ Or.inr ⟨hx, hy, h⟩⟩
  have hsat_mem : ∀ x : N, σ.mk' x ∈ C.map σ.mk' ↔ x ∈ C := fun x ↦
    ⟨fun ⟨y, hy, hxy⟩ ↦ ((hσ_iff y x).mp (σ.eq_iff.mp hxy)).elim (fun e ↦ e ▸ hy)
       fun ⟨_, hxC, _⟩ ↦ hxC, fun hx ↦ ⟨x, hx, rfl⟩⟩
  have hnotC_eq : ∀ {x y : N}, x ∉ C → (σ x y ↔ x = y) := fun hx ↦ by
    rw [hσ_iff]; exact ⟨fun h ↦ h.elim id fun ⟨hxC, _, _⟩ ↦ False.elim (hx hxC), Or.inl⟩
  have hN_fp := MulAction.forall_fg_subact_finitePresentation_iff.mpr hN
  have hC_fg : C.FG := (SubMulAction.fg_singleton p).sup (SubMulAction.fg_singleton q)
  have hσC_fg : σC.FG :=
    ⟨{(⟨p, hpC⟩, ⟨q, hqC⟩)}, Set.finite_singleton _,
      le_antisymm (SMulCon.smulConGen_mono fun _ _ ⟨hx, hy⟩ ↦ by subst hx hy; rfl)
        (SMulCon.smulConGen_mono fun _ _ h ↦ by injection h with hx hy; exact ⟨hx, hy⟩)⟩
  let Cbar : SubMulAction S σ.Quotient := C.map σ.mk'
  have hCbar_fp : MulAction.FinitePresentation S Cbar := by
    have hq_fp := (hN_fp hC_fg).quotient_of_fg hσC_fg
    rw [← hcomap_eq] at hq_fp
    exact hq_fp.of_equiv (SMulCon.quotientComapSubtypeEquivMapMk' σ C)
  have hCbar_mono : MulAction.IsMonogenic S Cbar := by
    have hpq : σ.mk' p = σ.mk' q := σ.eq_iff.mpr (SMulCon.rel_smulConGen_of ⟨rfl, rfl⟩)
    refine ⟨⟨σ.mk' p, p, hpC, rfl⟩, ?_⟩
    rintro ⟨_, z, hzp | hzq, rfl⟩
    · obtain ⟨s, rfl⟩ := SubMulAction.mem_closure_singleton_iff.mp hzp
      exact ⟨s, Subtype.ext (map_smul σ.mk' s p).symm⟩
    · obtain ⟨s, rfl⟩ := SubMulAction.mem_closure_singleton_iff.mp hzq
      refine ⟨s, Subtype.ext ?_⟩; change s • σ.mk' p = σ.mk' (s • q); rw [hpq, map_smul]
  obtain ⟨τ, ⟨eτ⟩⟩ := ((MulAction.isMonogenic_tfae S Cbar).out 1 3).mp hCbar_mono
  have hτ_fg : τ.FG :=
    (MulAction.finitePresentation_quotient_self_iff τ).mp (hCbar_fp.of_equiv eτ.symm)
  have hCbar_coh : HasCoherentOrbits S Cbar :=
    hasCoherentOrbits_of_equiv
      (MulAction.forall_fg_subact_finitePresentation_iff.mp (hS hτ_fg)) eτ
  have hCbar_sub_fp := MulAction.forall_fg_subact_finitePresentation_iff.mpr hCbar_coh
  let orbC (x : N) : SubMulAction S N := SubMulAction.closure S ({x} : Set N) ⊓ C
  have hOrbC_fg (x : N) : (orbC x).FG :=
    MulAction.fg_inf_of_orbit_inf_fg (fun u v ↦ (hN u v).1) (SubMulAction.fg_singleton x) hC_fg
  let toCbar (x : N) : orbC x →[S] Cbar :=
    ⟨fun d ↦ ⟨σ.mk' d.val, d.val, d.property.2, rfl⟩, fun _ _ ↦ rfl⟩
  have hRange_fg (x : N) : (SubMulAction.range (toCbar x)).FG :=
    SubMulAction.map_top (toCbar x) ▸
      (SubMulAction.fg_iff_mulAction_fg.mp (hOrbC_fg x)).map (toCbar x)
  intro q₁ q₂
  refine SMulCon.Quotient.inductionOn₂ q₁ q₂ fun a b ↦ ⟨?_, ?_⟩
  · have hKAB_fg := MulAction.fg_inf_of_orbit_inf_fg (fun x y ↦ (hCbar_coh x y).1)
      (hRange_fg a) (hRange_fg b)
    rw [singlePairQuotient_inf_eq hsat_mem hnotC_eq a b]
    exact (((hN a b).1).map σ.mk').sup (hKAB_fg.map Cbar.subtype)
  · rw [← MulAction.finitePresentation_closure_singleton_iff]
    let A₁ := SubMulAction.closure S ({a} : Set N)
    let KD := SubMulAction.range (toCbar a)
    let f : orbC a →[S] A₁ := ⟨fun d ↦ ⟨d.val, d.property.1⟩, fun _ _ ↦ rfl⟩
    let g : orbC a →[S] KD := SubMulAction.rangeRestrict (toCbar a)
    have hAmalg_fp := MulAction.Amalgam.finitePresentation
      (hN_fp (SubMulAction.fg_singleton a)) (hCbar_sub_fp (hRange_fg a))
      (SubMulAction.fg_iff_mulAction_fg.mp (hOrbC_fg a)) f g
    let target := SubMulAction.closure S ({σ.mk' a} : Set σ.Quotient)
    let φ : A₁ →[S] target :=
      ⟨fun x ↦ ⟨σ.mk' x.val, by
        obtain ⟨s, hs⟩ := SubMulAction.mem_closure_singleton_iff.mp x.property
        exact SubMulAction.mem_closure_singleton_iff.mpr ⟨s, by rw [← map_smul, hs]⟩⟩,
       fun s x ↦ Subtype.ext (map_smul σ.mk' s x.val)⟩
    let ψ : KD →[S] target :=
      ⟨fun y ↦ ⟨y.val.val, by
        obtain ⟨d, hd⟩ := y.property
        obtain ⟨s, hs⟩ := SubMulAction.mem_closure_singleton_iff.mp d.property.1
        have hy : σ.mk' d.val = y.val.val := congrArg Subtype.val hd
        exact SubMulAction.mem_closure_singleton_iff.mpr ⟨s, by rw [← map_smul, hs, hy]⟩⟩,
       fun _ _ ↦ rfl⟩
    let Φ : MulAction.Amalgam f g →[S] target := MulAction.Amalgam.desc φ ψ rfl
    have hcross : ∀ (x : A₁) (y : KD), σ.mk' x.val = y.val.val →
        MulAction.Amalgam.inl f g x = MulAction.Amalgam.inr f g y := fun x y hmk ↦ by
      let d : orbC a := ⟨x.val, x.property, (hsat_mem x.val).mp (hmk ▸ y.val.property)⟩
      have hf : f d = x := rfl
      have hg : g d = y := Subtype.ext (Subtype.ext hmk)
      rw [← hf, ← hg]; exact MulAction.Amalgam.inl_apply_eq_inr_apply f g d
    have hΦ_bij : Function.Bijective Φ := by
      refine ⟨fun w₁ w₂ ↦ ?_, fun ⟨z, hz⟩ ↦ ?_⟩
      · induction w₁ with
        | hinl x₁ =>
          induction w₂ with
          | hinl x₂ =>
            intro h
            have hmk : σ.mk' x₁.val = σ.mk' x₂.val := congrArg (Subtype.val : target → _) h
            by_cases hx₁C : x₁.val ∈ C
            · let d₁ : orbC a := ⟨x₁.val, x₁.property, hx₁C⟩
              let d₂ : orbC a :=
                  ⟨x₂.val, x₂.property, (hsat_mem x₂.val).mp (hmk ▸ (hsat_mem x₁.val).mpr hx₁C)⟩
              have hf₁ : f d₁ = x₁ := rfl
              have hf₂ : f d₂ = x₂ := rfl
              have hg₁₂ : g d₁ = g d₂ := Subtype.ext (Subtype.ext hmk)
              rw [← hf₁, ← hf₂, MulAction.Amalgam.inl_apply_eq_inr_apply,
                MulAction.Amalgam.inl_apply_eq_inr_apply, hg₁₂]
            · exact congrArg _ (Subtype.ext ((hnotC_eq hx₁C).mp (σ.eq_iff.mp hmk)))
          | hinr y₂ => intro h; exact hcross x₁ y₂ (congrArg (Subtype.val : target → _) h)
        | hinr y₁ =>
          induction w₂ with
          | hinl x₂ =>
            intro h; exact (hcross x₂ y₁ (congrArg (Subtype.val : target → _) h).symm).symm
          | hinr y₂ =>
            intro h
            exact congrArg _ (Subtype.ext (Subtype.ext (congrArg (Subtype.val : target → _) h)))
      · obtain ⟨s, hs⟩ := SubMulAction.mem_closure_singleton_iff.mp hz
        exact ⟨MulAction.Amalgam.inl f g ⟨s • a, SubMulAction.mem_closure_singleton_iff.mpr
          ⟨s, rfl⟩⟩, Subtype.ext ((map_smul σ.mk' s a).trans hs)⟩
    exact hAmalg_fp.of_equiv (MulActionEquiv.ofBijective Φ hΦ_bij)

private theorem hasCoherentOrbits_quotient_freeAct {S X : Type u} [Monoid S]
    (hS : ∀ ⦃τ : SMulCon S S⦄, τ.FG →
      ∀ ⦃B : SubMulAction S τ.Quotient⦄, B.FG → MulAction.FinitePresentation S B)
    {ρ : SMulCon S (MulAction.FreeAct S X)} (hρ : ρ.FG) :
    HasCoherentOrbits S ρ.Quotient := by
  classical
  obtain ⟨H, rfl⟩ := SMulCon.fg_iff_finset.mp hρ
  clear hρ
  induction H using Finset.induction_on with
  | empty =>
    have hbot : (SMulCon.smulConGen (S := S)
        (fun x y : MulAction.FreeAct S X ↦ (x, y) ∈ (∅ : Finset _))) = ⊥ :=
      le_antisymm (SMulCon.smulConGen_le.mpr fun _ _ h ↦ False.elim (Finset.notMem_empty _ h))
        bot_le
    rw [hbot]
    have hS_bot : HasCoherentOrbits S S :=
      hasCoherentOrbits_of_equiv
        (MulAction.forall_fg_subact_finitePresentation_iff.mp (hS SMulCon.fg_bot))
        SMulCon.quotientBotEquiv
    exact hasCoherentOrbits_of_equiv (hasCoherentOrbits_freeAct hS_bot)
      SMulCon.quotientBotEquiv.symm
  | insert pq H₀ _ ih =>
    let ρ₀ : SMulCon S (MulAction.FreeAct S X) := SMulCon.smulConGen fun x y ↦ (x, y) ∈ H₀
    let ρ₁ : SMulCon S (MulAction.FreeAct S X) :=
      SMulCon.smulConGen fun x y ↦ (x, y) ∈ insert pq H₀
    have hle : ρ₀ ≤ ρ₁ := SMulCon.smulConGen_mono fun _ _ h ↦ Finset.mem_insert_of_mem h
    let p : ρ₀.Quotient := ρ₀.mk' pq.1
    let q : ρ₀.Quotient := ρ₀.mk' pq.2
    let σ : SMulCon S ρ₀.Quotient := SMulCon.smulConGen fun x y ↦ x = p ∧ y = q
    have hquot_eq : SMulCon.quotientCon hle = σ := by
      refine le_antisymm (fun q₁ q₂ ↦ SMulCon.Quotient.inductionOn₂ q₁ q₂ fun x y hxy ↦ ?_)
        (SMulCon.smulConGen_le.mpr fun _ _ ⟨hx, hy⟩ ↦ by
          subst hx hy; exact SMulCon.rel_smulConGen_of (Finset.mem_insert_self pq H₀))
      refine (SMulCon.smulConGen_le.mpr fun u v huv ↦ ?_ : ρ₁ ≤ SMulCon.comap ρ₀.mk' σ) hxy
      rcases Finset.mem_insert.mp huv with heq | huv₀
      · subst heq; exact SMulCon.rel_smulConGen_of ⟨rfl, rfl⟩
      · change σ (ρ₀.mk' u) (ρ₀.mk' v)
        rw [ρ₀.eq_iff.mpr (SMulCon.rel_smulConGen_of huv₀)]
    have hσ_coh : HasCoherentOrbits S σ.Quotient :=
      hasCoherentOrbits_singlePairQuotient hS ih p q
    rw [← hquot_eq] at hσ_coh
    exact hasCoherentOrbits_of_equiv hσ_coh (SMulCon.quotientQuotientEquiv hle)

/-- **Gould's Characterization of Left Coherent Monoids**: for any monoid `S`, the following four
conditions are equivalent:
1. `Monoid.IsLeftCoherent S` (every finitely generated sub-act of every finitely presented left
   `S`-act is finitely presented);
2. for every finitely generated left congruence `ρ : SMulCon S S`, every finitely generated sub-act
   of `ρ.Quotient` is finitely presented;
3. for every finitely generated left congruence `ρ : SMulCon S S` and all `s, t : S`, both
   `closure S {ρ.mk' s} ⊓ closure S {ρ.mk' t}` and `annihilatorCon S (ρ.mk' s)` are finitely
   generated;
4. for every `n : ℕ`, every finitely generated congruence `ρ` on `FreeAct S (Fin n)`, and all
   `a, b : FreeAct S (Fin n)`, both `closure S {ρ.mk' a} ⊓ closure S {ρ.mk' b}` and
   `annihilatorCon S (ρ.mk' a)` are finitely generated. -/
theorem isLeftCoherent_tfae (S : Type u) [Monoid S] :
    List.TFAE
      [IsLeftCoherent S,
       ∀ ⦃ρ : SMulCon S S⦄, ρ.FG →
         ∀ ⦃B : SubMulAction S ρ.Quotient⦄, B.FG → MulAction.FinitePresentation S B,
       ∀ ⦃ρ : SMulCon S S⦄, ρ.FG → ∀ s t : S,
         (SubMulAction.closure S ({ρ.mk' s} : Set ρ.Quotient) ⊓
           SubMulAction.closure S ({ρ.mk' t} : Set ρ.Quotient)).FG ∧
           (MulAction.annihilatorCon S (ρ.mk' s)).FG,
       ∀ (n : ℕ) ⦃ρ : SMulCon S (MulAction.FreeAct S (Fin n))⦄, ρ.FG →
         ∀ a b : MulAction.FreeAct S (Fin n),
           (SubMulAction.closure S ({ρ.mk' a} : Set ρ.Quotient) ⊓
             SubMulAction.closure S ({ρ.mk' b} : Set ρ.Quotient)).FG ∧
             (MulAction.annihilatorCon S (ρ.mk' a)).FG] := by
  let P₂ : Prop := ∀ ⦃ρ : SMulCon S S⦄, ρ.FG →
    ∀ ⦃B : SubMulAction S ρ.Quotient⦄, B.FG → MulAction.FinitePresentation S B
  let P₃ : Prop := ∀ ⦃ρ : SMulCon S S⦄, ρ.FG → ∀ s t : S,
    (SubMulAction.closure S ({ρ.mk' s} : Set ρ.Quotient) ⊓
      SubMulAction.closure S ({ρ.mk' t} : Set ρ.Quotient)).FG ∧
      (MulAction.annihilatorCon S (ρ.mk' s)).FG
  let P₄ : Prop := ∀ (n : ℕ) ⦃ρ : SMulCon S (MulAction.FreeAct S (Fin n))⦄, ρ.FG →
    ∀ a b : MulAction.FreeAct S (Fin n),
      (SubMulAction.closure S ({ρ.mk' a} : Set ρ.Quotient) ⊓
        SubMulAction.closure S ({ρ.mk' b} : Set ρ.Quotient)).FG ∧
        (MulAction.annihilatorCon S (ρ.mk' a)).FG
  have h14 : IsLeftCoherent S → P₄ := fun hcoh n ρ hρ a b ↦ by
    have hfp := (MulAction.finitePresentation_quotient_freeAct_iff ρ).mpr hρ
    exact (MulAction.forall_fg_subact_finitePresentation_iff.mp
      (fun B hB ↦ @IsLeftCoherent.finitePresentation_subact S _ _ hcoh _ hfp B hB))
      (ρ.mk' a) (ρ.mk' b)
  have h43 : P₄ → P₃ := fun h4 ρ hρ s t ↦ by
    let eFin1 : MulAction.FreeAct S (Fin 1) ≃[S] S :=
      (MulAction.FreeAct.congrVar S (Equiv.ofUnique (Fin 1) Unit)).trans
        (MulAction.FreeAct.unitEquiv S)
    let ρ' := SMulCon.congr eFin1.symm ρ
    have hQ' : HasCoherentOrbits S ρ'.Quotient := fun q₁ q₂ ↦
      SMulCon.Quotient.inductionOn₂ q₁ q₂ fun a b ↦
        h4 1 ((SMulCon.fg_congr_iff eFin1.symm).mpr hρ) a b
    exact hasCoherentOrbits_of_equiv hQ' (SMulCon.quotientCongr eFin1.symm ρ).symm
      (ρ.mk' s) (ρ.mk' t)
  have h32 : P₃ ↔ P₂ := forall₂_congr fun ρ _ ↦ by
    rw [MulAction.forall_fg_subact_finitePresentation_iff]
    exact ⟨fun h q₁ q₂ ↦ SMulCon.Quotient.inductionOn₂ q₁ q₂ h,
      fun h s t ↦ h (ρ.mk' s) (ρ.mk' t)⟩
  have h21 : P₂ → IsLeftCoherent S := fun h2 ↦ ⟨fun {A} _ ⟨n, ρ, hρ, ⟨e⟩⟩ B hB ↦ by
    let eULift := MulAction.FreeAct.congrVar S (Equiv.ulift : ULift.{u} (Fin n) ≃ Fin n).symm
    have hcohA : HasCoherentOrbits S A :=
      hasCoherentOrbits_of_equiv
        (hasCoherentOrbits_quotient_freeAct h2 ((SMulCon.fg_congr_iff eULift).mpr hρ))
        ((SMulCon.quotientCongr eULift ρ).symm.trans e)
    exact MulAction.forall_fg_subact_finitePresentation_iff.mpr hcohA hB⟩
  refine List.tfae_of_forall (b := IsLeftCoherent S) fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact Iff.rfl
  · exact ⟨h21, fun h1 ↦ h32.mp (h43 (h14 h1))⟩
  · exact ⟨fun h3 ↦ h21 (h32.mp h3), fun h1 ↦ h43 (h14 h1)⟩
  · exact ⟨fun h4 ↦ h21 (h32.mp (h43 h4)), h14⟩

/-- **Gould's Characterization of Right Coherent Monoids**: for any monoid `S`, the following four
conditions are equivalent:
1. `Monoid.IsRightCoherent S` (every finitely generated sub-act of every finitely presented right
   `S`-act is finitely presented);
2. for every finitely generated right congruence `ρ : SMulCon Sᵐᵒᵖ S`, every finitely generated
   sub-act of `ρ.Quotient` is finitely presented;
3. for every finitely generated right congruence `ρ : SMulCon Sᵐᵒᵖ S` and all `s, t : S`, both
   `closure Sᵐᵒᵖ {ρ.mk' s} ⊓ closure Sᵐᵒᵖ {ρ.mk' t}` and `rightAnnihilatorCon S (ρ.mk' s)` are
   finitely generated;
4. for every `n : ℕ`, every finitely generated congruence `ρ` on `FreeRightAct S (Fin n)`, and all
   `a, b : FreeRightAct S (Fin n)`, both `closure Sᵐᵒᵖ {ρ.mk' a} ⊓ closure Sᵐᵒᵖ {ρ.mk' b}` and
   `rightAnnihilatorCon S (ρ.mk' a)` are finitely generated. -/
theorem isRightCoherent_tfae (S : Type u) [Monoid S] :
    List.TFAE
      [IsRightCoherent S,
       ∀ ⦃ρ : SMulCon Sᵐᵒᵖ S⦄, ρ.FG →
         ∀ ⦃B : SubMulAction Sᵐᵒᵖ ρ.Quotient⦄, B.FG → MulAction.FinitePresentation Sᵐᵒᵖ B,
       ∀ ⦃ρ : SMulCon Sᵐᵒᵖ S⦄, ρ.FG → ∀ s t : S,
         (SubMulAction.closure Sᵐᵒᵖ ({ρ.mk' s} : Set ρ.Quotient) ⊓
           SubMulAction.closure Sᵐᵒᵖ ({ρ.mk' t} : Set ρ.Quotient)).FG ∧
           (MulAction.rightAnnihilatorCon S (ρ.mk' s)).FG,
       ∀ (n : ℕ) ⦃ρ : SMulCon Sᵐᵒᵖ (MulAction.FreeRightAct S (Fin n))⦄, ρ.FG →
         ∀ a b : MulAction.FreeRightAct S (Fin n),
           (SubMulAction.closure Sᵐᵒᵖ ({ρ.mk' a} : Set ρ.Quotient) ⊓
             SubMulAction.closure Sᵐᵒᵖ ({ρ.mk' b} : Set ρ.Quotient)).FG ∧
             (MulAction.rightAnnihilatorCon S (ρ.mk' a)).FG] := by
  have hL := isLeftCoherent_tfae Sᵐᵒᵖ
  let eOp := MulOpposite.opMulActionEquiv S
  let R₂ : Prop := ∀ ⦃ρ : SMulCon Sᵐᵒᵖ S⦄, ρ.FG →
    ∀ ⦃B : SubMulAction Sᵐᵒᵖ ρ.Quotient⦄, B.FG → MulAction.FinitePresentation Sᵐᵒᵖ B
  let R₃ : Prop := ∀ ⦃ρ : SMulCon Sᵐᵒᵖ S⦄, ρ.FG → ∀ s t : S,
    (SubMulAction.closure Sᵐᵒᵖ ({ρ.mk' s} : Set ρ.Quotient) ⊓
      SubMulAction.closure Sᵐᵒᵖ ({ρ.mk' t} : Set ρ.Quotient)).FG ∧
      (MulAction.rightAnnihilatorCon S (ρ.mk' s)).FG
  let R₄ : Prop := ∀ (n : ℕ) ⦃ρ : SMulCon Sᵐᵒᵖ (MulAction.FreeRightAct S (Fin n))⦄, ρ.FG →
    ∀ a b : MulAction.FreeRightAct S (Fin n),
      (SubMulAction.closure Sᵐᵒᵖ ({ρ.mk' a} : Set ρ.Quotient) ⊓
        SubMulAction.closure Sᵐᵒᵖ ({ρ.mk' b} : Set ρ.Quotient)).FG ∧
        (MulAction.rightAnnihilatorCon S (ρ.mk' a)).FG
  have h12 : IsRightCoherent S ↔ R₂ := (hL.out 1 2).trans
    ⟨fun h ρ hρ B hB ↦ by
       let eQ := SMulCon.quotientCongr eOp ρ
       exact (h (ρ := SMulCon.congr eOp ρ) ((SMulCon.fg_congr_iff eOp).mpr hρ)
         (hB.map eQ.toMulActionHom)).of_equiv (subMulActionMapEquiv eQ B),
     fun h ρ hρ B hB ↦ by
       let eQ := SMulCon.quotientCongr eOp.symm ρ
       exact (h (ρ := SMulCon.congr eOp.symm ρ) ((SMulCon.fg_congr_iff eOp.symm).mpr hρ)
         (hB.map eQ.toMulActionHom)).of_equiv (subMulActionMapEquiv eQ B)⟩
  have h23 : R₂ ↔ R₃ := forall₂_congr fun ρ _ ↦ by
    rw [MulAction.forall_fg_rightSubact_finitePresentation_iff]
    exact ⟨fun h s t ↦ h (ρ.mk' s) (ρ.mk' t),
      fun h q₁ q₂ ↦ SMulCon.Quotient.inductionOn₂ q₁ q₂ h⟩
  have h14 : IsRightCoherent S ↔ R₄ := (hL.out 1 4).trans <|
    forall_congr' fun _ ↦ forall₂_congr fun ρ _ ↦ forall₂_congr fun a _ ↦
      and_congr_right fun _ ↦ (MulAction.rightAnnihilatorCon_fg_iff (ρ.mk' a)).symm
  refine List.tfae_of_forall (b := IsRightCoherent S) fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact Iff.rfl
  · exact h12.symm
  · exact (h12.trans h23).symm
  · exact h14.symm

/-- Universe-polymorphic form of Gould's condition `(iv)` for `Monoid.IsLeftCoherent S` over
arbitrary finite generator types `X : Type v`. -/
theorem isLeftCoherent_iff_forall_finite_freeAct (S : Type u) [Monoid S] :
    IsLeftCoherent S ↔
      ∀ (X : Type v) [Finite X] ⦃ρ : SMulCon S (MulAction.FreeAct S X)⦄, ρ.FG →
        ∀ a b : MulAction.FreeAct S X,
          (SubMulAction.closure S ({ρ.mk' a} : Set ρ.Quotient) ⊓
            SubMulAction.closure S ({ρ.mk' b} : Set ρ.Quotient)).FG ∧
            (MulAction.annihilatorCon S (ρ.mk' a)).FG := by
  refine ⟨fun hcoh X _ ρ hρ a b ↦ ?_, fun h ↦ ((isLeftCoherent_tfae S).out 4 1).mp ?_⟩
  · have hfp := (MulAction.finitePresentation_quotient_freeAct_iff ρ).mpr hρ
    exact (MulAction.forall_fg_subact_finitePresentation_iff.mp
      (fun B hB ↦ @IsLeftCoherent.finitePresentation_subact S _ _ hcoh _ hfp B hB))
      (ρ.mk' a) (ρ.mk' b)
  · intro n ρ hρ a b
    let e := MulAction.FreeAct.congrVar S (Equiv.ulift : ULift.{v} (Fin n) ≃ Fin n).symm
    have hQ : HasCoherentOrbits S (SMulCon.congr e ρ).Quotient := fun q₁ q₂ ↦
      SMulCon.Quotient.inductionOn₂ q₁ q₂ fun x y ↦
        h (ULift.{v} (Fin n)) ((SMulCon.fg_congr_iff e).mpr hρ) x y
    exact hasCoherentOrbits_of_equiv hQ (SMulCon.quotientCongr e ρ).symm (ρ.mk' a) (ρ.mk' b)

/-- Universe-polymorphic form of Gould's condition `(iv)` for `Monoid.IsRightCoherent S` over
arbitrary finite generator types `X : Type v`. -/
theorem isRightCoherent_iff_forall_finite_freeRightAct (S : Type u) [Monoid S] :
    IsRightCoherent S ↔
      ∀ (X : Type v) [Finite X] ⦃ρ : SMulCon Sᵐᵒᵖ (MulAction.FreeRightAct S X)⦄, ρ.FG →
        ∀ a b : MulAction.FreeRightAct S X,
          (SubMulAction.closure Sᵐᵒᵖ ({ρ.mk' a} : Set ρ.Quotient) ⊓
            SubMulAction.closure Sᵐᵒᵖ ({ρ.mk' b} : Set ρ.Quotient)).FG ∧
            (MulAction.rightAnnihilatorCon S (ρ.mk' a)).FG := by
  rw [IsRightCoherent, isLeftCoherent_iff_forall_finite_freeAct.{u, v}]
  exact forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall₂_congr fun ρ _ ↦
    forall₂_congr fun a _ ↦ and_congr_right fun _ ↦
      (MulAction.rightAnnihilatorCon_fg_iff (ρ.mk' a)).symm

end GouldTFAE
end Monoid
section MulEquivTransfer

private def mulEquivSMulConOrderIso {S : Type u} {T : Type v} [Monoid S] [Monoid T]
    (e : S ≃* T) : SMulCon S S ≃o SMulCon T T where
  toFun c :=
    { r := fun x y ↦ c (e.symm x) (e.symm y)
      iseqv := ⟨fun _ ↦ c.refl _, fun h ↦ c.symm h, fun h₁ h₂ ↦ c.trans h₁ h₂⟩
      smul := fun t _ _ h ↦ by simpa [map_mul] using c.smul_rel (e.symm t) h }
  invFun d :=
    { r := fun x y ↦ d (e x) (e y)
      iseqv := ⟨fun _ ↦ d.refl _, fun h ↦ d.symm h, fun h₁ h₂ ↦ d.trans h₁ h₂⟩
      smul := fun s _ _ h ↦ by simpa [map_mul] using d.smul_rel (e s) h }
  left_inv _ := SMulCon.ext fun _ _ ↦ by simp
  right_inv _ := SMulCon.ext fun _ _ ↦ by simp
  map_rel_iff' {c₁ c₂} :=
    ⟨fun h x y hxy ↦ by simpa using h (x := e x) (y := e y) (by simpa using hxy),
     fun h _ _ hxy ↦ h hxy⟩

private theorem mulEquivSMulCon_smulConGen {S : Type u} {T : Type v} [Monoid S] [Monoid T]
    (e : S ≃* T) (r : S → S → Prop) :
    mulEquivSMulConOrderIso e (SMulCon.smulConGen r) =
      SMulCon.smulConGen fun x y : T ↦ r (e.symm x) (e.symm y) :=
  le_antisymm
    ((mulEquivSMulConOrderIso e).le_symm_apply.mp
      (SMulCon.smulConGen_le.mpr fun _ _ h ↦ SMulCon.rel_smulConGen_of (by simpa using h)))
    (SMulCon.smulConGen_le.mpr fun _ _ h ↦ SMulCon.rel_smulConGen_of h)

private theorem mulEquivSMulCon_fg_iff {S : Type u} {T : Type v} [Monoid S] [Monoid T]
    (e : S ≃* T) (c : SMulCon S S) : (mulEquivSMulConOrderIso e c).FG ↔ c.FG := by
  refine ⟨fun ⟨H, hH, hc⟩ ↦ ?_, fun ⟨K, hK, hc⟩ ↦ ?_⟩
  · refine ⟨Prod.map e.symm e.symm '' H, hH.image _, ?_⟩
    apply (mulEquivSMulConOrderIso e).injective
    rw [mulEquivSMulCon_smulConGen, hc]
    congr with x y
    exact ⟨fun hxy ↦ ⟨(x, y), hxy, by simp⟩,
      fun ⟨⟨a, b⟩, hab, heq⟩ ↦ by
        injection heq with ha hb
        cases e.symm.injective ha; cases e.symm.injective hb; exact hab⟩
  · refine ⟨Prod.map e e '' K, hK.image _, ?_⟩
    rw [hc, mulEquivSMulCon_smulConGen]
    congr with x y
    exact ⟨fun hxy ↦ ⟨(e.symm x, e.symm y), hxy, by simp⟩,
      fun ⟨⟨a, b⟩, hab, heq⟩ ↦ by injection heq with ha hb; subst ha hb; simpa using hab⟩

private theorem isLeftCoherent_of_mulEquiv {S : Type u} {T : Type v} [Monoid S] [Monoid T]
    (e : S ≃* T) (hS : Monoid.IsLeftCoherent S) : Monoid.IsLeftCoherent T := by
  have hS3 := ((Monoid.isLeftCoherent_tfae S).out 1 3).mp hS
  refine ((Monoid.isLeftCoherent_tfae T).out 3 1).mp fun ρ hρ s t ↦ ?_
  let ρS : SMulCon S S := (mulEquivSMulConOrderIso e).symm ρ
  have hρS_fg : ρS.FG := by
    rw [← mulEquivSMulCon_fg_iff e ρS, OrderIso.apply_symm_apply]; exact hρ
  obtain ⟨⟨G₀, hG₀_fin, hG₀_eq⟩, hann⟩ := hS3 hρS_fg (e.symm s) (e.symm t)
  let qEquiv : ρS.Quotient ≃ ρ.Quotient :=
    { toFun := Quotient.lift (s := ρS.toSetoid) (fun x : S ↦ ρ.mk' (e x)) fun _ _ h ↦
        ρ.eq_iff.mpr h
      invFun := Quotient.lift (s := ρ.toSetoid) (fun y : T ↦ ρS.mk' (e.symm y)) fun _ _ h ↦
        ρS.eq_iff.mpr (by
          change ρ (e (e.symm _)) (e (e.symm _))
          rw [e.apply_symm_apply, e.apply_symm_apply]; exact h)
      left_inv := fun q ↦ q.inductionOn fun x ↦ by
        change ρS.mk' (e.symm (e x)) = ρS.mk' x; simp
      right_inv := fun q ↦ q.inductionOn fun y ↦ by
        change ρ.mk' (e (e.symm y)) = ρ.mk' y; simp }
  have hq_smul : ∀ (r : S) (q : ρS.Quotient), qEquiv (r • q) = e r • qEquiv q :=
    fun r q ↦ q.inductionOn fun x ↦ by
      change ρ.mk' (e (r * x)) = e r • ρ.mk' (e x)
      rw [map_mul, ← smul_eq_mul, map_smul]
  have hq_mk : ∀ y : T, qEquiv (ρS.mk' (e.symm y)) = ρ.mk' y := fun y ↦ by
    change ρ.mk' (e (e.symm y)) = ρ.mk' y; simp
  refine ⟨⟨qEquiv '' G₀, hG₀_fin.image _, le_antisymm ?_ ?_⟩, ?_⟩
  · intro q ⟨hq₁, hq₂⟩
    obtain ⟨u, rfl⟩ := SubMulAction.mem_closure_singleton_iff.mp hq₁
    obtain ⟨v, hv⟩ := SubMulAction.mem_closure_singleton_iff.mp hq₂
    have hmemS : qEquiv.symm (u • ρ.mk' s) ∈ SubMulAction.closure S G₀ := by
      rw [← hG₀_eq]
      refine ⟨SubMulAction.mem_closure_singleton_iff.mpr ⟨e.symm u, ?_⟩,
        SubMulAction.mem_closure_singleton_iff.mpr ⟨e.symm v, ?_⟩⟩
      · apply qEquiv.injective
        rw [hq_smul, hq_mk, e.apply_symm_apply, qEquiv.apply_symm_apply]
      · apply qEquiv.injective
        rw [hq_smul, hq_mk, e.apply_symm_apply, qEquiv.apply_symm_apply, hv]
    obtain ⟨g, hg, r, hr⟩ := SubMulAction.mem_closure_iff.mp hmemS
    exact SubMulAction.mem_closure_iff.mpr ⟨qEquiv g, ⟨g, hg, rfl⟩, e r, by
      rw [← hq_smul, hr, qEquiv.apply_symm_apply]⟩
  · refine SubMulAction.closure_le.mpr ?_
    rintro _ ⟨g, hg, rfl⟩
    have hg_inf := hG₀_eq ▸ SubMulAction.subset_closure hg
    obtain ⟨u, hu⟩ := SubMulAction.mem_closure_singleton_iff.mp hg_inf.1
    obtain ⟨v, hv⟩ := SubMulAction.mem_closure_singleton_iff.mp hg_inf.2
    exact ⟨SubMulAction.mem_closure_singleton_iff.mpr ⟨e u, by rw [← hq_mk s, ← hq_smul, hu]⟩,
      SubMulAction.mem_closure_singleton_iff.mpr ⟨e v, by rw [← hq_mk t, ← hq_smul, hv]⟩⟩
  · have hann_eq : MulAction.annihilatorCon T (ρ.mk' s) =
        mulEquivSMulConOrderIso e (MulAction.annihilatorCon S (ρS.mk' (e.symm s))) := by
      ext u v
      change MulAction.annihilatorCon T (ρ.mk' s) u v ↔
        MulAction.annihilatorCon S (ρS.mk' (e.symm s)) (e.symm u) (e.symm v)
      rw [MulAction.annihilatorCon_mk'_rel, MulAction.annihilatorCon_mk'_rel]
      change ρ (u * s) (v * s) ↔ ρ (e (e.symm u * e.symm s)) (e (e.symm v * e.symm s))
      simp [map_mul]
    rwa [hann_eq, mulEquivSMulCon_fg_iff]

/-- Monoid isomorphisms preserve and reflect `Monoid.IsLeftCoherent` across arbitrary universes. -/
theorem MulEquiv.isLeftCoherent_iff {S : Type u} {T : Type v} [Monoid S] [Monoid T]
    (e : S ≃* T) : Monoid.IsLeftCoherent S ↔ Monoid.IsLeftCoherent T :=
  ⟨isLeftCoherent_of_mulEquiv e, isLeftCoherent_of_mulEquiv e.symm⟩

/-- Monoid isomorphisms preserve and reflect `Monoid.IsRightCoherent` across arbitrary universes. -/
theorem MulEquiv.isRightCoherent_iff {S : Type u} {T : Type v} [Monoid S] [Monoid T]
    (e : S ≃* T) : Monoid.IsRightCoherent S ↔ Monoid.IsRightCoherent T :=
  ({ toFun := fun x ↦ MulOpposite.op (e x.unop)
     invFun := fun y ↦ MulOpposite.op (e.symm y.unop)
     left_inv := fun x ↦ MulOpposite.unop_injective (e.symm_apply_apply x.unop)
     right_inv := fun y ↦ MulOpposite.unop_injective (e.apply_symm_apply y.unop)
     map_mul' := fun x y ↦ MulOpposite.unop_injective (map_mul e y.unop x.unop) } :
    Sᵐᵒᵖ ≃* Tᵐᵒᵖ).isLeftCoherent_iff

/-- Over a commutative monoid `S`, right coherency and left coherency coincide. -/
theorem Monoid.isRightCoherent_iff_isLeftCoherent (S : Type u) [CommMonoid S] :
    Monoid.IsRightCoherent S ↔ Monoid.IsLeftCoherent S :=
  (MulOpposite.opMulEquiv (M := S)).symm.isLeftCoherent_iff

end MulEquivTransfer

/-! ### 5. Coherency of Finite Monoids and Groups -/

namespace Monoid

/-- Every finite monoid is left coherent. -/
instance isLeftCoherent_of_finite (S : Type u) [Monoid S] [Finite S] : IsLeftCoherent S := by
  refine ((isLeftCoherent_tfae S).out 2 1).mp ?_
  intro ρ _ B _
  have : Finite ρ.Quotient := Finite.of_surjective ρ.mk' ρ.mk'_surjective
  exact MulAction.FinitePresentation.of_finite
/-- Every finite monoid is right coherent. -/
instance isRightCoherent_of_finite (S : Type u) [Monoid S] [Finite S] : IsRightCoherent S := by
  have : Finite Sᵐᵒᵖ := Finite.of_equiv S MulOpposite.opEquiv
  exact isLeftCoherent_of_finite Sᵐᵒᵖ
end Monoid

namespace Group
section GroupCoherency
variable {G : Type u} [Group G]

/-- Order isomorphism between left congruences `SMulCon G G` on a group `G` and subgroups of `G`,
identifying `c : SMulCon G G` with `{h : G | c 1 h}` and `H : Subgroup G` with the left-coset
congruence `x⁻¹ * y ∈ H`. -/
def smulConOrderIsoSubgroup : SMulCon G G ≃o Subgroup G where
  toFun c :=
    { carrier := {h : G | c 1 h}
      one_mem' := c.refl 1
      mul_mem' := fun {a b} ha hb ↦ c.trans ha (by simpa using c.smul_rel a hb)
      inv_mem' := fun {a} ha ↦ c.symm (by simpa using c.smul_rel a⁻¹ ha) }
  invFun H :=
    { r := fun x y ↦ x⁻¹ * y ∈ H
      iseqv :=
        ⟨fun _ ↦ by simp [H.one_mem],
         fun h ↦ by simpa using H.inv_mem h,
         fun h₁ h₂ ↦ by simpa [mul_assoc] using H.mul_mem h₁ h₂⟩
      smul := fun g x y h ↦ by
        change (g * x)⁻¹ * (g * y) ∈ H; rwa [mul_inv_rev, mul_assoc, inv_mul_cancel_left] }
  left_inv c := SMulCon.ext fun x y ↦
    ⟨fun h ↦ by simpa [← mul_assoc] using c.smul_rel x h,
     fun h ↦ by simpa using c.smul_rel x⁻¹ h⟩
  right_inv _ := Subgroup.ext fun _ ↦ by simp
  map_rel_iff' {c₁ c₂} :=
    ⟨fun h x y hxy ↦ by
       have h1 : c₁ 1 (x⁻¹ * y) := by
         have hx1 := c₁.smul_rel x⁻¹ hxy
         rwa [smul_eq_mul, smul_eq_mul, inv_mul_cancel] at hx1
       have h2 := c₂.smul_rel x (h h1)
       rwa [smul_eq_mul, smul_eq_mul, mul_one, mul_inv_cancel_left] at h2,
     fun h _ hx ↦ h hx⟩
/-- Definitional unfolding of `Group.smulConOrderIsoSubgroup` on `c : SMulCon G G`. -/
theorem smulConOrderIsoSubgroup_def (c : SMulCon G G) :
    (smulConOrderIsoSubgroup c : Set G) = {h : G | c 1 h} := rfl
/-- Membership in `smulConOrderIsoSubgroup c` holds iff `c 1 h`. -/
@[simp, grind =] theorem mem_smulConOrderIsoSubgroup {c : SMulCon G G} {h : G} :
    h ∈ smulConOrderIsoSubgroup c ↔ c 1 h := Iff.rfl
/-- `smulConOrderIsoSubgroup.symm H` relates `x` and `y` iff `x⁻¹ * y ∈ H`. -/
@[simp, grind =] theorem smulConOrderIsoSubgroup_symm_rel (H : Subgroup G) (x y : G) :
    smulConOrderIsoSubgroup.symm H x y ↔ x⁻¹ * y ∈ H := Iff.rfl
/-- A left congruence `c : SMulCon G G` on a group `G` is finitely generated if and only if its
associated subgroup `smulConOrderIsoSubgroup c` is finitely generated. -/
theorem fg_smulCon_iff (c : SMulCon G G) : c.FG ↔ (smulConOrderIsoSubgroup c).FG := by
  refine ⟨fun ⟨K, hK, hc⟩ ↦ ?_, fun hH ↦ ?_⟩
  · rw [Subgroup.fg_iff]
    refine ⟨(fun p : G × G ↦ p.1⁻¹ * p.2) '' K, le_antisymm ?_ ?_, hK.image _⟩
    · rw [Subgroup.closure_le]
      rintro _ ⟨⟨x, y⟩, hxy, rfl⟩
      rw [SetLike.mem_coe, mem_smulConOrderIsoSubgroup, hc]
      have hrel : (SMulCon.smulConGen (S := G) fun a b ↦ (a, b) ∈ K) x y :=
        SMulCon.rel_smulConGen_of hxy
      simpa using (SMulCon.smulConGen (S := G) fun a b ↦ (a, b) ∈ K).smul_rel x⁻¹ hrel
    · rw [← smulConOrderIsoSubgroup.le_symm_apply, hc]
      exact SMulCon.smulConGen_le.mpr fun x y hxy ↦ Subgroup.subset_closure ⟨(x, y), hxy, rfl⟩
  · obtain ⟨S₀, hS₀_eq, hS₀_fin⟩ := (Subgroup.fg_iff _).mp hH
    refine ⟨(fun g : G ↦ ((1 : G), g)) '' S₀, hS₀_fin.image _, ?_⟩
    apply smulConOrderIsoSubgroup.injective
    rw [← hS₀_eq]
    refine le_antisymm ?_ ?_
    · rw [Subgroup.closure_le]; intro g hg; exact SMulCon.rel_smulConGen_of ⟨g, hg, rfl⟩
    · rw [← smulConOrderIsoSubgroup.le_symm_apply]
      refine SMulCon.smulConGen_le.mpr fun _ _ ⟨g, hg, heq⟩ ↦ ?_
      injection heq with hx hy; subst hx hy; simpa using Subgroup.subset_closure hg
end GroupCoherency

/-- Every group is left coherent as a monoid. -/
instance isLeftCoherent (G : Type u) [Group G] : Monoid.IsLeftCoherent G := by
  refine ((Monoid.isLeftCoherent_tfae G).out 3 1).mp ?_
  intro ρ hρ s t
  refine ⟨?_, ?_⟩
  · have htop : ∀ g : G,
        SubMulAction.closure G ({ρ.mk' g} : Set ρ.Quotient) = ⊤ := fun g ↦
      top_unique fun q _ ↦ q.inductionOn fun u ↦
        SubMulAction.mem_closure_singleton_iff.mpr
          ⟨u * g⁻¹, by rw [← map_smul, smul_eq_mul, inv_mul_cancel_right]⟩
    rw [htop s, htop t, top_inf_eq, ← htop 1]; exact SubMulAction.fg_singleton (ρ.mk' 1)
  · rw [fg_smulCon_iff]
    obtain ⟨S₀, hS₀_eq, hS₀_fin⟩ := (Subgroup.fg_iff _).mp ((fg_smulCon_iff ρ).mp hρ)
    let conjHom : G →* G :=
      { toFun := fun g ↦ s * g * s⁻¹, map_one' := by simp,
        map_mul' := fun x y ↦ by simp [mul_assoc] }
    have hann_eq : smulConOrderIsoSubgroup (MulAction.annihilatorCon G (ρ.mk' s)) =
        (smulConOrderIsoSubgroup ρ).map conjHom := by
      ext h
      simp only [mem_smulConOrderIsoSubgroup, MulAction.annihilatorCon_mk'_rel, smul_eq_mul,
        one_mul, Subgroup.mem_map, conjHom, MonoidHom.coe_mk, OneHom.coe_mk]
      refine ⟨fun hrel ↦ ⟨s⁻¹ * h * s, by simpa [mul_assoc] using ρ.smul_rel s⁻¹ hrel,
        by simp [mul_assoc]⟩, ?_⟩
      rintro ⟨g, hg, rfl⟩
      have h1 : ρ s (s * g) := by simpa using ρ.smul_rel s hg
      simpa [mul_assoc] using h1
    rw [hann_eq, ← hS₀_eq, MonoidHom.map_closure]
    exact (Subgroup.fg_iff _).mpr ⟨conjHom '' S₀, rfl, hS₀_fin.image _⟩
/-- Every group is right coherent as a monoid. -/
instance isRightCoherent (G : Type u) [Group G] : Monoid.IsRightCoherent G :=
  isLeftCoherent Gᵐᵒᵖ
end Group

/-! ### 6. Separating and Non-Vacuity Witnesses -/

namespace Monoid
section PositiveWitnesses
/-- Positive finite witness: the `[Nontrivial]` two-element commutative monoid `ZMod 2` (which has
an absorbing zero element and is not a group) is both left and right coherent. -/
theorem isRightCoherent_zmod_two :
    Nontrivial (ZMod 2) ∧ IsLeftCoherent (ZMod 2) ∧ IsRightCoherent (ZMod 2) :=
  ⟨⟨⟨0, 1, by decide⟩⟩, inferInstance, inferInstance⟩

/-- Positive infinite group witness: the infinite cyclic group `Multiplicative ℤ` is `[Nontrivial]`
and both left and right coherent. -/
theorem isRightCoherent_multiplicative_int :
    Nontrivial (Multiplicative ℤ) ∧ Infinite (Multiplicative ℤ) ∧
      IsLeftCoherent (Multiplicative ℤ) ∧ IsRightCoherent (Multiplicative ℤ) :=
  ⟨⟨⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, fun h ↦ by cases h⟩⟩,
    Infinite.of_injective (fun n : ℤ ↦ Multiplicative.ofAdd n) fun _ _ h ↦ h,
    inferInstance, inferInstance⟩

private theorem not_addGroup_fg_rat : ¬ AddGroup.FG ℚ := by
  intro hfg
  obtain ⟨_, S, _, hclosure⟩ := AddGroup.fg_iff'.mp hfg
  let D : ℕ := ∏ q ∈ S, q.den
  have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun q _ ↦ q.den_nz)
  let A : AddSubgroup ℚ :=
    { carrier := {x : ℚ | ∃ k : ℤ, (k : ℚ) = (D : ℚ) * x}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := fun ⟨k₁, h₁⟩ ⟨k₂, h₂⟩ ↦ ⟨k₁ + k₂, by push_cast; rw [h₁, h₂, mul_add]⟩
      neg_mem' := fun ⟨k, h⟩ ↦ ⟨-k, by push_cast; rw [h, mul_neg]⟩ }
  have hS_le : AddSubgroup.closure (S : Set ℚ) ≤ A := by
    rw [AddSubgroup.closure_le]
    intro q hq
    obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem (fun x : ℚ ↦ x.den) hq
    refine ⟨(m : ℤ) * q.num, ?_⟩
    have hq_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    calc
      (((m : ℤ) * q.num : ℤ) : ℚ) = (m : ℚ) * (q.num : ℚ) := by push_cast; rfl
      _ = (m : ℚ) * ((q.den : ℚ) * ((q.num : ℚ) / (q.den : ℚ))) := by rw [mul_div_cancel₀ _ hq_ne]
      _ = ((q.den * m : ℕ) : ℚ) * q := by
        rw [q.num_div_den, Nat.cast_mul, ← mul_assoc, mul_comm (m : ℚ) (q.den : ℚ)]
      _ = (D : ℚ) * q := by rw [← hm]
  obtain ⟨k, hk⟩ := hS_le (hclosure.symm ▸ trivial : ((2 * (D : ℚ))⁻¹ : ℚ) ∈ _)
  have htwo : ((2 * k : ℤ) : ℚ) = ((1 : ℤ) : ℚ) := by
    push_cast
    rw [hk, ← mul_assoc, mul_inv_cancel₀ (mul_ne_zero two_ne_zero hD_ne)]
  have hk_int : 2 * k = 1 := Int.cast_injective htwo
  omega

/-- Positive non-Noetherian witness: `Multiplicative ℚ` is `[Nontrivial]` and not finitely
generated as a monoid, yet is both left and right coherent because it is a group. -/
theorem isRightCoherent_and_not_fg_multiplicative_rat :
    Nontrivial (Multiplicative ℚ) ∧ ¬ Monoid.FG (Multiplicative ℚ) ∧
      IsLeftCoherent (Multiplicative ℚ) ∧ IsRightCoherent (Multiplicative ℚ) := by
  refine ⟨⟨⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, fun h ↦ by cases h⟩⟩, ?_,
    inferInstance, inferInstance⟩
  rw [← Group.fg_iff_monoid_fg, ← AddGroup.fg_iff_mul_fg]; exact not_addGroup_fg_rat

end PositiveWitnesses

section NonCoherentWitness

/-- The graded monoid `AdjoinNilZero G` obtained from a monoid `G` by adjoining a square-zero
element `nil` absorbed by `G` (`of g * nil = nil * of g = nil`, `nil * nil = zero`) and an
absorbing `zero` element. When `G` is a non-finitely-generated group (such as `Multiplicative ℚ`),
`rightAnnihilatorCon _ nil` equates all of `G` yet cannot be finitely generated, refuting right
coherency. -/
inductive AdjoinNilZero (G : Type*)
  /-- Embedded element of `G` in degree `0`. -/
  | of (g : G) : AdjoinNilZero G
  /-- Square-zero element absorbed by `G` in degree `1`. -/
  | nil : AdjoinNilZero G
  /-- Absorbing zero element in degree `2`. -/
  | zero : AdjoinNilZero G

namespace AdjoinNilZero

/-- `AdjoinNilZero G` is always `[Nontrivial]` since `nil ≠ zero`. -/
instance instNontrivial (G : Type*) : Nontrivial (AdjoinNilZero G) :=
  ⟨⟨nil, zero, fun h ↦ by cases h⟩⟩
/-- Graded multiplication on `AdjoinNilZero G`. -/
instance instMul {G : Type*} [Mul G] : Mul (AdjoinNilZero G) where
  mul
    | of g, of h => of (g * h)
    | of _, nil | nil, of _ => nil
    | nil, nil | zero, _ | _, zero => zero
/-- Multiplicative identity `of 1` on `AdjoinNilZero G`. -/
instance instOne {G : Type*} [One G] : One (AdjoinNilZero G) where one := of 1
/-- Multiplicative identity unfolding on `AdjoinNilZero G`. -/
theorem one_def {G : Type*} [One G] : (1 : AdjoinNilZero G) = of 1 := rfl
/-- Degree-`0` product `of g * of h = of (g * h)` in `AdjoinNilZero G`. -/
@[simp, grind =] theorem of_mul_of {G : Type*} [Mul G] (g h : G) :
    (of g * of h : AdjoinNilZero G) = of (g * h) := rfl
/-- Right absorption `of g * nil = nil` in `AdjoinNilZero G`. -/
@[simp, grind =] theorem of_mul_nil {G : Type*} [Mul G] (g : G) :
    (of g * nil : AdjoinNilZero G) = nil := rfl
/-- Left absorption `nil * of g = nil` in `AdjoinNilZero G`. -/
@[simp, grind =] theorem nil_mul_of {G : Type*} [Mul G] (g : G) :
    (nil * of g : AdjoinNilZero G) = nil := rfl
/-- Nilpotence `nil * nil = zero` in `AdjoinNilZero G`. -/
@[simp, grind =] theorem nil_mul_nil {G : Type*} [Mul G] :
    (nil * nil : AdjoinNilZero G) = zero := rfl
/-- Left zero absorption `zero * x = zero` in `AdjoinNilZero G`. -/
@[simp, grind =] theorem zero_mul {G : Type*} [Mul G] (x : AdjoinNilZero G) : zero * x = zero := by
  cases x <;> rfl
/-- Right zero absorption `x * zero = zero` in `AdjoinNilZero G`. -/
@[simp, grind =] theorem mul_zero {G : Type*} [Mul G] (x : AdjoinNilZero G) : x * zero = zero := by
  cases x <;> rfl
/-- `Monoid` structure on `AdjoinNilZero G` for any `[Monoid G]`. -/
instance instMonoid (G : Type*) [Monoid G] : Monoid (AdjoinNilZero G) where
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> simp [mul_assoc]
  one_mul a := by cases a <;> simp [one_def]
  mul_one a := by cases a <;> simp [one_def]
/-- `CommMonoid` structure on `AdjoinNilZero G` for any `[CommMonoid G]`. -/
instance instCommMonoid (G : Type*) [CommMonoid G] : CommMonoid (AdjoinNilZero G) where
  mul_comm a b := by cases a <;> cases b <;> simp [mul_comm]

private def subgroupRel {G : Type*} [Group G] (K : Subgroup G) :
    AdjoinNilZero G → AdjoinNilZero G → Prop
  | of g, of h => g * h⁻¹ ∈ K
  | nil, nil | nil, zero | zero, nil | zero, zero => True
  | of _, nil | of _, zero | nil, of _ | zero, of _ => False

private def subgroupRightCon {G : Type*} [Group G] (K : Subgroup G) :
    SMulCon (AdjoinNilZero G)ᵐᵒᵖ (AdjoinNilZero G) where
  r := subgroupRel K
  iseqv :=
    ⟨fun x ↦ by cases x with | of g => simp [subgroupRel, K.one_mem] | _ => trivial,
     fun {x y} h ↦ by
       cases x <;> cases y <;> first | exact h | simpa [subgroupRel] using K.inv_mem h,
     fun {x y z} h₁ h₂ ↦ by
       cases x <;> cases y <;> cases z <;> try exact False.elim h₁
       · simpa [subgroupRel, mul_assoc] using K.mul_mem h₁ h₂
       all_goals first | exact False.elim h₂ | trivial⟩
  smul t {x y} h := MulOpposite.rec' (fun w ↦ by
    change subgroupRel K (x * w) (y * w)
    cases w <;> cases x <;> cases y <;>
      first | exact False.elim h | trivial | simpa [subgroupRel, mul_assoc] using h) t

/-- For any group `G` that is not finitely generated, `AdjoinNilZero G` is not right coherent: its
right annihilator congruence `rightAnnihilatorCon _ nil` fails to be finitely generated. -/
theorem not_isRightCoherent_of_not_fg {G : Type u} [Group G] (hG : ¬ Group.FG G) :
    ¬ IsRightCoherent (AdjoinNilZero G) := by
  intro hcoh
  have hS_fp : MulAction.FinitePresentation (AdjoinNilZero G)ᵐᵒᵖ (AdjoinNilZero G) :=
    ((MulAction.finitePresentation_quotient_self_iff
      (⊥ : SMulCon (AdjoinNilZero G)ᵐᵒᵖ (AdjoinNilZero G)ᵐᵒᵖ)).mpr SMulCon.fg_bot).of_equiv
        (SMulCon.quotientBotEquiv.trans (MulOpposite.opMulActionEquiv (AdjoinNilZero G)).symm)
  have hsub_fp := @IsRightCoherent.finitePresentation_subact _ _ _ hcoh _ hS_fp _
    (SubMulAction.fg_singleton (nil : AdjoinNilZero G))
  have hann_fg :=
    (MulAction.finitePresentation_rightClosure_singleton_iff (S := AdjoinNilZero G) nil).mp hsub_fp
  rcases hann_fg with ⟨Hset, hH_fin, hr_eq⟩
  have hof_inj : Function.Injective (of (G := G)) := fun _ _ h ↦ by injection h
  let Gpairs : Set (G × G) := Prod.map of of ⁻¹' Hset
  have hGp_fin : Gpairs.Finite :=
    hH_fin.preimage (Prod.map_injective.mpr ⟨hof_inj, hof_inj⟩).injOn
  let K : Subgroup G := Subgroup.closure ((fun p : G × G ↦ p.1 * p.2⁻¹) '' Gpairs)
  have hr_le : MulAction.rightAnnihilatorCon (AdjoinNilZero G) (nil : AdjoinNilZero G) ≤
      subgroupRightCon K := by
    rw [hr_eq]
    refine SMulCon.smulConGen_le.mpr fun u v huv ↦ ?_
    have hrel : nil * u = nil * v := by
      change MulAction.rightAnnihilatorCon (AdjoinNilZero G) (nil : AdjoinNilZero G) u v
      rw [hr_eq]; exact SMulCon.rel_smulConGen_of huv
    cases u <;> cases v <;>
      first | exact True.intro | exact Subgroup.subset_closure ⟨(_, _), huv, rfl⟩ | cases hrel
  apply hG
  rw [Group.fg_iff]
  refine ⟨(fun p : G × G ↦ p.1 * p.2⁻¹) '' Gpairs, top_unique fun g _ ↦ ?_, hGp_fin.image _⟩
  have hrel_g : MulAction.rightAnnihilatorCon (AdjoinNilZero G) (nil : AdjoinNilZero G)
      (of g) (of 1) := by change nil * of g = nil * of 1; rfl
  simpa [subgroupRightCon, subgroupRel] using hr_le hrel_g
end AdjoinNilZero
/-- Concrete non-coherent commutative monoid witness: `AdjoinNilZero (Multiplicative ℚ)` is a
`[Nontrivial]` commutative monoid that is neither right coherent nor left coherent. -/
theorem not_isRightCoherent_adjoinNilZero_multiplicative_rat :
    ¬ IsRightCoherent (AdjoinNilZero (Multiplicative ℚ)) ∧
      ¬ IsLeftCoherent (AdjoinNilZero (Multiplicative ℚ)) := by
  have hnotR : ¬ IsRightCoherent (AdjoinNilZero (Multiplicative ℚ)) :=
    AdjoinNilZero.not_isRightCoherent_of_not_fg
      (mt AddGroup.fg_iff_mul_fg.mpr not_addGroup_fg_rat)
  exact ⟨hnotR, fun hL ↦ hnotR ((isRightCoherent_iff_isLeftCoherent _).mpr hL)⟩
/-- Existence of a `[Nontrivial]` commutative monoid that is not right coherent. -/
theorem exists_commMonoid_not_isRightCoherent :
    ∃ (S : Type) (_ : CommMonoid S) (_ : Nontrivial S), ¬ IsRightCoherent S :=
  ⟨AdjoinNilZero (Multiplicative ℚ), inferInstance, inferInstance,
    not_isRightCoherent_adjoinNilZero_multiplicative_rat.1⟩
end NonCoherentWitness
end Monoid
