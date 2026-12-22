module

public import PaperLib.RepresentationTheory.Induction.Monomial
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.Subgroup.Simple
public import TauCeti.RepresentationTheory.Augmentation.Basic
public import TauCeti.RepresentationTheory.Induction.Mackey.Dihedral
import Mathlib.Algebra.Group.Shrink
import Mathlib.Data.Fintype.Shrink
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import TauCeti.GroupTheory.Index.Basic
import TauCeti.RepresentationTheory.Induction.Monomial
import TauCeti.RepresentationTheory.Induction.Restriction

/-!
# Quotient Stability of $M$-Groups, Poincaré Primitivity Bounds, and Separation Witnesses

This module establishes group-isomorphism invariance and Dornhoff–Isaacs quotient stability of
$M$-groups over arbitrary fields, the universe-polymorphic Taketa–Dade–Isaacs theorem for finite
nilpotent groups, Poincaré's factorial primitivity bound `(Module.finrank k W).factorial <
Nat.card G` for simple modules of finite simple groups, and concrete positive and negative
separation witnesses on `DihedralGroup 4`, `alternatingGroup (Fin 5)`, and `Multiplicative (ZMod 3)`
over $\mathbb{C}$ and $\mathbb{R}$.

## Main declarations

* `FDRep.IsMGroup.of_mulEquiv` and `FDRep.isMGroup_congr`: invariance of the $M$-group property
  across group isomorphisms `G ≃* G'` across arbitrary universes.
* `FDRep.actionResQuotientMkIndFDRepIso` and `FDRep.IsMGroup.quotient`: inflation of induced and
  monomial representations along quotient projections and the Dornhoff–Isaacs theorem that every
  quotient `G ⧸ N` of an $M$-group over an arbitrary field `k` is an $M$-group over `k`.
* `FDRep.isMGroup_of_isNilpotent`: Taketa–Dade–Isaacs theorem that finite nilpotent groups are
  $M$-groups over algebraically closed fields of characteristic zero, across arbitrary universes.
* `FDRep.isPrimitiveRep_of_isSimpleGroup_of_factorial_lt_card`: Poincaré factorial primitivity
  criterion `(Module.finrank k W).factorial < Nat.card G` for simple modules of finite simple
  groups, implying non-monomiality and `¬ FDRep.IsMGroup k G` whenever `1 < Module.finrank k W`.
* `FDRep.dihedralFourTwoDimRep`, `FDRep.altFiveAugmentationRep`, and `FDRep.zmodThreeRealRotRep`:
  domain-authentic separation witnesses on `DihedralGroup 4` over `ℂ`, `alternatingGroup (Fin 5)`
  over `ℂ` (and any field of characteristic `≠ 5`), and `Multiplicative (ZMod 3)` over `ℝ`. -/

public section

open CategoryTheory

universe u v w

namespace FDRep

/-! ### Group Isomorphism Transport and Quotient Stability of $M$-Groups -/

section QuotientAndMulEquiv

variable {k : Type u} {G : Type v} [Field k] [Group G]

private noncomputable def actionResMulEquivIndFDRepIso {G' : Type w} [Group G'] (e : G ≃* G')
    {H : Subgroup G} [H.FiniteIndex] {H' : Subgroup G'} [H'.FiniteIndex]
    (hH' : H' = H.map (e : G →* G')) (B : FDRep k H') :
    (Action.res (FGModuleCat k) e.toMonoidHom).obj (TauCeti.indFDRep B) ≅
      TauCeti.indFDRep ((Action.res (FGModuleCat k)
        ((MulEquiv.subgroupCongr hH').symm.toMonoidHom.comp
          (e.subgroupMap H).toMonoidHom)).obj B) := by
  let eqvH : H ≃* H' := (e.subgroupMap H).trans (MulEquiv.subgroupCongr hH'.symm)
  let ψ : H →* H' :=
    (MulEquiv.subgroupCongr hH').symm.toMonoidHom.comp (e.subgroupMap H).toMonoidHom
  let ψinv : H' →* H := eqvH.symm.toMonoidHom
  let B' := (forget₂ (FDRep k H') (Rep k H')).obj B
  let coindEquiv : Representation.coindV H'.subtype B'.ρ ≃ₗ[k]
      Representation.coindV H.subtype (B'.ρ.comp ψ) :=
    LinearEquiv.ofLinearMap
      { toFun f := ⟨fun g ↦ f.val (e g), fun h x ↦ by
          have hf := f.property (ψ h) (e x)
          change f.val (H'.subtype (ψ h) * e x) = B'.ρ (ψ h) (f.val (e x)) at hf
          have hmul : H'.subtype (ψ h) * e x = e (H.subtype h * x) := by
            change e h.val * e x = e (h.val * x)
            exact (map_mul e h.val x).symm
          rwa [hmul] at hf⟩
        map_add' f₁ f₂ := rfl
        map_smul' c f := rfl }
      { toFun F := ⟨fun y ↦ F.val (e.symm y), fun h' y ↦ by
          have hF := F.property (ψinv h') (e.symm y)
          change F.val (H.subtype (ψinv h') * e.symm y) =
              B'.ρ (ψ (ψinv h')) (F.val (e.symm y)) at hF
          have hmul : H.subtype (ψinv h') * e.symm y = e.symm (H'.subtype h' * y) := by
            have hsub : H.subtype (ψinv h') = e.symm h'.val := rfl
            rw [hsub, ← map_mul e.symm]
            rfl
          have hψ : ψ (ψinv h') = h' := eqvH.apply_symm_apply h'
          rwa [hmul, hψ] at hF⟩
        map_add' F₁ F₂ := rfl
        map_smul' c F := rfl }
      (by ext F x; change F.val (e.symm (e x)) = F.val x; rw [e.symm_apply_apply])
      (by ext f y; change f.val (e (e.symm y)) = f.val y; rw [e.apply_symm_apply])
  have e1 := indFDRepEquivCoind B
  have e2 := indFDRepEquivCoind (show FDRep k H from (Action.res (FGModuleCat k) ψ).obj B)
  refine LinearEquiv.toFDRepIso
    (X := (Action.res (FGModuleCat k) e.toMonoidHom).obj (TauCeti.indFDRep B))
    (Y := TauCeti.indFDRep (show FDRep k H from (Action.res (FGModuleCat k) ψ).obj B))
    (e1.toLinearEquiv.trans (coindEquiv.trans e2.symm.toLinearEquiv)) fun g x ↦ ?_
  have h1 : e1.toLinearEquiv ((TauCeti.indFDRep B).ρ (e g) x) =
      Representation.coind H'.subtype B'.ρ (e g) (e1.toLinearEquiv x) :=
    Representation.IntertwiningMap.isIntertwining _ _ e1.toIntertwiningMap (e g) x
  have h2 : e2.symm.toLinearEquiv
      (Representation.coind H.subtype
        ((forget₂ (FDRep k H) (Rep k H)).obj
          (show FDRep k H from (Action.res (FGModuleCat k) ψ).obj B)).ρ
        g (coindEquiv (e1.toLinearEquiv x))) =
      (TauCeti.indFDRep (show FDRep k H from (Action.res (FGModuleCat k) ψ).obj B)).ρ g
        (e2.symm.toLinearEquiv (coindEquiv (e1.toLinearEquiv x))) :=
    Representation.IntertwiningMap.isIntertwining _ _ e2.symm.toIntertwiningMap g
      (coindEquiv (e1.toLinearEquiv x))
  change e2.symm.toLinearEquiv (coindEquiv (e1.toLinearEquiv ((TauCeti.indFDRep B).ρ (e g) x))) =
    (TauCeti.indFDRep _).ρ g (e2.symm.toLinearEquiv (coindEquiv (e1.toLinearEquiv x)))
  rw [← h2]
  congr 1
  rw [h1]
  ext y
  change (e1.toLinearEquiv x).val (e y * e g) = (e1.toLinearEquiv x).val (e (y * g))
  rw [map_mul]

private noncomputable def descActionResIso {G₁ : Type v} {G₂ : Type w} [Group G₁] [Group G₂]
    (π : G₁ →* G₂) (hπ : Function.Surjective π) {U V : FDRep k G₂}
    (iso : (Action.res (FGModuleCat k) π).obj U ≅ (Action.res (FGModuleCat k) π).obj V) :
    U ≅ V :=
  Action.mkIso ((Action.forget (FGModuleCat k) G₁).mapIso iso) fun g₂ ↦ by
    obtain ⟨g₁, rfl⟩ := hπ g₂
    exact iso.hom.comm g₁

/-- The $M$-group property transfers across group isomorphisms `G ≃* G'` across arbitrary
universes. -/
theorem IsMGroup.of_mulEquiv {G' : Type w} [Group G'] (hG : IsMGroup k G) (e : G ≃* G') :
    IsMGroup k G' := by
  intro W' hW'
  let W : FDRep k G := (Action.res (FGModuleCat k) e.toMonoidHom).obj W'
  have hSimpleW : Simple W := by
    rw [FDRep.simple_iff_isIrreducible]
    change Representation.IsIrreducible (W'.ρ.comp e.toMonoidHom)
    rw [MonoidHom.isIrreducible_comp_surjective_iff e.toMonoidHom e.surjective]
    exact FDRep.isIrreducible_of_simple W'
  rcases hG W hSimpleW with ⟨H, hH, χ, ⟨isoW⟩⟩
  let H' : Subgroup G' := H.map (e : G →* G')
  have hH' : H'.FiniteIndex := Subgroup.FiniteIndex.map_of_surjective H e.surjective
  let χ' : H' →* kˣ := χ.comp (e.subgroupMap H).symm.toMonoidHom
  have hχ : (Action.res (FGModuleCat k)
      ((MulEquiv.subgroupCongr (rfl : H' = H.map (e : G →* G'))).symm.toMonoidHom.comp
        (e.subgroupMap H).toMonoidHom)).obj (FDRep.ofLinearCharacter χ') =
      FDRep.ofLinearCharacter χ := by
    rw [FDRep.actionRes_obj_ofLinearCharacter]
    refine congrArg FDRep.ofLinearCharacter (MonoidHom.ext fun h ↦ ?_)
    change χ ((e.subgroupMap H).symm (e.subgroupMap H h)) = χ h
    rw [MulEquiv.symm_apply_apply]
  obtain ⟨isoChar⟩ := TauCeti.nonempty_iso_indFDRep (eqToIso hχ)
  let isoRes : (Action.res (FGModuleCat k) e.toMonoidHom).obj W' ≅
      (Action.res (FGModuleCat k) e.toMonoidHom).obj
        (TauCeti.indFDRep (FDRep.ofLinearCharacter χ')) :=
    isoW ≪≫ isoChar.symm ≪≫
      (actionResMulEquivIndFDRepIso e rfl (FDRep.ofLinearCharacter χ')).symm
  exact ⟨H', hH', χ', ⟨descActionResIso e.toMonoidHom e.surjective isoRes⟩⟩

/-- Isomorphic groups (possibly in distinct universes) are simultaneously $M$-groups over `k`. -/
theorem isMGroup_congr {G' : Type w} [Group G'] (e : G ≃* G') :
    IsMGroup k G ↔ IsMGroup k G' :=
  ⟨fun h ↦ h.of_mulEquiv e, fun h ↦ h.of_mulEquiv e.symm⟩

/-- Restricting the quotient projection `QuotientGroup.mk' N` to a subgroup `H ≤ G` satisfying
`H ≤ Q.comap (QuotientGroup.mk' N)` yields a group homomorphism `H →* Q`. -/
@[expose]
def quotientMkSubgroupHom {N : Subgroup G} [N.Normal] {Q : Subgroup (G ⧸ N)} {H : Subgroup G}
    (hHQ : H ≤ Q.comap (QuotientGroup.mk' N)) : H →* Q where
  toFun h := ⟨QuotientGroup.mk' N h.val, hHQ h.property⟩
  map_one' := Subtype.ext (map_one (QuotientGroup.mk' N))
  map_mul' a b := Subtype.ext (map_mul (QuotientGroup.mk' N) a.val b.val)

/-- Definitional characterization of `FDRep.quotientMkSubgroupHom` on elements. -/
theorem quotientMkSubgroupHom_def {N : Subgroup G} [N.Normal] {Q : Subgroup (G ⧸ N)}
    {H : Subgroup G} (hHQ : H ≤ Q.comap (QuotientGroup.mk' N)) (h : H) :
    quotientMkSubgroupHom hHQ h = ⟨QuotientGroup.mk' N h.val, hHQ h.property⟩ := rfl

/-- Coercion of `FDRep.quotientMkSubgroupHom hHQ h` to `G ⧸ N` equals `QuotientGroup.mk' N h.1`. -/
@[simp, grind =] theorem coe_quotientMkSubgroupHom_apply {N : Subgroup G} [N.Normal]
    {Q : Subgroup (G ⧸ N)} {H : Subgroup G} (hHQ : H ≤ Q.comap (QuotientGroup.mk' N)) (h : H) :
    (quotientMkSubgroupHom hHQ h : G ⧸ N) = QuotientGroup.mk' N h.val := rfl

private lemma coindQuotientPullback_const {V : Type w} [AddCommGroup V] [Module k V]
    {N : Subgroup G} [hN : N.Normal] {Q : Subgroup (G ⧸ N)} {H : Subgroup G}
    (hHQ : H = Q.comap (QuotientGroup.mk' N)) (ρ : Representation k Q V)
    (F : Representation.coindV H.subtype (ρ.comp (quotientMkSubgroupHom hHQ.le)))
    (x y : G) (hrel : QuotientGroup.leftRel N x y) :
    F.val x = F.val y := by
  have hN_le : N ≤ H := by
    rw [hHQ]
    intro n hn
    change QuotientGroup.mk' N n ∈ Q
    rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff n).mpr hn]
    exact Q.one_mem
  have hxy : y * x⁻¹ ∈ N := by
    have hx : x⁻¹ * y ∈ N := QuotientGroup.leftRel_apply.mp hrel
    have hconj := hN.conj_mem (x⁻¹ * y) hx x
    have heq : x * (x⁻¹ * y) * x⁻¹ = y * x⁻¹ := by group
    rwa [heq] at hconj
  let nH : H := ⟨y * x⁻¹, hN_le hxy⟩
  have hφn : quotientMkSubgroupHom hHQ.le nH = 1 := by
    ext
    change QuotientGroup.mk' N (y * x⁻¹) = 1
    rw [QuotientGroup.mk'_apply]
    exact (QuotientGroup.eq_one_iff _).mpr hxy
  have hF := F.property nH x
  have hmul : H.subtype nH * x = y := inv_mul_cancel_right y x
  change F.val (H.subtype nH * x) = ρ (quotientMkSubgroupHom hHQ.le nH) (F.val x) at hF
  rw [hmul, hφn, map_one, _root_.one_apply_eq_self] at hF
  exact hF.symm

private noncomputable def coindQuotientPullbackTo {V : Type w} [AddCommGroup V] [Module k V]
    {N : Subgroup G} [N.Normal] {Q : Subgroup (G ⧸ N)} {H : Subgroup G}
    (hHQ : H = Q.comap (QuotientGroup.mk' N)) (ρ : Representation k Q V) :
    Representation.coindV Q.subtype ρ →ₗ[k]
      Representation.coindV H.subtype (ρ.comp (quotientMkSubgroupHom hHQ.le)) where
  toFun f := ⟨fun g ↦ f.val (QuotientGroup.mk' N g), fun h x ↦ by
    have h1 := f.property (quotientMkSubgroupHom hHQ.le h) (QuotientGroup.mk' N x)
    change f.val (Q.subtype (quotientMkSubgroupHom hHQ.le h) * QuotientGroup.mk' N x) =
      ρ (quotientMkSubgroupHom hHQ.le h) (f.val (QuotientGroup.mk' N x)) at h1
    have hmul : Q.subtype (quotientMkSubgroupHom hHQ.le h) * QuotientGroup.mk' N x =
        QuotientGroup.mk' N (H.subtype h * x) :=
      (map_mul (QuotientGroup.mk' N) h.val x).symm
    rwa [hmul] at h1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def coindQuotientPullbackInv {V : Type w} [AddCommGroup V] [Module k V]
    {N : Subgroup G} [N.Normal] {Q : Subgroup (G ⧸ N)} {H : Subgroup G}
    (hHQ : H = Q.comap (QuotientGroup.mk' N)) (ρ : Representation k Q V) :
    Representation.coindV H.subtype (ρ.comp (quotientMkSubgroupHom hHQ.le)) →ₗ[k]
      Representation.coindV Q.subtype ρ where
  toFun F := ⟨Quotient.lift F.val (coindQuotientPullback_const hHQ ρ F), fun q y ↦ by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N y
    obtain ⟨h₀, hh₀⟩ := QuotientGroup.mk'_surjective N q.val
    have hh₀H : h₀ ∈ H := by
      rw [hHQ]
      change QuotientGroup.mk' N h₀ ∈ Q
      rw [hh₀]
      exact q.property
    have hφ₀ : quotientMkSubgroupHom hHQ.le ⟨h₀, hh₀H⟩ = q := Subtype.ext hh₀
    have hq : Q.subtype q * QuotientGroup.mk' N x = QuotientGroup.mk' N (h₀ * x) := by
      change q.val * QuotientGroup.mk' N x = _
      rw [← hh₀, ← map_mul]
    rw [hq]
    change F.val (h₀ * x) = ρ q (F.val x)
    exact (F.property ⟨h₀, hh₀H⟩ x).trans
      (by change ρ (quotientMkSubgroupHom hHQ.le ⟨h₀, hh₀H⟩) _ = _; rw [hφ₀])⟩
  map_add' _ _ := by ext y; obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N y; rfl
  map_smul' _ _ := by ext y; obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N y; rfl

private noncomputable def coindQuotientPullbackLinearEquiv {V : Type w} [AddCommGroup V]
    [Module k V] {N : Subgroup G} [N.Normal] {Q : Subgroup (G ⧸ N)} {H : Subgroup G}
    (hHQ : H = Q.comap (QuotientGroup.mk' N)) (ρ : Representation k Q V) :
    Representation.coindV Q.subtype ρ ≃ₗ[k]
      Representation.coindV H.subtype (ρ.comp (quotientMkSubgroupHom hHQ.le)) :=
  LinearEquiv.ofLinearMap (coindQuotientPullbackTo hHQ ρ) (coindQuotientPullbackInv hHQ ρ)
    (by ext F x; rfl)
    (by ext f y; obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N y; rfl)

/-- Canonical isomorphism identifying the inflation of `TauCeti.indFDRep B` along
`QuotientGroup.mk' N` with `TauCeti.indFDRep` from the preimage subgroup `H = Q.comap π`. -/
noncomputable def actionResQuotientMkIndFDRepIso {N : Subgroup G} [N.Normal]
    {Q : Subgroup (G ⧸ N)} [Q.FiniteIndex] {H : Subgroup G} [H.FiniteIndex]
    (hHQ : H = Q.comap (QuotientGroup.mk' N)) (B : FDRep k Q) :
    (Action.res (FGModuleCat k) (QuotientGroup.mk' N)).obj (TauCeti.indFDRep B) ≅
      @TauCeti.indFDRep k G _ _ H _
        ((Action.res (FGModuleCat k) (G := H) (H := Q) (quotientMkSubgroupHom hHQ.le)).obj B) := by
  let ψ : H →* Q := quotientMkSubgroupHom hHQ.le
  let BH : FDRep k H := (Action.res (FGModuleCat k) (G := H) (H := Q) ψ).obj B
  let B_rep : Rep k Q := (forget₂ (FDRep k Q) (Rep k Q)).obj B
  let BH_rep : Rep k H := (forget₂ (FDRep k H) (Rep k H)).obj BH
  have hBH_ρ : BH_rep.ρ = B_rep.ρ.comp ψ := by
    rw [FDRep.forget₂_ρ, FDRep.forget₂_ρ]
    rfl
  have e1 := indFDRepEquivCoind B
  have e2 := indFDRepEquivCoind BH
  let eCast : Representation.coindV H.subtype (B_rep.ρ.comp ψ) ≃ₗ[k]
      Representation.coindV H.subtype BH_rep.ρ :=
    LinearEquiv.ofEq _ _ (congrArg (Representation.coindV H.subtype) hBH_ρ.symm)
  let eCoind := (coindQuotientPullbackLinearEquiv hHQ B_rep.ρ).trans eCast
  refine LinearEquiv.toFDRepIso
    (X := (Action.res (FGModuleCat k) (QuotientGroup.mk' N)).obj (TauCeti.indFDRep B))
    (Y := TauCeti.indFDRep BH)
    (e1.toLinearEquiv.trans (eCoind.trans e2.symm.toLinearEquiv)) fun g x ↦ ?_
  have h1 : e1.toLinearEquiv ((TauCeti.indFDRep B).ρ (QuotientGroup.mk' N g) x) =
      Representation.coind Q.subtype B_rep.ρ
        (QuotientGroup.mk' N g) (e1.toLinearEquiv x) :=
    Representation.IntertwiningMap.isIntertwining _ _ e1.toIntertwiningMap
      (QuotientGroup.mk' N g) x
  have h2 : e2.symm.toLinearEquiv
      (Representation.coind H.subtype BH_rep.ρ
        g (eCoind (e1.toLinearEquiv x))) =
      (TauCeti.indFDRep BH).ρ g (e2.symm.toLinearEquiv (eCoind (e1.toLinearEquiv x))) :=
    Representation.IntertwiningMap.isIntertwining _ _ e2.symm.toIntertwiningMap g
      (eCoind (e1.toLinearEquiv x))
  change e2.symm.toLinearEquiv
      (eCoind (e1.toLinearEquiv ((TauCeti.indFDRep B).ρ (QuotientGroup.mk' N g) x))) =
    (TauCeti.indFDRep BH).ρ g (e2.symm.toLinearEquiv (eCoind (e1.toLinearEquiv x)))
  rw [← h2]
  congr 1
  rw [h1]
  ext y
  change ((eCast (coindQuotientPullbackLinearEquiv hHQ B_rep.ρ
      (Representation.coind Q.subtype B_rep.ρ (QuotientGroup.mk' N g)
          (e1.toLinearEquiv x)))).val y) =
    (eCast (coindQuotientPullbackLinearEquiv hHQ B_rep.ρ (e1.toLinearEquiv x))).val (y * g)
  have heCast (u : Representation.coindV H.subtype (B_rep.ρ.comp ψ)) : (eCast u).val = u.val := rfl
  rw [heCast, heCast]
  change (e1.toLinearEquiv x).val (QuotientGroup.mk' N y * QuotientGroup.mk' N g) =
    (e1.toLinearEquiv x).val (QuotientGroup.mk' N (y * g))
  rw [map_mul]

/-- Inflating a representation `W : FDRep k (G ⧸ N)` induced from `Q ≤ G ⧸ N` along
`QuotientGroup.mk' N` produces a representation of `G` induced from `Q.comap (QuotientGroup.mk' N)`.
-/
theorem IsInducedFrom.actionRes_quotientMk {N : Subgroup G} [N.Normal]
    {Q : Subgroup (G ⧸ N)} {W : FDRep k (G ⧸ N)} (hW : W.IsInducedFrom Q) :
    IsInducedFrom (Q.comap (QuotientGroup.mk' N))
      ((Action.res (FGModuleCat k) (QuotientGroup.mk' N)).obj W) := by
  rcases hW with ⟨hQ, B, ⟨eW⟩⟩
  let π := QuotientGroup.mk' N
  have hH_idx : (Q.comap π).index = Q.index := by
    rw [Subgroup.index_comap, π.range_eq_top_of_surjective (QuotientGroup.mk'_surjective N),
      Subgroup.relIndex_top_right]
  have hH : (Q.comap π).FiniteIndex := ⟨hH_idx ▸ hQ.index_ne_zero⟩
  refine ⟨hH, (Action.res (FGModuleCat k) (G := Q.comap π) (H := Q)
      (quotientMkSubgroupHom le_rfl)).obj B,
    ⟨(Action.res (FGModuleCat k) π).mapIso eW ≪≫ actionResQuotientMkIndFDRepIso rfl B⟩⟩

/-- Inflating a monomial representation of `G ⧸ N` along `QuotientGroup.mk' N` produces a monomial
representation of `G`. -/
theorem IsMonomial.actionRes_quotientMk {N : Subgroup G} [N.Normal] {W : FDRep k (G ⧸ N)}
    (hW : W.IsMonomial) :
    IsMonomial ((Action.res (FGModuleCat k) (QuotientGroup.mk' N)).obj W) := by
  rcases hW with ⟨Q, hQ, χQ, ⟨eW⟩⟩
  let π := QuotientGroup.mk' N
  have hH_idx : (Q.comap π).index = Q.index := by
    rw [Subgroup.index_comap, π.range_eq_top_of_surjective (QuotientGroup.mk'_surjective N),
      Subgroup.relIndex_top_right]
  have hH : (Q.comap π).FiniteIndex := ⟨hH_idx ▸ hQ.index_ne_zero⟩
  let φ : Q.comap π →* Q := quotientMkSubgroupHom le_rfl
  have hlin : (Action.res (FGModuleCat k) (G := Q.comap π) (H := Q) φ).obj
      (FDRep.ofLinearCharacter χQ) = FDRep.ofLinearCharacter (χQ.comp φ) :=
    FDRep.actionRes_obj_ofLinearCharacter φ χQ
  obtain ⟨isoLin⟩ := @TauCeti.nonempty_iso_indFDRep k G _ _ (Q.comap π) hH _ _ (eqToIso hlin)
  refine ⟨Q.comap π, hH, χQ.comp φ,
    ⟨(Action.res (FGModuleCat k) π).mapIso eW ≪≫
      actionResQuotientMkIndFDRepIso rfl (FDRep.ofLinearCharacter χQ) ≪≫ isoLin⟩⟩

/-- **Dornhoff–Isaacs Quotient Theorem**: over an arbitrary field `k` and group `G` (without
characteristic, algebraic-closure, or finiteness assumptions), every quotient `G ⧸ N` of an
$M$-group over `k` is an $M$-group over `k`. -/
theorem IsMGroup.quotient (N : Subgroup G) [N.Normal] (hG : IsMGroup k G) :
    IsMGroup k (G ⧸ N) := by
  intro W hSimpleW
  let π := QuotientGroup.mk' N
  let W' : FDRep k G := (Action.res (FGModuleCat k) π).obj W
  have hSimpleW' : Simple W' := by
    rw [FDRep.simple_iff_isIrreducible]
    change Representation.IsIrreducible (W.ρ.comp π)
    rw [MonoidHom.isIrreducible_comp_surjective_iff π (QuotientGroup.mk'_surjective N)]
    exact FDRep.isIrreducible_of_simple W
  have hN_ker : N ≤ W'.ρ.ker := by
    intro n hn
    rw [MonoidHom.mem_ker]
    change W.ρ (QuotientGroup.mk' N n) = 1
    rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff n).mpr hn, map_one]
  rcases hG W' hSimpleW' with ⟨H, hH, χ, ⟨e₁⟩⟩
  have hker_eq : W'.ρ.ker = (χ.ker.map H.subtype).normalCore :=
    (FDRep.isoToEquiv e₁).ker_eq.trans (ker_indFDRep_ofLinearCharacter χ)
  have hN_le_map : N ≤ χ.ker.map H.subtype :=
    (hN_ker.trans_eq hker_eq).trans (Subgroup.normalCore_le _)
  have hNH : N ≤ H := hN_le_map.trans (Subgroup.map_subtype_le χ.ker)
  let Q : Subgroup (G ⧸ N) := H.map π
  have hQ : Q.FiniteIndex := Subgroup.finiteIndex_map_mk' H N
  have hHQ : H = Q.comap π := by
    rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_of_le_left hNH]
  let φ : H →* Q := quotientMkSubgroupHom hHQ.le
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨y, h, hh, rfl⟩
    exact ⟨⟨h, hh⟩, rfl⟩
  have hφ_ker : φ.ker ≤ χ.ker := by
    intro h hh
    have hhN : h.val ∈ N := by
      have hπ : QuotientGroup.mk' N h.val = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp hh)
      rw [QuotientGroup.mk'_apply] at hπ
      exact (QuotientGroup.eq_one_iff h.val).mp hπ
    obtain ⟨h', hh'ker, hh'eq⟩ := Subgroup.mem_map.mp (hN_le_map hhN)
    obtain rfl : h' = h := H.subtype_injective hh'eq
    exact hh'ker
  let χQ : Q →* kˣ :=
    (QuotientGroup.lift φ.ker χ hφ_ker).comp
      (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj).symm.toMonoidHom
  have hχQ : χQ.comp φ = χ := by
    ext h
    have hsymm : (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj).symm (φ h) =
        QuotientGroup.mk h :=
      (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj).symm_apply_eq.mpr rfl
    change Units.val (QuotientGroup.lift φ.ker χ hφ_ker
      ((QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj).symm (φ h))) = Units.val (χ h)
    rw [hsymm, QuotientGroup.lift_mk]
  have hResObj : (Action.res (FGModuleCat k) (G := H) (H := Q) φ).obj
      (FDRep.ofLinearCharacter χQ) =
      FDRep.ofLinearCharacter χ := by
    rw [FDRep.actionRes_obj_ofLinearCharacter, hχQ]
  obtain ⟨isoChar⟩ := TauCeti.nonempty_iso_indFDRep (eqToIso hResObj)
  let e₂ : (Action.res (FGModuleCat k) π).obj W ≅
      (Action.res (FGModuleCat k) π).obj (TauCeti.indFDRep (FDRep.ofLinearCharacter χQ)) :=
    e₁ ≪≫ isoChar.symm ≪≫ (actionResQuotientMkIndFDRepIso hHQ (FDRep.ofLinearCharacter χQ)).symm
  exact ⟨Q, hQ, χQ, ⟨descActionResIso π (QuotientGroup.mk'_surjective N) e₂⟩⟩

/-- **Taketa–Dade–Isaacs Theorem**: over an algebraically closed field of characteristic zero,
every finite nilpotent group (in any universe) is an $M$-group. -/
theorem isMGroup_of_isNilpotent [IsAlgClosed k] [CharZero k] [Finite G] [Group.IsNilpotent G] :
    IsMGroup k G := by
  let e : Shrink.{u} G ≃* G := Shrink.mulEquiv
  have : Group.IsNilpotent (Shrink.{u} G) := (Group.isNilpotent_congr e).mpr ‹_›
  have hShrink : IsMGroup k (Shrink.{u} G) := by
    intro W hW
    obtain ⟨H, χ, ⟨isoW⟩⟩ :=
      FDRep.exists_nonempty_iso_indFDRep_ofLinearCharacter_of_isNilpotent W
    exact ⟨H, inferInstance, χ, ⟨isoW⟩⟩
  exact hShrink.of_mulEquiv e

end QuotientAndMulEquiv

/-! ### Poincaré Factorial Primitivity Bound for Simple Groups -/

section SimpleGroupBound

variable {k : Type u} {G : Type v} [Field k] [Group G] [IsSimpleGroup G] [Finite G]

/-- **Poincaré Factorial Primitivity Bound**: if `G` is a finite simple group and `W : FDRep k G`
is simple with `(Module.finrank k W).factorial < Nat.card G`, then `W` is primitive. -/
theorem isPrimitiveRep_of_isSimpleGroup_of_factorial_lt_card (W : FDRep k G) [Simple W]
    (hbound : (Module.finrank k W).factorial < Nat.card G) : W.IsPrimitiveRep := by
  refine ⟨‹Simple W›, ?_⟩
  rintro ⟨H, hHtop, hH, A, ⟨e⟩⟩
  have : Nontrivial W := (FDRep.isIrreducible_of_simple W).nontrivial
  have hW_pos : 0 < Module.finrank k W := Module.finrank_pos
  have hdim : Module.finrank k W = H.index * Module.finrank k A := by
    rw [(FDRep.isoToLinearEquiv e).finrank_eq]
    exact @TauCeti.finrank_indFDRep k G _ _ H hH A
  have hA_pos : 0 < Module.finrank k A := by
    by_contra hA0
    have hA_eq : Module.finrank k A = 0 := Nat.eq_zero_of_not_pos hA0
    rw [hA_eq, mul_zero] at hdim
    omega
  have hidx_le : H.index ≤ Module.finrank k W := by
    rw [hdim]
    exact Nat.le_mul_of_pos_right H.index hA_pos
  have hfac_lt : H.index.factorial < Nat.card G :=
    (Nat.factorial_le hidx_le).trans_lt hbound
  have hH_card_lt : Nat.card H < Nat.card (⊤ : Subgroup G) :=
    Subgroup.card_lt_of_lt (lt_top_iff_ne_top.mpr hHtop)
  have hcore_bot : H.normalCore = ⊥ :=
    (Subgroup.normalCore_normal H).eq_bot_or_eq_top.resolve_right fun htop ↦
      (lt_of_le_of_lt (Subgroup.card_le_of_le H.normalCore_le) hH_card_lt).ne
        (congrArg (fun S : Subgroup G ↦ Nat.card S) htop)
  have hcard_le : Nat.card G ≤ H.index.factorial := by
    have hbot_idx : (⊥ : Subgroup G).index = Nat.card G := by
      have hmul := (⊥ : Subgroup G).card_mul_index
      rw [Subgroup.card_bot, one_mul] at hmul
      exact hmul
    rw [← hbot_idx, ← hcore_bot]
    exact H.index_normalCore_le_factorial_index
  exact Nat.lt_irrefl _ (hfac_lt.trans_le hcard_le)

/-- If `G` is a finite simple group and `W : FDRep k G` is simple with
`(Module.finrank k W).factorial < Nat.card G` and `1 < Module.finrank k W`, then `W` is not
monomial. -/
theorem not_isMonomial_of_isSimpleGroup_of_factorial_lt_card (W : FDRep k G) [Simple W]
    (hbound : (Module.finrank k W).factorial < Nat.card G) (hdim : 1 < Module.finrank k W) :
    ¬ W.IsMonomial := by
  intro hmon
  have hprim := isPrimitiveRep_of_isSimpleGroup_of_factorial_lt_card W hbound
  have heq1 := hprim.finrank_eq_one_of_isMonomial hmon
  omega

/-- If a finite simple group `G` admits a simple representation `W : FDRep k G` with
`(Module.finrank k W).factorial < Nat.card G` and `1 < Module.finrank k W`, then `G` is not an
$M$-group over `k`. -/
theorem not_isMGroup_of_isSimpleGroup_of_factorial_lt_card (W : FDRep k G) [Simple W]
    (hbound : (Module.finrank k W).factorial < Nat.card G) (hdim : 1 < Module.finrank k W) :
    ¬ IsMGroup k G :=
  fun hG ↦ not_isMonomial_of_isSimpleGroup_of_factorial_lt_card W hbound hdim hG.isMonomial

end SimpleGroupBound

end FDRep

/-! ### Separation Witnesses for Monomiality, Primitivity, and $M$-Groups -/

namespace Representation

private def altThreeCycle {α : Type*} [Fintype α] [DecidableEq α] {x y z : α}
    (hxy : x ≠ y) (hyz : y ≠ z) : alternatingGroup α :=
  ⟨Equiv.swap x y * Equiv.swap y z,
    Equiv.Perm.mul_mem_alternatingGroup_of_isSwap ⟨x, y, hxy, rfl⟩ ⟨y, z, hyz, rfl⟩⟩

private theorem altThreeCycle_inv_smul_fst {α : Type*} [Fintype α] [DecidableEq α] {x y z : α}
    (hxy : x ≠ y) (hyz : y ≠ z) :
    (altThreeCycle hxy hyz)⁻¹ • x = z := by
  change (Equiv.swap y z * Equiv.swap x y) x = z
  simp

private theorem altThreeCycle_inv_smul_snd {α : Type*} [Fintype α] [DecidableEq α] {x y z : α}
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    (altThreeCycle hxy hyz)⁻¹ • y = x := by
  change (Equiv.swap y z * Equiv.swap x y) y = x
  rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hxy hxz]

private theorem altThreeCycle_inv_smul_trd {α : Type*} [Fintype α] [DecidableEq α] {x y z : α}
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    (altThreeCycle hxy hyz)⁻¹ • z = y := by
  change (Equiv.swap y z * Equiv.swap x y) z = y
  rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hxz.symm hyz.symm, Equiv.swap_apply_right]

private theorem altThreeCycle_inv_smul_of_ne {α : Type*} [Fintype α] [DecidableEq α] {x y z t : α}
    (hxy : x ≠ y) (hyz : y ≠ z) (htx : t ≠ x) (hty : t ≠ y) (htz : t ≠ z) :
    (altThreeCycle hxy hyz)⁻¹ • t = t := by
  change (Equiv.swap y z * Equiv.swap x y) t = t
  rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne htx hty,
    Equiv.swap_apply_of_ne_of_ne hty htz]

/-- Over any field `k` in which `(5 : k) ≠ 0`, the `4`-dimensional standard augmentation
representation of `alternatingGroup (Fin 5)` is irreducible. -/
theorem isIrreducible_augmentation_altFive {k : Type u} [Field k] (hchar : (5 : k) ≠ 0) :
    (TauCeti.augmentationSubrepresentation k (alternatingGroup (Fin 5))
      (Fin 5)).toRepresentation.IsIrreducible := by
  apply Representation.isIrreducible_toRepresentation_of_isAtom
  set W₀ := TauCeti.augmentationSubrepresentation k (alternatingGroup (Fin 5)) (Fin 5)
  refine ⟨?_, fun τ hτ ↦ ?_⟩
  · intro hbot
    have hmem : (MonoidAlgebra.single (0 : Fin 5) 1 - MonoidAlgebra.single 1 1 :
        MonoidAlgebra k (Fin 5)) ∈ W₀ :=
      TauCeti.single_sub_single_mem_augmentationSubrepresentation 0 1
    rw [hbot] at hmem
    have hne : (MonoidAlgebra.single (0 : Fin 5) 1 - MonoidAlgebra.single 1 1 :
        MonoidAlgebra k (Fin 5)) ≠ 0 :=
      sub_ne_zero.mpr ((MonoidAlgebra.single_left_injective one_ne_zero).ne (by decide))
    exact hne ((Submodule.mem_bot k).mp hmem)
  · by_contra hτbot
    have hτne : τ.toSubmodule ≠ ⊥ := fun hc ↦
      hτbot (Subrepresentation.toSubmodule_injective hc)
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hτne
    have hvker : (MonoidAlgebra.basis (Fin 5) k).sumCoords v = 0 :=
      TauCeti.mem_augmentationSubrepresentation_iff.mp (hτ.le hv)
    have hcard5 : (Fintype.card (Fin 5) : k) ≠ 0 := by simpa using hchar
    obtain ⟨a, b, hab, hcoeff⟩ :=
      (MonoidAlgebra.basis (Fin 5) k).exists_repr_ne_of_ne_zero_of_sumCoords_eq_zero
        (IsRegular.of_ne_zero hcard5).left hv0 hvker
    obtain ⟨c, -, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := ({a, b} : Finset (Fin 5))) (t := Finset.univ)
      (by grw [Finset.card_le_two]; decide)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
    obtain ⟨d, -, hd⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := ({a, b, c} : Finset (Fin 5))) (t := Finset.univ)
      (by grw [Finset.card_insert_le, Finset.card_le_two]; decide)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd
    obtain ⟨e, -, he⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := ({a, b, c, d} : Finset (Fin 5))) (t := Finset.univ)
      (by grw [Finset.card_insert_le, Finset.card_insert_le, Finset.card_le_two]; decide)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he
    have huniv : ({a, b, c, d, e} : Finset (Fin 5)) = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      have hcd : ({a, b, c, d, e} : Finset (Fin 5)).card = 5 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_pair (Ne.symm he.2.2.2)]
        · simp [Ne.symm hd.2.2, Ne.symm he.2.2.1]
        · simp [Ne.symm hc.2, Ne.symm hd.2.1, Ne.symm he.2.1]
        · simp [hab, Ne.symm hc.1, Ne.symm hd.1, Ne.symm he.1]
      simp [hcd]
    let g1 := altThreeCycle hab (Ne.symm hc.2)
    let u := v - Representation.ofMulAction k (alternatingGroup (Fin 5)) (Fin 5) g1 v
    have hu_mem : u ∈ τ.toSubmodule := Submodule.sub_mem _ hv (τ.apply_mem_toSubmodule g1 hv)
    let g2 := altThreeCycle (Ne.symm hd.2.1) (Ne.symm he.2.2.2)
    let w := u - Representation.ofMulAction k (alternatingGroup (Fin 5)) (Fin 5) g2 u
    have hw_mem : w ∈ τ.toSubmodule :=
      Submodule.sub_mem _ hu_mem (τ.apply_mem_toSubmodule g2 hu_mem)
    have hw_eq : w = (v.coeff b - v.coeff a) •
        (MonoidAlgebra.single b 1 - MonoidAlgebra.single d 1 : MonoidAlgebra k (Fin 5)) := by
      ext q
      have hq : q ∈ ({a, b, c, d, e} : Finset (Fin 5)) := by
        rw [huniv]
        exact Finset.mem_univ q
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      have hu_coeff : ∀ t : Fin 5, u.coeff t = v.coeff t - v.coeff (g1⁻¹ • t) := fun t ↦ by
        simp [u, Representation.coeff_ofMulAction]
      have hw_coeff : ∀ t : Fin 5, w.coeff t = u.coeff t - u.coeff (g2⁻¹ • t) := fun t ↦ by
        simp [w, Representation.coeff_ofMulAction]
      rcases hq with rfl | rfl | rfl | rfl | rfl
      · rw [hw_coeff, altThreeCycle_inv_smul_of_ne _ _ hab (Ne.symm hd.1) (Ne.symm he.1), sub_self]
        simp [Ne.symm hab, Ne.symm hd.1]
      · rw [hw_coeff, altThreeCycle_inv_smul_fst, hu_coeff, hu_coeff,
          altThreeCycle_inv_smul_snd _ _ (Ne.symm hc.1),
          altThreeCycle_inv_smul_of_ne _ _ he.1 he.2.1 he.2.2.1, sub_self, sub_zero]
        simp [hd.2.1]
      · rw [hw_coeff,
          altThreeCycle_inv_smul_of_ne _ _ hc.2 (Ne.symm hd.2.2) (Ne.symm he.2.2.1), sub_self]
        simp [hc.2, Ne.symm hd.2.2]
      · rw [hw_coeff, altThreeCycle_inv_smul_snd _ _ (Ne.symm he.2.1), hu_coeff, hu_coeff,
          altThreeCycle_inv_smul_of_ne _ _ hd.1 hd.2.1 hd.2.2,
          altThreeCycle_inv_smul_snd _ _ (Ne.symm hc.1), sub_self, zero_sub]
        simp [Ne.symm hd.2.1]
      · rw [hw_coeff, altThreeCycle_inv_smul_trd _ _ (Ne.symm he.2.1), hu_coeff, hu_coeff,
          altThreeCycle_inv_smul_of_ne _ _ he.1 he.2.1 he.2.2.1,
          altThreeCycle_inv_smul_of_ne _ _ hd.1 hd.2.1 hd.2.2, sub_self, sub_self]
        simp [he.2.1, he.2.2.2]
    rw [hw_eq] at hw_mem
    have hba : v.coeff b - v.coeff a ≠ 0 := sub_ne_zero.mpr hcoeff.symm
    have hbd_mem : (MonoidAlgebra.single b 1 - MonoidAlgebra.single d 1 :
        MonoidAlgebra k (Fin 5)) ∈ τ.toSubmodule := by
      simpa [smul_smul, inv_mul_cancel₀ hba] using
        τ.toSubmodule.smul_mem (v.coeff b - v.coeff a)⁻¹ hw_mem
    have hall_mem : ∀ z : Fin 5,
        (MonoidAlgebra.single z 1 - MonoidAlgebra.single b 1 : MonoidAlgebra k (Fin 5)) ∈
          τ.toSubmodule := by
      intro z
      by_cases hzb : z = b
      · subst hzb; simp
      by_cases hzd : z = d
      · subst hzd; simpa using τ.toSubmodule.neg_mem hbd_mem
      obtain ⟨p, -, hp⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (s := ({b, d, z} : Finset (Fin 5))) (t := Finset.univ)
        (by grw [Finset.card_insert_le, Finset.card_le_two]; decide)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
      let g3 := altThreeCycle (Ne.symm hzd) (Ne.symm hp.2.2)
      have hm := τ.apply_mem_toSubmodule g3 hbd_mem
      rw [map_sub, Representation.ofMulAction_single, Representation.ofMulAction_single] at hm
      have hgb : g3 • b = b := by
        simp [g3, altThreeCycle, Subgroup.smul_def, Equiv.Perm.smul_def, Equiv.swap_apply_def,
          Ne.symm hd.2.1, Ne.symm hzb, Ne.symm hp.1]
      have hgd : g3 • d = z := by
        simp [g3, altThreeCycle, Subgroup.smul_def, Equiv.Perm.smul_def, Equiv.swap_apply_def,
          Ne.symm hzd, Ne.symm hp.2.1]
      rw [hgb, hgd] at hm
      simpa using τ.toSubmodule.neg_mem hm
    have hle : W₀ ≤ τ := by
      intro x hx
      have hx' : x ∈ LinearMap.ker (MonoidAlgebra.basis (Fin 5) k).sumCoords :=
        TauCeti.mem_augmentationSubrepresentation_iff.mp hx
      rw [(MonoidAlgebra.basis (Fin 5) k).ker_sumCoords_eq_span b] at hx'
      exact Submodule.span_le.mpr (by rintro y ⟨z, rfl⟩; exact hall_mem z) hx'
    exact hτ.ne (le_antisymm hτ.le hle)

end Representation

namespace FDRep

section DihedralFourWitness

/-- Over `ℂ`, the dihedral group `DihedralGroup 4` of order `8` is an $M$-group. -/
theorem isMGroup_complex_dihedralGroupFour : IsMGroup ℂ (DihedralGroup 4) := by
  have : Group.IsNilpotent (DihedralGroup 4) :=
    (IsPGroup.of_card (p := 2) (n := 3) (by rw [DihedralGroup.nat_card]; norm_num)).isNilpotent
  exact isMGroup_of_isNilpotent

/-- `DihedralGroup 4` is nonabelian, making `isMGroup_complex_dihedralGroupFour` a nonabelian
$M$-group witness. -/
theorem exists_mul_ne_comm_dihedralGroupFour :
    ∃ g h : DihedralGroup 4, g * h ≠ h * g :=
  ⟨DihedralGroup.r 1, DihedralGroup.sr 0, by decide⟩

/-- The `2`-dimensional complex representation of `DihedralGroup 4` induced from a faithful
order-`4` character of its rotation subgroup. -/
@[expose]
noncomputable def dihedralFourTwoDimRep : FDRep ℂ (DihedralGroup 4) :=
  TauCeti.indFDRep (FDRep.ofLinearCharacter TauCeti.dihedralGroupFourRotationChar)

/-- Definitional unfolding of `FDRep.dihedralFourTwoDimRep`. -/
theorem dihedralFourTwoDimRep_def : dihedralFourTwoDimRep =
    TauCeti.indFDRep (FDRep.ofLinearCharacter TauCeti.dihedralGroupFourRotationChar) := rfl

/-- `FDRep.dihedralFourTwoDimRep` has dimension `2` over `ℂ`. -/
@[simp, grind =]
theorem finrank_dihedralFourTwoDimRep : Module.finrank ℂ dihedralFourTwoDimRep = 2 :=
  TauCeti.finrank_indFDRep_ofLinearCharacter_dihedralGroupFourRotationChar

/-- `FDRep.dihedralFourTwoDimRep` is simple in `FDRep ℂ (DihedralGroup 4)`. -/
scoped instance simple_dihedralFourTwoDimRep : Simple dihedralFourTwoDimRep :=
  TauCeti.simple_indFDRep_ofLinearCharacter_dihedralGroupFourRotationChar

/-- `FDRep.dihedralFourTwoDimRep` is a monomial representation. -/
theorem isMonomial_dihedralFourTwoDimRep : dihedralFourTwoDimRep.IsMonomial :=
  ⟨TauCeti.dihedralRotations 4, inferInstance, TauCeti.dihedralGroupFourRotationChar,
    ⟨Iso.refl _⟩⟩

/-- `FDRep.dihedralFourTwoDimRep` is imprimitive. -/
theorem isImprimitive_dihedralFourTwoDimRep : dihedralFourTwoDimRep.IsImprimitive :=
  isMonomial_dihedralFourTwoDimRep.isImprimitive_of_finrank_gt_one (by simp)

/-- `FDRep.dihedralFourTwoDimRep` is simple and monomial, yet not primitive. -/
theorem not_isPrimitiveRep_dihedralFourTwoDimRep : ¬ dihedralFourTwoDimRep.IsPrimitiveRep :=
  fun h ↦ h.not_isImprimitive isImprimitive_dihedralFourTwoDimRep

end DihedralFourWitness

section AltFiveWitness

/-- The `4`-dimensional standard augmentation representation of `alternatingGroup (Fin 5)` over a
field `k`, bundled in `FDRep k (alternatingGroup (Fin 5))`. -/
@[expose]
noncomputable def altFiveAugmentationRep (k : Type u) [Field k] :
    FDRep k (alternatingGroup (Fin 5)) :=
  FDRep.ofShrink
    (TauCeti.augmentationSubrepresentation k (alternatingGroup (Fin 5)) (Fin 5)).toRepresentation

/-- Definitional unfolding of `FDRep.altFiveAugmentationRep`. -/
theorem altFiveAugmentationRep_def (k : Type u) [Field k] : altFiveAugmentationRep k =
    FDRep.ofShrink (TauCeti.augmentationSubrepresentation k (alternatingGroup (Fin 5))
      (Fin 5)).toRepresentation := rfl

/-- `FDRep.altFiveAugmentationRep k` has dimension `4`. -/
@[simp, grind =]
theorem finrank_altFiveAugmentationRep (k : Type u) [Field k] :
    Module.finrank k (altFiveAugmentationRep k) = 4 := by
  rw [altFiveAugmentationRep_def, FDRep.finrank_ofShrink,
    TauCeti.finrank_augmentationSubrepresentation]
  decide

/-- When `(5 : k) ≠ 0`, `FDRep.altFiveAugmentationRep k` is simple in
`FDRep k (alternatingGroup (Fin 5))`. -/
theorem simple_altFiveAugmentationRep {k : Type u} [Field k] (hchar : (5 : k) ≠ 0) :
    Simple (altFiveAugmentationRep k) := by
  rw [FDRep.simple_iff_isIrreducible, altFiveAugmentationRep_def]
  let eqv := (FDRep.ofShrinkEquiv
    (TauCeti.augmentationSubrepresentation k (alternatingGroup (Fin 5))
      (Fin 5)).toRepresentation).symm
  exact Representation.isIrreducible_of_linearEquiv eqv.toLinearEquiv
    (fun g v ↦ Representation.IntertwiningMap.isIntertwining _ _ eqv.toIntertwiningMap g v)
    (Representation.isIrreducible_augmentation_altFive hchar)

private theorem factorial_four_lt_card_altFive :
    (4 : ℕ).factorial < Nat.card (alternatingGroup (Fin 5)) := by
  rw [nat_card_alternatingGroup]
  have hcard : Nat.card (Fin 5) = 5 := by simp
  rw [hcard]
  decide

/-- Over any field `k` with `(5 : k) ≠ 0`, `FDRep.altFiveAugmentationRep k` is primitive by
Poincaré's factorial bound (`4! = 24 < 60 = |A₅|`). -/
theorem isPrimitiveRep_altFiveAugmentationRep {k : Type u} [Field k] (hchar : (5 : k) ≠ 0) :
    (altFiveAugmentationRep k).IsPrimitiveRep := by
  have : IsSimpleGroup (alternatingGroup (Fin 5)) := alternatingGroup.isSimpleGroup (by simp)
  have : Simple (altFiveAugmentationRep k) := simple_altFiveAugmentationRep hchar
  refine isPrimitiveRep_of_isSimpleGroup_of_factorial_lt_card (altFiveAugmentationRep k) ?_
  rw [finrank_altFiveAugmentationRep]
  exact factorial_four_lt_card_altFive

/-- Over any field `k` with `(5 : k) ≠ 0`, `FDRep.altFiveAugmentationRep k` is not imprimitive. -/
theorem not_isImprimitive_altFiveAugmentationRep {k : Type u} [Field k] (hchar : (5 : k) ≠ 0) :
    ¬ (altFiveAugmentationRep k).IsImprimitive :=
  (isPrimitiveRep_altFiveAugmentationRep hchar).not_isImprimitive

/-- Over any field `k` with `(5 : k) ≠ 0`, `FDRep.altFiveAugmentationRep k` is not monomial. -/
theorem not_isMonomial_altFiveAugmentationRep {k : Type u} [Field k] (hchar : (5 : k) ≠ 0) :
    ¬ (altFiveAugmentationRep k).IsMonomial := by
  have : IsSimpleGroup (alternatingGroup (Fin 5)) := alternatingGroup.isSimpleGroup (by simp)
  have : Simple (altFiveAugmentationRep k) := simple_altFiveAugmentationRep hchar
  refine not_isMonomial_of_isSimpleGroup_of_factorial_lt_card (altFiveAugmentationRep k) ?_ ?_
  · rw [finrank_altFiveAugmentationRep]
    exact factorial_four_lt_card_altFive
  · rw [finrank_altFiveAugmentationRep]
    decide

/-- Over any field `k` in which `(5 : k) ≠ 0`, the alternating group `A₅` is not an $M$-group. -/
theorem not_isMGroup_alternatingGroup_fin_five {k : Type u} [Field k] (hchar : (5 : k) ≠ 0) :
    ¬ IsMGroup k (alternatingGroup (Fin 5)) := by
  intro hG
  have : Simple (altFiveAugmentationRep k) := simple_altFiveAugmentationRep hchar
  exact not_isMonomial_altFiveAugmentationRep hchar hG.isMonomial

/-- Over `ℂ`, the finite simple alternating group `alternatingGroup (Fin 5)` is not an $M$-group. -/
theorem not_isMGroup_complex_alternatingGroup_fin_five :
    ¬ IsMGroup ℂ (alternatingGroup (Fin 5)) :=
  not_isMGroup_alternatingGroup_fin_five (by norm_num)

end AltFiveWitness

section RealZModThreeWitness

/-- Companion `ℝ`-linear operator `(x, y) ↦ (-y, x - y)` of `X² + X + 1` on `Fin 2 → ℝ`. -/
@[expose]
def realRotStep : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun v := ![ -v 1, v 0 - v 1 ]
  map_add' v w := by funext i; fin_cases i <;> simp <;> ring
  map_smul' c v := by
    funext i; fin_cases i
    · simp
    · simp; ring

/-- Definitional evaluation of `FDRep.realRotStep` on a vector `v : Fin 2 → ℝ`. -/
theorem realRotStep_def (v : Fin 2 → ℝ) : realRotStep v = ![ -v 1, v 0 - v 1 ] := rfl

/-- Zeroth coordinate of `FDRep.realRotStep v` is `-v 1`. -/
@[simp, grind =] theorem realRotStep_apply_zero (v : Fin 2 → ℝ) : realRotStep v 0 = -v 1 := rfl

/-- First coordinate of `FDRep.realRotStep v` is `v 0 - v 1`. -/
@[simp, grind =] theorem realRotStep_apply_one (v : Fin 2 → ℝ) :
    realRotStep v 1 = v 0 - v 1 := rfl

private theorem realRotStep_cube : realRotStep ^ 3 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_succ, pow_zero, realRotStep, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Unbundled `2`-dimensional real representation of `Multiplicative (ZMod 3)` on `Fin 2 → ℝ`
generated by the companion operator `(x, y) ↦ (-y, x - y)` of `X² + X + 1`. -/
@[expose]
noncomputable def zmodThreeRealRotRepresentation :
    Representation ℝ (Multiplicative (ZMod 3)) (Fin 2 → ℝ) where
  toFun g := realRotStep ^ (Multiplicative.toAdd g).val
  map_one' := by
    change realRotStep ^ (0 : ZMod 3).val = 1
    simp
  map_mul' g h := by
    change realRotStep ^ (Multiplicative.toAdd g + Multiplicative.toAdd h).val =
      realRotStep ^ (Multiplicative.toAdd g).val * realRotStep ^ (Multiplicative.toAdd h).val
    rw [ZMod.val_add, ← pow_add]
    have hdiv := Nat.div_add_mod ((Multiplicative.toAdd g).val + (Multiplicative.toAdd h).val) 3
    conv_rhs => rw [← hdiv, pow_add, pow_mul, realRotStep_cube, one_pow, one_mul]

/-- Definitional formula for `FDRep.zmodThreeRealRotRepresentation` via powers of `realRotStep`. -/
theorem zmodThreeRealRotRepresentation_def (g : Multiplicative (ZMod 3)) :
    zmodThreeRealRotRepresentation g = realRotStep ^ (Multiplicative.toAdd g).val := rfl

/-- Pointwise evaluation of `FDRep.zmodThreeRealRotRepresentation g` on `v : Fin 2 → ℝ`. -/
@[simp, grind =] theorem zmodThreeRealRotRepresentation_apply (g : Multiplicative (ZMod 3))
    (v : Fin 2 → ℝ) :
    zmodThreeRealRotRepresentation g v = (realRotStep ^ (Multiplicative.toAdd g).val) v := rfl

/-- The `2`-dimensional real rotation representation of `Multiplicative (ZMod 3)` generated by the
companion operator `(x, y) ↦ (-y, x - y)` of `X² + X + 1`. -/
@[expose]
noncomputable def zmodThreeRealRotRep : FDRep ℝ (Multiplicative (ZMod 3)) :=
  FDRep.of zmodThreeRealRotRepresentation

/-- Definitional unfolding of `FDRep.zmodThreeRealRotRep`. -/
theorem zmodThreeRealRotRep_def :
    zmodThreeRealRotRep = FDRep.of zmodThreeRealRotRepresentation := rfl

/-- `FDRep.zmodThreeRealRotRep` has dimension `2` over `ℝ`. -/
@[simp, grind =]
theorem finrank_zmodThreeRealRotRep : Module.finrank ℝ zmodThreeRealRotRep = 2 := by
  rw [zmodThreeRealRotRep_def]
  change Module.finrank ℝ (Fin 2 → ℝ) = 2
  simp

/-- `FDRep.zmodThreeRealRotRep` is simple in `FDRep ℝ (Multiplicative (ZMod 3))`. -/
scoped instance simple_zmodThreeRealRotRep : Simple zmodThreeRealRotRep := by
  rw [FDRep.simple_iff_isIrreducible, zmodThreeRealRotRep_def, FDRep.of_ρ']
  have hfin2 : Module.finrank ℝ (Fin 2 → ℝ) = 2 := by simp
  have : Nontrivial (Subrepresentation zmodThreeRealRotRepresentation) :=
    ⟨⟨⊥, ⊤, fun h ↦ by
      have h0 := congrArg (fun S : Subrepresentation zmodThreeRealRotRepresentation ↦
        Module.finrank ℝ S.toSubmodule) h
      simp [hfin2] at h0⟩⟩
  refine ⟨fun W ↦ ?_⟩
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  right
  by_contra htop
  have hlt : W.toSubmodule < ⊤ := lt_top_iff_ne_top.mpr fun hc ↦
    htop (Subrepresentation.toSubmodule_injective hc)
  have hne : W.toSubmodule ≠ ⊥ := fun hc ↦
    hbot (Subrepresentation.toSubmodule_injective hc)
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hv_sub : (⟨v, hv⟩ : W.toSubmodule) ≠ 0 := fun h0 ↦ hv0 (congrArg Subtype.val h0)
  have hpos : 0 < Module.finrank ℝ W.toSubmodule :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨v, hv⟩, hv_sub⟩
  have hlt2 : Module.finrank ℝ W.toSubmodule < 2 := by
    simpa [hfin2] using Submodule.finrank_lt hlt.ne
  have hfin1 : Module.finrank ℝ W.toSubmodule = 1 := by omega
  have hspan_sub : (ℝ ∙ (⟨v, hv⟩ : W.toSubmodule)) = ⊤ :=
    (finrank_eq_one_iff_of_ne_zero (⟨v, hv⟩ : W.toSubmodule) hv_sub).mp hfin1
  have hspan : ℝ ∙ v = W.toSubmodule := by
    ext x
    constructor
    · intro hx
      exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv) hx
    · intro hx
      have hx_top : (⟨x, hx⟩ : W.toSubmodule) ∈ (ℝ ∙ (⟨v, hv⟩ : W.toSubmodule)) := by
        rw [hspan_sub]
        trivial
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx_top
      exact Submodule.mem_span_singleton.mpr ⟨c, congrArg Subtype.val hc⟩
  have hmem : zmodThreeRealRotRepresentation (Multiplicative.ofAdd 1) v ∈ ℝ ∙ v := by
    rw [hspan]
    exact W.apply_mem_toSubmodule (Multiplicative.ofAdd 1) hv
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  have hgen : zmodThreeRealRotRepresentation (Multiplicative.ofAdd 1) v = realRotStep v := by
    change (realRotStep ^ (1 : ZMod 3).val) v = realRotStep v
    rw [ZMod.val_one, pow_one]
  rw [hgen] at hc
  have hc0 : c * v 0 = -v 1 := by
    simpa [realRotStep] using congrFun hc 0
  have hc1 : c * v 1 = v 0 - v 1 := by
    simpa [realRotStep] using congrFun hc 1
  have hv1_neg : v 1 = -(c * v 0) := by
    have h := congrArg Neg.neg hc0
    simpa using h.symm
  have hquad : ((c + 1 / 2) ^ 2 + 3 / 4) * v 0 = 0 := by
    have hsub : v 0 - v 1 - c * v 1 = 0 := sub_eq_zero.mpr hc1.symm
    rw [hv1_neg] at hsub
    calc ((c + 1 / 2) ^ 2 + 3 / 4) * v 0
      _ = v 0 - -(c * v 0) - c * -(c * v 0) := by ring
      _ = 0 := hsub
  have hpos_q : (c + 1 / 2) ^ 2 + 3 / 4 ≠ 0 := by positivity
  have hv0_eq : v 0 = 0 := (mul_eq_zero.mp hquad).resolve_left hpos_q
  have hv1_eq : v 1 = 0 := by rw [hv1_neg, hv0_eq, mul_zero, neg_zero]
  apply hv0
  funext i
  fin_cases i
  · exact hv0_eq
  · exact hv1_eq

/-- `FDRep.zmodThreeRealRotRep` is not imprimitive: any proper subgroup of `C₃` has index dividing
both `2` and `3`, forcing index `1`. -/
theorem not_isImprimitive_zmodThreeRealRotRep : ¬ zmodThreeRealRotRep.IsImprimitive := by
  rintro ⟨H, hHtop, hInd⟩
  have hdvd2 : H.index ∣ 2 := by
    have hd := hInd.index_dvd_finrank
    rwa [finrank_zmodThreeRealRotRep] at hd
  have hdvd3 : H.index ∣ 3 := by
    have hd := H.index_dvd_card
    have hcard : Nat.card (Multiplicative (ZMod 3)) = 3 := by simp
    rwa [hcard] at hd
  have hdvd1 : H.index ∣ 1 := Nat.dvd_gcd hdvd2 hdvd3
  exact hHtop (Subgroup.index_eq_one.mp (Nat.eq_one_of_dvd_one hdvd1))

/-- `FDRep.zmodThreeRealRotRep` is primitive in `FDRep ℝ (Multiplicative (ZMod 3))`. -/
theorem isPrimitiveRep_zmodThreeRealRotRep : zmodThreeRealRotRep.IsPrimitiveRep :=
  ⟨inferInstance, not_isImprimitive_zmodThreeRealRotRep⟩

/-- `FDRep.zmodThreeRealRotRep` is not monomial, since `2 ∤ 3 = Nat.card (Multiplicative (ZMod 3))`.
-/
theorem not_isMonomial_zmodThreeRealRotRep : ¬ zmodThreeRealRotRep.IsMonomial := by
  intro hmon
  have hdvd := hmon.finrank_dvd_card
  have hcard : Nat.card (Multiplicative (ZMod 3)) = 3 := by simp
  rw [finrank_zmodThreeRealRotRep, hcard] at hdvd
  omega

/-- Over `ℝ`, the cyclic group `Multiplicative (ZMod 3)` of order `3` is not an $M$-group. -/
theorem not_isMGroup_real_multiplicative_zmod_three :
    ¬ IsMGroup ℝ (Multiplicative (ZMod 3)) :=
  fun hG ↦ not_isMonomial_zmodThreeRealRotRep hG.isMonomial

end RealZModThreeWitness

end FDRep
