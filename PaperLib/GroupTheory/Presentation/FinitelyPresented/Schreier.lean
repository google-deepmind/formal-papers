module

public import PaperLib.GroupTheory.Presentation.Basic
public import Mathlib.GroupTheory.Commensurable
public import TauCeti.GroupTheory.Presentation.Schreier.Presentation

import PaperLib.GroupTheory.Presentation.FinitelyPresented.Basic
import PaperLib.GroupTheory.Presentation.FinitelyPresented.Extension

/-!
# Reidemeister--Schreier Coset Presentation and Finite-Index Invariance

This module specializes `TauCeti.Schreier.stabilizerEquiv` to the left-coset action of a presented
group `G₀ = PresentedGroup (FreeGroup.mk '' W)` on `G₀ ⧸ H` and deduces finite-index and
commensurability invariance of finite presentability:

1. **Coset stabilizer identification**: the stabilizer of the identity coset in `G ⧸ H` is `H`.
2. **Reidemeister--Schreier coset presentation**: explicit isomorphism `Subgroup.schreierCosetEquiv`
   and bundled presentation `Subgroup.schreierCosetPresentation` of any subgroup `H ≤ G₀` on
   `(G₀ ⧸ H) × α`.
3. **Finite-index and commensurability invariance**: a finite-index subgroup `H ≤ G` is finitely
   presented if and only if `G` is finitely presented, and commensurable subgroups of a group are
   simultaneously finitely presented.

## Main declarations

* `Subgroup.stabilizer_quotient_mk_one`: stabilizer of the identity coset under left multiplication.
* `Subgroup.schreierCosetEquiv`, `Subgroup.schreierCosetPresentation`: Reidemeister--Schreier
  coset presentation and evaluation API.
* `Subgroup.isFinitelyPresented_of_finiteIndex`,
  `AddSubgroup.isFinitelyPresented_of_finiteIndex`,
  `Group.isFinitelyPresented_of_finiteIndex_subgroup`,
  `Subgroup.isFinitelyPresented_iff_of_finiteIndex`,
  `Subgroup.Commensurable.isFinitelyPresented_iff`: finite-index and commensurability invariance
  of finite presentability.

## References

* Achyuth Jayadevan, *Finite presentations of metabelian groups: effective enumeration via
  Laurent relations*, arXiv:2609.10281 (2026) (source licensed under CC BY 4.0).
-/

public section

/-! ### 6. Reidemeister--Schreier Coset Presentation & Finite-Index Invariance -/

section ReidemeisterSchreier

/-- The stabilizer in `G` of the identity coset `QuotientGroup.mk (s := H) 1` under left
multiplication is `H`. -/
@[to_additive /-- The stabilizer in `G` of `QuotientAddGroup.mk (s := H) 0` under left
translation is `H`. -/]
theorem Subgroup.stabilizer_quotient_mk_one {G : Type*} [Group G] (H : Subgroup G) :
    MulAction.stabilizer G (QuotientGroup.mk (s := H) 1) = H := by
  ext g
  rw [MulAction.mem_stabilizer_iff]
  change QuotientGroup.mk (s := H) (g * 1) = QuotientGroup.mk (s := H) 1 ↔ g ∈ H
  rw [mul_one, QuotientGroup.eq, mul_one, inv_mem_iff]

section SchreierCoset

variable {α : Type*} {W : Set (TauCeti.PresentationWord α)}
  (H : Subgroup (PresentedGroup (FreeGroup.mk '' W)))
  (r : PresentedGroup (FreeGroup.mk '' W) ⧸ H → TauCeti.PresentationWord α)
  (hr : ∀ q : PresentedGroup (FreeGroup.mk '' W) ⧸ H,
    (PresentedGroup.mk (FreeGroup.mk '' W) (FreeGroup.mk (r q)))⁻¹ •
      QuotientGroup.mk (s := H) 1 = q)
  (hb : PresentedGroup.mk (FreeGroup.mk '' W)
    (FreeGroup.mk (r (QuotientGroup.mk (s := H) 1))) = 1)

/-- **Reidemeister--Schreier coset presentation.** For `G₀ = PresentedGroup (FreeGroup.mk '' W)`
and `H : Subgroup G₀`, choosing coset representative words `r` whose evaluated inverses carry the
identity coset to each coset `q` and with `r 1` evaluating to `1` yields an explicit isomorphism
between the signed Schreier rewritten presentation on `(G₀ ⧸ H) × α` and `H`. -/
noncomputable def Subgroup.schreierCosetEquiv :
    PresentedGroup (TauCeti.Schreier.stabilizerRelators
      (TauCeti.Schreier.actionPerm (Q := PresentedGroup (FreeGroup.mk '' W) ⧸ H)
        (PresentedGroup.of : α → PresentedGroup (FreeGroup.mk '' W)))
      W (QuotientGroup.mk (s := H) 1) r) ≃* H :=
  (TauCeti.Schreier.stabilizerEquiv W (QuotientGroup.mk (s := H) 1) r hr hb).trans
    (MulEquiv.subgroupCongr (Subgroup.stabilizer_quotient_mk_one H))

/-- Unfolding lemma for `Subgroup.schreierCosetEquiv`. -/
theorem Subgroup.schreierCosetEquiv_def :
    H.schreierCosetEquiv r hr hb =
      (TauCeti.Schreier.stabilizerEquiv W (QuotientGroup.mk (s := H) 1) r hr hb).trans
        (MulEquiv.subgroupCongr (Subgroup.stabilizer_quotient_mk_one H)) := by
  rw [Subgroup.schreierCosetEquiv]

/-- The Reidemeister--Schreier isomorphism sends each presentation generator `e = (q, a)` to the
corresponding Schreier generator in the ambient presented group. -/
@[simp, grind =]
theorem Subgroup.coe_schreierCosetEquiv_of
    (e : (PresentedGroup (FreeGroup.mk '' W) ⧸ H) × α) :
    (H.schreierCosetEquiv r hr hb (PresentedGroup.of e) :
        PresentedGroup (FreeGroup.mk '' W)) =
      TauCeti.Schreier.generator
        (TauCeti.Schreier.actionPerm (Q := PresentedGroup (FreeGroup.mk '' W) ⧸ H)
          (PresentedGroup.of : α → PresentedGroup (FreeGroup.mk '' W)))
        (PresentedGroup.of : α → PresentedGroup (FreeGroup.mk '' W))
        (fun q ↦ PresentedGroup.mk (FreeGroup.mk '' W) (FreeGroup.mk (r q))) e := by
  simp [Subgroup.schreierCosetEquiv, MulEquiv.subgroupCongr_apply]

/-- The inverse Reidemeister--Schreier isomorphism sends any word evaluating into `H` to the class
of its Schreier-rewritten word. -/
@[simp]
theorem Subgroup.schreierCosetEquiv_symm_word (w : TauCeti.PresentationWord α)
    (hw : PresentedGroup.mk (FreeGroup.mk '' W) (FreeGroup.mk w) ∈ H) :
    (H.schreierCosetEquiv r hr hb).symm
        ⟨PresentedGroup.mk (FreeGroup.mk '' W) (FreeGroup.mk w), hw⟩ =
      PresentedGroup.mk _
        (FreeGroup.mk (TauCeti.Schreier.rewrite
          (TauCeti.Schreier.actionPerm (Q := PresentedGroup (FreeGroup.mk '' W) ⧸ H)
            (PresentedGroup.of : α → PresentedGroup (FreeGroup.mk '' W)))
          (QuotientGroup.mk (s := H) 1) w)) := by
  have hw' : PresentedGroup.mk (FreeGroup.mk '' W) (FreeGroup.mk w) ∈
      MulAction.stabilizer (PresentedGroup (FreeGroup.mk '' W)) (QuotientGroup.mk (s := H) 1) := by
    rwa [Subgroup.stabilizer_quotient_mk_one]
  change (TauCeti.Schreier.stabilizerEquiv W (QuotientGroup.mk (s := H) 1) r hr hb).symm
    ⟨PresentedGroup.mk (FreeGroup.mk '' W) (FreeGroup.mk w), hw'⟩ = _
  exact TauCeti.Schreier.stabilizerEquiv_symm_word W (QuotientGroup.mk (s := H) 1) r hr hb w hw'

/-- **Bundled Reidemeister--Schreier coset `Group.Presentation`.** Given coset representative words
`r` for `H : Subgroup (PresentedGroup (FreeGroup.mk '' W))` whose evaluated inverses carry the
identity coset to each coset `q` and with `r 1` evaluating to `1`, packages the signed Schreier
rewritten presentation on `(G₀ ⧸ H) × α` as a `Group.Presentation` of `H`. -/
@[expose]
noncomputable def Subgroup.schreierCosetPresentation :
    Group.Presentation H ((PresentedGroup (FreeGroup.mk '' W) ⧸ H) × α) :=
  (Group.Presentation.presentedGroup _).ofMulEquiv (H.schreierCosetEquiv r hr hb)

/-- Unfolding lemma for `Subgroup.schreierCosetPresentation`. -/
theorem Subgroup.schreierCosetPresentation_def :
    H.schreierCosetPresentation r hr hb =
      (Group.Presentation.presentedGroup _).ofMulEquiv (H.schreierCosetEquiv r hr hb) := by
  rw [Subgroup.schreierCosetPresentation]

/-- The generator map of `Subgroup.schreierCosetPresentation` is the composition of
`Subgroup.schreierCosetEquiv` with `PresentedGroup.of`. -/
@[simp, grind =]
theorem Subgroup.schreierCosetPresentation_val :
    (H.schreierCosetPresentation r hr hb).val =
      H.schreierCosetEquiv r hr hb ∘ PresentedGroup.of := by
  rw [Subgroup.schreierCosetPresentation, Group.Presentation.ofMulEquiv_val,
    Group.Presentation.presentedGroup_val]

/-- The relator set of `Subgroup.schreierCosetPresentation` is the Schreier stabilizer relator set
for the left-coset action. -/
@[simp, grind =]
theorem Subgroup.schreierCosetPresentation_rel :
    (H.schreierCosetPresentation r hr hb).rel =
      TauCeti.Schreier.stabilizerRelators
        (TauCeti.Schreier.actionPerm (Q := PresentedGroup (FreeGroup.mk '' W) ⧸ H)
          (PresentedGroup.of : α → PresentedGroup (FreeGroup.mk '' W)))
        W (QuotientGroup.mk (s := H) 1) r := by
  rw [Subgroup.schreierCosetPresentation, Group.Presentation.ofMulEquiv_rel,
    Group.Presentation.presentedGroup_rel]

/-- The canonical isomorphism associated to `Subgroup.schreierCosetPresentation` is
`Subgroup.schreierCosetEquiv`. -/
@[simp, grind =]
theorem Subgroup.schreierCosetPresentation_presentedGroupEquiv :
    (H.schreierCosetPresentation r hr hb).presentedGroupEquiv =
      H.schreierCosetEquiv r hr hb :=
  ((H.schreierCosetPresentation r hr hb).eq_presentedGroupEquiv_iff.mpr fun e ↦ by
    rw [Subgroup.schreierCosetPresentation_val, Function.comp_apply]; rfl).symm

end SchreierCoset

/-- **Reidemeister--Schreier Theorem for finite-index subgroups.** Every finite-index subgroup of
a finitely presented group is finitely presented. -/
theorem Subgroup.isFinitelyPresented_of_finiteIndex {G : Type*} [Group G]
    [Group.IsFinitelyPresented G] (H : Subgroup G) [H.FiniteIndex] :
    Group.IsFinitelyPresented H := by
  classical
  obtain ⟨n, s, hsfin, ⟨e⟩⟩ := Group.IsFinitelyPresented.exists_mulEquiv_presentedGroup (G := G)
  let W : Set (TauCeti.PresentationWord (Fin n)) := FreeGroup.toWord '' s
  have hWfin : W.Finite := hsfin.image FreeGroup.toWord
  have hW_eq : FreeGroup.mk '' W = s := by ext v; simp [W, FreeGroup.mk_toWord]
  let e₀ : G ≃* PresentedGroup (FreeGroup.mk '' W) :=
    e.trans (QuotientGroup.quotientMulEquivOfEq (congrArg Subgroup.normalClosure hW_eq.symm))
  set G₀ := PresentedGroup (FreeGroup.mk '' W)
  let H₀ : Subgroup G₀ := H.map e₀.toMonoidHom
  let b₀ : G₀ ⧸ H₀ := QuotientGroup.mk (s := H₀) 1
  have eH : H ≃* H₀ := e₀.subgroupMap H
  have : Finite (G ⧸ H) := Subgroup.finiteIndex_iff_finite_quotient.mp inferInstance
  let qMap : G ⧸ H → G₀ ⧸ H₀ :=
    Quotient.lift (fun g : G ↦ QuotientGroup.mk (s := H₀) (e₀ g)) fun g₁ g₂ hrel ↦
      QuotientGroup.eq.mpr ⟨g₁⁻¹ * g₂, QuotientGroup.leftRel_apply.mp hrel, by simp⟩
  have hqMap_surj : Function.Surjective qMap := fun q ↦ by
    obtain ⟨g₀, rfl⟩ := Quotient.exists_rep q
    exact ⟨QuotientGroup.mk (s := H) (e₀.symm g₀), by
      change QuotientGroup.mk (s := H₀) (e₀ (e₀.symm g₀)) = _; simp⟩
  have : Finite (G₀ ⧸ H₀) := Finite.of_surjective qMap hqMap_surj
  have hex_rep : ∀ q : G₀ ⧸ H₀, ∃ w : TauCeti.PresentationWord (Fin n),
      (PresentedGroup.mk (FreeGroup.mk '' W) (FreeGroup.mk w))⁻¹ • b₀ = q := fun q ↦ by
    obtain ⟨g₀, rfl⟩ := Quotient.exists_rep q
    obtain ⟨v, hv⟩ := PresentedGroup.mk_surjective (FreeGroup.mk '' W) g₀⁻¹
    refine ⟨v.toWord, ?_⟩
    rw [FreeGroup.mk_toWord, hv, inv_inv]
    change QuotientGroup.mk (s := H₀) (g₀ * 1) = _
    rw [mul_one]
  choose r₀ hr₀ using hex_rep
  let r : G₀ ⧸ H₀ → TauCeti.PresentationWord (Fin n) := fun q ↦ if q = b₀ then [] else r₀ q
  have hr : ∀ q : G₀ ⧸ H₀,
      (PresentedGroup.mk (FreeGroup.mk '' W) (FreeGroup.mk (r q)))⁻¹ • b₀ = q := fun q ↦ by
    by_cases hq : q = b₀
    · subst hq; simp [r, ← FreeGroup.one_eq_mk]
    · simp only [r, hq, ↓reduceIte]; exact hr₀ q
  have hb : PresentedGroup.mk (FreeGroup.mk '' W) (FreeGroup.mk (r b₀)) = 1 := by
    simp [r, ← FreeGroup.one_eq_mk]
  set σ := TauCeti.Schreier.actionPerm (Q := G₀ ⧸ H₀) (PresentedGroup.of : Fin n → G₀)
  set R_H := TauCeti.Schreier.stabilizerRelators σ W b₀ r
  have : Finite W := hWfin.to_subtype
  have hR_H_eq : R_H =
      Set.range (fun p : (G₀ ⧸ H₀) × W ↦ FreeGroup.mk (TauCeti.Schreier.rewrite σ p.1 p.2.val)) ∪
        Set.range (fun q : G₀ ⧸ H₀ ↦ FreeGroup.mk (TauCeti.Schreier.rewrite σ b₀ (r q))) := by
    ext v
    rw [TauCeti.Schreier.mem_stabilizerRelators, Set.mem_union, Set.mem_range, Set.mem_range]
    exact ⟨fun h ↦ h.elim (fun ⟨q, w, hw, hv⟩ ↦ Or.inl ⟨(q, ⟨w, hw⟩), hv⟩)
        (fun ⟨q, hv⟩ ↦ Or.inr ⟨q, hv⟩),
      fun h ↦ h.elim (fun ⟨⟨q, ⟨w, hw⟩⟩, hv⟩ ↦ Or.inl ⟨q, w, hw, hv⟩)
        (fun ⟨q, hv⟩ ↦ Or.inr ⟨q, hv⟩)⟩
  have hR_H_fin : R_H.Finite := hR_H_eq ▸ (Set.finite_range _).union (Set.finite_range _)
  have : Finite R_H := hR_H_fin.to_subtype
  exact Group.IsFinitelyPresented.equiv ((H₀.schreierCosetEquiv r hr hb).trans eH.symm)

/-- **Reidemeister--Schreier Theorem for finite-index additive subgroups.** Every finite-index
additive subgroup of a finitely presented additive group is finitely presented. -/
theorem AddSubgroup.isFinitelyPresented_of_finiteIndex {A : Type*} [AddGroup A]
    [AddGroup.IsFinitelyPresented A] (H : AddSubgroup A) [H.FiniteIndex] :
    AddGroup.IsFinitelyPresented H := by
  let H' : Subgroup (Multiplicative A) :=
    { carrier := {x : Multiplicative A | Multiplicative.toAdd x ∈ H}
      one_mem' := H.zero_mem
      mul_mem' := fun hx hy ↦ H.add_mem hx hy
      inv_mem' := fun hx ↦ H.neg_mem hx }
  have : Finite (A ⧸ H) := AddSubgroup.finiteIndex_iff_finite_quotient.mp inferInstance
  let qEquiv : A ⧸ H → Multiplicative A ⧸ H' :=
    Quotient.lift (fun a : A ↦ QuotientGroup.mk (s := H') (Multiplicative.ofAdd a))
      fun a₁ a₂ hrel ↦ by
        have hmem : -a₁ + a₂ ∈ H := QuotientAddGroup.leftRel_apply.mp hrel
        exact QuotientGroup.eq.mpr hmem
  have hq_surj : Function.Surjective qEquiv := fun q ↦ by
    obtain ⟨g, rfl⟩ := Quotient.exists_rep q
    exact ⟨QuotientAddGroup.mk (s := H) (Multiplicative.toAdd g), rfl⟩
  have : H'.FiniteIndex :=
    Subgroup.finiteIndex_iff_finite_quotient.mpr (Finite.of_surjective qEquiv hq_surj)
  have : Group.IsFinitelyPresented H' := Subgroup.isFinitelyPresented_of_finiteIndex H'
  have eH : H' ≃* Multiplicative H :=
    { toFun := fun x ↦ Multiplicative.ofAdd ⟨Multiplicative.toAdd x.val, x.property⟩
      invFun := fun y ↦
        ⟨Multiplicative.ofAdd (Multiplicative.toAdd y).val, (Multiplicative.toAdd y).property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  have : Group.IsFinitelyPresented (Multiplicative H) := Group.IsFinitelyPresented.equiv eH
  exact Group.isFinitelyPresented_multiplicative_iff.mp this

attribute [to_additive existing] Subgroup.isFinitelyPresented_of_finiteIndex

/-- If `H` is a finite-index subgroup of `G` and `H` is finitely presented, then `G` is finitely
presented. -/
@[to_additive /-- If `H` is a finite-index additive subgroup of `G` and `H` is finitely presented,
then `G` is finitely presented. -/]
theorem Group.isFinitelyPresented_of_finiteIndex_subgroup {G : Type*} [Group G]
    (H : Subgroup G) [H.FiniteIndex] [Group.IsFinitelyPresented H] :
    Group.IsFinitelyPresented G := by
  let N := H.normalCore
  have hN_idx : N.index ≠ 0 := N.index_ne_zero_of_finite
  have hrel_ne : N.relIndex H ≠ 0 := fun hzero ↦
    hN_idx (by rw [← Subgroup.relIndex_mul_index H.normalCore_le, hzero, zero_mul])
  have : (N.subgroupOf H).FiniteIndex := ⟨hrel_ne⟩
  have : Group.IsFinitelyPresented (N.subgroupOf H) :=
    Subgroup.isFinitelyPresented_of_finiteIndex (N.subgroupOf H)
  have : Group.IsFinitelyPresented N :=
    Group.IsFinitelyPresented.equiv (Subgroup.subgroupOfEquivOfLe H.normalCore_le)
  have : Finite (G ⧸ N) := Subgroup.finiteIndex_iff_finite_quotient.mp inferInstance
  exact Group.IsFinitelyPresented.of_quotient N

/-- **Finite-index invariance of finite presentability.** For a finite-index subgroup `H ≤ G`, `H`
is finitely presented if and only if `G` is finitely presented. -/
@[to_additive /-- **Finite-index invariance of additive finite presentability.** For a
finite-index additive subgroup `H ≤ G`, `H` is finitely presented if and only if `G` is finitely
presented. -/]
theorem Subgroup.isFinitelyPresented_iff_of_finiteIndex {G : Type*} [Group G]
    (H : Subgroup G) [H.FiniteIndex] :
    Group.IsFinitelyPresented H ↔ Group.IsFinitelyPresented G :=
  ⟨fun _ ↦ Group.isFinitelyPresented_of_finiteIndex_subgroup H,
    fun _ ↦ Subgroup.isFinitelyPresented_of_finiteIndex H⟩

/-- **Commensurability invariance of finite presentability.** Commensurable subgroups of a group
are simultaneously finitely presented. -/
@[to_additive /-- **Commensurability invariance of additive finite presentability.** Commensurable
additive subgroups of an additive group are simultaneously finitely presented. -/]
theorem Subgroup.Commensurable.isFinitelyPresented_iff {G : Type*} [Group G]
    {H K : Subgroup G} (h : Subgroup.Commensurable H K) :
    Group.IsFinitelyPresented H ↔ Group.IsFinitelyPresented K := by
  have : (H.subgroupOf K).FiniteIndex := ⟨h.1.relIndex_ne_zero⟩
  have : (K.subgroupOf H).FiniteIndex := ⟨h.2.relIndex_ne_zero⟩
  let eHK : K.subgroupOf H ≃* H.subgroupOf K :=
    { toFun := fun x ↦ ⟨⟨x.val.val, x.property⟩, x.val.property⟩
      invFun := fun y ↦ ⟨⟨y.val.val, y.property⟩, y.val.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  rw [← Subgroup.isFinitelyPresented_iff_of_finiteIndex (K.subgroupOf H),
    ← Subgroup.isFinitelyPresented_iff_of_finiteIndex (H.subgroupOf K)]
  exact ⟨fun _ ↦ Group.IsFinitelyPresented.equiv eHK,
    fun _ ↦ Group.IsFinitelyPresented.equiv eHK.symm⟩

end ReidemeisterSchreier

end
