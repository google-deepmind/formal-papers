module

public import PaperLib.Order.Frame.Nucleus
public import Mathlib.Order.Ideal
public import Mathlib.Topology.Separation.Regular
public import Mathlib.Topology.Sets.Opens

/-!
# Rather-Below Separation, Way-Below Continuity, Ideal Frames, and Stone–Coherent Duality

This module develops point-free separation axioms via the rather-below relation `Order.RatherBelow`
($\neg a \vee b = \top$), establishing the hierarchy `CompleteBooleanAlgebra → IsRegularFrame →
IsFitFrame → IsSubfitFrame`, sublocale characterizations of fitness and subfitness in terms of
`Sublocale.closedSublocale` and `Sublocale.openSublocale`, and the equivalence between frame
regularity of `TopologicalSpace.Opens X` and topological regularity `RegularSpace X`. It then
formalizes the way-below relation `Order.WayBelow`, continuous preorders
`Order.IsContinuousPreorder`, the compact-top bridge `RatherBelow x y → WayBelow x y` and
continuity of compact-top regular frames, zero-dimensionality of compactly generated regular
frames, coherent frames `Order.IsCoherentFrame`, the frame and coherence structures on
`Order.Ideal D` for bounded distributive lattices `D`, and the Stone–coherent representation
`A ≃o Order.Ideal (CompactElements A)`.

## Main declarations

- `Order.RatherBelow`: the point-free rather-below (well-inside) relation $a \prec b$ defined by
  `aᶜ ⊔ b = ⊤`, with existential disjoint-supplement characterization, closure laws, and topological
  bridge `TopologicalSpace.Opens.ratherBelow_iff`.
- `Order.IsRegularFrame`, `Order.IsFitFrame`, `Order.IsSubfitFrame`: regular, fit, and subfit frame
  typeclasses, the implication chain `CompleteBooleanAlgebra → IsRegularFrame → IsFitFrame →
  IsSubfitFrame`, canonical open/closed sublocale characterizations
  (`Order.isFitFrame_iff_forall_closed_eq_sInf_open`,
  `Order.isFitFrame_iff_forall_sublocale_eq_sInf_open`,
  `Order.isSubfitFrame_iff_forall_open_eq_sSup_closed`),
  `TopologicalSpace.Opens.isRegularFrame_iff_regularSpace`, and `[Nontrivial]` positive (`Bool`) and
  negative (`Fin 3`, `Order.setOf_ratherBelow_one_fin_three`) witnesses.
- `Order.WayBelow`, `Order.IsContinuousPreorder`: the way-below approximation relation $x \ll y$ and
  continuous preorders, bridge from `IsCompactlyGenerated`, compact-top bridges
  (`Order.RatherBelow.wayBelow_of_isCompactElement`,
  `Order.RatherBelow.wayBelow_of_isCompactElement_top`,
  `Order.isContinuousPreorder_of_isRegularFrame`), `[Nontrivial]` negative witness
  `Order.not_isContinuousPreorder_punctured_bool_mul_withTop_nat`, and zero-dimensionality of
  compactly
  generated regular frames (`IsCompactElement.compl_sup_eq_top`).
- `Order.CompactElements`, `Order.IsCoherentFrame`, `Order.Ideal.instFrame`,
  `Order.Ideal.instIsCoherentFrame`, `Order.Ideal.principalOrderIsoCompact`,
  `Order.CoherentFrame.orderIsoIdealCompact`: bundled compact elements, coherent frames, ideal
  frames of bounded distributive lattices, bounded lattice isomorphism between `D` and
  `CompactElements (Order.Ideal D)`, Stone–coherent representation of coherent frames, and
  `[Nontrivial]` positive (`Fin 3`) and negative (`Set ℕ`) witnesses.

## References

* Huarong Zhang, Dongsheng Zhao, *The sheaf representation of residuated lattices*,
  arXiv:2211.15922 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Order
section RatherBelow
variable {L : Type*} [HeytingAlgebra L]
/-- In a Heyting algebra (and in particular a frame), `a` is *rather below* (or *well inside*) `b`,
written `RatherBelow a b`, if `aᶜ ⊔ b = ⊤`. -/
def RatherBelow (a b : L) : Prop := aᶜ ⊔ b = ⊤

/-- Unfolding equation for `Order.RatherBelow`. -/
theorem ratherBelow_def (a b : L) : RatherBelow a b = (aᶜ ⊔ b = ⊤) := rfl

@[grind =] theorem ratherBelow_iff {a b : L} : RatherBelow a b ↔ aᶜ ⊔ b = ⊤ := Iff.rfl

/-- `RatherBelow a b` holds if and only if there exists a separating element `c` disjoint from `a`
that joins with `b` to `⊤`. -/
theorem ratherBelow_iff_exists {a b : L} :
    RatherBelow a b ↔ ∃ c : L, a ⊓ c = ⊥ ∧ c ⊔ b = ⊤ := by
  refine ⟨fun h ↦ ⟨aᶜ, inf_compl_eq_bot, h⟩, ?_⟩
  rintro ⟨c, hac, hcb⟩
  have hca : c ≤ aᶜ := le_compl_iff_disjoint_left.mpr (disjoint_iff.mpr (inf_comm c a ▸ hac))
  exact top_unique (hcb ▸ sup_le_sup_right hca b)

/-- If `a` is rather below `b`, then the double pseudocomplement `aᶜᶜ` lies below `b`. -/
theorem RatherBelow.le_compl_compl {a b : L} (h : RatherBelow a b) : aᶜᶜ ≤ b := by
  calc aᶜᶜ = aᶜᶜ ⊓ ⊤ := (inf_top_eq _).symm
    _ = aᶜᶜ ⊓ (aᶜ ⊔ b) := by rw [h]
    _ = (aᶜᶜ ⊓ aᶜ) ⊔ (aᶜᶜ ⊓ b) := inf_sup_left _ _ _
    _ = ⊥ ⊔ (aᶜᶜ ⊓ b) := by rw [inf_comm aᶜᶜ aᶜ, inf_compl_eq_bot]
    _ = aᶜᶜ ⊓ b := bot_sup_eq _
    _ ≤ b := inf_le_right

/-- If `a` is rather below `b`, then `a ≤ b`. -/
theorem RatherBelow.le {a b : L} (h : RatherBelow a b) : a ≤ b :=
  _root_.le_compl_compl.trans h.le_compl_compl

/-- In any Heyting algebra, `⊥` is rather below every element `a`. -/
@[simp] theorem bot_ratherBelow (a : L) : RatherBelow ⊥ a := by
  rw [ratherBelow_iff, compl_bot, top_sup_eq]

/-- In any Heyting algebra, every element `a` is rather below `⊤`. -/
@[simp] theorem ratherBelow_top (a : L) : RatherBelow a ⊤ := by rw [ratherBelow_iff, sup_top_eq]

/-- `RatherBelow` is antitone in its first argument and monotone in its second argument. -/
theorem RatherBelow.mono {a' a b b' : L} (ha : a' ≤ a) (hab : RatherBelow a b) (hb : b ≤ b') :
    RatherBelow a' b' :=
  top_unique (hab.symm.le.trans (sup_le_sup (compl_anti ha) hb))

/-- Binary joins on the left preserve `RatherBelow`. -/
theorem RatherBelow.sup_left {a₁ a₂ b : L} (h₁ : RatherBelow a₁ b) (h₂ : RatherBelow a₂ b) :
    RatherBelow (a₁ ⊔ a₂) b := by
  rw [ratherBelow_iff, compl_sup, sup_inf_right, h₁, h₂, top_inf_eq]

/-- Binary meets on the right preserve `RatherBelow`. -/
theorem RatherBelow.inf_right {a b₁ b₂ : L} (h₁ : RatherBelow a b₁) (h₂ : RatherBelow a b₂) :
    RatherBelow a (b₁ ⊓ b₂) := by
  rw [ratherBelow_iff, sup_inf_left, h₁, h₂, top_inf_eq]

/-- An element `a` is rather below itself if and only if `aᶜ ⊔ a = ⊤` (`a` is complemented). -/
theorem ratherBelow_self_iff {a : L} : RatherBelow a a ↔ aᶜ ⊔ a = ⊤ := Iff.rfl
end RatherBelow

section SeparationClasses
/-- A frame `L` is *regular* if every element `a : L` is the supremum of the elements rather below
`a`. -/
class IsRegularFrame (L : Type*) [Order.Frame L] : Prop where
  /-- Every element equals the join of all elements rather below it. -/
  eq_sSup_ratherBelow : ∀ a : L, a = sSup {x : L | RatherBelow x a}

/-- A frame `L` is *fit* if `(∀ c, a ⊔ c = ⊤ → c ⇨ b ≤ b) → a ≤ b` for all `a b : L`. -/
class IsFitFrame (L : Type*) [Order.Frame L] : Prop where
  /-- Fitness implication criterion. -/
  le_of_forall_sup_eq_top_himp_le :
    ∀ ⦃a b : L⦄, (∀ c : L, a ⊔ c = ⊤ → c ⇨ b ≤ b) → a ≤ b

/-- A frame `L` is *subfit* (or *conjunctive*) if `(∀ c, a ⊔ c = ⊤ → b ⊔ c = ⊤) → a ≤ b` for all
`a b : L`. -/
class IsSubfitFrame (L : Type*) [Order.Frame L] : Prop where
  /-- Subfitness implication criterion. -/
  le_of_forall_sup_eq_top : ∀ ⦃a b : L⦄, (∀ c : L, a ⊔ c = ⊤ → b ⊔ c = ⊤) → a ≤ b
end SeparationClasses

section SeparationAxioms
variable {L : Type*} [Order.Frame L]
/-- Unfolding characterization of `Order.IsRegularFrame`. -/
@[grind =] theorem isRegularFrame_iff :
    IsRegularFrame L ↔ ∀ a : L, a = sSup {x : L | RatherBelow x a} :=
  ⟨fun h ↦ h.eq_sSup_ratherBelow, fun h ↦ ⟨h⟩⟩

/-- Unfolding characterization of `Order.IsFitFrame`. -/
@[grind =] theorem isFitFrame_iff :
    IsFitFrame L ↔ ∀ ⦃a b : L⦄, (∀ c : L, a ⊔ c = ⊤ → c ⇨ b ≤ b) → a ≤ b :=
  ⟨fun h ↦ h.le_of_forall_sup_eq_top_himp_le, fun h ↦ ⟨h⟩⟩

/-- Contrapositive witness form of `Order.IsFitFrame`: if `¬ a ≤ b`, there exists `c` with
`a ⊔ c = ⊤` and `¬ (c ⇨ b ≤ b)`. -/
theorem IsFitFrame.exists_sup_eq_top_and_not_himp_le_of_not_le [IsFitFrame L] {a b : L}
    (hab : ¬ a ≤ b) : ∃ c : L, a ⊔ c = ⊤ ∧ ¬ (c ⇨ b ≤ b) := by
  by_contra! h
  exact hab (IsFitFrame.le_of_forall_sup_eq_top_himp_le h)

/-- Unfolding characterization of `Order.IsSubfitFrame`. -/
@[grind =] theorem isSubfitFrame_iff :
    IsSubfitFrame L ↔ ∀ ⦃a b : L⦄, (∀ c : L, a ⊔ c = ⊤ → b ⊔ c = ⊤) → a ≤ b :=
  ⟨fun h ↦ h.le_of_forall_sup_eq_top, fun h ↦ ⟨h⟩⟩

/-- Contrapositive witness form of `Order.IsSubfitFrame`: if `¬ a ≤ b`, there exists `c` with
`a ⊔ c = ⊤` and `b ⊔ c ≠ ⊤`. -/
theorem IsSubfitFrame.exists_sup_eq_top_and_ne_top_of_not_le [IsSubfitFrame L] {a b : L}
    (hab : ¬ a ≤ b) : ∃ c : L, a ⊔ c = ⊤ ∧ b ⊔ c ≠ ⊤ := by
  by_contra! h
  exact hab (IsSubfitFrame.le_of_forall_sup_eq_top h)

/-- Every complete Boolean algebra is a regular frame. -/
instance instIsRegularFrameOfCompleteBooleanAlgebra {B : Type*} [CompleteBooleanAlgebra B] :
    IsRegularFrame B where
  eq_sSup_ratherBelow a :=
    le_antisymm (le_sSup (by simp [RatherBelow, compl_sup_eq_top]))
      (sSup_le fun _ hx ↦ hx.le)

/-- Every regular frame is fit. -/
instance IsRegularFrame.toIsFitFrame [IsRegularFrame L] : IsFitFrame L where
  le_of_forall_sup_eq_top_himp_le a b h := by
    rw [IsRegularFrame.eq_sSup_ratherBelow a]
    refine sSup_le fun x hx ↦ ?_
    have htop : a ⊔ xᶜ = ⊤ := sup_comm xᶜ a ▸ hx
    have hcb : xᶜ ⇨ b ≤ b := h xᶜ htop
    have hxc : x ≤ xᶜ ⇨ b :=
      le_himp_iff.mpr ((inf_compl_eq_bot (a := x)).le.trans bot_le)
    exact hxc.trans hcb

/-- Every fit frame is subfit. -/
instance IsFitFrame.toIsSubfitFrame [IsFitFrame L] : IsSubfitFrame L where
  le_of_forall_sup_eq_top a b h :=
    IsFitFrame.le_of_forall_sup_eq_top_himp_le fun c hac ↦ by
      have hbc : b ⊔ c = ⊤ := h c hac
      calc c ⇨ b = (b ⊔ c) ⊓ (c ⇨ b) := by rw [hbc, top_inf_eq]
        _ = (b ⊓ (c ⇨ b)) ⊔ (c ⊓ (c ⇨ b)) := inf_sup_right _ _ _
        _ ≤ b ⊔ b := sup_le_sup inf_le_left (inf_comm c (c ⇨ b) ▸ himp_inf_le)
        _ = b := sup_idem b

/-- A frame `L` is fit if and only if every closed sublocale `Sublocale.closedSublocale a` equals
the infimum of the open sublocales `Sublocale.openSublocale c` containing it. -/
theorem isFitFrame_iff_forall_closed_eq_sInf_open :
    IsFitFrame L ↔ ∀ a : L, Sublocale.closedSublocale a =
      sInf {U : Sublocale L |
        (∃ c : L, U = Sublocale.openSublocale c) ∧ Sublocale.closedSublocale a ≤ U} := by
  rw [isFitFrame_iff]
  refine ⟨fun hfit a ↦ le_antisymm (le_sInf fun _ hU ↦ hU.2) fun b hb ↦ ?_,
    fun h a b hab ↦ ?_⟩
  · rw [Sublocale.mem_sInf] at hb
    rw [Sublocale.mem_closedSublocale_iff]
    refine hfit fun c hac ↦ ?_
    have hmem : b ∈ Sublocale.openSublocale c :=
      hb (Sublocale.openSublocale c)
        ⟨⟨c, rfl⟩, Sublocale.closedSublocale_le_openSublocale_iff.mpr hac⟩
    exact (Sublocale.mem_openSublocale_iff.mp hmem).le
  · have hb : b ∈ Sublocale.closedSublocale a := by
      rw [h a, Sublocale.mem_sInf]
      rintro U ⟨⟨c, rfl⟩, hle⟩
      rw [Sublocale.mem_openSublocale_iff]
      exact le_antisymm (hab c (Sublocale.closedSublocale_le_openSublocale_iff.mp hle)) le_himp
    exact Sublocale.mem_closedSublocale_iff.mp hb

/-- A frame `L` is fit if and only if every sublocale `S : Sublocale L` is an infimum of open
sublocales. -/
theorem isFitFrame_iff_forall_sublocale_eq_sInf_open :
    IsFitFrame L ↔ ∀ S : Sublocale L,
      ∃ 𝒪 : Set (Sublocale L),
        (∀ U ∈ 𝒪, ∃ c : L, U = Sublocale.openSublocale c) ∧ S = sInf 𝒪 := by
  rw [isFitFrame_iff_forall_closed_eq_sInf_open]
  refine ⟨fun hclosed S ↦ ?_, fun hall a ↦ ?_⟩
  · refine ⟨{U : Sublocale L | (∃ c : L, U = Sublocale.openSublocale c) ∧ S ≤ U},
      fun _ hU ↦ hU.1, le_antisymm (le_sInf fun _ hU ↦ hU.2) fun b hb ↦ ?_⟩
    rw [Sublocale.mem_sInf] at hb
    let d := S.toNucleus b
    have hS_le : ∀ c : L, d ⊔ c = ⊤ → S ≤ Sublocale.openSublocale (c ⊔ b) := by
      intro c hdc z hz
      rw [Sublocale.mem_openSublocale_iff]
      refine le_antisymm ?_ le_himp
      rw [sup_himp_distrib]
      have hbz : d ≤ (b ⇨ z) ⇨ z := by
        have hmem2 : (b ⇨ z) ⇨ z ∈ S := S.himp_mem (a := b ⇨ z) hz
        have hle : b ≤ (b ⇨ z) ⇨ z := le_himp_iff.mpr (inf_comm b (b ⇨ z) ▸ himp_inf_le)
        calc S.toNucleus b ≤ S.toNucleus ((b ⇨ z) ⇨ z) := S.toNucleus.monotone hle
          _ = (b ⇨ z) ⇨ z := by
            have hr : (b ⇨ z) ⇨ z ∈ Set.range S.toNucleus := by
              rwa [Sublocale.range_toNucleus]
            exact Nucleus.mem_range.mp hr
      have hdz : d ⊓ (b ⇨ z) ≤ z := le_himp_iff.mp hbz
      have hcz : c ⇨ z ≤ d ⊔ z := by
        have hc' : c ⇨ (d ⊔ z) = d ⊔ z := Sublocale.mem_openSublocale_iff.mp <|
          (Sublocale.closedSublocale_le_openSublocale_iff.mpr hdc)
            (Sublocale.mem_closedSublocale_iff.mpr le_sup_left)
        calc c ⇨ z ≤ c ⇨ (d ⊔ z) := himp_le_himp_left le_sup_right
          _ = d ⊔ z := hc'
      calc (c ⇨ z) ⊓ (b ⇨ z) ≤ (d ⊔ z) ⊓ (b ⇨ z) := inf_le_inf_right _ hcz
        _ = (d ⊓ (b ⇨ z)) ⊔ (z ⊓ (b ⇨ z)) := inf_sup_right _ _ _
        _ ≤ z ⊔ z := sup_le_sup hdz inf_le_left
        _ = z := sup_idem z
    have hdb : b ∈ Sublocale.closedSublocale d := by
      rw [hclosed d, Sublocale.mem_sInf]
      rintro U ⟨⟨c, rfl⟩, hle⟩
      have hdc : d ⊔ c = ⊤ := Sublocale.closedSublocale_le_openSublocale_iff.mp hle
      have hb_in : b ∈ Sublocale.openSublocale (c ⊔ b) :=
        hb (Sublocale.openSublocale (c ⊔ b)) ⟨⟨c ⊔ b, rfl⟩, hS_le c hdc⟩
      rw [Sublocale.mem_openSublocale_iff, sup_himp_distrib, himp_self, inf_top_eq] at hb_in
      exact Sublocale.mem_openSublocale_iff.mpr hb_in
    have hle_b : S.toNucleus b ≤ b := Sublocale.mem_closedSublocale_iff.mp hdb
    have hmem : b ∈ Set.range S.toNucleus :=
      Nucleus.mem_range.mpr (hle_b.antisymm Nucleus.le_apply)
    rwa [Sublocale.range_toNucleus] at hmem
  · obtain ⟨𝒪, h𝒪, heq⟩ := hall (Sublocale.closedSublocale a)
    refine le_antisymm (le_sInf fun _ hU ↦ hU.2) ?_
    calc sInf {U : Sublocale L |
          (∃ c : L, U = Sublocale.openSublocale c) ∧ Sublocale.closedSublocale a ≤ U}
      _ ≤ sInf 𝒪 := sInf_le_sInf fun U hU ↦ ⟨h𝒪 U hU, heq ▸ sInf_le hU⟩
      _ = Sublocale.closedSublocale a := heq.symm

/-- A frame `L` is subfit if and only if every open sublocale `Sublocale.openSublocale a` is the
join in `Sublocale L` of the closed sublocales contained in it. -/
theorem isSubfitFrame_iff_forall_open_eq_sSup_closed :
    IsSubfitFrame L ↔ ∀ a : L, Sublocale.openSublocale a =
      sSup {S : Sublocale L |
        (∃ c : L, S = Sublocale.closedSublocale c) ∧ S ≤ Sublocale.openSublocale a} := by
  rw [isSubfitFrame_iff]
  refine ⟨fun hsub a ↦ ?_, fun h a b hab ↦ ?_⟩
  · let 𝒞 : Set (Sublocale L) :=
      {S : Sublocale L |
        (∃ c : L, S = Sublocale.closedSublocale c) ∧ S ≤ Sublocale.openSublocale a}
    refine le_antisymm ?_ (sSup_le fun _ hS ↦ hS.2)
    rw [← Sublocale.toNucleus_le_toNucleus]
    have hsSup : (sSup 𝒞).toNucleus = ⨅ S ∈ 𝒞, S.toNucleus :=
      nucleusIsoSublocale.symm.map_sSup 𝒞
    rw [hsSup]
    intro x
    rw [Sublocale.toNucleus_openSublocale, Nucleus.openNucleus_apply]
    let y := (⨅ S ∈ 𝒞, S.toNucleus) x
    change y ≤ a ⇨ x
    rw [le_himp_iff]
    refine hsub fun d hya ↦ ?_
    have hyd : (y ⊔ d) ⊓ (a ⊔ d) = ⊤ := by rwa [← sup_inf_right]
    have hy_top : y ⊔ d = ⊤ := eq_top_iff.mpr (hyd ▸ inf_le_left)
    have ha_top : d ⊔ a = ⊤ := sup_comm a d ▸ eq_top_iff.mpr (hyd ▸ inf_le_right)
    have hmem : Sublocale.closedSublocale d ∈ 𝒞 :=
      ⟨⟨d, rfl⟩, Sublocale.closedSublocale_le_openSublocale_iff.mpr ha_top⟩
    have hy_le : y ≤ d ⊔ x := by
      calc y ≤ (Sublocale.closedSublocale d).toNucleus x :=
          (iInf₂_le (f := fun (S : Sublocale L) (_ : S ∈ 𝒞) ↦ S.toNucleus)
            (Sublocale.closedSublocale d) hmem) x
        _ = d ⊔ x := by rw [Sublocale.toNucleus_closedSublocale, Nucleus.closedNucleus_apply]
    exact top_unique (hy_top ▸ (sup_le_sup_right hy_le d).trans_eq (by ac_rfl))
  · let 𝒞 : Set (Sublocale L) :=
      {S : Sublocale L |
        (∃ c : L, S = Sublocale.closedSublocale c) ∧ S ≤ Sublocale.openSublocale a}
    have heq := congr_arg Sublocale.toNucleus (h a)
    have hsSup : (sSup 𝒞).toNucleus = ⨅ S ∈ 𝒞, S.toNucleus :=
      nucleusIsoSublocale.symm.map_sSup 𝒞
    rw [hsSup] at heq
    have hb : a ⇨ b = (⨅ S ∈ 𝒞, S.toNucleus) b := by
      rw [← Nucleus.openNucleus_apply, ← Sublocale.toNucleus_openSublocale, heq]
    have htop : a ⇨ b = ⊤ := by
      rw [hb]
      refine eq_top_iff.mpr ?_
      rw [Nucleus.iInf_apply]
      refine le_iInf fun S ↦ ?_
      by_cases hS : S ∈ 𝒞
      · rw [ciInf_pos hS]
        rcases hS with ⟨⟨c, rfl⟩, hSle⟩
        rw [Sublocale.toNucleus_closedSublocale, Nucleus.closedNucleus_apply, sup_comm]
        exact (hab c (sup_comm c a ▸
          Sublocale.closedSublocale_le_openSublocale_iff.mp hSle)).ge
      · rw [iInf_neg hS, Nucleus.top_apply]
    exact himp_eq_top_iff.mp htop
end SeparationAxioms

section SeparationWitnesses
/-- Positive `[Nontrivial]` witness: the two-element frame `Bool` is regular. -/
theorem isRegularFrame_bool : IsRegularFrame Bool := inferInstance

/-- Positive `[Nontrivial]` witness: the two-element frame `Bool` is fit. -/
theorem isFitFrame_bool : IsFitFrame Bool := inferInstance

/-- Positive `[Nontrivial]` witness: the two-element frame `Bool` is subfit. -/
theorem isSubfitFrame_bool : IsSubfitFrame Bool := inferInstance

/-- On the nontrivial three-element linear frame `Fin 3`, `{x | RatherBelow x 1} = {0}`. -/
theorem setOf_ratherBelow_one_fin_three :
    {x : Fin 3 | RatherBelow x 1} = {0} := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  fin_cases x
  · exact ⟨fun _ ↦ rfl, fun _ ↦ bot_ratherBelow 1⟩
  · refine ⟨fun h ↦ ?_, fun h ↦ absurd h (by decide)⟩
    have h1 : (1 : Fin 3)ᶜ = ⊥ := (min_eq_bot.mp inf_compl_eq_bot).resolve_left (by decide)
    exact absurd (h1 ▸ ratherBelow_iff.mp h) (by decide)
  · exact ⟨fun h ↦ absurd h.le (by decide), fun h ↦ absurd h (by decide)⟩

/-- Non-tautology witness: on `Fin 3`, `1` is not rather below `1`. -/
theorem not_ratherBelow_one_one_fin_three : ¬ RatherBelow (1 : Fin 3) 1 := fun h ↦ by
  have hmem : (1 : Fin 3) ∈ {x : Fin 3 | RatherBelow x 1} := h
  rw [setOf_ratherBelow_one_fin_three, Set.mem_singleton_iff] at hmem
  exact absurd hmem (by decide)

/-- Non-tautology witness: the nontrivial three-element linear frame `Fin 3` is not subfit. -/
theorem not_isSubfitFrame_fin_three : ¬ IsSubfitFrame (Fin 3) := by
  intro h
  have hle : (1 : Fin 3) ≤ 0 :=
    IsSubfitFrame.le_of_forall_sup_eq_top (a := (1 : Fin 3)) (b := (0 : Fin 3)) fun c hc ↦ by
      fin_cases c <;> first | exact absurd hc (by decide) | decide
  exact absurd hle (by decide)

/-- Non-tautology witness: `Fin 3` is not fit. -/
theorem not_isFitFrame_fin_three : ¬ IsFitFrame (Fin 3) :=
  fun h ↦ not_isSubfitFrame_fin_three (@IsFitFrame.toIsSubfitFrame (Fin 3) _ h)

/-- Non-tautology witness: `Fin 3` is not regular. -/
theorem not_isRegularFrame_fin_three : ¬ IsRegularFrame (Fin 3) :=
  fun h ↦ not_isFitFrame_fin_three (@IsRegularFrame.toIsFitFrame (Fin 3) _ h)
end SeparationWitnesses
end Order

namespace TopologicalSpace.Opens
section RegularBridge
variable {X : Type*} [TopologicalSpace X]
/-- In the open-set frame `Opens X` of a topological space `X`, `Order.RatherBelow V U` holds if
and only if `closure (V : Set X) ⊆ U`. -/
theorem ratherBelow_iff {V U : Opens X} :
    Order.RatherBelow V U ↔ closure (V : Set X) ⊆ U := by
  rw [Order.ratherBelow_iff, ← SetLike.coe_set_eq, coe_sup, coe_top,
    coe_compl_eq_interior_compl, _root_.interior_compl, Set.eq_univ_iff_forall]
  exact ⟨fun h x hx ↦ (h x).resolve_left (not_not.mpr hx),
    fun h x ↦ Classical.or_iff_not_imp_left.mpr fun hx ↦ h (not_not.mp hx)⟩

/-- For any topological space `X`, the open-set frame `Opens X` satisfies `Order.IsRegularFrame`
if and only if `X` satisfies `RegularSpace`. -/
theorem isRegularFrame_iff_regularSpace :
    Order.IsRegularFrame (Opens X) ↔ RegularSpace X := by
  rw [Order.isRegularFrame_iff]
  refine ⟨fun h ↦ RegularSpace.of_exists_mem_nhds_isClosed_subset fun x s hs ↦ ?_, fun h U ↦ ?_⟩
  · obtain ⟨U, hUs, hUo, hxU⟩ := mem_nhds_iff.mp hs
    let Uo : Opens X := ⟨U, hUo⟩
    have hxUo : x ∈ sSup {V : Opens X | Order.RatherBelow V Uo} := by
      rwa [← h Uo]
    obtain ⟨V, hVU, hxV⟩ := mem_sSup.mp hxUo
    have hcl : closure (V : Set X) ⊆ U := ratherBelow_iff.mp hVU
    exact ⟨closure (V : Set X), Filter.mem_of_superset (V.isOpen.mem_nhds hxV) subset_closure,
      isClosed_closure, hcl.trans hUs⟩
  · refine le_antisymm (fun x hxU ↦ ?_) (sSup_le fun _ hV ↦ hV.le)
    obtain ⟨t, htx, htc, htU⟩ := exists_mem_nhds_isClosed_subset (U.isOpen.mem_nhds hxU)
    obtain ⟨V, hVt, hVo, hxV⟩ := mem_nhds_iff.mp htx
    let Vo : Opens X := ⟨V, hVo⟩
    have hcl : closure (Vo : Set X) ⊆ U := (closure_minimal hVt htc).trans htU
    exact mem_sSup.mpr ⟨Vo, ratherBelow_iff.mpr hcl, hxV⟩
end RegularBridge
end TopologicalSpace.Opens

namespace Order
section WayBelowAndContinuity
variable {P : Type*} [Preorder P]
/-- In a preorder `P`, `x` is *way below* `y` (`WayBelow x y`) if every nonempty upward-directed
subset `D` with least upper bound `u` satisfying `y ≤ u` contains an element `d ∈ D` with
`x ≤ d`. -/
def WayBelow (x y : P) : Prop :=
  ∀ ⦃D : Set P⦄ (u : P), D.Nonempty → DirectedOn (· ≤ ·) D → IsLUB D u → y ≤ u → ∃ d ∈ D, x ≤ d

/-- Unfolding equation for `Order.WayBelow`. -/
theorem wayBelow_def (x y : P) :
    WayBelow x y =
      (∀ ⦃D : Set P⦄ (u : P),
        D.Nonempty → DirectedOn (· ≤ ·) D → IsLUB D u → y ≤ u → ∃ d ∈ D, x ≤ d) := rfl

@[grind =] theorem wayBelow_iff {x y : P} :
    WayBelow x y ↔
      ∀ ⦃D : Set P⦄ (u : P),
        D.Nonempty → DirectedOn (· ≤ ·) D → IsLUB D u → y ≤ u → ∃ d ∈ D, x ≤ d := Iff.rfl

/-- An element `k` of a preorder is way below itself if and only if `k` is compact
(`IsCompactElement k`). -/
@[simp, grind =] theorem wayBelow_self_iff_isCompactElement {k : P} :
    WayBelow k k ↔ IsCompactElement k := Iff.rfl

/-- A compact element lying below `y` is way below `y`. -/
theorem _root_.IsCompactElement.wayBelow_of_le {k y : P} (hk : IsCompactElement k) (hky : k ≤ y) :
    WayBelow k y :=
  fun _ u hne hdir hlub hyu ↦ hk _ u hne hdir hlub (hky.trans hyu)

/-- `WayBelow` is antitone in its first argument and monotone in its second argument. -/
theorem WayBelow.mono {x' x y y' : P} (hx : x' ≤ x) (hxy : WayBelow x y) (hy : y ≤ y') :
    WayBelow x' y' :=
  fun _ u hne hdir hlub hy'u ↦
    let ⟨d, hdD, hxd⟩ := hxy u hne hdir hlub (hy.trans hy'u)
    ⟨d, hdD, hx.trans hxd⟩
end WayBelowAndContinuity

/-- A preorder `P` is *continuous* if for every `a : P`, the way-below set `{x | WayBelow x a}` is
nonempty, upward-directed, and has `a` as a least upper bound. -/
class IsContinuousPreorder (P : Type*) [Preorder P] : Prop where
  /-- Every element has at least one element way below it. -/
  nonempty_wayBelow : ∀ a : P, {x : P | WayBelow x a}.Nonempty
  /-- The way-below approximations of `a` are upward-directed. -/
  directedOn_wayBelow : ∀ a : P, DirectedOn (· ≤ ·) {x : P | WayBelow x a}
  /-- Every element is a least upper bound of its way-below approximations. -/
  isLUB_wayBelow : ∀ a : P, IsLUB {x : P | WayBelow x a} a

/-- Unfolding characterization of `Order.IsContinuousPreorder`. -/
@[grind =] theorem isContinuousPreorder_iff {P : Type*} [Preorder P] :
    IsContinuousPreorder P ↔
      (∀ a : P, {x : P | WayBelow x a}.Nonempty) ∧
        (∀ a : P, DirectedOn (· ≤ ·) {x : P | WayBelow x a}) ∧
        (∀ a : P, IsLUB {x : P | WayBelow x a} a) :=
  ⟨fun h ↦ ⟨h.nonempty_wayBelow, h.directedOn_wayBelow, h.isLUB_wayBelow⟩,
    fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

section WayBelowCompleteLattice
variable {L : Type*} [CompleteLattice L]
/-- Characterization of `Order.WayBelow` in a complete lattice via `sSup`. -/
theorem wayBelow_iff_sSup {x y : L} :
    WayBelow x y ↔ ∀ ⦃S : Set L⦄, S.Nonempty → DirectedOn (· ≤ ·) S → y ≤ sSup S →
      ∃ s ∈ S, x ≤ s := by
  refine ⟨fun h S hne hdir hys ↦ h (sSup S) hne hdir (isLUB_sSup S) hys,
    fun h S u hne hdir hlub hyu ↦ h hne hdir (hlub.sSup_eq ▸ hyu)⟩

/-- In a complete lattice, `WayBelow x y` implies `x ≤ y`. -/
theorem WayBelow.le {x y : L} (h : WayBelow x y) : x ≤ y := by
  obtain ⟨d, hd, hxd⟩ :=
    h y (Set.singleton_nonempty y) (directedOn_singleton y) isLUB_singleton le_rfl
  exact hxd.trans (Set.mem_singleton_iff.mp hd).le

/-- In any complete lattice, `⊥` is way below every element `y`. -/
@[simp] theorem bot_wayBelow (y : L) : WayBelow ⊥ y := fun _ _ ⟨d, hd⟩ _ _ _ ↦ ⟨d, hd, bot_le⟩

/-- Binary joins on the left preserve `WayBelow`. -/
theorem WayBelow.sup_left {x₁ x₂ y : L} (h₁ : WayBelow x₁ y) (h₂ : WayBelow x₂ y) :
    WayBelow (x₁ ⊔ x₂) y := by
  intro D u hne hdir hlub hyu
  obtain ⟨d₁, hd₁, hx₁⟩ := h₁ u hne hdir hlub hyu
  obtain ⟨d₂, hd₂, hx₂⟩ := h₂ u hne hdir hlub hyu
  obtain ⟨d, hd, hd₁d, hd₂d⟩ := hdir d₁ hd₁ d₂ hd₂
  exact ⟨d, hd, sup_le (hx₁.trans hd₁d) (hx₂.trans hd₂d)⟩

/-- Every compactly generated complete lattice is a continuous preorder. -/
instance instIsContinuousPreorderOfIsCompactlyGenerated [IsCompactlyGenerated L] :
    IsContinuousPreorder L where
  nonempty_wayBelow a := ⟨⊥, bot_wayBelow a⟩
  directedOn_wayBelow a _ hx _ hy := ⟨_, hx.sup_left hy, le_sup_left, le_sup_right⟩
  isLUB_wayBelow a :=
    ⟨fun _ hx ↦ hx.le, fun b hb ↦ by
      rw [← sSup_compact_le_eq a]
      exact sSup_le fun k hk ↦ hb (hk.1.wayBelow_of_le hk.2)⟩

/-- In a continuous complete lattice, `sSup {x | WayBelow x a} = a` for all `a`. -/
@[simp] theorem sSup_wayBelow_eq [IsContinuousPreorder L] (a : L) :
    sSup {x : L | WayBelow x a} = a :=
  (IsContinuousPreorder.isLUB_wayBelow a).sSup_eq
end WayBelowCompleteLattice

section CompactRegularAndContinuity
/-- In any Heyting algebra, if `x` is rather below `y` and `x` is compact, then `x` is way below
`y`. -/
theorem RatherBelow.wayBelow_of_isCompactElement {H : Type*} [HeytingAlgebra H] {x y : H}
    (hxy : RatherBelow x y) (hx : IsCompactElement x) : WayBelow x y :=
  hx.wayBelow_of_le hxy.le

/-- In a frame whose top element `⊤` is compact, `RatherBelow x y` implies `WayBelow x y` for all
`x, y : L`. -/
theorem RatherBelow.wayBelow_of_isCompactElement_top {L : Type*} [Order.Frame L] {x y : L}
    (htop : IsCompactElement (⊤ : L)) (hxy : RatherBelow x y) : WayBelow x y := by
  rw [wayBelow_iff_sSup]
  intro S hne hdir hyS
  let S' : Set L := (fun s ↦ xᶜ ⊔ s) '' S
  have hne' : S'.Nonempty := hne.image _
  have hdir' : DirectedOn (· ≤ ·) S' := by
    rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩
    obtain ⟨s, hs, h₁, h₂⟩ := hdir s₁ hs₁ s₂ hs₂
    exact ⟨xᶜ ⊔ s, ⟨s, hs, rfl⟩, sup_le_sup_left h₁ _, sup_le_sup_left h₂ _⟩
  have htop_le : ⊤ ≤ sSup S' := by
    obtain ⟨s₀, hs₀⟩ := hne
    calc (⊤ : L) = xᶜ ⊔ y := hxy.symm
      _ ≤ xᶜ ⊔ sSup S := sup_le_sup_left hyS _
      _ ≤ sSup S' := sup_le
        ((le_sup_left (b := s₀)).trans (le_sSup ⟨s₀, hs₀, rfl⟩))
        (sSup_le fun s hs ↦ (le_sup_right (a := xᶜ)).trans (le_sSup ⟨s, hs, rfl⟩))
  obtain ⟨_, ⟨s, hsS, rfl⟩, htop_s⟩ := htop S' (sSup S') hne' hdir' (isLUB_sSup S') htop_le
  refine ⟨s, hsS, ?_⟩
  calc x = x ⊓ ⊤ := (inf_top_eq x).symm
    _ ≤ x ⊓ (xᶜ ⊔ s) := inf_le_inf_left x htop_s
    _ = (x ⊓ xᶜ) ⊔ (x ⊓ s) := inf_sup_left x xᶜ s
    _ = ⊥ ⊔ (x ⊓ s) := by rw [inf_compl_eq_bot]
    _ = x ⊓ s := bot_sup_eq _
    _ ≤ s := inf_le_right

/-- Every regular frame whose top element `⊤` is compact is a continuous preorder. -/
theorem isContinuousPreorder_of_isRegularFrame {L : Type*} [Order.Frame L] [IsRegularFrame L]
    (htop : IsCompactElement (⊤ : L)) : IsContinuousPreorder L where
  nonempty_wayBelow a := ⟨⊥, bot_wayBelow a⟩
  directedOn_wayBelow a _ hx _ hy := ⟨_, hx.sup_left hy, le_sup_left, le_sup_right⟩
  isLUB_wayBelow a :=
    ⟨fun _ hx ↦ hx.le, fun b hb ↦ by
      rw [IsRegularFrame.eq_sSup_ratherBelow a]
      exact sSup_le fun z hz ↦ hb (hz.wayBelow_of_isCompactElement_top htop)⟩

/-- The punctured product poset `{p : Bool × WithTop ℕ // p ≠ (false, ⊤)}` is nontrivial. -/
scoped instance instNontrivialPuncturedBoolMulWithTopNat :
    Nontrivial {p : Bool × WithTop ℕ // p ≠ (false, ⊤)} :=
  ⟨⟨(false, ↑(0 : ℕ)), by decide⟩, ⟨(true, ⊤), by decide⟩, by decide⟩

/-- Negative `[Nontrivial]` witness: `{p : Bool × WithTop ℕ // p ≠ (false, ⊤)}` is not a
continuous preorder because every element way below `(true, 0)` lies below `(false, 0)`. -/
theorem not_isContinuousPreorder_punctured_bool_mul_withTop_nat :
    ¬ IsContinuousPreorder {p : Bool × WithTop ℕ // p ≠ (false, ⊤)} := by
  intro h
  let P := {p : Bool × WithTop ℕ // p ≠ (false, ⊤)}
  let a : P := ⟨(true, ↑(0 : ℕ)), by decide⟩
  let u : P := ⟨(true, ⊤), by decide⟩
  let b₀ : P := ⟨(false, ↑(0 : ℕ)), by decide⟩
  let D : Set P := Set.range fun n : ℕ ↦ (⟨(false, ↑n), by simp⟩ : P)
  have hne : D.Nonempty := ⟨b₀, 0, rfl⟩
  have hdir : DirectedOn (· ≤ ·) D := by
    rintro _ ⟨n₁, rfl⟩ _ ⟨n₂, rfl⟩
    exact ⟨⟨(false, ↑(max n₁ n₂)), by simp⟩, ⟨max n₁ n₂, rfl⟩,
      ⟨le_rfl, WithTop.coe_le_coe.mpr (le_max_left n₁ n₂)⟩,
      ⟨le_rfl, WithTop.coe_le_coe.mpr (le_max_right n₁ n₂)⟩⟩
  have hlub : IsLUB D u := by
    refine ⟨by rintro _ ⟨_, rfl⟩; exact ⟨Bool.false_le true, le_top⟩, fun ⟨⟨c, w⟩, hcw⟩ hw ↦ ?_⟩
    cases w with
    | top => cases c; exacts [False.elim (hcw rfl), ⟨le_rfl, le_rfl⟩]
    | coe m =>
      exact absurd (WithTop.coe_le_coe.mp (hw ⟨m + 1, rfl⟩).2) (Nat.not_succ_le_self m)
  have hle : a ≤ b₀ := (IsContinuousPreorder.isLUB_wayBelow a).2 fun z hz ↦ by
    obtain ⟨_, ⟨_, rfl⟩, hzn⟩ := hz u hne hdir hlub ⟨le_rfl, le_top⟩
    obtain ⟨d, hd, hzd⟩ :=
      hz a (Set.singleton_nonempty a) (directedOn_singleton a) isLUB_singleton le_rfl
    exact ⟨hzn.1, (hzd.trans (Set.mem_singleton_iff.mp hd).le).2⟩
  exact absurd hle.1 (by decide)

/-- In a regular frame, every compact element `k` is complemented (`kᶜ ⊔ k = ⊤`). -/
theorem _root_.IsCompactElement.compl_sup_eq_top {L : Type*} [Order.Frame L] [IsRegularFrame L]
    {k : L} (hk : IsCompactElement k) :
    kᶜ ⊔ k = ⊤ := by
  have hsup : k ≤ sSup {x : L | RatherBelow x k} := (IsRegularFrame.eq_sSup_ratherBelow k).le
  obtain ⟨F, hFsub, hFk⟩ :=
    (_root_.isCompactElement_iff_exists_le_sSup_of_le_sSup k).mp hk {x : L | RatherBelow x k} hsup
  have hfin : ∀ G : Finset L, (G : Set L) ⊆ {x : L | RatherBelow x k} →
      RatherBelow (G.sup id) k := by
    classical
    intro G
    induction G using Finset.induction_on with
    | empty => intro _; simp
    | insert a s _ ih =>
      intro hG
      rw [Finset.sup_insert, id_eq]
      exact (hG (Finset.mem_insert_self a s)).sup_left
        (ih (Set.Subset.trans (Finset.coe_subset.mpr (Finset.subset_insert a s)) hG))
  exact (hfin F hFsub).mono hFk le_rfl

/-- Every element of a compactly generated regular frame is a join of clopen compact elements. -/
theorem eq_sSup_isCompactElement_and_compl_sup_eq_top {L : Type*} [Order.Frame L]
    [IsCompactlyGenerated L] [IsRegularFrame L] (a : L) :
    a = sSup {k : L | IsCompactElement k ∧ kᶜ ⊔ k = ⊤ ∧ k ≤ a} := by
  conv_lhs => rw [← sSup_compact_le_eq a]
  congr 1
  ext k
  exact ⟨fun ⟨hk, hka⟩ ↦ ⟨hk, hk.compl_sup_eq_top, hka⟩, fun ⟨hk, _, hka⟩ ↦ ⟨hk, hka⟩⟩
end CompactRegularAndContinuity

section CoherentAndIdealFrames
/-- A frame `L` is *coherent* (or *arithmetic*) if `L` is compactly generated, `⊤` is compact, and
binary meets of compact elements are compact. -/
class IsCoherentFrame (L : Type*) [Order.Frame L] : Prop extends IsCompactlyGenerated L where
  /-- The top element of a coherent frame is compact. -/
  isCompactElement_top : IsCompactElement (⊤ : L)
  /-- Compact elements of a coherent frame are closed under binary meets. -/
  isCompactElement_inf :
    ∀ ⦃a b : L⦄, IsCompactElement a → IsCompactElement b → IsCompactElement (a ⊓ b)

/-- Unfolding characterization of `Order.IsCoherentFrame`. -/
@[grind =] theorem isCoherentFrame_iff {L : Type*} [Order.Frame L] :
    IsCoherentFrame L ↔
      IsCompactlyGenerated L ∧ IsCompactElement (⊤ : L) ∧
        ∀ ⦃a b : L⦄, IsCompactElement a → IsCompactElement b → IsCompactElement (a ⊓ b) :=
  ⟨fun h ↦ ⟨h.toIsCompactlyGenerated, h.isCompactElement_top, h.isCompactElement_inf⟩,
    fun ⟨h₁, h₂, h₃⟩ ↦ @IsCoherentFrame.mk L _ h₁ h₂ h₃⟩

/-- Bundled compact elements of a preorder `A`. -/
structure CompactElements (A : Type*) [Preorder A] where
  /-- Underlying compact element and its compactness proof. -/
  toSubtype : {k : A // IsCompactElement k}

namespace CompactElements
section Preorder
variable {A : Type*} [Preorder A]
/-- Construct a bundled compact element of `A` from `k : A` and a proof `IsCompactElement k`. -/
def ofIsCompactElement (k : A) (hk : IsCompactElement k) : CompactElements A := ⟨⟨k, hk⟩⟩

/-- Unfolding equation for `Order.CompactElements.ofIsCompactElement`. -/
theorem ofIsCompactElement_def (k : A) (hk : IsCompactElement k) :
    ofIsCompactElement k hk = ⟨⟨k, hk⟩⟩ := rfl

/-- Underlying element in `A` of a bundled compact element. -/
@[coe] def val (k : CompactElements A) : A := k.toSubtype.val

/-- Unfolding equation for `Order.CompactElements.val`. -/
theorem val_def (k : CompactElements A) : k.val = k.toSubtype.val := rfl

/-- Coercion from `CompactElements A` to `A`. -/
instance instCoeOut : CoeOut (CompactElements A) A := ⟨val⟩

@[simp, norm_cast, grind =] lemma coe_ofIsCompactElement (k : A) (hk : IsCompactElement k) :
    ((ofIsCompactElement k hk : CompactElements A) : A) = k := rfl

/-- Every bundled `k : CompactElements A` is a compact element of `A`. -/
theorem isCompactElement (k : CompactElements A) : IsCompactElement (k : A) := k.toSubtype.property

/-- The coercion `CompactElements A → A` is injective. -/
lemma coe_injective : Function.Injective ((↑) : CompactElements A → A) := by
  rintro ⟨⟨a, _⟩⟩ ⟨⟨b, _⟩⟩ (rfl : a = b); rfl

@[ext] lemma ext {a b : CompactElements A} (h : (a : A) = b) : a = b := coe_injective h

/-- Preorder on `CompactElements A` induced by `A`. -/
instance instPreorder : Preorder (CompactElements A) := Preorder.lift ((↑) : CompactElements A → A)

@[simp, norm_cast] lemma coe_le_coe {a b : CompactElements A} : (a : A) ≤ b ↔ a ≤ b := Iff.rfl
end Preorder

section PartialOrder
variable {A : Type*} [PartialOrder A]
/-- Partial order on `CompactElements A` induced by `A`. -/
instance instPartialOrder : PartialOrder (CompactElements A) :=
  PartialOrder.lift ((↑) : CompactElements A → A) coe_injective
end PartialOrder

section OrderBot
variable {A : Type*} [Preorder A] [OrderBot A]
/-- Bottom element `⟨⊥, IsCompactElement.bot⟩` of `CompactElements A`. -/
instance instBot : Bot (CompactElements A) := ⟨ofIsCompactElement ⊥ IsCompactElement.bot⟩

@[simp, norm_cast] lemma coe_bot : ((⊥ : CompactElements A) : A) = ⊥ := rfl
end OrderBot

section SemilatticeSup
variable {A : Type*} [SemilatticeSup A]
/-- Binary join on `CompactElements A`. -/
instance instSup : Max (CompactElements A) where
  max a b := ofIsCompactElement ((a : A) ⊔ b) (a.isCompactElement.sup b.isCompactElement)

@[simp, norm_cast] lemma coe_sup (a b : CompactElements A) :
    ((a ⊔ b : CompactElements A) : A) = (a : A) ⊔ b := rfl
end SemilatticeSup

section CoherentFrame
variable {A : Type*} [Order.Frame A] [IsCoherentFrame A]
/-- Top element `⟨⊤, isCompactElement_top⟩` of `CompactElements A`. -/
instance instTop : Top (CompactElements A) :=
  ⟨ofIsCompactElement ⊤ IsCoherentFrame.isCompactElement_top⟩

/-- Binary meet on `CompactElements A`. -/
instance instInf : Min (CompactElements A) where
  min a b := ofIsCompactElement ((a : A) ⊓ b)
    (IsCoherentFrame.isCompactElement_inf a.isCompactElement b.isCompactElement)

@[simp, norm_cast] lemma coe_top : ((⊤ : CompactElements A) : A) = ⊤ := rfl

@[simp, norm_cast] lemma coe_inf (a b : CompactElements A) :
    ((a ⊓ b : CompactElements A) : A) = (a : A) ⊓ b := rfl

/-- Bounded order structure on `CompactElements A`. -/
instance instBoundedOrder : BoundedOrder (CompactElements A) where
  le_top a := le_top (a := (a : A))
  bot_le a := bot_le (a := (a : A))

/-- Distributive lattice structure on `CompactElements A`. -/
instance instDistribLattice : DistribLattice (CompactElements A) :=
  coe_injective.distribLattice ((↑) : CompactElements A → A) .rfl .rfl coe_sup coe_inf
end CoherentFrame
end CompactElements

namespace Ideal
section IdealFrame
variable {D : Type*} [DistribLattice D] [BoundedOrder D]
private def idealSpanUnion (𝒮 : Set (Order.Ideal D)) : Order.Ideal D where
  carrier := {x : D | ∃ (s : Finset D),
    (∀ a ∈ s, ∃ I ∈ 𝒮, a ∈ I) ∧ x ≤ s.sup id}
  lower' := by
    rintro x y hyx ⟨s, hs, hxs⟩
    exact ⟨s, hs, hyx.trans hxs⟩
  nonempty' := ⟨⊥, ∅, by simp, by simp⟩
  directed' := by
    classical
    rintro x ⟨s₁, hs₁, hx⟩ y ⟨s₂, hs₂, hy⟩
    refine ⟨x ⊔ y, ⟨s₁ ∪ s₂, ?_, ?_⟩, le_sup_left, le_sup_right⟩
    · intro a ha; exact (Finset.mem_union.mp ha).elim (hs₁ a) (hs₂ a)
    · rw [Finset.sup_union]; exact sup_le_sup hx hy

private lemma sSup_eq_idealSpanUnion (𝒮 : Set (Order.Ideal D)) :
    sSup 𝒮 = idealSpanUnion 𝒮 := by
  refine le_antisymm (sSup_le fun I hI x hx ↦ ⟨{x}, ?_, by simp⟩) ?_
  · intro a ha; rw [Finset.mem_singleton.mp ha]; exact ⟨I, hI, hx⟩
  · rintro x ⟨s, hs, hxs⟩
    have hmem : s.sup id ∈ sSup 𝒮 := by
      rw [Order.Ideal.finsetSup_mem_iff]
      intro a ha
      obtain ⟨I, hI, haI⟩ := hs a ha
      exact le_sSup hI haI
    exact (sSup 𝒮).lower hxs hmem

/-- For any bounded distributive lattice `D`, its lattice of ideals `Order.Ideal D` is a frame. -/
instance instFrame : Order.Frame (Order.Ideal D) :=
  Order.Frame.ofMinimalAxioms
    { inf_sSup_le_iSup_inf := fun J 𝒮 x hx ↦ by
        rcases hx with ⟨hxJ, hxS⟩
        rw [sSup_eq_idealSpanUnion] at hxS
        obtain ⟨s, hs, hxs⟩ := hxS
        have hdist : x ≤ s.sup (fun a ↦ x ⊓ a) :=
          (le_inf le_rfl hxs).trans_eq (s.sup_inf_distrib_left id x)
        refine (⨆ I ∈ 𝒮, J ⊓ I).lower hdist ?_
        change s.sup (fun a ↦ x ⊓ a) ∈ (⨆ I ∈ 𝒮, J ⊓ I)
        rw [Order.Ideal.finsetSup_mem_iff]
        intro a ha
        obtain ⟨I, hI, haI⟩ := hs a ha
        have hJI : x ⊓ a ∈ J ⊓ I := ⟨J.lower inf_le_left hxJ, I.lower inf_le_right haI⟩
        exact le_biSup (fun K ↦ J ⊓ K) hI hJI }

/-- Every principal ideal `Order.Ideal.principal d` in `Order.Ideal D` is a compact element. -/
theorem isCompactElement_principal (d : D) : IsCompactElement (Order.Ideal.principal d) := by
  intro 𝒮 U hne hdir hlub hdU
  have heq : U = sSup 𝒮 := hlub.sSup_eq.symm
  have hd_mem : d ∈ sSup 𝒮 := heq ▸ Order.Ideal.principal_le_iff.mp hdU
  rw [sSup_eq_idealSpanUnion] at hd_mem
  obtain ⟨s, hs, hds⟩ := hd_mem
  classical
  have hex : ∀ t : Finset D, (∀ b ∈ t, ∃ I ∈ 𝒮, b ∈ I) → ∃ I ∈ 𝒮, ∀ b ∈ t, b ∈ I := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; obtain ⟨I, hI⟩ := hne; exact ⟨I, hI, by simp⟩
    | insert a r _ ih =>
      intro hr
      have hr' : ∀ b ∈ r, ∃ I ∈ 𝒮, b ∈ I :=
        fun b hb ↦ hr b (Finset.mem_insert_of_mem hb)
      obtain ⟨I₁, hI₁, ha₁⟩ := hr a (Finset.mem_insert_self a r)
      obtain ⟨I₂, hI₂, hr₂⟩ := ih hr'
      obtain ⟨I, hI, h₁I, h₂I⟩ := hdir I₁ hI₁ I₂ hI₂
      refine ⟨I, hI, fun b hb ↦ ?_⟩
      exact (Finset.mem_insert.mp hb).elim (fun e ↦ e ▸ h₁I ha₁) (fun hbr ↦ h₂I (hr₂ b hbr))
  obtain ⟨I, hI, hsI⟩ := hex s hs
  refine ⟨I, hI, Order.Ideal.principal_le_iff.mpr ?_⟩
  exact I.lower hds ((Order.Ideal.finsetSup_mem_iff I).mpr hsI)

/-- An ideal `I : Order.Ideal D` is compact if and only if it is principal. -/
theorem isCompactElement_iff_exists_principal {I : Order.Ideal D} :
    IsCompactElement I ↔ ∃ d : D, I = Order.Ideal.principal d := by
  refine ⟨fun hI ↦ ?_, ?_⟩
  · let 𝒟 : Set (Order.Ideal D) := {Order.Ideal.principal d | d ∈ I}
    have hne : 𝒟.Nonempty := ⟨Order.Ideal.principal ⊥, ⊥, I.bot_mem, rfl⟩
    have hdir : DirectedOn (· ≤ ·) 𝒟 := by
      rintro _ ⟨d₁, hd₁, rfl⟩ _ ⟨d₂, hd₂, rfl⟩
      refine ⟨Order.Ideal.principal (d₁ ⊔ d₂), ⟨d₁ ⊔ d₂, I.sup_mem hd₁ hd₂, rfl⟩, ?_, ?_⟩
      exacts [by simp [le_sup_left], by simp [le_sup_right]]
    have hsup : I ≤ sSup 𝒟 := fun x hx ↦
      le_sSup (s := 𝒟) ⟨x, hx, rfl⟩ Order.Ideal.mem_principal_self
    obtain ⟨J, ⟨d, hdI, rfl⟩, hIJ⟩ := hI 𝒟 (sSup 𝒟) hne hdir (isLUB_sSup 𝒟) hsup
    exact ⟨d, le_antisymm hIJ (Order.Ideal.principal_le_iff.mpr hdI)⟩
  · rintro ⟨d, rfl⟩
    exact isCompactElement_principal d

/-- For any bounded distributive lattice `D`, `Order.Ideal D` is a coherent frame. -/
instance instIsCoherentFrame : Order.IsCoherentFrame (Order.Ideal D) where
  exists_isLUB I :=
    ⟨{Order.Ideal.principal d | d ∈ I},
      by rintro _ ⟨d, _, rfl⟩; exact isCompactElement_principal d,
      ⟨by rintro _ ⟨d, hd, rfl⟩; exact Order.Ideal.principal_le_iff.mpr hd,
        fun J hJ x hx ↦ hJ ⟨x, hx, rfl⟩ Order.Ideal.mem_principal_self⟩⟩
  isCompactElement_top := by
    rw [← Order.Ideal.principal_top (P := D)]; exact isCompactElement_principal ⊤
  isCompactElement_inf := by
    intro I₁ I₂ h₁ h₂
    obtain ⟨d₁, rfl⟩ := isCompactElement_iff_exists_principal.mp h₁
    obtain ⟨d₂, rfl⟩ := isCompactElement_iff_exists_principal.mp h₂
    have hinf : Order.Ideal.principal d₁ ⊓ Order.Ideal.principal d₂ =
        Order.Ideal.principal (d₁ ⊓ d₂) := by ext x; simp [le_inf_iff]
    rw [hinf]
    exact isCompactElement_principal (d₁ ⊓ d₂)

variable (D) in
/-- Order isomorphism (hence bounded distributive lattice isomorphism) between a bounded
distributive lattice `D` and the sublattice `CompactElements (Order.Ideal D)` of compact ideals of
`Order.Ideal D`, sending `d ↦ ⟨Order.Ideal.principal d, isCompactElement_principal d⟩`. -/
noncomputable def principalOrderIsoCompact :
    D ≃o CompactElements (Order.Ideal D) where
  toFun d := .ofIsCompactElement (Order.Ideal.principal d) (isCompactElement_principal d)
  invFun I := (Order.Ideal.isCompactElement_iff_exists_principal.mp I.isCompactElement).choose
  left_inv d := by
    let c := (Order.Ideal.isCompactElement_iff_exists_principal.mp
      (isCompactElement_principal d)).choose
    have hc : Order.Ideal.principal d = Order.Ideal.principal c :=
      (Order.Ideal.isCompactElement_iff_exists_principal.mp
        (isCompactElement_principal d)).choose_spec
    have h1 : d ∈ Order.Ideal.principal c := hc ▸ Order.Ideal.mem_principal_self
    have h2 : c ∈ Order.Ideal.principal d := hc.symm ▸ Order.Ideal.mem_principal_self
    exact le_antisymm (Order.Ideal.mem_principal.mp h2) (Order.Ideal.mem_principal.mp h1)
  right_inv I := CompactElements.ext <| by
    rw [CompactElements.coe_ofIsCompactElement]
    exact (Order.Ideal.isCompactElement_iff_exists_principal.mp I.isCompactElement).choose_spec.symm
  map_rel_iff' {a b} := by
    change (CompactElements.ofIsCompactElement (Order.Ideal.principal a) _ :
        CompactElements (Order.Ideal D)) ≤
      CompactElements.ofIsCompactElement (Order.Ideal.principal b) _ ↔ a ≤ b
    rw [← CompactElements.coe_le_coe, CompactElements.coe_ofIsCompactElement,
      CompactElements.coe_ofIsCompactElement, Order.Ideal.principal_le_iff,
      Order.Ideal.mem_principal]

/-- Unfolding equation for `Order.Ideal.principalOrderIsoCompact`. -/
theorem principalOrderIsoCompact_def :
    ⇑(principalOrderIsoCompact D) =
      fun d : D ↦ CompactElements.ofIsCompactElement (Order.Ideal.principal d)
        (isCompactElement_principal d) := rfl

@[simp, norm_cast, grind =] theorem coe_principalOrderIsoCompact_apply (d : D) :
    ((principalOrderIsoCompact D d : CompactElements (Order.Ideal D)) : Order.Ideal D) =
      Order.Ideal.principal d := rfl

@[simp, grind =] theorem principal_principalOrderIsoCompact_symm_apply
    (I : CompactElements (Order.Ideal D)) :
    Order.Ideal.principal ((principalOrderIsoCompact D).symm I) = (I : Order.Ideal D) :=
  (Order.Ideal.isCompactElement_iff_exists_principal.mp I.isCompactElement).choose_spec.symm
end IdealFrame
end Ideal

namespace CoherentFrame
variable {A : Type*} [Order.Frame A] [IsCoherentFrame A]
variable (A) in
/-- Stone–coherent representation: every coherent frame `A` is order-isomorphic (hence
frame-isomorphic) to the ideal frame `Order.Ideal (CompactElements A)` via
`a ↦ {k : CompactElements A | (k : A) ≤ a}` with explicit inverse `I ↦ ⨆ k ∈ I, (k : A)`. -/
def orderIsoIdealCompact :
    A ≃o Order.Ideal (CompactElements A) where
  toFun a :=
    { carrier := {k : CompactElements A | (k : A) ≤ a}
      lower' := fun _ _ hkl hka ↦ le_trans hkl hka
      nonempty' := ⟨⊥, bot_le⟩
      directed' := fun x hx y hy ↦ ⟨x ⊔ y, sup_le hx hy,
        le_sup_left (a := (x : A)) (b := (y : A)),
        le_sup_right (a := (x : A)) (b := (y : A))⟩ }
  invFun I := ⨆ k ∈ I, (k : A)
  left_inv a := by
    refine le_antisymm (iSup₂_le fun k hk ↦ hk) ?_
    conv_lhs => rw [← sSup_compact_le_eq a]
    exact sSup_le fun k ⟨hk, hka⟩ ↦
      le_iSup₂ (f := fun (m : CompactElements A) (_ : (m : A) ≤ a) ↦ (m : A))
        (.ofIsCompactElement k hk) hka
  right_inv I := by
    ext k
    change (k : A) ≤ ⨆ m ∈ I, (m : A) ↔ k ∈ I
    refine ⟨fun hk ↦ ?_,
      fun hk ↦ le_iSup₂ (f := fun (m : CompactElements A) (_ : m ∈ I) ↦ (m : A)) k hk⟩
    let D : Set A := ((↑) : CompactElements A → A) '' (I : Set (CompactElements A))
    have hne : D.Nonempty := I.nonempty.image _
    have hdir : DirectedOn (· ≤ ·) D := by
      rintro _ ⟨m₁, hm₁, rfl⟩ _ ⟨m₂, hm₂, rfl⟩
      exact ⟨((m₁ ⊔ m₂ : CompactElements A) : A), ⟨m₁ ⊔ m₂, I.sup_mem hm₁ hm₂, rfl⟩,
        le_sup_left (a := (m₁ : A)) (b := (m₂ : A)),
        le_sup_right (a := (m₁ : A)) (b := (m₂ : A))⟩
    have hsup : ⨆ m ∈ I, (m : A) = sSup D := (sSup_image).symm
    obtain ⟨_, ⟨m, hmI, rfl⟩, hkm⟩ :=
      k.isCompactElement D (sSup D) hne hdir (isLUB_sSup D) (hsup ▸ hk)
    exact I.lower hkm hmI
  map_rel_iff' {a b} := ⟨fun h ↦ sSup_compact_le_eq a ▸
    sSup_le fun k ⟨hk, hka⟩ ↦ @h (.ofIsCompactElement k hk) hka,
    fun hab _ hka ↦ le_trans hka hab⟩

@[simp, norm_cast] theorem coe_orderIsoIdealCompact_apply (a : A) :
    (orderIsoIdealCompact A a : Set (CompactElements A)) = {k : CompactElements A | (k : A) ≤ a} :=
  rfl

@[simp, grind =] theorem mem_orderIsoIdealCompact_iff {a : A} {k : CompactElements A} :
    k ∈ orderIsoIdealCompact A a ↔ (k : A) ≤ a := Iff.rfl

@[simp, grind =] theorem orderIsoIdealCompact_symm_apply (I : Order.Ideal (CompactElements A)) :
    (orderIsoIdealCompact A).symm I = ⨆ k ∈ I, (k : A) := rfl
end CoherentFrame

/-- Positive `[Nontrivial]` witness: the finite nontrivial frame `Fin 3` is a coherent frame. -/
scoped instance instIsCoherentFrameFinThree : IsCoherentFrame (Fin 3) where
  exists_isLUB := (IsCompactlyGenerated.of_wellFoundedGT (α := Fin 3)).exists_isLUB
  isCompactElement_top := .of_wellFoundedGT ⊤
  isCompactElement_inf _ _ _ _ := .of_wellFoundedGT _

/-- Negative `[Nontrivial]` witness: the powerset frame `Set ℕ` (which is a nontrivial compactly
generated frame) is not coherent because `⊤ = Set.univ` is not a compact element. -/
theorem not_isCoherentFrame_set_nat : ¬ IsCoherentFrame (Set ℕ) := by
  intro h
  have htop : IsCompactElement (Set.univ : Set ℕ) := IsCoherentFrame.isCompactElement_top
  let D : Set (Set ℕ) := Set.range fun n : ℕ ↦ {m : ℕ | m < n}
  have hne : D.Nonempty := ⟨{m : ℕ | m < 0}, 0, rfl⟩
  have hdir : DirectedOn (· ≤ ·) D := by
    rintro _ ⟨n₁, rfl⟩ _ ⟨n₂, rfl⟩
    refine ⟨{m : ℕ | m < max n₁ n₂}, ⟨max n₁ n₂, rfl⟩, ?_, ?_⟩
    exacts [fun _ hm ↦ lt_of_lt_of_le hm (le_max_left n₁ n₂),
      fun _ hm ↦ lt_of_lt_of_le hm (le_max_right n₁ n₂)]
  have hsup : sSup D = Set.univ := by
    ext m
    simp only [Set.sSup_eq_sUnion, Set.mem_sUnion, Set.mem_univ, iff_true]
    exact ⟨{k : ℕ | k < m + 1}, ⟨m + 1, rfl⟩, Nat.lt_succ_self m⟩
  obtain ⟨_, ⟨n, rfl⟩, hle⟩ := htop D (sSup D) hne hdir (isLUB_sSup D) hsup.symm.le
  exact lt_irrefl n (hle (Set.mem_univ n))
end CoherentAndIdealFrames
end Order
