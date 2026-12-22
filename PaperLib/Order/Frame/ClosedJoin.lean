module

public import PaperLib.Order.BooleanAlgebra.Sikorski
public import PaperLib.Order.Frame.Regular

/-!
# Weak Subfitness and Joins of Closed Sublocales

This module develops weak subfitness for frames (`Order.IsWeaklySubfitFrame`) and the Picado–Pultr
characterization of pseudocomplements and coframeness in weakly subfit frames, order-isomorphism
transport of sublocales (`OrderIso.sublocaleCongr`), the complete lattice and frame of joins of
closed sublocales (`Sublocale.ClosedJoin L`), and the Picado–Pultr–Tozzi theorem identifying when
`Sublocale.ClosedJoin L` is Boolean and coincides with the Booleanization of `(Sublocale L)ᵒᵈ`.

## Main declarations

- `Order.IsWeaklySubfitFrame`, `Order.isWeaklySubfitFrame_iff`,
  `Order.IsWeaklySubfitFrame.exists_ne_top_sup_eq_top_of_ne_bot`,
  `Order.IsSubfitFrame.toIsWeaklySubfitFrame`,
  `Order.IsWeaklySubfitFrame.of_forall_sup_compl_eq_top`: weakly subfit frames and their
  implications.
- `Order.IsWeaklySubfitFrame.compl_eq_sInf`,
  `Order.IsWeaklySubfitFrame.sup_compl_eq_top_of_forall_iInf_sup_le`,
  `Order.IsWeaklySubfitFrame.sup_compl_eq_top_of_coframeMinimalAxioms`,
  `Order.IsWeaklySubfitFrame.toCompleteBooleanAlgebraOfCoframeMinimalAxioms`,
  `Order.IsWeaklySubfitFrame.toCompleteBooleanAlgebra`: Picado–Pultr pseudocomplement formula in
  weakly subfit frames and Booleanness when the frame is additionally a coframe.
- `OrderIso.isSubfitFrame_iff`, `OrderIso.isWeaklySubfitFrame_iff`, `OrderIso.sublocaleCongr`,
  `OrderIso.closedJoinCongr`: order-isomorphism transfer of (weak) subfitness and induced
  isomorphisms on `Sublocale` and `Sublocale.ClosedJoin`.
- `Sublocale.mem_sSup_iff`, `Sublocale.mem_iSup_iff`, `Sublocale.IsClosedJoin`,
  `Sublocale.ClosedJoin`, `Sublocale.ClosedJoin.closed`, `Sublocale.ClosedJoin.instCompleteLattice`,
  `Sublocale.ClosedJoin.instFrame`: arbitrary sublocale joins, joins of closed sublocales, and the
  Picado–Pultr–Tozzi theorem proving `Sublocale.ClosedJoin L` is always a frame.
- `Order.isSubfitFrame_iff_closedJoin_boolean`,
  `Order.isSubfitFrame_iff_forall_isClosedJoin_iff_isRegular`,
  `Sublocale.ClosedJoin.orderDualOrderIsoRegular`,
  `Sublocale.ClosedJoin.toCompleteBooleanAlgebra`: equivalence between subfitness of `L`,
  Booleanness of `ClosedJoin L`, and coincidence of `(ClosedJoin L)ᵒᵈ` with the Booleanization
  `Heyting.Regular (Sublocale L)ᵒᵈ`.
- `Order.isWeaklySubfitFrame_bool`, `Order.not_isWeaklySubfitFrame_fin_three`,
  `Sublocale.ClosedJoin.sup_compl_eq_top_bool`,
  `Sublocale.ClosedJoin.exists_sup_compl_ne_top_fin_three`: concrete `[Nontrivial]` positive and
  negative witnesses on `Bool` and `Fin 3`.

## References

* Igor Arrieta, *Joins of closed sublocales are not always a coframe*, arXiv:2510.00987 (2025)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Order

section WeaklySubfit

/-- A frame `L` is *weakly subfit* if for every nonzero `a ≠ ⊥`, there exists `c ≠ ⊤` such that
`a ⊔ c = ⊤`. -/
class IsWeaklySubfitFrame (L : Type*) [Order.Frame L] : Prop where
  /-- Every nonzero element has a non-top element joining with it to `⊤`. -/
  exists_ne_top_sup_eq_top : ∀ ⦃a : L⦄, a ≠ ⊥ → ∃ c : L, c ≠ ⊤ ∧ a ⊔ c = ⊤

variable {L : Type*} [Order.Frame L]

/-- Unfolding characterization of `Order.IsWeaklySubfitFrame`. -/
@[grind =]
theorem isWeaklySubfitFrame_iff :
    IsWeaklySubfitFrame L ↔ ∀ ⦃a : L⦄, a ≠ ⊥ → ∃ c : L, c ≠ ⊤ ∧ a ⊔ c = ⊤ :=
  ⟨fun h ↦ h.exists_ne_top_sup_eq_top, fun h ↦ ⟨h⟩⟩

/-- Witness form of `Order.IsWeaklySubfitFrame` for `a ≠ ⊥`. -/
theorem IsWeaklySubfitFrame.exists_ne_top_sup_eq_top_of_ne_bot [IsWeaklySubfitFrame L]
    {a : L} (ha : a ≠ ⊥) : ∃ c : L, c ≠ ⊤ ∧ a ⊔ c = ⊤ :=
  IsWeaklySubfitFrame.exists_ne_top_sup_eq_top ha

/-- Every subfit frame is weakly subfit. -/
instance IsSubfitFrame.toIsWeaklySubfitFrame [IsSubfitFrame L] : IsWeaklySubfitFrame L where
  exists_ne_top_sup_eq_top a ha := by
    obtain ⟨c, hac, hbc⟩ :=
      IsSubfitFrame.exists_sup_eq_top_and_ne_top_of_not_le (mt le_bot_iff.mp ha)
    exact ⟨c, fun hc ↦ hbc (by rw [bot_sup_eq, hc]), hac⟩

/-- Any frame in which every element satisfies `a ⊔ aᶜ = ⊤` is weakly subfit. -/
theorem IsWeaklySubfitFrame.of_forall_sup_compl_eq_top (h : ∀ a : L, a ⊔ aᶜ = ⊤) :
    IsWeaklySubfitFrame L where
  exists_ne_top_sup_eq_top a ha :=
    ⟨aᶜ, fun hc ↦ ha (le_bot_iff.mp (by rw [← inf_compl_eq_bot (a := a), hc, inf_top_eq])), h a⟩

/-- In a weakly subfit frame, `aᶜ` equals `sInf {x | x ⊔ a = ⊤}`. -/
theorem IsWeaklySubfitFrame.compl_eq_sInf [IsWeaklySubfitFrame L] (a : L) :
    aᶜ = sInf {x : L | x ⊔ a = ⊤} := by
  refine le_antisymm (le_sInf fun x hx ↦ ?_) ?_
  · calc aᶜ = aᶜ ⊓ ⊤ := (inf_top_eq _).symm
      _ = aᶜ ⊓ (x ⊔ a) := by rw [hx]
      _ = (aᶜ ⊓ x) ⊔ (aᶜ ⊓ a) := inf_sup_left _ _ _
      _ = aᶜ ⊓ x := by rw [compl_inf_eq_bot, sup_bot_eq]
      _ ≤ x := inf_le_right
  · rw [← himp_bot, le_himp_iff]
    by_contra hne
    obtain ⟨c, hc_ne, hc_top⟩ :=
      IsWeaklySubfitFrame.exists_ne_top_sup_eq_top_of_ne_bot (mt le_bot_iff.mpr hne)
    have ha_top : a ⊔ c = ⊤ := eq_top_iff.mpr (hc_top ▸ sup_le_sup_right inf_le_right c)
    have hdc : sInf {x : L | x ⊔ a = ⊤} ≤ c :=
      sInf_le (Set.mem_ofPred_eq.mpr (sup_comm a c ▸ ha_top))
    exact hc_ne (eq_top_iff.mpr (hc_top ▸ sup_le (inf_le_left.trans hdc) le_rfl))

/-- If a weakly subfit frame additionally satisfies coframe distributivity, every element is
complemented (`a ⊔ aᶜ = ⊤`). -/
theorem IsWeaklySubfitFrame.sup_compl_eq_top_of_forall_iInf_sup_le [IsWeaklySubfitFrame L]
    (hco : ∀ (a : L) (s : Set L), ⨅ b ∈ s, a ⊔ b ≤ a ⊔ sInf s) (a : L) :
    a ⊔ aᶜ = ⊤ := by
  rw [compl_eq_sInf]
  have hiInf : (⨅ x ∈ {x : L | x ⊔ a = ⊤}, a ⊔ x) = ⊤ := by
    simp only [iInf_eq_top, Set.mem_ofPred_eq]
    intro x hx
    rwa [sup_comm]
  exact eq_top_iff.mpr (hiInf.ge.trans (hco a {x : L | x ⊔ a = ⊤}))

/-- If a weakly subfit frame satisfies `Order.Coframe.MinimalAxioms`, every element satisfies
`a ⊔ aᶜ = ⊤`. -/
theorem IsWeaklySubfitFrame.sup_compl_eq_top_of_coframeMinimalAxioms [IsWeaklySubfitFrame L]
    (hco : Order.Coframe.MinimalAxioms L) (a : L) : a ⊔ aᶜ = ⊤ :=
  sup_compl_eq_top_of_forall_iInf_sup_le hco.iInf_sup_le_sup_sInf a

/-- A weakly subfit frame equipped with `Order.Coframe.MinimalAxioms` is a complete Boolean
algebra. -/
@[instance_reducible]
def IsWeaklySubfitFrame.toCompleteBooleanAlgebraOfCoframeMinimalAxioms [IsWeaklySubfitFrame L]
    (hco : Order.Coframe.MinimalAxioms L) : CompleteBooleanAlgebra L where
  __ := (inferInstance : CompleteLattice L)
  __ := BooleanAlgebra.ofRegular fun a ↦ by
    rw [sup_compl_eq_top_of_coframeMinimalAxioms hco a]
    exact Heyting.isRegular_top

/-- Every weakly subfit complete distributive lattice is a complete Boolean algebra. -/
@[instance_reducible]
def IsWeaklySubfitFrame.toCompleteBooleanAlgebra
    (L : Type*) [CompleteDistribLattice L] [IsWeaklySubfitFrame L] :
    CompleteBooleanAlgebra L :=
  toCompleteBooleanAlgebraOfCoframeMinimalAxioms Order.Coframe.MinimalAxioms.of

/-- In any weakly subfit complete distributive lattice, `a ⊔ aᶜ = ⊤`. -/
theorem IsWeaklySubfitFrame.sup_compl_eq_top
    {L : Type*} [CompleteDistribLattice L] [IsWeaklySubfitFrame L] (a : L) : a ⊔ aᶜ = ⊤ :=
  sup_compl_eq_top_of_coframeMinimalAxioms Order.Coframe.MinimalAxioms.of a

end WeaklySubfit

end Order

section OrderIsoTransfer

variable {L M : Type*} [Order.Frame L] [Order.Frame M]

/-- An order isomorphism between frames preserves Heyting implication. -/
theorem OrderIso.map_himp (e : L ≃o M) (a b : L) : e (a ⇨ b) = e a ⇨ e b :=
  eq_of_forall_le_iff fun z ↦ by
    rw [← e.symm_apply_le, le_himp_iff, ← e.map_rel_iff, e.map_inf, e.apply_symm_apply,
      le_himp_iff]

private lemma isSubfitFrame_of_orderIso {A B : Type*} [Order.Frame A] [Order.Frame B]
    (f : A ≃o B) (hA : Order.IsSubfitFrame A) : Order.IsSubfitFrame B where
  le_of_forall_sup_eq_top a b hab := by
    rw [← f.symm.map_rel_iff]
    refine hA.le_of_forall_sup_eq_top fun c hc ↦ ?_
    have htop : a ⊔ f c = ⊤ := by
      rw [← f.symm.injective.eq_iff, f.symm.map_sup, f.symm.map_top, f.symm_apply_apply, hc]
    have hbc : b ⊔ f c = ⊤ := hab (f c) htop
    rw [← f.injective.eq_iff, f.map_sup, f.map_top, f.apply_symm_apply, hbc]

/-- An order isomorphism between frames preserves `Order.IsSubfitFrame`. -/
theorem OrderIso.isSubfitFrame_iff (e : L ≃o M) :
    Order.IsSubfitFrame L ↔ Order.IsSubfitFrame M :=
  ⟨isSubfitFrame_of_orderIso e, isSubfitFrame_of_orderIso e.symm⟩

private lemma isWeaklySubfitFrame_of_orderIso {A B : Type*} [Order.Frame A] [Order.Frame B]
    (f : A ≃o B) (hA : Order.IsWeaklySubfitFrame A) : Order.IsWeaklySubfitFrame B where
  exists_ne_top_sup_eq_top a ha := by
    have ha' : f.symm a ≠ ⊥ := fun hb ↦ ha (by rw [← f.apply_symm_apply a, hb, f.map_bot])
    obtain ⟨c, hne, htop⟩ := hA.exists_ne_top_sup_eq_top ha'
    refine ⟨f c, fun ht ↦ hne (by rw [← f.symm_apply_apply c, ht, f.symm.map_top]), ?_⟩
    rw [← f.symm.injective.eq_iff, f.symm.map_sup, f.symm.map_top, f.symm_apply_apply]
    exact htop

/-- An order isomorphism between frames preserves `Order.IsWeaklySubfitFrame`. -/
theorem OrderIso.isWeaklySubfitFrame_iff (e : L ≃o M) :
    Order.IsWeaklySubfitFrame L ↔ Order.IsWeaklySubfitFrame M :=
  ⟨isWeaklySubfitFrame_of_orderIso e, isWeaklySubfitFrame_of_orderIso e.symm⟩

/-- An order isomorphism `e : L ≃o M` induces an order isomorphism `Sublocale L ≃o Sublocale M`. -/
def OrderIso.sublocaleCongr (e : L ≃o M) : Sublocale L ≃o Sublocale M where
  toFun S :=
    { carrier := e '' (S : Set L)
      sInf_mem' := fun t ht ↦ by
        refine ⟨sInf (e.symm '' t), S.sInf_mem fun x ⟨y, hy, hyx⟩ ↦ ?_, ?_⟩
        · obtain ⟨z, hz, rfl⟩ := ht hy
          simpa [← hyx] using hz
        · rw [e.map_sInf, ← sInf_image, ← Set.image_comp]; simp
      himp_mem' := fun a _ hb ↦ by
        rcases hb with ⟨x, hx, rfl⟩
        exact ⟨e.symm a ⇨ x, S.himp_mem hx, by rw [e.map_himp, e.apply_symm_apply]⟩ }
  invFun T :=
    { carrier := e.symm '' (T : Set M)
      sInf_mem' := fun t ht ↦ by
        refine ⟨sInf (e '' t), T.sInf_mem fun x ⟨y, hy, hyx⟩ ↦ ?_, ?_⟩
        · obtain ⟨z, hz, rfl⟩ := ht hy
          simpa [← hyx] using hz
        · rw [e.symm.map_sInf, ← sInf_image, ← Set.image_comp]; simp
      himp_mem' := fun a _ hb ↦ by
        rcases hb with ⟨x, hx, rfl⟩
        exact ⟨e a ⇨ x, T.himp_mem hx, by rw [e.symm.map_himp, e.symm_apply_apply]⟩ }
  left_inv S := Sublocale.ext fun x ↦ by
    change x ∈ e.symm '' (e '' (S : Set L)) ↔ x ∈ S
    rw [← Set.image_comp]; simp
  right_inv T := Sublocale.ext fun y ↦ by
    change y ∈ e '' (e.symm '' (T : Set M)) ↔ y ∈ T
    rw [← Set.image_comp]; simp
  map_rel_iff' {S T} := by
    change e '' (S : Set L) ⊆ e '' (T : Set L) ↔ (S : Set L) ⊆ (T : Set L)
    exact Set.image_subset_image_iff e.injective

/-- Membership characterization in `OrderIso.sublocaleCongr`. -/
@[simp, grind =]
theorem OrderIso.mem_sublocaleCongr_iff (e : L ≃o M) {S : Sublocale L} {y : M} :
    y ∈ e.sublocaleCongr S ↔ e.symm y ∈ S :=
  ⟨by rintro ⟨x, hx, rfl⟩; simpa using hx, fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩⟩

@[simp, grind =]
theorem OrderIso.sublocaleCongr_closedSublocale (e : L ≃o M) (a : L) :
    e.sublocaleCongr (Sublocale.closedSublocale a) = Sublocale.closedSublocale (e a) := by
  ext y
  simp [Sublocale.mem_closedSublocale_iff, e.le_symm_apply]

@[simp, grind =]
theorem OrderIso.sublocaleCongr_openSublocale (e : L ≃o M) (a : L) :
    e.sublocaleCongr (Sublocale.openSublocale a) = Sublocale.openSublocale (e a) := by
  ext y
  simp only [OrderIso.mem_sublocaleCongr_iff, Sublocale.mem_openSublocale_iff]
  rw [← e.injective.eq_iff, e.map_himp, e.apply_symm_apply]

@[grind =]
theorem OrderIso.isDense_sublocaleCongr_iff (e : L ≃o M) {S : Sublocale L} :
    (e.sublocaleCongr S).IsDense ↔ S.IsDense := by
  rw [Sublocale.isDense_iff, Sublocale.isDense_iff, OrderIso.mem_sublocaleCongr_iff, e.symm.map_bot]

end OrderIsoTransfer

namespace Sublocale

section SublocaleAlgebra

variable {L : Type*} [Order.Frame L]

@[simp, grind =] theorem closedSublocale_bot : closedSublocale (⊥ : L) = ⊤ := by ext x; simp

@[simp, grind =] theorem closedSublocale_top : closedSublocale (⊤ : L) = ⊥ := by ext x; simp

@[simp, grind =] theorem closedSublocale_eq_bot_iff {a : L} : closedSublocale a = ⊥ ↔ a = ⊤ := by
  rw [← le_bot_iff, ← closedSublocale_top, closedSublocale_le_closedSublocale_iff, top_le_iff]

@[simp, grind =] theorem closedSublocale_eq_top_iff {a : L} : closedSublocale a = ⊤ ↔ a = ⊥ := by
  rw [← top_le_iff, ← closedSublocale_bot, closedSublocale_le_closedSublocale_iff, le_bot_iff]

/-- Binary meet of closed sublocales corresponds to binary join of elements:
`closedSublocale a ⊓ closedSublocale b = closedSublocale (a ⊔ b)`. -/
@[simp, grind =]
theorem closedSublocale_inf_closedSublocale (a b : L) :
    closedSublocale a ⊓ closedSublocale b = closedSublocale (a ⊔ b) := by
  ext x; simp [sup_le_iff]

private lemma toNucleus_sup (S T : Sublocale L) :
    (S ⊔ T).toNucleus = S.toNucleus ⊓ T.toNucleus :=
  OrderDual.toDual.injective (nucleusIsoSublocale.symm.map_sup S T)

/-- Binary join of closed sublocales corresponds to binary meet of elements:
`closedSublocale a ⊔ closedSublocale b = closedSublocale (a ⊓ b)`. -/
@[simp, grind =]
theorem closedSublocale_sup_closedSublocale (a b : L) :
    closedSublocale a ⊔ closedSublocale b = closedSublocale (a ⊓ b) := by
  rw [le_antisymm_iff, ← toNucleus_le_toNucleus, ← toNucleus_le_toNucleus, toNucleus_sup,
    toNucleus_closedSublocale, toNucleus_closedSublocale, toNucleus_closedSublocale,
    ← Nucleus.closedNucleus_inf]
  exact ⟨le_rfl, le_rfl⟩

/-- Arbitrary infimum of closed sublocales corresponds to supremum of elements:
`sInf (closedSublocale '' s) = closedSublocale (sSup s)`. -/
@[simp]
theorem closedSublocale_sInf_image (s : Set L) :
    sInf (closedSublocale '' s) = closedSublocale (sSup s) := by
  ext x
  simp only [mem_sInf, Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    mem_closedSublocale_iff, sSup_le_iff]

@[simp, grind =] theorem openSublocale_top : openSublocale (⊤ : L) = ⊤ := by ext x; simp

@[simp, grind =] theorem openSublocale_bot : openSublocale (⊥ : L) = ⊥ := by ext x; simp [eq_comm]

@[simp, grind =] theorem openSublocale_eq_top_iff {a : L} : openSublocale a = ⊤ ↔ a = ⊤ := by
  rw [← top_le_iff, ← openSublocale_top, openSublocale_le_openSublocale_iff, top_le_iff]

@[simp, grind =] theorem openSublocale_eq_bot_iff {a : L} : openSublocale a = ⊥ ↔ a = ⊥ := by
  rw [← le_bot_iff, ← openSublocale_bot, openSublocale_le_openSublocale_iff, le_bot_iff]

/-- Every open sublocale `openSublocale a` is contained in its closure `closedSublocale aᶜ`. -/
theorem openSublocale_le_closedSublocale_compl (a : L) :
    openSublocale a ≤ closedSublocale aᶜ := by
  intro x hx
  rw [mem_closedSublocale_iff, ← himp_bot, ← mem_openSublocale_iff.mp hx]
  exact himp_le_himp_left bot_le

/-- `openSublocale a ≤ closedSublocale c` holds if and only if
`closedSublocale aᶜ ≤ closedSublocale c`. -/
theorem openSublocale_le_closedSublocale_iff {a c : L} :
    openSublocale a ≤ closedSublocale c ↔ c ≤ aᶜ := by
  refine ⟨fun h ↦ ?_, fun h ↦
    (openSublocale_le_closedSublocale_compl a).trans (closedSublocale_le_closedSublocale_iff.mpr h)⟩
  have ha : aᶜ ∈ openSublocale a := by
    rw [mem_openSublocale_iff, ← himp_bot, himp_himp, inf_idem]
  exact mem_closedSublocale_iff.mp (h ha)

/-- For `S : Sublocale L` and `x : L`,
`S ≤ openSublocale x ⊔ closedSublocale (S.toNucleus x)`. -/
theorem le_openSublocale_sup_closedSublocale (S : Sublocale L) (x : L) :
    S ≤ openSublocale x ⊔ closedSublocale (S.toNucleus x) := by
  rw [← toNucleus_le_toNucleus, toNucleus_sup, toNucleus_openSublocale, toNucleus_closedSublocale]
  intro y
  have hy_mem : S.toNucleus y ∈ S := by
    have : S.toNucleus y ∈ Set.range S.toNucleus := ⟨y, rfl⟩
    rwa [range_toNucleus] at this
  let w : S := ⟨(x ⇨ S.toNucleus y) ⇨ S.toNucleus y, S.himp_mem hy_mem⟩
  have hnucl : S.toNucleus x ≤ (w : L) :=
    Subtype.coe_le_coe.mpr (S.giRestrict.gc.le_iff_le.mpr (le_himp_iff.mpr inf_himp_le))
  have hinf : S.toNucleus x ⊓ (x ⇨ S.toNucleus y) ≤ S.toNucleus y := le_himp_iff.mp hnucl
  calc (x ⇨ y) ⊓ (S.toNucleus x ⊔ y)
    _ ≤ (x ⇨ S.toNucleus y) ⊓ (S.toNucleus x ⊔ S.toNucleus y) :=
      inf_le_inf (himp_le_himp_left S.toNucleus.le_apply) (sup_le_sup_left S.toNucleus.le_apply _)
    _ = ((x ⇨ S.toNucleus y) ⊓ S.toNucleus x) ⊔ ((x ⇨ S.toNucleus y) ⊓ S.toNucleus y) :=
      inf_sup_left _ _ _
    _ ≤ S.toNucleus y ⊔ S.toNucleus y :=
      sup_le_sup (inf_comm (S.toNucleus x) _ ▸ hinf) inf_le_right
    _ = S.toNucleus y := sup_idem _

/-- Every sublocale `S : Sublocale L` equals the meet over `x : L` of
`openSublocale x ⊔ closedSublocale (S.toNucleus x)`. -/
theorem eq_iInf_openSublocale_sup_closedSublocale (S : Sublocale L) :
    S = ⨅ x : L, (openSublocale x ⊔ closedSublocale (S.toNucleus x)) := by
  refine le_antisymm (le_iInf fun x ↦ S.le_openSublocale_sup_closedSublocale x) fun y hy ↦ ?_
  rw [mem_iInf] at hy
  have hj : (openSublocale y ⊔ closedSublocale (S.toNucleus y)).toNucleus y ≤ y := by
    have hr : y ∈ Set.range (openSublocale y ⊔ closedSublocale (S.toNucleus y)).toNucleus := by
      rw [range_toNucleus]; exact hy y
    exact (Nucleus.mem_range.mp hr).le
  rw [toNucleus_sup, toNucleus_openSublocale, toNucleus_closedSublocale, Nucleus.inf_apply,
    Nucleus.openNucleus_apply, Nucleus.closedNucleus_apply, himp_self, top_inf_eq,
    sup_eq_left.mpr S.toNucleus.le_apply] at hj
  have hmem : y ∈ Set.range S.toNucleus := Nucleus.mem_range.mpr (hj.antisymm S.toNucleus.le_apply)
  rwa [range_toNucleus] at hmem

private lemma isCompl_inf_sSup_eq {D : Type*} [Order.Coframe D]
    {c o : D} (hco : IsCompl c o) (𝒯 : Set D) :
    c ⊓ sSup 𝒯 = ⨆ T ∈ 𝒯, c ⊓ T := by
  refine le_antisymm ?_ (iSup₂_le fun T hT ↦ inf_le_inf_left c (le_sSup hT))
  set X : D := ⨆ T ∈ 𝒯, c ⊓ T
  have hsSup : sSup 𝒯 ≤ X ⊔ o := sSup_le fun T hT ↦ by
    calc T = T ⊓ ⊤ := (inf_top_eq T).symm
      _ = T ⊓ (c ⊔ o) := by rw [hco.codisjoint.eq_top]
      _ = (T ⊓ c) ⊔ (T ⊓ o) := inf_sup_left T c o
      _ ≤ (c ⊓ T) ⊔ o := sup_le_sup (inf_comm T c).le inf_le_right
      _ ≤ X ⊔ o := sup_le_sup_right (le_biSup (fun U ↦ c ⊓ U) hT) o
  calc c ⊓ sSup 𝒯
    _ ≤ c ⊓ (X ⊔ o) := inf_le_inf_left c hsSup
    _ = (c ⊓ X) ⊔ (c ⊓ o) := inf_sup_left c X o
    _ = c ⊓ X := by rw [hco.disjoint.eq_bot, sup_bot_eq]
    _ ≤ X := inf_le_right

/-- `closedSublocale a ⊓ openSublocale b` and `openSublocale a ⊔ closedSublocale b` are Boolean
complements in `Sublocale L`. -/
theorem isCompl_closedSublocale_inf_openSublocale (a b : L) :
    IsCompl (closedSublocale a ⊓ openSublocale b) (openSublocale a ⊔ closedSublocale b) := by
  refine IsCompl.of_eq ?_ ?_
  · rw [inf_sup_left]
    have h1 : (closedSublocale a ⊓ openSublocale b) ⊓ openSublocale a = ⊥ := by
      rw [inf_right_comm, closedSublocale_inf_openSublocale, bot_inf_eq]
    have h2 : (closedSublocale a ⊓ openSublocale b) ⊓ closedSublocale b = ⊥ := by
      rw [inf_assoc, inf_comm (openSublocale b), closedSublocale_inf_openSublocale, inf_bot_eq]
    rw [h1, h2, bot_sup_eq]
  · rw [sup_inf_right]
    have h1 : closedSublocale a ⊔ (openSublocale a ⊔ closedSublocale b) = ⊤ := by
      rw [← sup_assoc, closedSublocale_sup_openSublocale, top_sup_eq]
    have h2 : openSublocale b ⊔ (openSublocale a ⊔ closedSublocale b) = ⊤ := by
      rw [sup_left_comm, sup_comm (openSublocale b), closedSublocale_sup_openSublocale, sup_top_eq]
    rw [h1, h2, top_inf_eq]

/-- Membership characterization for arbitrary joins of sublocales: `x ∈ sSup 𝒜` holds if and
only if `x` is the infimum in `L` of some subset of `⋃ S ∈ 𝒜, (S : Set L)`. -/
theorem mem_sSup_iff {𝒜 : Set (Sublocale L)} {x : L} :
    x ∈ sSup 𝒜 ↔ ∃ M : Set L, (∀ m ∈ M, ∃ S ∈ 𝒜, m ∈ S) ∧ x = sInf M := by
  let T : Sublocale L :=
    { carrier := {y : L | ∃ M : Set L, (∀ m ∈ M, ∃ S ∈ 𝒜, m ∈ S) ∧ y = sInf M}
      sInf_mem' := fun s hs ↦ by
        let M₀ : Set L :=
          {m : L | ∃ y ∈ s, ∃ M : Set L, (∀ u ∈ M, ∃ S ∈ 𝒜, u ∈ S) ∧ y = sInf M ∧ m ∈ M}
        refine ⟨M₀, fun m ⟨_, _, M, hM, _, hm⟩ ↦ hM m hm, le_antisymm ?_ ?_⟩
        · exact le_sInf fun m ⟨y, hy, M, _, hyM, hm⟩ ↦ (sInf_le hy).trans (hyM ▸ sInf_le hm)
        · refine le_sInf fun y hy ↦ ?_
          obtain ⟨M, hM, hyM⟩ := hs hy
          rw [hyM]
          exact sInf_le_sInf fun m hm ↦ ⟨y, hy, M, hM, hyM, hm⟩
      himp_mem' := fun a b ⟨M, hM, hb⟩ ↦ by
        refine ⟨(fun m ↦ a ⇨ m) '' M, ?_, ?_⟩
        · rintro _ ⟨m, hm, rfl⟩
          obtain ⟨S, hS, hmS⟩ := hM m hm
          exact ⟨S, hS, S.himp_mem hmS⟩
        · rw [hb, sInf_eq_iInf', himp_iInf_eq, sInf_image, iInf_subtype'] }
  refine ⟨fun hx ↦ ?_, fun ⟨M, hM, hx⟩ ↦ ?_⟩
  · have hle : sSup 𝒜 ≤ T := sSup_le fun S hS y hy ↦ ⟨{y}, fun _ hz ↦ by
      rw [Set.mem_singleton_iff.mp hz]; exact ⟨S, hS, hy⟩, sInf_singleton.symm⟩
    exact hle hx
  · rw [hx]
    refine (sSup 𝒜).sInf_mem fun m hm ↦ ?_
    obtain ⟨S, hS, hmS⟩ := hM m hm
    exact (le_sSup hS) hmS

/-- Membership characterization for indexed joins of sublocales: `x ∈ ⨆ i, f i` holds if and
only if `x` is the infimum in `L` of some subset of `⋃ i, (f i : Set L)`. -/
theorem mem_iSup_iff {ι : Sort*} {f : ι → Sublocale L} {x : L} :
    x ∈ ⨆ i, f i ↔ ∃ M : Set L, (∀ m ∈ M, ∃ i, m ∈ f i) ∧ x = sInf M := by
  rw [iSup, mem_sSup_iff]
  simp only [Set.mem_range, exists_exists_eq_and]

end SublocaleAlgebra

section ClosedJoinProp

variable {L : Type*} [Order.Frame L]

/-- A sublocale `S : Sublocale L` is a *join of closed sublocales* if
`S = sSup (closedSublocale '' A)` for some `A : Set L`. -/
def IsClosedJoin (S : Sublocale L) : Prop :=
  ∃ A : Set L, S = sSup (closedSublocale '' A)

/-- Definitional formula for `Sublocale.IsClosedJoin`. -/
theorem isClosedJoin_def (S : Sublocale L) :
    S.IsClosedJoin = ∃ A : Set L, S = sSup (closedSublocale '' A) := rfl

@[grind =]
theorem isClosedJoin_iff {S : Sublocale L} :
    S.IsClosedJoin ↔ ∃ A : Set L, S = sSup (closedSublocale '' A) := Iff.rfl

/-- `S.IsClosedJoin` holds if and only if `S` is the join of all closed sublocales below it. -/
theorem isClosedJoin_iff_eq_sSup_closedSublocale_le {S : Sublocale L} :
    S.IsClosedJoin ↔
      S = sSup {T : Sublocale L | (∃ a : L, T = closedSublocale a) ∧ T ≤ S} := by
  refine ⟨fun ⟨A, hA⟩ ↦ le_antisymm ?_ (sSup_le fun _ hT ↦ hT.2), fun h ↦ ?_⟩
  · rw [hA]
    refine sSup_le_sSup fun T hT ↦ ?_
    simp only [Set.mem_ofPred_eq]
    rcases hT with ⟨a, ha, rfl⟩
    exact ⟨⟨a, rfl⟩, le_sSup (Set.mem_image_of_mem closedSublocale ha)⟩
  · have hset : {T : Sublocale L | (∃ a : L, T = closedSublocale a) ∧ T ≤ S} =
        closedSublocale '' {a : L | closedSublocale a ≤ S} := by
      ext T
      simp only [Set.mem_ofPred_eq, Set.mem_image]
      exact ⟨fun ⟨⟨a, ha⟩, hTS⟩ ↦ ⟨a, ha ▸ hTS, ha.symm⟩,
        fun ⟨a, haS, haT⟩ ↦ ⟨⟨a, haT.symm⟩, haT ▸ haS⟩⟩
    exact ⟨{a : L | closedSublocale a ≤ S}, h.trans (congrArg sSup hset)⟩

/-- The least sublocale `⊥` is a join of closed sublocales (`sSup ∅`). -/
@[simp] theorem isClosedJoin_bot : (⊥ : Sublocale L).IsClosedJoin := ⟨∅, by simp⟩

/-- The greatest sublocale `⊤` is a join of closed sublocales (`closedSublocale ⊥`). -/
@[simp] theorem isClosedJoin_top : (⊤ : Sublocale L).IsClosedJoin := ⟨{⊥}, by simp⟩

/-- Every closed sublocale is a join of closed sublocales. -/
@[simp] theorem isClosedJoin_closedSublocale (a : L) : (closedSublocale a).IsClosedJoin :=
  ⟨{a}, by simp⟩

/-- An arbitrary join of joins of closed sublocales is a join of closed sublocales. -/
theorem isClosedJoin_sSup {𝒜 : Set (Sublocale L)} (h𝒜 : ∀ S ∈ 𝒜, S.IsClosedJoin) :
    (sSup 𝒜).IsClosedJoin := by
  refine isClosedJoin_iff_eq_sSup_closedSublocale_le.mpr
    (le_antisymm ?_ (sSup_le fun _ hT ↦ hT.2))
  refine sSup_le fun S hS ↦ ?_
  rw [isClosedJoin_iff_eq_sSup_closedSublocale_le.mp (h𝒜 S hS)]
  exact sSup_le_sSup fun T ⟨hT1, hTS⟩ ↦ ⟨hT1, hTS.trans (le_sSup hS)⟩

/-- An indexed join of joins of closed sublocales is a join of closed sublocales. -/
theorem isClosedJoin_iSup {ι : Sort*} {f : ι → Sublocale L} (hf : ∀ i, (f i).IsClosedJoin) :
    (⨆ i, f i).IsClosedJoin :=
  isClosedJoin_sSup (by rintro _ ⟨i, rfl⟩; exact hf i)

/-- A binary join of joins of closed sublocales is a join of closed sublocales. -/
theorem IsClosedJoin.sup {S T : Sublocale L} (hS : S.IsClosedJoin) (hT : T.IsClosedJoin) :
    (S ⊔ T).IsClosedJoin := by
  rw [← sSup_pair]; exact isClosedJoin_sSup (by rintro U (rfl | rfl) <;> assumption)

/-- Meeting a join of closed sublocales with any closed sublocale yields a join of closed
sublocales. -/
theorem isClosedJoin_closedSublocale_inf {S : Sublocale L} (a : L) (hS : S.IsClosedJoin) :
    (closedSublocale a ⊓ S).IsClosedJoin := by
  rcases hS with ⟨A, rfl⟩
  rw [isCompl_inf_sSup_eq (isCompl_closedSublocale_openSublocale a) (closedSublocale '' A)]
  refine isClosedJoin_iSup fun T ↦ ?_
  by_cases hT : T ∈ closedSublocale '' A
  · rw [iSup_pos hT]
    obtain ⟨b, hb, rfl⟩ := hT
    rw [closedSublocale_inf_closedSublocale]
    exact isClosedJoin_closedSublocale (a ⊔ b)
  · simp only [iSup_neg hT, isClosedJoin_bot]

private lemma isRegular_of_isCompl {α : Type*} [HeytingAlgebra α] {x y : α}
    (h : IsCompl x y) : Heyting.IsRegular x := by
  rw [Heyting.IsRegular, h.compl_eq, h.symm.compl_eq]

/-- Every join of closed sublocales `S` is regular in `(Sublocale L)ᵒᵈ`. -/
theorem IsClosedJoin.isRegular_toDual {S : Sublocale L} (hS : S.IsClosedJoin) :
    Heyting.IsRegular (OrderDual.toDual S) := by
  rcases hS with ⟨A, rfl⟩
  rw [_root_.toDual_sSup]
  refine Heyting.isRegular_sInf ?_
  rintro y ⟨a, _, ha⟩
  have hy : y = OrderDual.toDual (closedSublocale a) := OrderDual.ofDual.injective ha.symm
  rw [hy]
  exact isRegular_of_isCompl (isCompl_closedSublocale_openSublocale a).dual

/-- In a subfit frame, every Heyting-regular element of `(Sublocale L)ᵒᵈ` is a join of closed
sublocales. -/
theorem isClosedJoin_ofDual_of_isRegular [Order.IsSubfitFrame L]
    {r : (Sublocale L)ᵒᵈ} (hr : Heyting.IsRegular r) :
    (OrderDual.ofDual r).IsClosedJoin := by
  let T : Sublocale L := OrderDual.ofDual rᶜ
  have hT_dual : OrderDual.toDual T =
      ⨆ x : L, OrderDual.toDual (openSublocale x ⊔ closedSublocale (T.toNucleus x)) := by
    simpa only [_root_.toDual_iInf] using
      congrArg OrderDual.toDual T.eq_iInf_openSublocale_sup_closedSublocale
  have hcompl : r =
      ⨅ x : L, OrderDual.toDual (closedSublocale x ⊓ openSublocale (T.toNucleus x)) := by
    have hr' : r = (OrderDual.toDual T)ᶜ := hr.eq.symm
    rw [hr', hT_dual, ← himp_bot, iSup_himp_eq]
    refine iInf_congr fun x ↦ ?_
    rw [himp_bot]
    exact (isCompl_closedSublocale_inf_openSublocale x (T.toNucleus x)).dual.symm.compl_eq
  have hofDual : OrderDual.ofDual r =
      ⨆ x : L, (closedSublocale x ⊓ openSublocale (T.toNucleus x)) := by
    simpa only [_root_.ofDual_iInf, OrderDual.ofDual_toDual] using
      congrArg OrderDual.ofDual hcompl
  rw [hofDual]
  refine isClosedJoin_iSup fun x ↦ isClosedJoin_closedSublocale_inf x ?_
  rw [isClosedJoin_iff_eq_sSup_closedSublocale_le]
  exact Order.isSubfitFrame_iff_forall_open_eq_sSup_closed.mp inferInstance (T.toNucleus x)

private lemma isClosedJoin_sublocaleCongr_of {A B : Type*} [Order.Frame A] [Order.Frame B]
    (f : A ≃o B) {S : Sublocale A} (hS : S.IsClosedJoin) :
    (f.sublocaleCongr S).IsClosedJoin := by
  rcases hS with ⟨C, hC⟩
  refine ⟨f '' C, ?_⟩
  rw [hC, map_sSup]
  congr 1
  ext T
  simp only [Set.mem_image]
  exact ⟨fun ⟨U, ⟨a, ha, hUa⟩, hUT⟩ ↦
      ⟨f a, ⟨a, ha, rfl⟩, hUT ▸ hUa ▸ (f.sublocaleCongr_closedSublocale a).symm⟩,
    fun ⟨_, ⟨a, ha, hfa⟩, hfb⟩ ↦
      ⟨closedSublocale a, ⟨a, ha, rfl⟩, hfb ▸ hfa ▸ f.sublocaleCongr_closedSublocale a⟩⟩

/-- `OrderIso.sublocaleCongr` preserves `IsClosedJoin`. -/
@[simp, grind =]
theorem isClosedJoin_sublocaleCongr_iff {M : Type*} [Order.Frame M] (e : L ≃o M)
    {S : Sublocale L} : (e.sublocaleCongr S).IsClosedJoin ↔ S.IsClosedJoin := by
  have hinv : e.symm.sublocaleCongr (e.sublocaleCongr S) = S := by ext x; simp
  exact ⟨fun h ↦ hinv ▸ isClosedJoin_sublocaleCongr_of e.symm h,
    isClosedJoin_sublocaleCongr_of e⟩

end ClosedJoinProp

/-- The lattice `ClosedJoin L` ($\mathsf{S}_c(L)$) of joins of closed sublocales of a frame `L`,
ordered by inclusion inherited from `Sublocale L`. -/
@[ext]
structure ClosedJoin (L : Type*) [Order.Frame L] where
  /-- The underlying sublocale of `L`. -/
  toSublocale : Sublocale L
  /-- Witness that the underlying sublocale is a join of closed sublocales. -/
  isClosedJoin : toSublocale.IsClosedJoin

namespace ClosedJoin

section FrameStructure

variable {L : Type*} [Order.Frame L]

/-- Coercion from `ClosedJoin L` to `Sublocale L`. -/
@[coe] def val (S : ClosedJoin L) : Sublocale L := S.toSublocale

/-- Definitional formula for `ClosedJoin.val`. -/
lemma val_def (S : ClosedJoin L) : S.val = S.toSublocale := rfl

instance instCoeOut : CoeOut (ClosedJoin L) (Sublocale L) := ⟨val⟩

/-- Coercion `ClosedJoin L → Sublocale L` is injective. -/
lemma coe_injective : Function.Injective ((↑) : ClosedJoin L → Sublocale L) := by
  rintro ⟨_, _⟩ ⟨_, _⟩ (rfl : _ = _); rfl

@[simp, norm_cast] lemma coe_inj {S T : ClosedJoin L} : (S : Sublocale L) = T ↔ S = T :=
  coe_injective.eq_iff

instance instPartialOrder : PartialOrder (ClosedJoin L) :=
  PartialOrder.lift ((↑) : ClosedJoin L → Sublocale L) coe_injective

@[simp, norm_cast] lemma coe_le_coe {S T : ClosedJoin L} : (S : Sublocale L) ≤ T ↔ S ≤ T := Iff.rfl

@[simp, norm_cast] lemma coe_lt_coe {S T : ClosedJoin L} : (S : Sublocale L) < T ↔ S < T := Iff.rfl

instance instMax : Max (ClosedJoin L) where
  max S T := ⟨(S : Sublocale L) ⊔ T, S.isClosedJoin.sup T.isClosedJoin⟩

instance instBot : Bot (ClosedJoin L) where bot := ⟨⊥, isClosedJoin_bot⟩

instance instTop : Top (ClosedJoin L) where top := ⟨⊤, isClosedJoin_top⟩

instance instSupSet : SupSet (ClosedJoin L) where
  sSup 𝒮 := ⟨sSup ((↑) '' 𝒮), isClosedJoin_sSup (by rintro _ ⟨S, _, rfl⟩; exact S.isClosedJoin)⟩

@[simp, norm_cast, grind =] lemma coe_sSup (𝒮 : Set (ClosedJoin L)) :
    ((sSup 𝒮 : ClosedJoin L) : Sublocale L) = sSup ((↑) '' 𝒮) := rfl

@[simp, norm_cast, grind =] theorem coe_bot : ((⊥ : ClosedJoin L) : Sublocale L) = ⊥ := rfl

@[simp, norm_cast, grind =] theorem coe_top : ((⊤ : ClosedJoin L) : Sublocale L) = ⊤ := rfl

@[simp, norm_cast, grind =] theorem coe_sup (S T : ClosedJoin L) :
    ((S ⊔ T : ClosedJoin L) : Sublocale L) = (S : Sublocale L) ⊔ T := rfl

instance instCompleteLattice : CompleteLattice (ClosedJoin L) where
  sup := (· ⊔ ·)
  le_sup_left S T := coe_le_coe.mp (_root_.le_sup_left : (S : Sublocale L) ≤ (S : Sublocale L) ⊔ T)
  le_sup_right S T :=
    coe_le_coe.mp (_root_.le_sup_right : (T : Sublocale L) ≤ (S : Sublocale L) ⊔ T)
  sup_le S T U h1 h2 := coe_le_coe.mp (_root_.sup_le (coe_le_coe.mpr h1) (coe_le_coe.mpr h2))
  top := ⊤
  le_top _ := coe_le_coe.mp _root_.le_top
  bot := ⊥
  bot_le _ := coe_le_coe.mp _root_.bot_le
  __ := completeLatticeOfSup (ClosedJoin L) fun 𝒮 ↦
    ⟨fun S hS ↦ coe_le_coe.mp (_root_.le_sSup (Set.mem_image_of_mem val hS)),
     fun U hU ↦ coe_le_coe.mp (_root_.sSup_le (by
       rintro _ ⟨T, hT, rfl⟩; exact coe_le_coe.mpr (hU hT)))⟩

@[simp, norm_cast, grind =] theorem coe_iSup {ι : Sort*} (f : ι → ClosedJoin L) :
    ((⨆ i, f i : ClosedJoin L) : Sublocale L) = ⨆ i, (f i : Sublocale L) := by
  rw [iSup, coe_sSup, ← Set.range_comp, iSup]; rfl

instance instNontrivial [Nontrivial L] : Nontrivial (ClosedJoin L) :=
  ⟨⟨⊥, ⊤, fun h ↦ bot_ne_top (congrArg val h)⟩⟩

/-- Embed `a : L` as the closed sublocale `closedSublocale a` inside `ClosedJoin L`. -/
def closed (a : L) : ClosedJoin L := ⟨closedSublocale a, isClosedJoin_closedSublocale a⟩

/-- Definitional formula for `ClosedJoin.closed`. -/
lemma closed_def (a : L) : closed a = ⟨closedSublocale a, isClosedJoin_closedSublocale a⟩ := rfl

@[simp, norm_cast, grind =] lemma coe_closed (a : L) :
    (closed a : Sublocale L) = closedSublocale a := rfl

@[simp, grind =] theorem closed_le_closed_iff {a b : L} : closed a ≤ closed b ↔ b ≤ a :=
  closedSublocale_le_closedSublocale_iff

@[simp] theorem closed_top : closed (⊤ : L) = ⊥ := coe_injective (by simp)

@[simp] theorem closed_bot : closed (⊥ : L) = ⊤ := coe_injective (by simp)

@[simp] theorem closed_eq_bot_iff {a : L} : closed a = ⊥ ↔ a = ⊤ := by
  rw [← coe_inj, coe_closed, coe_bot, closedSublocale_eq_bot_iff]

@[simp] theorem closed_eq_top_iff {a : L} : closed a = ⊤ ↔ a = ⊥ := by
  rw [← coe_inj, coe_closed, coe_top, closedSublocale_eq_top_iff]

@[simp, grind =]
theorem closed_sup (a b : L) : closed (a ⊔ b) = closed a ⊓ closed b :=
  le_antisymm
    (le_inf (closed_le_closed_iff.mpr le_sup_left) (closed_le_closed_iff.mpr le_sup_right))
    (by
      rw [← coe_le_coe, coe_closed, ← closedSublocale_inf_closedSublocale]
      exact le_inf (coe_le_coe.mpr inf_le_left) (coe_le_coe.mpr inf_le_right))

@[simp, grind =]
theorem closed_inf (a b : L) : closed (a ⊓ b) = closed a ⊔ closed b :=
  coe_injective (by rw [coe_sup, coe_closed, coe_closed, coe_closed,
    closedSublocale_sup_closedSublocale])

/-- Every element `S : ClosedJoin L` is the join of the closed sublocales contained in it. -/
theorem eq_sSup_closed_le (S : ClosedJoin L) :
    S = sSup {W : ClosedJoin L | ∃ a : L, W = closed a ∧ W ≤ S} := by
  refine le_antisymm ?_ (sSup_le (by rintro _ ⟨a, rfl, hW⟩; exact hW))
  rw [← coe_le_coe, coe_sSup]
  rcases S.isClosedJoin with ⟨A, hA⟩
  change (S : Sublocale L) = sSup (closedSublocale '' A) at hA
  rw [hA]
  refine sSup_le ?_
  rintro _ ⟨a, ha, rfl⟩
  have hle : closed a ≤ S := by rw [← coe_le_coe, coe_closed, hA]; exact le_sSup ⟨a, ha, rfl⟩
  exact le_sSup ⟨closed a, ⟨a, rfl, hle⟩, rfl⟩

/-- Picado–Pultr–Tozzi theorem: for every frame `L`, `Sublocale.ClosedJoin L` is a frame. -/
instance instFrame : Order.Frame (ClosedJoin L) :=
  Order.Frame.ofMinimalAxioms
    { inf_sSup_le_iSup_inf := fun S 𝒯 ↦ by
        rw [eq_sSup_closed_le (S ⊓ sSup 𝒯)]
        refine sSup_le ?_
        rintro _ ⟨a, rfl, ha⟩
        have haS : closed a ≤ S := ha.trans inf_le_left
        have haT : (closedSublocale a : Sublocale L) ≤ sSup ((↑) '' 𝒯) := ha.trans inf_le_right
        rw [← coe_le_coe, coe_closed, ← inf_eq_left.mpr haT,
          isCompl_inf_sSup_eq (isCompl_closedSublocale_openSublocale a) ((↑) '' 𝒯)]
        refine iSup₂_le ?_
        rintro _ ⟨T, hT, rfl⟩
        let W : ClosedJoin L := ⟨closedSublocale a ⊓ (T : Sublocale L),
          isClosedJoin_closedSublocale_inf a T.isClosedJoin⟩
        have hWinf : W ≤ S ⊓ T :=
          le_inf ((coe_le_coe.mp inf_le_left).trans haS) (coe_le_coe.mp inf_le_right)
        exact coe_le_coe.mpr (hWinf.trans (le_biSup (fun U ↦ S ⊓ U) hT)) }

end FrameStructure

end ClosedJoin

end Sublocale

namespace OrderIso

/-- Transfer `Sublocale.ClosedJoin L ≃o Sublocale.ClosedJoin M` induced by an order isomorphism
`e : L ≃o M`. -/
def closedJoinCongr {L M : Type*} [Order.Frame L] [Order.Frame M] (e : L ≃o M) :
    Sublocale.ClosedJoin L ≃o Sublocale.ClosedJoin M where
  toFun S :=
    ⟨e.sublocaleCongr S.toSublocale,
      (Sublocale.isClosedJoin_sublocaleCongr_iff e).mpr S.isClosedJoin⟩
  invFun T :=
    ⟨e.symm.sublocaleCongr T.toSublocale,
      (Sublocale.isClosedJoin_sublocaleCongr_iff e.symm).mpr T.isClosedJoin⟩
  left_inv S := Sublocale.ClosedJoin.coe_injective <| by
    change e.symm.sublocaleCongr (e.sublocaleCongr (S : Sublocale L)) = (S : Sublocale L)
    ext x; simp
  right_inv T := Sublocale.ClosedJoin.coe_injective <| by
    change e.sublocaleCongr (e.symm.sublocaleCongr (T : Sublocale M)) = (T : Sublocale M)
    ext y; simp
  map_rel_iff' {S T} := by
    change e.sublocaleCongr (S : Sublocale L) ≤ e.sublocaleCongr (T : Sublocale L) ↔ _
    exact e.sublocaleCongr.map_rel_iff

end OrderIso

namespace Sublocale

namespace ClosedJoin

section FrameStructureCongr

variable {L : Type*} [Order.Frame L]

@[simp, norm_cast, grind =]
theorem coe_closedJoinCongr_apply {M : Type*} [Order.Frame M] (e : L ≃o M) (S : ClosedJoin L) :
    ((e.closedJoinCongr S : ClosedJoin M) : Sublocale M) = e.sublocaleCongr (S : Sublocale L) :=
  rfl

@[simp, norm_cast, grind =]
theorem coe_closedJoinCongr_symm_apply {M : Type*} [Order.Frame M] (e : L ≃o M)
    (T : ClosedJoin M) :
    ((e.closedJoinCongr.symm T : ClosedJoin L) : Sublocale L) =
      e.symm.sublocaleCongr (T : Sublocale M) := rfl

end FrameStructureCongr

section BooleanizationCoincidence

variable {L : Type*} [Order.Frame L]

/-- When `L` is subfit, `(ClosedJoin L)ᵒᵈ` is order-isomorphic to the Booleanization
`Heyting.Regular (Sublocale L)ᵒᵈ` of `(Sublocale L)ᵒᵈ`. -/
def orderDualOrderIsoRegular [Order.IsSubfitFrame L] :
    (ClosedJoin L)ᵒᵈ ≃o Heyting.Regular (Sublocale L)ᵒᵈ where
  toFun S := ⟨OrderDual.toDual ((OrderDual.ofDual S : ClosedJoin L) : Sublocale L),
    (OrderDual.ofDual S).isClosedJoin.isRegular_toDual⟩
  invFun r := OrderDual.toDual
    ⟨OrderDual.ofDual (r : (Sublocale L)ᵒᵈ), isClosedJoin_ofDual_of_isRegular r.property⟩
  left_inv _ := OrderDual.ofDual.injective (coe_injective rfl)
  right_inv _ := Heyting.Regular.coe_injective rfl
  map_rel_iff' := Iff.rfl

@[simp, grind =]
theorem orderDualOrderIsoRegular_apply [Order.IsSubfitFrame L] (S : (ClosedJoin L)ᵒᵈ) :
    ((orderDualOrderIsoRegular S : Heyting.Regular (Sublocale L)ᵒᵈ) : (Sublocale L)ᵒᵈ) =
      OrderDual.toDual ((OrderDual.ofDual S : ClosedJoin L) : Sublocale L) := rfl

@[simp, grind =]
theorem orderDualOrderIsoRegular_symm_apply [Order.IsSubfitFrame L]
    (r : Heyting.Regular (Sublocale L)ᵒᵈ) :
    ((OrderDual.ofDual (orderDualOrderIsoRegular.symm r) : ClosedJoin L) : Sublocale L) =
      OrderDual.ofDual (r : (Sublocale L)ᵒᵈ) := rfl

private lemma sup_compl_eq_top_of_isSubfit [Order.IsSubfitFrame L] (S : ClosedJoin L) :
    S ⊔ Sᶜ = ⊤ := by
  let e := (orderDualOrderIsoRegular (L := L)).dual
  have hcompS : IsCompl S (e.symm (e S)ᶜ) :=
    e.isCompl_iff.mpr (by simpa only [e.apply_symm_apply] using isCompl_compl (x := e S))
  have hle : e.symm (e S)ᶜ ≤ Sᶜ := le_compl_iff_disjoint_left.mpr hcompS.disjoint
  exact eq_top_iff.mpr (hcompS.codisjoint.top_le.trans (sup_le_sup_left hle S))

end BooleanizationCoincidence

/-- When `L` is subfit, `Sublocale.ClosedJoin L` carries a complete Boolean algebra structure. -/
@[instance_reducible]
def toCompleteBooleanAlgebra (L : Type*) [Order.Frame L] [Order.IsSubfitFrame L] :
    CompleteBooleanAlgebra (ClosedJoin L) where
  __ := (inferInstance : CompleteLattice (ClosedJoin L))
  __ := BooleanAlgebra.ofRegular fun S ↦ by
    rw [sup_compl_eq_top_of_isSubfit S]
    exact Heyting.isRegular_top

end ClosedJoin

end Sublocale

namespace Order

section PicadoPultrTozzi

variable {L : Type*} [Order.Frame L]

/-- Picado–Pultr–Tozzi theorem (Booleanness characterization): a frame `L` is subfit if and only
if `Sublocale.ClosedJoin L` is Boolean (`S ⊔ Sᶜ = ⊤` for all `S`). -/
theorem isSubfitFrame_iff_closedJoin_boolean :
    IsSubfitFrame L ↔ ∀ S : Sublocale.ClosedJoin L, S ⊔ Sᶜ = ⊤ := by
  refine ⟨fun _ S ↦ Sublocale.ClosedJoin.sup_compl_eq_top_of_isSubfit S, fun hbool ↦ ?_⟩
  rw [isSubfitFrame_iff_forall_open_eq_sSup_closed]
  intro a
  rw [← Sublocale.isClosedJoin_iff_eq_sSup_closedSublocale_le]
  let S : Sublocale.ClosedJoin L := Sublocale.ClosedJoin.closed a
  have hS_sup : (S : Sublocale L) ⊔ (Sᶜ : Sublocale.ClosedJoin L) = ⊤ := by
    rw [← Sublocale.ClosedJoin.coe_sup, hbool S, Sublocale.ClosedJoin.coe_top]
  have hSc_le : ((Sᶜ : Sublocale.ClosedJoin L) : Sublocale L) ≤ Sublocale.openSublocale a := by
    rcases (Sᶜ : Sublocale.ClosedJoin L).isClosedJoin with ⟨B, hB⟩
    change ((Sᶜ : Sublocale.ClosedJoin L) : Sublocale L) = sSup (Sublocale.closedSublocale '' B)
      at hB
    rw [hB]
    refine sSup_le ?_
    rintro _ ⟨b, hb, rfl⟩
    have hle : Sublocale.ClosedJoin.closed (a ⊔ b) ≤ S ⊓ Sᶜ := by
      refine le_inf (Sublocale.ClosedJoin.closed_le_closed_iff.mpr le_sup_left) ?_
      rw [← Sublocale.ClosedJoin.coe_le_coe, Sublocale.ClosedJoin.coe_closed, hB,
        ← Sublocale.closedSublocale_inf_closedSublocale]
      exact inf_le_right.trans (le_sSup ⟨b, hb, rfl⟩)
    rw [inf_compl_eq_bot, le_bot_iff, Sublocale.ClosedJoin.closed_eq_bot_iff] at hle
    exact Sublocale.closedSublocale_le_openSublocale_iff.mpr (sup_comm a b ▸ hle)
  have hopen_le : Sublocale.openSublocale a ≤ ((Sᶜ : Sublocale.ClosedJoin L) : Sublocale L) := by
    have h1 : Sublocale.openSublocale a =
        (Sublocale.openSublocale a ⊓ Sublocale.closedSublocale a) ⊔
          (Sublocale.openSublocale a ⊓ (Sᶜ : Sublocale.ClosedJoin L)) := by
      rw [← inf_sup_left, ← Sublocale.ClosedJoin.coe_closed, hS_sup, inf_top_eq]
    rw [h1, inf_comm (Sublocale.openSublocale a), Sublocale.closedSublocale_inf_openSublocale,
      bot_sup_eq]
    exact inf_le_right
  rw [le_antisymm hopen_le hSc_le]
  exact (Sᶜ : Sublocale.ClosedJoin L).isClosedJoin

/-- Picado–Pultr–Tozzi theorem (Booleanization coincidence): `L` is subfit if and only if
the joins of closed sublocales coincide precisely with the Booleanization of `(Sublocale L)ᵒᵈ`. -/
theorem isSubfitFrame_iff_forall_isClosedJoin_iff_isRegular :
    IsSubfitFrame L ↔
      ∀ S : Sublocale L, S.IsClosedJoin ↔ Heyting.IsRegular (OrderDual.toDual S) := by
  refine ⟨fun hsub S ↦ ⟨Sublocale.IsClosedJoin.isRegular_toDual, fun hreg ↦ ?_⟩, fun h ↦ ?_⟩
  · exact @Sublocale.isClosedJoin_ofDual_of_isRegular L _ hsub (OrderDual.toDual S) hreg
  · rw [isSubfitFrame_iff_forall_open_eq_sSup_closed]
    intro a
    rw [← Sublocale.isClosedJoin_iff_eq_sSup_closedSublocale_le]
    have hc := (Sublocale.isCompl_closedSublocale_openSublocale a).symm.dual
    refine (h (Sublocale.openSublocale a)).mpr ?_
    rw [Heyting.IsRegular, hc.compl_eq, hc.symm.compl_eq]

end PicadoPultrTozzi

end Order

namespace Sublocale.ClosedJoin

/-- Positive `[Nontrivial]` witness: `Sublocale.ClosedJoin Bool` is Boolean. -/
theorem sup_compl_eq_top_bool (S : Sublocale.ClosedJoin Bool) :
    S ⊔ Sᶜ = ⊤ :=
  Order.isSubfitFrame_iff_closedJoin_boolean.mp Order.isSubfitFrame_bool S

/-- Negative `[Nontrivial]` witness: `Sublocale.ClosedJoin (Fin 3)` is not Boolean. -/
theorem exists_sup_compl_ne_top_fin_three :
    ∃ S : Sublocale.ClosedJoin (Fin 3), S ⊔ Sᶜ ≠ ⊤ := by
  by_contra! hall
  exact Order.not_isSubfitFrame_fin_three (Order.isSubfitFrame_iff_closedJoin_boolean.mpr hall)

end Sublocale.ClosedJoin

namespace Order

section Witnesses

/-- Positive `[Nontrivial]` witness: `Bool` is a weakly subfit frame. -/
theorem isWeaklySubfitFrame_bool : IsWeaklySubfitFrame Bool := inferInstance

/-- Negative `[Nontrivial]` witness: `Fin 3` is not weakly subfit. -/
theorem not_isWeaklySubfitFrame_fin_three : ¬ IsWeaklySubfitFrame (Fin 3) := by
  intro h
  obtain ⟨c, hc_ne, hc_top⟩ :=
    IsWeaklySubfitFrame.exists_ne_top_sup_eq_top_of_ne_bot (a := (1 : Fin 3)) (by decide)
  fin_cases c
  · exact absurd hc_top (by decide)
  · exact absurd hc_top (by decide)
  · exact hc_ne rfl

end Witnesses

end Order
