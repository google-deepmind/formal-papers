module

public import Mathlib.Data.Fintype.Order
public import Mathlib.Order.Heyting.Regular
public import Mathlib.Order.Sublocale

/-!
# Canonical Nuclei, Sublocales, Isbell's Density Theorem, and Boolean Sublocales

For a frame `L` (`[Order.Frame L]`), nuclei `Nucleus L` (ordered pointwise) and sublocales
`Sublocale L` (ordered by inclusion) are linked by the order-reversing isomorphism
`nucleusIsoSublocale : (Nucleus L)ᵒᵈ ≃o Sublocale L`. This module develops the algebraic calculus
of the canonical closed, open, codense, and double-negation nuclei on `L`, the corresponding
closed, open, codense, and Booleanization sublocales, Isbell's density theorem, and the complete
classification of Boolean sublocales.

## Main declarations

- `Nucleus.closedNucleus`, `Nucleus.openNucleus`, `Nucleus.codenseNucleus`,
  `Nucleus.doubleNegation`: closed (`x ↦ a ⊔ x`), open (`x ↦ a ⇨ x`), codense
  (`x ↦ (x ⇨ a) ⇨ a`), and double-negation (`x ↦ xᶜᶜ`) nuclei on `L`, with
  `Nucleus.doubleNegation_eq_codenseNucleus_bot`.
- `Nucleus.closedNucleusFrameHom`: injective frame homomorphism `L → Nucleus L` sending
  `a ↦ Nucleus.closedNucleus a` (`Nucleus.closedNucleus_bot`, `Nucleus.closedNucleus_top`,
  `Nucleus.closedNucleus_inf`, `Nucleus.closedNucleus_sSup`, `Nucleus.closedNucleus_iSup`,
  `Nucleus.closedNucleus_le_closedNucleus_iff`, `Nucleus.closedNucleus_injective`,
  `Nucleus.closedNucleusFrameHom_injective`).
- `Nucleus.openNucleus_top`, `Nucleus.openNucleus_bot`, `Nucleus.openNucleus_sup`,
  `Nucleus.openNucleus_sSup`, `Nucleus.openNucleus_iSup`, `Nucleus.openNucleus_le_openNucleus_iff`,
  `Nucleus.openNucleus_injective`, `Nucleus.openNucleus_le_closedNucleus_iff`,
  `Nucleus.closedNucleus_inf_openNucleus`, `Nucleus.closedNucleus_sup_openNucleus`,
  `Nucleus.isCompl_closedNucleus_openNucleus`: algebraic laws and Boolean complementation of closed
  and open nuclei in `Nucleus L`.
- `Sublocale.coe_bot`, `Sublocale.mem_bot_iff`, `Sublocale.coe_top`, `Sublocale.mem_top`,
  `Sublocale.coe_inf_set`, `Sublocale.mem_inf`, `Sublocale.coe_sInf_set`, `Sublocale.mem_sInf`,
  `Sublocale.coe_iInf_set`, `Sublocale.mem_iInf`: carrier and membership characterizations of `⊥`,
  `⊤`, `⊓`, `sInf`, and `iInf` in `Sublocale L`.
- `Sublocale.closedSublocale`, `Sublocale.openSublocale`, `Sublocale.codenseSublocale`,
  `Sublocale.booleanization`: canonical sublocales associated to `a : L` and `{x : L | xᶜᶜ = x}`.
- `Sublocale.closedSublocale_inf_openSublocale`, `Sublocale.closedSublocale_sup_openSublocale`,
  `Sublocale.isCompl_closedSublocale_openSublocale`,
  `Sublocale.closedSublocale_le_closedSublocale_iff`,
  `Sublocale.openSublocale_le_openSublocale_iff`, `Sublocale.closedSublocale_le_openSublocale_iff`,
  `Sublocale.openSublocaleOrderIsoIic`: complementation in the coframe `Sublocale L`, inclusion
  criteria, and the explicit order isomorphism `openSublocale a ≃o Set.Iic a`.
- `Nucleus.IsDense`, `Sublocale.IsDense`, `Nucleus.isDense_iff_le_doubleNegation`,
  `Sublocale.isDense_iff_booleanization_le`, `Sublocale.isDense_booleanization`,
  `Sublocale.isDense_openSublocale_iff`, `Sublocale.isDense_closedSublocale_iff`,
  `Sublocale.isDense_codenseSublocale_iff`: dense nuclei and sublocales and Isbell's density
  theorem identifying `Sublocale.booleanization` as the smallest dense sublocale.
- `Sublocale.coe_bot_carrier`, `Sublocale.toNucleus_bot_eq_sInf`, `Sublocale.coe_compl_carrier`,
  `Sublocale.IsBoolean`, `Sublocale.instCompleteBooleanAlgebraCodenseSublocale`,
  `Sublocale.instCompleteBooleanAlgebraBooleanization`, `Sublocale.isBoolean_codenseSublocale`,
  `Sublocale.eq_codenseSublocale_of_isBoolean`,
  `Sublocale.isBoolean_iff_exists_eq_codenseSublocale`, `Sublocale.isDense_and_isBoolean_iff`,
  `Sublocale.booleanizationOrderIsoRegular`: complete Boolean algebra structure on codense
  sublocales and `Sublocale.booleanization`, classification of Boolean sublocales, uniqueness of
  `Sublocale.booleanization` among dense Boolean sublocales, and order isomorphism
  `(booleanization : Sublocale L) ≃o Heyting.Regular L`.
- `Sublocale.booleanization_lt_top_fin_three`, `Sublocale.isBoolean_closedSublocale_one_fin_three`,
  `Sublocale.not_isDense_closedSublocale_one_fin_three`, `Sublocale.isDense_top_fin_three`,
  `Sublocale.not_isBoolean_top_fin_three`: concrete nontrivial witnesses on `Fin 3`.

## References

* Partha Pratim Ghosh, *Internal Neighbourhood Structures III: Finite Sum of Subobjects*,
  arXiv:2012.03125 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Nucleus

section Frame

variable {L : Type*} [Order.Frame L]

/-- The closed nucleus `c(a)` on a frame `L` associated to `a : L`, sending `x ↦ a ⊔ x`. -/
def closedNucleus (a : L) : Nucleus L where
  toFun x := a ⊔ x
  map_inf' x y := sup_inf_left a x y
  idempotent' x := by rw [← sup_assoc, sup_idem]
  le_apply' _ := le_sup_right

/-- Underlying function formula for `Nucleus.closedNucleus`. -/
lemma closedNucleus_def (a : L) : ⇑(closedNucleus a) = fun x ↦ a ⊔ x := rfl

@[simp, grind =] lemma closedNucleus_apply (a x : L) : closedNucleus a x = a ⊔ x := rfl

/-- The open nucleus `u(a)` on a frame `L` associated to `a : L`, sending `x ↦ a ⇨ x`. -/
def openNucleus (a : L) : Nucleus L where
  toFun x := a ⇨ x
  map_inf' x y := himp_inf_distrib a x y
  idempotent' x := by rw [himp_himp, inf_idem]
  le_apply' _ := le_himp

/-- Underlying function formula for `Nucleus.openNucleus`. -/
lemma openNucleus_def (a : L) : ⇑(openNucleus a) = fun x ↦ a ⇨ x := rfl

@[simp, grind =] lemma openNucleus_apply (a x : L) : openNucleus a x = a ⇨ x := rfl

/-- The codense nucleus `b(a)` on a frame `L` associated to `a : L`, sending
`x ↦ (x ⇨ a) ⇨ a`. -/
def codenseNucleus (a : L) : Nucleus L where
  toFun x := (x ⇨ a) ⇨ a
  map_inf' x y := by
    refine le_antisymm
      (le_inf (himp_le_himp_right (himp_le_himp_right inf_le_left))
        (himp_le_himp_right (himp_le_himp_right inf_le_right))) ?_
    rw [le_himp_iff]
    set z := x ⊓ y ⇨ a
    have h1 : z ⊓ x ≤ y ⇨ a := le_himp_iff.mpr <| by
      rw [inf_assoc]
      exact himp_inf_le
    have h2 : z ⊓ ((y ⇨ a) ⇨ a) ≤ x ⇨ a := le_himp_iff.mpr <| by
      calc (z ⊓ ((y ⇨ a) ⇨ a)) ⊓ x
        _ = ((y ⇨ a) ⇨ a) ⊓ (z ⊓ x) := by ac_rfl
        _ ≤ ((y ⇨ a) ⇨ a) ⊓ (y ⇨ a) := inf_le_inf_left _ h1
        _ ≤ a := himp_inf_le
    calc (((x ⇨ a) ⇨ a) ⊓ ((y ⇨ a) ⇨ a)) ⊓ z
      _ = ((x ⇨ a) ⇨ a) ⊓ (z ⊓ ((y ⇨ a) ⇨ a)) := by ac_rfl
      _ ≤ ((x ⇨ a) ⇨ a) ⊓ (x ⇨ a) := inf_le_inf_left _ h2
      _ ≤ a := himp_inf_le
  idempotent' x := by
    have hle : ((x ⇨ a) ⇨ a) ⇨ a ≤ x ⇨ a := himp_le_himp_right (le_himp_iff.mpr inf_himp_le)
    have hge : x ⇨ a ≤ ((x ⇨ a) ⇨ a) ⇨ a := le_himp_iff.mpr inf_himp_le
    rw [le_antisymm hle hge]
  le_apply' _ := le_himp_iff.mpr inf_himp_le

/-- Underlying function formula for `Nucleus.codenseNucleus`. -/
lemma codenseNucleus_def (a : L) : ⇑(codenseNucleus a) = fun x ↦ (x ⇨ a) ⇨ a := rfl

@[simp, grind =] lemma codenseNucleus_apply (a x : L) : codenseNucleus a x = (x ⇨ a) ⇨ a := rfl

/-- The double-negation nucleus `j_¬¬` on a frame `L`, sending `x ↦ xᶜᶜ`. -/
def doubleNegation : Nucleus L where
  toFun x := xᶜᶜ
  map_inf' x y := compl_compl_inf_distrib x y
  idempotent' x := by rw [compl_compl_compl]
  le_apply' _ := le_compl_compl

/-- Underlying function formula for `Nucleus.doubleNegation`. -/
lemma doubleNegation_def : ⇑(doubleNegation : Nucleus L) = fun x ↦ xᶜᶜ := rfl

@[simp, grind =] lemma doubleNegation_apply (x : L) : (doubleNegation : Nucleus L) x = xᶜᶜ := rfl

/-- The double-negation nucleus agrees with `Nucleus.codenseNucleus ⊥`. -/
theorem doubleNegation_eq_codenseNucleus_bot :
    (doubleNegation : Nucleus L) = codenseNucleus ⊥ := by ext x; simp

/-- The closed nucleus associated to `⊥` is the identity nucleus `⊥`. -/
@[simp, grind =]
theorem closedNucleus_bot : closedNucleus (⊥ : L) = ⊥ := by ext x; simp

/-- The closed nucleus associated to `⊤` is the top nucleus `⊤`. -/
@[simp, grind =]
theorem closedNucleus_top : closedNucleus (⊤ : L) = ⊤ := by ext x; simp

/-- `Nucleus.closedNucleus` preserves binary meets. -/
theorem closedNucleus_inf (a b : L) :
    closedNucleus (a ⊓ b) = closedNucleus a ⊓ closedNucleus b := by
  ext x; exact sup_inf_right a b x

/-- `Nucleus.closedNucleus` preserves arbitrary suprema into `Nucleus L`. -/
theorem closedNucleus_sSup (s : Set L) :
    closedNucleus (sSup s) = sSup (closedNucleus '' s) := by
  refine le_antisymm ?_ (sSup_le ?_)
  · intro x
    have hs : sSup s ≤ (sSup (closedNucleus '' s)) ⊥ := sSup_le fun a ha ↦ by
      have hle : closedNucleus a ≤ sSup (closedNucleus '' s) :=
        le_sSup (Set.mem_image_of_mem closedNucleus ha)
      simpa using hle ⊥
    exact sup_le (hs.trans ((sSup (closedNucleus '' s)).monotone bot_le))
      (sSup (closedNucleus '' s)).le_apply
  · rintro _ ⟨a, ha, rfl⟩ x
    exact sup_le_sup_right (le_sSup ha) x

/-- `Nucleus.closedNucleus` preserves indexed suprema into `Nucleus L`. -/
theorem closedNucleus_iSup {ι : Sort*} (f : ι → L) :
    closedNucleus (⨆ i, f i) = ⨆ i, closedNucleus (f i) := by
  rw [iSup, closedNucleus_sSup, sSup_image, iSup_range]

/-- `Nucleus.closedNucleus` is an order embedding `L ↪o Nucleus L`. -/
@[simp, grind =]
theorem closedNucleus_le_closedNucleus_iff {a b : L} :
    closedNucleus a ≤ closedNucleus b ↔ a ≤ b where
  mp h := by simpa using h ⊥
  mpr h _ := sup_le_sup_right h _

/-- `Nucleus.closedNucleus` is injective. -/
theorem closedNucleus_injective : Function.Injective (closedNucleus : L → Nucleus L) :=
  fun _ _ h ↦ le_antisymm
    (closedNucleus_le_closedNucleus_iff.mp h.le)
    (closedNucleus_le_closedNucleus_iff.mp h.ge)

/-- `Nucleus.closedNucleus` bundled as a frame homomorphism `FrameHom L (Nucleus L)`. -/
def closedNucleusFrameHom : FrameHom L (Nucleus L) where
  toFun := closedNucleus
  map_inf' := closedNucleus_inf
  map_top' := closedNucleus_top
  map_sSup' := closedNucleus_sSup

/-- Underlying function formula for `Nucleus.closedNucleusFrameHom`. -/
lemma closedNucleusFrameHom_def :
    ⇑(closedNucleusFrameHom : FrameHom L (Nucleus L)) = closedNucleus := rfl

@[simp, grind =]
lemma closedNucleusFrameHom_apply (a : L) : closedNucleusFrameHom a = closedNucleus a := rfl

/-- `Nucleus.closedNucleusFrameHom` is injective. -/
theorem closedNucleusFrameHom_injective :
    Function.Injective (closedNucleusFrameHom : FrameHom L (Nucleus L)) :=
  closedNucleus_injective

/-- For any nontrivial frame `L`, the frame `Nucleus L` is nontrivial. -/
instance instNontrivial [Nontrivial L] : Nontrivial (Nucleus L) :=
  closedNucleus_injective.nontrivial

/-- The open nucleus associated to `⊤` is the identity nucleus `⊥`. -/
@[simp, grind =]
theorem openNucleus_top : openNucleus (⊤ : L) = ⊥ := by ext x; simp

/-- The open nucleus associated to `⊥` is the top nucleus `⊤`. -/
@[simp, grind =]
theorem openNucleus_bot : openNucleus (⊥ : L) = ⊤ := by ext x; simp

/-- `Nucleus.openNucleus` sends binary joins to binary meets of nuclei. -/
theorem openNucleus_sup (a b : L) :
    openNucleus (a ⊔ b) = openNucleus a ⊓ openNucleus b := by ext x; simp [sup_himp_distrib]

/-- `Nucleus.openNucleus` sends arbitrary suprema in `L` to infima in `Nucleus L`. -/
theorem openNucleus_sSup (s : Set L) :
    openNucleus (sSup s) = sInf (openNucleus '' s) := by
  ext x
  rw [openNucleus_apply, sSup_eq_iSup, iSup_himp_eq, sInf_apply, iInf_image]
  simp_rw [iSup_himp_eq, openNucleus_apply]

/-- `Nucleus.openNucleus` sends indexed suprema in `L` to indexed infima in `Nucleus L`. -/
theorem openNucleus_iSup {ι : Sort*} (f : ι → L) :
    openNucleus (⨆ i, f i) = ⨅ i, openNucleus (f i) := by
  rw [iSup, openNucleus_sSup, sInf_image, iInf_range]

/-- `Nucleus.openNucleus` reverses and reflects the partial order. -/
@[simp, grind =]
theorem openNucleus_le_openNucleus_iff {a b : L} :
    openNucleus b ≤ openNucleus a ↔ a ≤ b where
  mp h := himp_eq_top_iff.mp <| top_unique <| by simpa using h b
  mpr h _ := himp_le_himp_right h

/-- `Nucleus.openNucleus` is injective. -/
theorem openNucleus_injective : Function.Injective (openNucleus : L → Nucleus L) :=
  fun _ _ h ↦ le_antisymm
    (openNucleus_le_openNucleus_iff.mp h.ge)
    (openNucleus_le_openNucleus_iff.mp h.le)

/-- For `a, b : L`, `openNucleus b ≤ closedNucleus a` holds if and only if `a ⊔ b = ⊤`. -/
theorem openNucleus_le_closedNucleus_iff {a b : L} :
    openNucleus b ≤ closedNucleus a ↔ a ⊔ b = ⊤ where
  mp h := top_unique <| by simpa using h b
  mpr h x := by
    calc b ⇨ x
      _ = (a ⊔ b) ⊓ (b ⇨ x) := by rw [h, top_inf_eq]
      _ = a ⊓ (b ⇨ x) ⊔ b ⊓ (b ⇨ x) := inf_sup_right a b (b ⇨ x)
      _ ≤ a ⊔ x := sup_le_sup inf_le_left inf_himp_le

/-- For every `a : L`, `closedNucleus a` and `openNucleus a` have meet `⊥` in `Nucleus L`. -/
@[simp, grind =]
theorem closedNucleus_inf_openNucleus (a : L) :
    closedNucleus a ⊓ openNucleus a = ⊥ := by
  refine le_antisymm (fun x ↦ ?_) bot_le
  calc (a ⊔ x) ⊓ (a ⇨ x)
    _ = a ⊓ (a ⇨ x) ⊔ x ⊓ (a ⇨ x) := inf_sup_right a x (a ⇨ x)
    _ ≤ x ⊔ x := sup_le_sup inf_himp_le inf_le_left
    _ = x := sup_idem x

/-- For every `a : L`, `closedNucleus a` and `openNucleus a` have join `⊤` in `Nucleus L`. -/
@[simp, grind =]
theorem closedNucleus_sup_openNucleus (a : L) :
    closedNucleus a ⊔ openNucleus a = ⊤ := by
  rw [eq_top_iff]
  set j : Nucleus L := closedNucleus a ⊔ openNucleus a
  have hcj : closedNucleus a ≤ j := le_sup_left
  have hoj : openNucleus a ≤ j := le_sup_right
  intro x
  calc (⊤ : L)
    _ = a ⇨ a ⊔ x := (himp_eq_top_iff.mpr le_sup_left).symm
    _ ≤ a ⇨ j x := himp_le_himp_left (hcj x)
    _ = openNucleus a (j x) := rfl
    _ ≤ j (j x) := hoj (j x)
    _ = j x := j.idempotent x

/-- For every `a : L`, `closedNucleus a` and `openNucleus a` are Boolean complements in
`Nucleus L`. -/
theorem isCompl_closedNucleus_openNucleus (a : L) :
    IsCompl (closedNucleus a) (openNucleus a) :=
  IsCompl.of_eq (closedNucleus_inf_openNucleus a) (closedNucleus_sup_openNucleus a)

/-- A nucleus `j : Nucleus L` on a frame `L` is dense if `j ⊥ = ⊥`. -/
def IsDense (j : Nucleus L) : Prop := j ⊥ = ⊥

/-- Definitional formula for `Nucleus.IsDense`. -/
lemma isDense_def (j : Nucleus L) : j.IsDense = (j ⊥ = ⊥) := rfl

@[simp, grind =] lemma isDense_iff {j : Nucleus L} : j.IsDense ↔ j ⊥ = ⊥ := Iff.rfl

/-- The double-negation nucleus `Nucleus.doubleNegation` is dense. -/
theorem isDense_doubleNegation : (doubleNegation : Nucleus L).IsDense := by simp

/-- Isbell's density theorem for nuclei: a nucleus `j : Nucleus L` is dense if and only if
`j ≤ Nucleus.doubleNegation`. -/
theorem isDense_iff_le_doubleNegation {j : Nucleus L} :
    j.IsDense ↔ j ≤ doubleNegation where
  mp hj x := by
    rw [doubleNegation_apply, ← himp_bot, le_himp_iff]
    calc j x ⊓ xᶜ
      _ ≤ j x ⊓ j xᶜ := inf_le_inf_left (j x) j.le_apply
      _ = j (x ⊓ xᶜ) := (j.map_inf).symm
      _ = j ⊥ := by rw [inf_compl_eq_bot]
      _ = ⊥ := hj
  mpr h := le_bot_iff.mp <| (h ⊥).trans (by simp)

/-- Converting a nucleus `j` to a sublocale and back recovers `j`. -/
@[simp, grind =]
theorem toNucleus_toSublocale (j : Nucleus L) : j.toSublocale.toNucleus = j :=
  OrderDual.toDual.injective <| nucleusIsoSublocale.symm_apply_apply (OrderDual.toDual j)

end Frame

end Nucleus

namespace Sublocale

section Frame

variable {L : Type*} [Order.Frame L]

/-- Converting a sublocale `S` to a nucleus and back recovers `S`. -/
@[simp, grind =]
theorem toSublocale_toNucleus (S : Sublocale L) : S.toNucleus.toSublocale = S :=
  nucleusIsoSublocale.apply_symm_apply S

/-- Membership in the least (void) sublocale `⊥ : Sublocale L` holds if and only if `x = ⊤`. -/
@[simp, grind =]
theorem mem_bot_iff {x : L} : x ∈ (⊥ : Sublocale L) ↔ x = ⊤ := by
  have hbot : (⊥ : Sublocale L) = (⊤ : Nucleus L).toSublocale :=
    nucleusIsoSublocale.map_bot.symm
  rw [hbot, Nucleus.mem_toSublocale]
  exact ⟨by rintro ⟨_, rfl⟩; rfl, fun hx ↦ ⟨⊤, hx.symm⟩⟩

/-- The carrier of the least (void) sublocale `⊥ : Sublocale L` is `{⊤}`. -/
@[simp, norm_cast, grind =]
theorem coe_bot : ((⊥ : Sublocale L) : Set L) = {⊤} := Set.ext fun _ ↦ mem_bot_iff

/-- Every element of `L` belongs to the largest sublocale `⊤ : Sublocale L`. -/
@[simp]
theorem mem_top (x : L) : x ∈ (⊤ : Sublocale L) := by
  have htop : (⊤ : Sublocale L) = (⊥ : Nucleus L).toSublocale :=
    nucleusIsoSublocale.map_top.symm
  rw [htop, Nucleus.mem_toSublocale]
  exact ⟨x, rfl⟩

/-- The carrier of the largest sublocale `⊤ : Sublocale L` is `Set.univ`. -/
@[simp, norm_cast, grind =]
theorem coe_top : ((⊤ : Sublocale L) : Set L) = Set.univ := Set.eq_univ_of_forall mem_top

/-- Membership in an arbitrary infimum `sInf 𝒜` of sublocales is intersection membership. -/
@[simp, grind =]
theorem mem_sInf {𝒜 : Set (Sublocale L)} {x : L} :
    x ∈ sInf 𝒜 ↔ ∀ S ∈ 𝒜, x ∈ S where
  mp hx S hS := sInf_le hS hx
  mpr hx := by
    let T : Sublocale L :=
      { carrier := ⋂ S ∈ 𝒜, (S : Set L)
        sInf_mem' := fun s hs ↦ Set.mem_iInter₂.mpr fun S hS ↦
          S.sInf_mem fun y hy ↦ Set.mem_iInter₂.mp (hs hy) S hS
        himp_mem' := fun a b hb ↦ Set.mem_iInter₂.mpr fun S hS ↦
          S.himp_mem (Set.mem_iInter₂.mp hb S hS) }
    have hT : T ≤ sInf 𝒜 := le_sInf fun S hS y hy ↦ Set.mem_iInter₂.mp hy S hS
    exact hT (Set.mem_iInter₂.mpr hx)

/-- The carrier of `sInf 𝒜` in `Sublocale L` is the set-theoretic intersection `⋂ S ∈ 𝒜, S`. -/
@[simp, norm_cast, grind =]
theorem coe_sInf_set (𝒜 : Set (Sublocale L)) :
    ((sInf 𝒜 : Sublocale L) : Set L) = ⋂ S ∈ 𝒜, (S : Set L) :=
  Set.ext fun _ ↦ mem_sInf.trans Set.mem_iInter₂.symm

/-- Membership in an indexed infimum `⨅ i, f i` of sublocales is pointwise membership. -/
@[simp, grind =]
theorem mem_iInf {ι : Sort*} {f : ι → Sublocale L} {x : L} :
    x ∈ ⨅ i, f i ↔ ∀ i, x ∈ f i := by
  rw [iInf, mem_sInf, Set.forall_mem_range]

/-- The carrier of `⨅ i, f i` in `Sublocale L` is `⋂ i, (f i : Set L)`. -/
@[simp, norm_cast, grind =]
theorem coe_iInf_set {ι : Sort*} (f : ι → Sublocale L) :
    ((⨅ i, f i : Sublocale L) : Set L) = ⋂ i, (f i : Set L) :=
  Set.ext fun _ ↦ mem_iInf.trans Set.mem_iInter.symm

/-- Membership in the binary meet `S ⊓ T` of sublocales holds if and only if an element belongs
to both `S` and `T`. -/
@[simp, grind =]
theorem mem_inf {S T : Sublocale L} {x : L} :
    x ∈ S ⊓ T ↔ x ∈ S ∧ x ∈ T := by
  rw [← sInf_pair, mem_sInf, Set.forall_mem_insert, Set.forall_mem_singleton]

/-- The carrier of `S ⊓ T` in `Sublocale L` is `(S : Set L) ∩ (T : Set L)`. -/
@[simp, norm_cast, grind =]
theorem coe_inf_set (S T : Sublocale L) :
    ((S ⊓ T : Sublocale L) : Set L) = (S : Set L) ∩ (T : Set L) :=
  Set.ext fun _ ↦ mem_inf

/-- The closed sublocale `𝔠(a)` of `L` determined by `a : L`, defined as the range of
`Nucleus.closedNucleus a`. -/
def closedSublocale (a : L) : Sublocale L := (Nucleus.closedNucleus a).toSublocale

/-- Definitional formula for `Sublocale.closedSublocale`. -/
lemma closedSublocale_def (a : L) : closedSublocale a = (Nucleus.closedNucleus a).toSublocale :=
  rfl

@[simp, grind =]
theorem toNucleus_closedSublocale (a : L) :
    (closedSublocale a).toNucleus = Nucleus.closedNucleus a :=
  (Nucleus.closedNucleus a).toNucleus_toSublocale

@[simp, grind =]
theorem mem_closedSublocale_iff {a x : L} : x ∈ closedSublocale a ↔ a ≤ x where
  mp := by rintro ⟨_, rfl⟩; exact le_sup_left
  mpr h := ⟨x, sup_eq_right.mpr h⟩

/-- The carrier of `Sublocale.closedSublocale a` is the principal upset `Set.Ici a`. -/
@[simp, norm_cast, grind =]
theorem coe_closedSublocale (a : L) : (closedSublocale a : Set L) = Set.Ici a :=
  Set.ext fun _ ↦ mem_closedSublocale_iff

/-- The open sublocale `𝔬(a)` of `L` determined by `a : L`, defined as the range of
`Nucleus.openNucleus a`. -/
def openSublocale (a : L) : Sublocale L := (Nucleus.openNucleus a).toSublocale

/-- Definitional formula for `Sublocale.openSublocale`. -/
lemma openSublocale_def (a : L) : openSublocale a = (Nucleus.openNucleus a).toSublocale := rfl

@[simp, grind =]
theorem toNucleus_openSublocale (a : L) :
    (openSublocale a).toNucleus = Nucleus.openNucleus a :=
  (Nucleus.openNucleus a).toNucleus_toSublocale

@[simp, grind =]
theorem mem_openSublocale_iff {a x : L} : x ∈ openSublocale a ↔ a ⇨ x = x :=
  (Nucleus.openNucleus a).mem_range

/-- Carrier formula for `Sublocale.openSublocale a`. -/
theorem coe_openSublocale (a : L) : (openSublocale a : Set L) = {x : L | a ⇨ x = x} :=
  Set.ext fun _ ↦ mem_openSublocale_iff

/-- The codense sublocale `𝔟(a)` of `L` determined by `a : L`, defined as the range of
`Nucleus.codenseNucleus a`. -/
def codenseSublocale (a : L) : Sublocale L := (Nucleus.codenseNucleus a).toSublocale

/-- Definitional formula for `Sublocale.codenseSublocale`. -/
lemma codenseSublocale_def (a : L) :
    codenseSublocale a = (Nucleus.codenseNucleus a).toSublocale := rfl

@[simp, grind =]
theorem toNucleus_codenseSublocale (a : L) :
    (codenseSublocale a).toNucleus = Nucleus.codenseNucleus a :=
  (Nucleus.codenseNucleus a).toNucleus_toSublocale

@[simp, grind =]
theorem mem_codenseSublocale_iff {a x : L} :
    x ∈ codenseSublocale a ↔ (x ⇨ a) ⇨ a = x :=
  (Nucleus.codenseNucleus a).mem_range

/-- Carrier formula for `Sublocale.codenseSublocale a`. -/
theorem coe_codenseSublocale (a : L) :
    (codenseSublocale a : Set L) = {x : L | (x ⇨ a) ⇨ a = x} :=
  Set.ext fun _ ↦ mem_codenseSublocale_iff

/-- The Booleanization sublocale `L_¬¬` of a frame `L`, defined as the range of
`Nucleus.doubleNegation`. -/
def booleanization : Sublocale L := Nucleus.doubleNegation.toSublocale

/-- Definitional formula for `Sublocale.booleanization`. -/
lemma booleanization_def : (booleanization : Sublocale L) = Nucleus.doubleNegation.toSublocale :=
  rfl

/-- `Sublocale.booleanization` equals `Sublocale.codenseSublocale ⊥`. -/
theorem booleanization_eq_codenseSublocale_bot :
    (booleanization : Sublocale L) = codenseSublocale ⊥ := by
  rw [booleanization_def, codenseSublocale_def, Nucleus.doubleNegation_eq_codenseNucleus_bot]

@[simp, grind =]
theorem toNucleus_booleanization :
    (booleanization : Sublocale L).toNucleus = Nucleus.doubleNegation :=
  (Nucleus.doubleNegation : Nucleus L).toNucleus_toSublocale

@[simp, grind =]
theorem mem_booleanization_iff {x : L} : x ∈ (booleanization : Sublocale L) ↔ xᶜᶜ = x :=
  (Nucleus.doubleNegation : Nucleus L).mem_range

/-- Carrier formula for `Sublocale.booleanization`. -/
theorem coe_booleanization : ((booleanization : Sublocale L) : Set L) = {x : L | xᶜᶜ = x} :=
  Set.ext fun _ ↦ mem_booleanization_iff

/-- Closed sublocales reverse and reflect the order on `L`. -/
@[simp, grind =]
theorem closedSublocale_le_closedSublocale_iff {a b : L} :
    closedSublocale a ≤ closedSublocale b ↔ b ≤ a := by
  rw [closedSublocale_def, closedSublocale_def, Nucleus.toSublocale_le_toSublocale,
    Nucleus.closedNucleus_le_closedNucleus_iff]

/-- For any nontrivial frame `L`, the coframe `Sublocale L` is nontrivial. -/
instance instNontrivial [Nontrivial L] : Nontrivial (Sublocale L) :=
  (Function.Injective.nontrivial (f := (closedSublocale : L → Sublocale L))) fun _ _ h ↦
    le_antisymm (closedSublocale_le_closedSublocale_iff.mp h.ge)
      (closedSublocale_le_closedSublocale_iff.mp h.le)

/-- Open sublocales preserve and reflect the order on `L`. -/
@[simp, grind =]
theorem openSublocale_le_openSublocale_iff {a b : L} :
    openSublocale a ≤ openSublocale b ↔ a ≤ b := by
  rw [openSublocale_def, openSublocale_def, Nucleus.toSublocale_le_toSublocale,
    Nucleus.openNucleus_le_openNucleus_iff]

/-- `closedSublocale a ≤ openSublocale b` holds if and only if `a ⊔ b = ⊤`. -/
theorem closedSublocale_le_openSublocale_iff {a b : L} :
    closedSublocale a ≤ openSublocale b ↔ a ⊔ b = ⊤ := by
  rw [closedSublocale_def, openSublocale_def, Nucleus.toSublocale_le_toSublocale,
    Nucleus.openNucleus_le_closedNucleus_iff]

/-- For every `a : L`, `closedSublocale a` and `openSublocale a` have meet `⊥` in `Sublocale L`. -/
@[simp, grind =]
theorem closedSublocale_inf_openSublocale (a : L) :
    closedSublocale a ⊓ openSublocale a = ⊥ := by
  ext x
  simp only [mem_inf, mem_closedSublocale_iff, mem_openSublocale_iff, mem_bot_iff]
  refine ⟨fun ⟨ha, hx⟩ ↦ ?_, fun hx ↦ hx ▸ ⟨le_top, himp_top⟩⟩
  rw [← hx, himp_eq_top_iff]
  exact ha

/-- For every `a : L`, `closedSublocale a` and `openSublocale a` have join `⊤` in `Sublocale L`. -/
@[simp, grind =]
theorem closedSublocale_sup_openSublocale (a : L) :
    closedSublocale a ⊔ openSublocale a = ⊤ := by
  rw [eq_top_iff, ← toNucleus_le_toNucleus]
  have hc : (closedSublocale a ⊔ openSublocale a).toNucleus ≤ Nucleus.closedNucleus a := by
    rw [← toNucleus_closedSublocale, toNucleus_le_toNucleus]
    exact le_sup_left
  have ho : (closedSublocale a ⊔ openSublocale a).toNucleus ≤ Nucleus.openNucleus a := by
    rw [← toNucleus_openSublocale, toNucleus_le_toNucleus]
    exact le_sup_right
  exact (le_inf hc ho).trans <| (Nucleus.closedNucleus_inf_openNucleus a).trans_le bot_le

/-- For every `a : L`, `closedSublocale a` and `openSublocale a` are complements in the coframe
`Sublocale L`. -/
theorem isCompl_closedSublocale_openSublocale (a : L) :
    IsCompl (closedSublocale a) (openSublocale a) :=
  IsCompl.of_eq (closedSublocale_inf_openSublocale a) (closedSublocale_sup_openSublocale a)

/-- Explicit order isomorphism between the open sublocale `openSublocale a` and the principal
downset `Set.Iic a`, sending `s ↦ ⟨s.1 ⊓ a, inf_le_right⟩` with inverse `y ↦ ⟨a ⇨ y.1, _⟩`. -/
def openSublocaleOrderIsoIic (a : L) : openSublocale a ≃o Set.Iic a where
  toFun s := ⟨s.val ⊓ a, inf_le_right⟩
  invFun y := ⟨a ⇨ y.val, mem_openSublocale_iff.mpr (by rw [himp_himp, inf_idem])⟩
  left_inv s := by
    ext
    dsimp only
    rw [himp_inf_distrib, mem_openSublocale_iff.mp s.property, himp_self, inf_top_eq]
  right_inv y := by
    ext
    dsimp only
    rw [himp_inf_self, inf_eq_left.mpr y.property]
  map_rel_iff' {s t} := by
    refine ⟨fun h ↦ ?_, fun h ↦ inf_le_inf_right a h⟩
    rw [← Subtype.coe_le_coe, ← mem_openSublocale_iff.mp t.property, le_himp_iff]
    exact (Subtype.coe_le_coe.mpr h).trans inf_le_left

/-- Underlying function formula for `Sublocale.openSublocaleOrderIsoIic`. -/
lemma openSublocaleOrderIsoIic_def (a : L) :
    ⇑(openSublocaleOrderIsoIic a) = fun s ↦ ⟨s.val ⊓ a, inf_le_right⟩ := rfl

@[simp, grind =]
lemma openSublocaleOrderIsoIic_apply (a : L) (s : openSublocale a) :
    openSublocaleOrderIsoIic a s = ⟨s.val ⊓ a, inf_le_right⟩ := rfl

@[simp, grind =]
lemma openSublocaleOrderIsoIic_symm_apply (a : L) (y : Set.Iic a) :
    (openSublocaleOrderIsoIic a).symm y =
      ⟨a ⇨ y.val, mem_openSublocale_iff.mpr (by rw [himp_himp, inf_idem])⟩ := rfl

/-- A sublocale `S : Sublocale L` is dense if `(⊥ : L) ∈ S`. -/
def IsDense (S : Sublocale L) : Prop := (⊥ : L) ∈ S

/-- Definitional formula for `Sublocale.IsDense`. -/
lemma isDense_def (S : Sublocale L) : S.IsDense = ((⊥ : L) ∈ S) := rfl

@[simp, grind =] lemma isDense_iff {S : Sublocale L} : S.IsDense ↔ (⊥ : L) ∈ S := Iff.rfl

/-- The sublocale associated to a nucleus `j` is dense if and only if `j` is dense. -/
theorem isDense_toSublocale_iff {j : Nucleus L} : j.toSublocale.IsDense ↔ j.IsDense :=
  j.mem_range

/-- The nucleus associated to a sublocale `S` is dense if and only if `S` is dense. -/
theorem isDense_toNucleus_iff {S : Sublocale L} : S.toNucleus.IsDense ↔ S.IsDense := by
  rw [← isDense_toSublocale_iff, toSublocale_toNucleus]

/-- Isbell's density theorem for sublocales: a sublocale `S : Sublocale L` is dense if and only if
`Sublocale.booleanization ≤ S`. -/
theorem isDense_iff_booleanization_le {S : Sublocale L} : S.IsDense ↔ booleanization ≤ S := by
  rw [← isDense_toNucleus_iff, Nucleus.isDense_iff_le_doubleNegation,
    ← toNucleus_booleanization, toNucleus_le_toNucleus]

/-- The Booleanization sublocale `Sublocale.booleanization` is dense, hence the smallest dense
sublocale of `L`. -/
theorem isDense_booleanization : (booleanization : Sublocale L).IsDense :=
  isDense_iff_booleanization_le.mpr le_rfl

/-- An open sublocale `openSublocale a` is dense if and only if `aᶜ = ⊥`. -/
theorem isDense_openSublocale_iff {a : L} : (openSublocale a).IsDense ↔ aᶜ = ⊥ := by
  rw [isDense_iff, mem_openSublocale_iff, himp_bot]

/-- A closed sublocale `closedSublocale a` is dense if and only if `a = ⊥`. -/
theorem isDense_closedSublocale_iff {a : L} : (closedSublocale a).IsDense ↔ a = ⊥ := by
  rw [isDense_iff, mem_closedSublocale_iff, le_bot_iff]

/-- A codense sublocale `codenseSublocale a` is dense if and only if `a = ⊥`. -/
theorem isDense_codenseSublocale_iff {a : L} : (codenseSublocale a).IsDense ↔ a = ⊥ := by
  rw [isDense_iff, mem_codenseSublocale_iff, bot_himp, top_himp]

/-- A sublocale `S : Sublocale L` is Boolean if every element `s : S` satisfies `s ⊔ sᶜ = ⊤` in
the induced frame structure on `S`. -/
def IsBoolean (S : Sublocale L) : Prop := ∀ s : S, s ⊔ sᶜ = ⊤

/-- Definitional formula for `Sublocale.IsBoolean`. -/
lemma isBoolean_def (S : Sublocale L) : S.IsBoolean = (∀ s : S, s ⊔ sᶜ = ⊤) := rfl

/-- A sublocale `S : Sublocale L` is Boolean if and only if every `s : S` satisfies
`s ⊔ sᶜ = ⊤`. -/
@[simp, grind =]
lemma isBoolean_iff {S : Sublocale L} : S.IsBoolean ↔ ∀ s : S, s ⊔ sᶜ = ⊤ := Iff.rfl

/-- In any sublocale `S : Sublocale L`, the underlying element of `⊤ : S` in `L` equals `⊤`. -/
@[simp, norm_cast]
theorem coe_top_carrier (S : Sublocale L) : ((⊤ : S) : L) = ⊤ := rfl

/-- In any sublocale `S : Sublocale L`, the underlying element of `⊥ : S` in `L` equals
`S.toNucleus ⊥`. -/
theorem coe_bot_carrier (S : Sublocale L) : ((⊥ : S) : L) = S.toNucleus ⊥ := by
  have hbot : S.restrict ⊥ = (⊥ : S) := map_bot S.restrict
  rw [← hbot, toNucleus_apply]

/-- For any sublocale `S : Sublocale L`, `S.toNucleus ⊥` equals `sInf (S : Set L)`. -/
theorem toNucleus_bot_eq_sInf (S : Sublocale L) : S.toNucleus ⊥ = sInf (S : Set L) := by
  rw [← coe_bot_carrier]
  refine le_antisymm (le_sInf fun x hx ↦ ?_) (sInf_le (⊥ : S).property)
  exact Subtype.coe_le_coe.mpr (bot_le : (⊥ : S) ≤ ⟨x, hx⟩)

/-- In any sublocale `S : Sublocale L`, the Heyting pseudocomplement of `s : S` inside `S` has
underlying element `(s : L) ⇨ S.toNucleus ⊥`. -/
theorem coe_compl_carrier (S : Sublocale L) (s : S) : ((sᶜ : S) : L) = (s : L) ⇨ S.toNucleus ⊥ := by
  rw [← himp_bot, coe_himp, coe_bot_carrier]

/-- The least element of `Sublocale.codenseSublocale a` has underlying value `a`. -/
@[simp]
theorem coe_bot_codenseSublocale (a : L) : ((⊥ : codenseSublocale a) : L) = a := by
  rw [coe_bot_carrier, toNucleus_codenseSublocale, Nucleus.codenseNucleus_apply, bot_himp, top_himp]

/-- The pseudocomplement of `s : codenseSublocale a` inside `codenseSublocale a` has underlying
value `(s : L) ⇨ a`. -/
@[simp, grind =]
theorem coe_compl_codenseSublocale (a : L) (s : codenseSublocale a) :
    ((sᶜ : codenseSublocale a) : L) = (s : L) ⇨ a := by
  rw [coe_compl_carrier, ← coe_bot_carrier, coe_bot_codenseSublocale]

/-- The least element of `Sublocale.booleanization` has underlying value `⊥`. -/
@[simp, norm_cast]
theorem coe_bot_booleanization : ((⊥ : (booleanization : Sublocale L)) : L) = ⊥ := by
  rw [coe_bot_carrier, toNucleus_booleanization, Nucleus.doubleNegation_apply,
    compl_bot, compl_top]

/-- The pseudocomplement of `s : Sublocale.booleanization` inside `Sublocale.booleanization` has
underlying value `(s : L)ᶜ`. -/
@[simp, norm_cast, grind =]
theorem coe_compl_booleanization (s : (booleanization : Sublocale L)) :
    ((sᶜ : (booleanization : Sublocale L)) : L) = (s : L)ᶜ := by
  rw [coe_compl_carrier, ← coe_bot_carrier, coe_bot_booleanization, himp_bot]

/-- Every codense sublocale `Sublocale.codenseSublocale a` is a complete Boolean algebra. -/
instance instCompleteBooleanAlgebraCodenseSublocale (a : L) :
    CompleteBooleanAlgebra (codenseSublocale a) where
  __ := (inferInstance : CompleteLattice (codenseSublocale a))
  __ := BooleanAlgebra.ofRegular fun s ↦ by
    change (s ⊔ sᶜ)ᶜᶜ = s ⊔ sᶜ
    set t : codenseSublocale a := s ⊔ sᶜ
    ext
    rw [coe_compl_codenseSublocale, coe_compl_codenseSublocale]
    exact mem_codenseSublocale_iff.mp t.property

/-- The Booleanization sublocale `Sublocale.booleanization` is a complete Boolean algebra. -/
instance instCompleteBooleanAlgebraBooleanization :
    CompleteBooleanAlgebra (booleanization (L := L)) where
  __ := (inferInstance : CompleteLattice (booleanization (L := L)))
  __ := BooleanAlgebra.ofRegular fun s ↦ by
    change (s ⊔ sᶜ)ᶜᶜ = s ⊔ sᶜ
    set t : booleanization (L := L) := s ⊔ sᶜ
    ext
    rw [coe_compl_booleanization, coe_compl_booleanization]
    exact mem_booleanization_iff.mp t.property

/-- Every codense sublocale `Sublocale.codenseSublocale a` is Boolean. -/
theorem isBoolean_codenseSublocale (a : L) : (codenseSublocale a).IsBoolean :=
  fun _ ↦ sup_compl_eq_top

/-- The Booleanization sublocale `Sublocale.booleanization` is Boolean. -/
theorem isBoolean_booleanization : (booleanization : Sublocale L).IsBoolean :=
  fun _ ↦ sup_compl_eq_top

/-- Every Boolean sublocale `S : Sublocale L` coincides with `codenseSublocale (S.toNucleus ⊥)`. -/
theorem eq_codenseSublocale_of_isBoolean {S : Sublocale L} (hS : S.IsBoolean) :
    S = codenseSublocale (S.toNucleus ⊥) := by
  let _ : BooleanAlgebra S :=
    BooleanAlgebra.ofRegular fun s ↦ (hS s).symm ▸ Heyting.isRegular_top
  have ha : S.toNucleus ⊥ ∈ S := coe_bot_carrier S ▸ (⊥ : S).property
  ext x
  rw [mem_codenseSublocale_iff]
  refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ S.himp_mem ha⟩
  have hcc : (⟨x, hx⟩ : S)ᶜᶜ = ⟨x, hx⟩ := compl_compl _
  have hval := congrArg Subtype.val hcc
  rwa [coe_compl_carrier, coe_compl_carrier] at hval

/-- A sublocale `S : Sublocale L` is Boolean if and only if `S = codenseSublocale a` for some
`a : L`. -/
theorem isBoolean_iff_exists_eq_codenseSublocale {S : Sublocale L} :
    S.IsBoolean ↔ ∃ a : L, S = codenseSublocale a where
  mp hS := ⟨S.toNucleus ⊥, eq_codenseSublocale_of_isBoolean hS⟩
  mpr := by rintro ⟨a, rfl⟩; exact isBoolean_codenseSublocale a

/-- `Sublocale.booleanization` is the unique dense Boolean sublocale of `L`. -/
theorem isDense_and_isBoolean_iff {S : Sublocale L} :
    S.IsDense ∧ S.IsBoolean ↔ S = booleanization where
  mp := fun ⟨hd, hb⟩ ↦ by
    rw [eq_codenseSublocale_of_isBoolean hb, isDense_toNucleus_iff.mpr hd,
      booleanization_eq_codenseSublocale_bot]
  mpr := by rintro rfl; exact ⟨isDense_booleanization, isBoolean_booleanization⟩

/-- Explicit order isomorphism between the Booleanization sublocale
`Sublocale.booleanization : Sublocale L` and the Boolean algebra `Heyting.Regular L` of
Heyting-regular elements `{x : L // xᶜᶜ = x}`. -/
def booleanizationOrderIsoRegular :
    (booleanization : Sublocale L) ≃o Heyting.Regular L where
  toFun s := ⟨s.val, mem_booleanization_iff.mp s.property⟩
  invFun r := ⟨r.val, mem_booleanization_iff.mpr r.property.eq⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Heyting.Regular.coe_injective rfl
  map_rel_iff' := Iff.rfl

/-- Underlying function formula for `Sublocale.booleanizationOrderIsoRegular`. -/
lemma booleanizationOrderIsoRegular_def :
    ⇑(booleanizationOrderIsoRegular (L := L)) =
      fun s ↦ ⟨s.val, mem_booleanization_iff.mp s.property⟩ := rfl

@[simp, grind =]
lemma booleanizationOrderIsoRegular_apply (s : (booleanization : Sublocale L)) :
    ((booleanizationOrderIsoRegular s : Heyting.Regular L) : L) = s.val := rfl

@[simp, grind =]
lemma booleanizationOrderIsoRegular_symm_apply (r : Heyting.Regular L) :
    (booleanizationOrderIsoRegular.symm r : (booleanization : Sublocale L)) =
      ⟨(r : L), mem_booleanization_iff.mpr r.property.eq⟩ := rfl

end Frame

section FinThreeWitnesses

/-- Non-vacuity witness: on `Fin 3`, the double-negation nucleus is dense. -/
theorem _root_.Nucleus.isDense_doubleNegation_fin_three :
    (Nucleus.doubleNegation : Nucleus (Fin 3)).IsDense :=
  Nucleus.isDense_doubleNegation

/-- Non-tautology witness: on `Fin 3`, `Nucleus.closedNucleus 1` is not dense. -/
theorem _root_.Nucleus.not_isDense_closedNucleus_one_fin_three :
    ¬ (Nucleus.closedNucleus (1 : Fin 3)).IsDense := by
  rw [Nucleus.isDense_iff, Nucleus.closedNucleus_apply]
  change (1 : Fin 3) ⊔ 0 ≠ 0
  decide

/-- On `Fin 3`, `Sublocale.booleanization` is strictly smaller than `⊤`. -/
theorem booleanization_lt_top_fin_three :
    (booleanization : Sublocale (Fin 3)) < ⊤ := by
  refine lt_of_le_of_ne le_top fun h ↦ ?_
  have hmem : (1 : Fin 3) ∈ (booleanization : Sublocale (Fin 3)) := h ▸ mem_top 1
  have h1 : (1 : Fin 3)ᶜ = ⊥ := (min_eq_bot.mp inf_compl_eq_bot).resolve_left (by decide)
  rw [mem_booleanization_iff, h1, compl_bot] at hmem
  exact absurd hmem (by decide)

/-- Non-vacuity witness: on `Fin 3`, `Sublocale.booleanization` is simultaneously dense, Boolean,
and proper (`< ⊤`). -/
theorem isDense_and_isBoolean_and_lt_top_booleanization_fin_three :
    (booleanization : Sublocale (Fin 3)).IsDense ∧
      (booleanization : Sublocale (Fin 3)).IsBoolean ∧
      (booleanization : Sublocale (Fin 3)) < ⊤ :=
  ⟨isDense_booleanization, isBoolean_booleanization, booleanization_lt_top_fin_three⟩

/-- On `Fin 3`, the closed sublocale `closedSublocale 1` coincides with `codenseSublocale 1`. -/
theorem closedSublocale_one_eq_codenseSublocale_one_fin_three :
    closedSublocale (1 : Fin 3) = codenseSublocale (1 : Fin 3) := by
  ext ⟨x, hx⟩
  rw [mem_closedSublocale_iff, mem_codenseSublocale_iff]
  match x, hx with
  | 0, hx =>
    change (1 : Fin 3) ≤ 0 ↔ (((0 : Fin 3) ⇨ 1) ⇨ 1) = 0
    refine ⟨fun h ↦ absurd h (by decide), fun h ↦ ?_⟩
    have h01 : ((0 : Fin 3) ⇨ (1 : Fin 3)) = ⊤ := himp_eq_top_iff.mpr (by decide)
    rw [h01, top_himp] at h
    exact absurd h (by decide)
  | 1, _ =>
    change (1 : Fin 3) ≤ 1 ↔ (((1 : Fin 3) ⇨ 1) ⇨ 1) = 1
    simp
  | 2, _ =>
    change (1 : Fin 3) ≤ 2 ↔ (((2 : Fin 3) ⇨ 1) ⇨ 1) = 2
    exact ⟨fun _ ↦ mem_codenseSublocale_iff.mp top_mem, fun _ ↦ by decide⟩

/-- On `Fin 3`, `closedSublocale 1` is Boolean. -/
theorem isBoolean_closedSublocale_one_fin_three :
    (closedSublocale (1 : Fin 3)).IsBoolean :=
  closedSublocale_one_eq_codenseSublocale_one_fin_three ▸ isBoolean_codenseSublocale 1

/-- On `Fin 3`, `closedSublocale 1` is not dense. -/
theorem not_isDense_closedSublocale_one_fin_three :
    ¬ (closedSublocale (1 : Fin 3)).IsDense := by rw [isDense_closedSublocale_iff]; decide

/-- On `Fin 3`, the top sublocale `⊤` is dense. -/
theorem isDense_top_fin_three : (⊤ : Sublocale (Fin 3)).IsDense := mem_top ⊥

/-- On `Fin 3`, the top sublocale `⊤` is not Boolean. -/
theorem not_isBoolean_top_fin_three : ¬ (⊤ : Sublocale (Fin 3)).IsBoolean := fun hB ↦
  booleanization_lt_top_fin_three.ne
    (isDense_and_isBoolean_iff.mp ⟨isDense_top_fin_three, hB⟩).symm

end FinThreeWitnesses

end Sublocale
