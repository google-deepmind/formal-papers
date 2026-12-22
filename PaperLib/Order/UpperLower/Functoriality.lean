module

public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.Heyting.Hom
public import Mathlib.Order.Hom.CompleteLattice
public import Mathlib.Order.UpperLower.Closure
public import Mathlib.Order.UpperLower.Fibration

import Mathlib.Tactic.TFAE

/-!
# Pullbacks, Kan Extensions, Free Completions, and Bounded Morphisms on Lower and Upper Sets

Contravariant complete-lattice pullbacks, covariant left and right order-theoretic Kan extensions,
free join-completion and meet-completion universal properties, and Kripke–Esakia downward fibration
characterizations of Heyting preservation on `LowerSet` and `UpperSet`:

1. **Pullbacks and injectivity–surjectivity duality**: `CompleteLatticeHom` preimage pullbacks
   `LowerSet.comap` and `UpperSet.comap`, complementation intertwining, antitonicity, `map`
   compatibility, and 3-way `List.TFAE` characterizations of surjectivity and injectivity.
2. **Adjoint triples and De Morgan duality**: Kan pushforwards `LowerSet.existsMap`,
   `LowerSet.forallMap`, `UpperSet.forallMap`, `UpperSet.existsMap`, Galois connections, De Morgan
   duality, and order-reflecting retractions / Galois (co)insertions.
3. **Free complete completions**: principal-cone maps `LowerSet.iicOrderHom` and
   `UpperSet.iciOrderHom`, Kan lifts `LowerSet.liftSup` and `UpperSet.liftInf`, nerves
   `LowerSet.nerve` and `UpperSet.coNerve`, and `sSupHomOrderIso` / `sInfHomOrderIso`.
4. **Heyting implication and downward fibrations**: pointwise formulas `LowerSet.mem_himp_iff` and
   `LowerSet.mem_compl_iff_forall`, lax inclusion `LowerSet.comap_himp_le`, preorder criterion
   `LowerSet.forall_comap_himp_eq_iff`, 5-way poset `LowerSet.comap_heyting_tfae`,
   `LowerSet.comapHeytingHom`, and `[Nontrivial]` witnesses on `ℤ × ℤ` and `Fin 2 →o Fin 3`.

## Main declarations

- `CompleteLatticeHom.instPartialOrder`: pointwise partial order on `CompleteLatticeHom`.
- `LowerSet.comap`, `UpperSet.comap`, `LowerSet.comap_surjective_tfae`,
  `LowerSet.comap_injective_tfae`, `LowerSet.comap_injective_iff`, `UpperSet.comap_injective_iff`:
  contravariant complete-lattice pullbacks and injectivity–surjectivity characterizations.
- `LowerSet.existsMap`, `LowerSet.forallMap`, `UpperSet.forallMap`, `UpperSet.existsMap`,
  `LowerSet.gc_existsMap_comap`, `LowerSet.gc_comap_forallMap`, `UpperSet.gc_forallMap_comap`,
  `UpperSet.gc_comap_existsMap`, `LowerSet.gciExistsMapComap`, `LowerSet.giComapForallMap`,
  `UpperSet.gciForallMapComap`, `UpperSet.giComapExistsMap`: Kan extensions and adjoint triples.
- `LowerSet.iicOrderHom`, `LowerSet.liftSup`, `LowerSet.nerve`, `LowerSet.sSupHomOrderIso`,
  `UpperSet.iciOrderHom`, `UpperSet.liftInf`, `UpperSet.coNerve`, `UpperSet.sInfHomOrderIso`: free
  complete join-completion and meet-completion universal properties.
- `LowerSet.mem_himp_iff`, `LowerSet.mem_compl_iff_forall`, `LowerSet.comap_himp_le`,
  `LowerSet.forall_comap_himp_eq_iff`, `LowerSet.comap_heyting_tfae`, `LowerSet.comapHeytingHom`,
  `Relation.fibration_orderHom_fst`, `LowerSet.finTwoToFinThreeStep`,
  `LowerSet.not_fibration_finTwoToFinThreeStep`,
  `LowerSet.exists_comap_himp_ne_finTwoToFinThreeStep`: Heyting implication and downward fibrations.
-/

@[expose] public section

namespace CompleteLatticeHom
variable {α β : Type*} [CompleteLattice α] [CompleteLattice β]

/-- Pointwise partial order on `CompleteLatticeHom α β` lifted from `α → β`. -/
instance instPartialOrder : PartialOrder (CompleteLatticeHom α β) :=
  PartialOrder.lift _ DFunLike.coe_injective

/-- Pointwise characterization of the order on `CompleteLatticeHom α β`. -/
@[simp, grind =] theorem le_def {f g : CompleteLatticeHom α β} : f ≤ g ↔ ∀ x, f x ≤ g x := Iff.rfl
end CompleteLatticeHom

/-! ### Contravariant complete-lattice pullbacks on lower and upper sets -/

namespace LowerSet
section Preorder
variable {α β γ : Type*} [Preorder α] [Preorder β] [Preorder γ]

/-- Contravariant complete-lattice pullback `f^* : LowerSet β → LowerSet α` sending a lower set
`J` of `β` to its preimage `f ⁻¹' J` along a monotone map `f : α →o β`. -/
def comap (f : α →o β) : CompleteLatticeHom (LowerSet β) (LowerSet α) where
  toFun J := ⟨f ⁻¹' J, J.lower.preimage f.monotone⟩
  map_sInf' S := by
    have hgc : GaloisConnection (fun I : LowerSet α ↦ lowerClosure (f '' (I : Set α)))
        (fun J : LowerSet β ↦ (⟨f ⁻¹' J, J.lower.preimage f.monotone⟩ : LowerSet α)) :=
      fun _ _ ↦ lowerClosure_le.trans Set.image_subset_iff
    simpa only [sInf_image] using hgc.u_sInf
  map_sSup' S := by
    have hgc : GaloisConnection
        (fun J : LowerSet β ↦ (⟨f ⁻¹' J, J.lower.preimage f.monotone⟩ : LowerSet α))
        (fun I : LowerSet α ↦ (⟨{q : β | ∀ p : α, f p ≤ q → p ∈ I},
          fun _ _ hq₁₂ hq₂ p hfp ↦ hq₂ p (hfp.trans hq₁₂)⟩ : LowerSet β)) :=
      fun J _ ↦ ⟨fun h _ hq _ hfp ↦ h (J.lower hfp hq), fun h p hp ↦ h hp p le_rfl⟩
    simpa only [sSup_image] using hgc.l_sSup

/-- Explicit constructor presentation of `LowerSet.comap`. -/
theorem comap_def (f : α →o β) (J : LowerSet β) :
    comap f J = ⟨f ⁻¹' J, J.lower.preimage f.monotone⟩ := rfl

/-- Underlying carrier set of `LowerSet.comap f J`. -/
@[simp, grind =] theorem coe_comap (f : α →o β) (J : LowerSet β) : (comap f J : Set α) = f ⁻¹' J :=
  rfl

/-- Membership criterion for `LowerSet.comap f J`. -/
@[simp, grind =] theorem mem_comap {f : α →o β} {J : LowerSet β} {x : α} :
    x ∈ comap f J ↔ f x ∈ J := Iff.rfl

/-- Pullback along the identity order homomorphism is the identity on `LowerSet α`. -/
@[simp, grind =] theorem comap_id :
    comap (OrderHom.id : α →o α) = CompleteLatticeHom.id (LowerSet α) := by ext; rfl

/-- Contravariant composition identity `(g ∘ f)^* = f^* ∘ g^*` for `LowerSet.comap`. -/
theorem comap_comp (g : β →o γ) (f : α →o β) :
    comap (g.comp f) = (comap f).comp (comap g) := by ext; rfl

/-- Pointwise contravariant composition identity for `LowerSet.comap`. -/
@[simp, grind =] theorem comap_comp_apply (g : β →o γ) (f : α →o β) (J : LowerSet γ) :
    comap (g.comp f) J = comap f (comap g J) := rfl

/-- Pointwise dominance `f₁ ≤ f₂` reverses the inclusion order on `LowerSet.comap`. -/
theorem comap_anti {f₁ f₂ : α →o β} (h : f₁ ≤ f₂) : comap f₂ ≤ comap f₁ :=
  fun J _ hx ↦ J.lower (h _) hx

/-- Compatibility of `LowerSet.comap` with `LowerSet.map` along `e : α ≃o β`. -/
@[simp, grind =] theorem comap_coe_orderIso (e : α ≃o β) (J : LowerSet β) :
    comap e.toOrderHom J = LowerSet.map e.symm J := by rw [← LowerSet.symm_map]; rfl
end Preorder
end LowerSet

namespace UpperSet
section Preorder
variable {α β γ : Type*} [Preorder α] [Preorder β] [Preorder γ]

/-- Contravariant complete-lattice pullback `f^# : UpperSet β → UpperSet α` (with `UpperSet`
ordered by reverse inclusion) sending an upper set `V` of `β` to `f ⁻¹' V` along `f : α →o β`. -/
def comap (f : α →o β) : CompleteLatticeHom (UpperSet β) (UpperSet α) where
  toFun V := ⟨f ⁻¹' V, V.upper.preimage f.monotone⟩
  map_sInf' S := by
    have hgc : GaloisConnection
        (fun U : UpperSet α ↦ (⟨{q : β | ∀ p : α, q ≤ f p → p ∈ U},
          fun _ _ hq₁₂ hq₁ p hq₂f ↦ hq₁ p (hq₁₂.trans hq₂f)⟩ : UpperSet β))
        (fun V : UpperSet β ↦ (⟨f ⁻¹' V, V.upper.preimage f.monotone⟩ : UpperSet α)) :=
      fun _ V ↦ ⟨fun h p hp ↦ h hp p le_rfl, fun h _ hq _ hqfp ↦ h (V.upper hqfp hq)⟩
    simpa only [sInf_image] using hgc.u_sInf
  map_sSup' S := by
    have hgc : GaloisConnection
        (fun V : UpperSet β ↦ (⟨f ⁻¹' V, V.upper.preimage f.monotone⟩ : UpperSet α))
        (fun U : UpperSet α ↦ upperClosure (f '' (U : Set α))) :=
      fun _ _ ↦ Set.image_subset_iff.symm.trans le_upperClosure.symm
    simpa only [sSup_image] using hgc.l_sSup

/-- Explicit constructor presentation of `UpperSet.comap`. -/
theorem comap_def (f : α →o β) (V : UpperSet β) :
    comap f V = ⟨f ⁻¹' V, V.upper.preimage f.monotone⟩ := rfl

/-- Underlying carrier set of `UpperSet.comap f V`. -/
@[simp, grind =] theorem coe_comap (f : α →o β) (V : UpperSet β) : (comap f V : Set α) = f ⁻¹' V :=
  rfl

/-- Membership criterion for `UpperSet.comap f V`. -/
@[simp, grind =] theorem mem_comap {f : α →o β} {V : UpperSet β} {x : α} :
    x ∈ comap f V ↔ f x ∈ V := Iff.rfl

/-- Pullback along the identity order homomorphism is the identity on `UpperSet α`. -/
@[simp, grind =] theorem comap_id :
    comap (OrderHom.id : α →o α) = CompleteLatticeHom.id (UpperSet α) := by ext; rfl

/-- Contravariant composition identity `(g ∘ f)^# = f^# ∘ g^#` for `UpperSet.comap`. -/
theorem comap_comp (g : β →o γ) (f : α →o β) :
    comap (g.comp f) = (comap f).comp (comap g) := by ext; rfl

/-- Pointwise contravariant composition identity for `UpperSet.comap`. -/
@[simp, grind =] theorem comap_comp_apply (g : β →o γ) (f : α →o β) (V : UpperSet γ) :
    comap (g.comp f) V = comap f (comap g V) := rfl

/-- Pointwise dominance `f₁ ≤ f₂` reverses the reverse-inclusion order on `UpperSet.comap`. -/
theorem comap_anti {f₁ f₂ : α →o β} (h : f₁ ≤ f₂) : comap f₂ ≤ comap f₁ :=
  fun V _ hx ↦ V.upper (h _) hx

/-- Compatibility of `UpperSet.comap` with `UpperSet.map` along `e : α ≃o β`. -/
@[simp, grind =] theorem comap_coe_orderIso (e : α ≃o β) (V : UpperSet β) :
    comap e.toOrderHom V = UpperSet.map e.symm V := by rw [← UpperSet.symm_map]; rfl

/-- Set complementation intertwines `UpperSet.comap` and `LowerSet.comap`. -/
@[simp, grind =] theorem compl_comap (f : α →o β) (V : UpperSet β) :
    (comap f V).compl = LowerSet.comap f V.compl := rfl
end Preorder
end UpperSet

namespace LowerSet
section Preorder
variable {α β : Type*} [Preorder α] [Preorder β]

/-- Set complementation intertwines `LowerSet.comap` and `UpperSet.comap`. -/
@[simp, grind =] theorem compl_comap (f : α →o β) (J : LowerSet β) :
    (comap f J).compl = UpperSet.comap f J.compl := rfl

/-- Surjectivity criterion for `LowerSet.comap`: `f^* : LowerSet β → LowerSet α` is surjective if
and only if `f` is order-reflecting (`∀ x y, f x ≤ f y → x ≤ y`). -/
theorem comap_surjective_iff {f : α →o β} :
    Function.Surjective (comap f) ↔ ∀ ⦃x y : α⦄, f x ≤ f y → x ≤ y := by
  refine ⟨fun hsurj x y hfxy ↦ ?_, fun hrefl I ↦ ⟨lowerClosure (f '' (I : Set α)), ?_⟩⟩
  · obtain ⟨J, hJ⟩ := hsurj (LowerSet.Iic y)
    have hy : y ∈ comap f J := by rw [hJ]; exact LowerSet.mem_Iic_iff.mpr le_rfl
    have hfx : x ∈ comap f J := J.lower hfxy hy
    rwa [hJ, LowerSet.mem_Iic_iff] at hfx
  · ext x; simp only [SetLike.mem_coe, mem_comap, mem_lowerClosure, Set.mem_image]
    exact ⟨fun ⟨_, ⟨y, hy, rfl⟩, hfxy⟩ ↦ I.lower (hrefl hfxy) hy,
      fun hx ↦ ⟨f x, ⟨x, hx, rfl⟩, le_rfl⟩⟩

/-- Surjectivity criterion for `UpperSet.comap`: `f^# : UpperSet β → UpperSet α` is surjective if
and only if `f` is order-reflecting (`∀ x y, f x ≤ f y → x ≤ y`). -/
theorem _root_.UpperSet.comap_surjective_iff {f : α →o β} :
    Function.Surjective (UpperSet.comap f) ↔ ∀ ⦃x y : α⦄, f x ≤ f y → x ≤ y := by
  rw [← LowerSet.comap_surjective_iff]
  refine ⟨fun h I ↦ ?_, fun h U ↦ ?_⟩
  · obtain ⟨V, hV⟩ := h I.compl; exact ⟨V.compl, by rw [← UpperSet.compl_comap, hV, compl_compl]⟩
  · obtain ⟨J, hJ⟩ := h U.compl; exact ⟨J.compl, by rw [← compl_comap, hJ, UpperSet.compl_compl]⟩

/-- Three-way equivalence (`List.TFAE`) between surjectivity of `LowerSet.comap f`, surjectivity
of `UpperSet.comap f`, and order-reflection of `f`. -/
theorem comap_surjective_tfae (f : α →o β) :
    List.TFAE [Function.Surjective (comap f), Function.Surjective (UpperSet.comap f),
      ∀ ⦃x y : α⦄, f x ≤ f y → x ≤ y] := by
  tfae_have 1 ↔ 3 := LowerSet.comap_surjective_iff
  tfae_have 2 ↔ 3 := UpperSet.comap_surjective_iff
  tfae_finish

/-- Preorder injectivity criterion for `LowerSet.comap`: `f^* : LowerSet β → LowerSet α` is
injective if and only if `f` is order-essentially surjective (`∀ q, ∃ p, f p ≤ q ∧ q ≤ f p`). -/
theorem comap_injective_iff_exists_antisymmRel {f : α →o β} :
    Function.Injective (comap f) ↔ ∀ q : β, ∃ p : α, f p ≤ q ∧ q ≤ f p := by
  refine ⟨fun hinj q ↦ ?_, fun hsurj J₁ J₂ hJ ↦ ?_⟩
  · let J₁ : LowerSet β := LowerSet.Iic q
    let J₂ : LowerSet β := ⟨{y : β | y ≤ q ∧ ¬ q ≤ y},
      fun _ _ hzy hy ↦ ⟨hzy.trans hy.1, fun hqz ↦ hy.2 (hqz.trans hzy)⟩⟩
    have hne : J₁ ≠ J₂ := fun h ↦ ((h ▸ LowerSet.mem_Iic_iff.mpr le_rfl : q ∈ J₂)).2 le_rfl
    by_contra! hno; refine hne (hinj ?_); ext p
    exact ⟨fun hfp ↦ ⟨hfp, hno p hfp⟩, fun h ↦ h.1⟩
  · ext q; obtain ⟨p, hfpq, hqfp⟩ := hsurj q
    have hp : p ∈ comap f J₁ ↔ p ∈ comap f J₂ := by rw [hJ]
    exact ⟨fun hq ↦ J₂.lower hqfp (hp.mp (J₁.lower hfpq hq)),
      fun hq ↦ J₁.lower hqfp (hp.mpr (J₂.lower hfpq hq))⟩

/-- Preorder injectivity criterion for `UpperSet.comap`: `f^# : UpperSet β → UpperSet α` is
injective if and only if `f` is order-essentially surjective (`∀ q, ∃ p, f p ≤ q ∧ q ≤ f p`). -/
theorem _root_.UpperSet.comap_injective_iff_exists_antisymmRel {f : α →o β} :
    Function.Injective (UpperSet.comap f) ↔ ∀ q : β, ∃ p : α, f p ≤ q ∧ q ≤ f p := by
  rw [← LowerSet.comap_injective_iff_exists_antisymmRel]
  refine ⟨fun hinj J₁ J₂ hJ ↦ ?_, fun hinj V₁ V₂ hV ↦ ?_⟩
  · have hV : UpperSet.comap f J₁.compl = UpperSet.comap f J₂.compl := by
      rw [← compl_comap, ← compl_comap, hJ]
    simpa only [compl_compl] using congrArg UpperSet.compl (hinj hV)
  · have hJ : comap f V₁.compl = comap f V₂.compl := by
      rw [← UpperSet.compl_comap, ← UpperSet.compl_comap, hV]
    simpa only [UpperSet.compl_compl] using congrArg LowerSet.compl (hinj hJ)

/-- Three-way equivalence (`List.TFAE`) between injectivity of `LowerSet.comap f`, injectivity of
`UpperSet.comap f`, and order-essential surjectivity of `f`. -/
theorem comap_injective_tfae (f : α →o β) :
    List.TFAE [Function.Injective (comap f), Function.Injective (UpperSet.comap f),
      ∀ q : β, ∃ p : α, f p ≤ q ∧ q ≤ f p] := by
  tfae_have 1 ↔ 3 := LowerSet.comap_injective_iff_exists_antisymmRel
  tfae_have 2 ↔ 3 := UpperSet.comap_injective_iff_exists_antisymmRel
  tfae_finish
end Preorder

section PartialOrderCodomain
variable {α β : Type*} [Preorder α] [PartialOrder β]

/-- On a partially ordered target `β`, `LowerSet.comap f` is injective iff `f` is surjective. -/
theorem comap_injective_iff {f : α →o β} :
    Function.Injective (comap f) ↔ Function.Surjective f := by
  rw [LowerSet.comap_injective_iff_exists_antisymmRel]
  exact forall_congr' fun _ ↦ exists_congr fun _ ↦
    ⟨fun h ↦ le_antisymm h.1 h.2, fun h ↦ ⟨h.le, h.ge⟩⟩

/-- On a partially ordered target `β`, `UpperSet.comap f` is injective iff `f` is surjective. -/
theorem _root_.UpperSet.comap_injective_iff {f : α →o β} :
    Function.Injective (UpperSet.comap f) ↔ Function.Surjective f := by
  rw [UpperSet.comap_injective_iff_exists_antisymmRel]
  exact forall_congr' fun _ ↦ exists_congr fun _ ↦
    ⟨fun h ↦ le_antisymm h.1 h.2, fun h ↦ ⟨h.le, h.ge⟩⟩
end PartialOrderCodomain

/-! ### Left and right Kan extensions and triple Galois adjunctions -/

section KanExtensions
variable {α β γ : Type*} [Preorder α] [Preorder β] [Preorder γ]

/-- Existential lower-set pushforward (left Kan extension) `f_! : sSupHom (LowerSet α) (LowerSet β)`
sending `I` to `lowerClosure (f '' I)`. -/
def existsMap (f : α →o β) : sSupHom (LowerSet α) (LowerSet β) where
  toFun I := lowerClosure (f '' I)
  map_sSup' S := by
    have hgc : GaloisConnection (fun I : LowerSet α ↦ lowerClosure (f '' (I : Set α)))
        (comap f) := fun _ _ ↦ lowerClosure_le.trans Set.image_subset_iff
    simpa only [sSup_image] using hgc.l_sSup

/-- Explicit formula for `LowerSet.existsMap`. -/
theorem existsMap_def (f : α →o β) (I : LowerSet α) :
    existsMap f I = lowerClosure (f '' (I : Set α)) := rfl

/-- Membership criterion for `LowerSet.existsMap f I`. -/
@[simp, grind =] theorem mem_existsMap {f : α →o β} {I : LowerSet α} {q : β} :
    q ∈ existsMap f I ↔ ∃ p ∈ I, q ≤ f p := by
  change q ∈ lowerClosure (f '' (I : Set α)) ↔ _; simp

/-- Universal lower-set pushforward (right Kan extension) `f_* : sInfHom (LowerSet α) (LowerSet β)`
sending `I` to `{q : β | ∀ p : α, f p ≤ q → p ∈ I}`. -/
def forallMap (f : α →o β) : sInfHom (LowerSet α) (LowerSet β) where
  toFun I := ⟨{q : β | ∀ p : α, f p ≤ q → p ∈ I},
    fun _ _ hq₁₂ hq₂ p hfp ↦ hq₂ p (hfp.trans hq₁₂)⟩
  map_sInf' S := by
    have hgc : GaloisConnection (comap f)
        (fun I : LowerSet α ↦ (⟨{q : β | ∀ p : α, f p ≤ q → p ∈ I},
          fun _ _ hq₁₂ hq₂ p hfp ↦ hq₂ p (hfp.trans hq₁₂)⟩ : LowerSet β)) :=
      fun J _ ↦ ⟨fun h _ hq _ hfp ↦ h (J.lower hfp hq), fun h p hp ↦ h hp p le_rfl⟩
    simpa only [sInf_image] using hgc.u_sInf

/-- Explicit constructor presentation of `LowerSet.forallMap`. -/
theorem forallMap_def (f : α →o β) (I : LowerSet α) :
    forallMap f I = ⟨{q : β | ∀ p : α, f p ≤ q → p ∈ I},
      fun _ _ hq₁₂ hq₂ p hfp ↦ hq₂ p (hfp.trans hq₁₂)⟩ := rfl

/-- Underlying carrier set of `LowerSet.forallMap`. -/
@[simp, grind =] theorem coe_forallMap (f : α →o β) (I : LowerSet α) :
    (forallMap f I : Set β) = {q : β | ∀ p : α, f p ≤ q → p ∈ I} := rfl

/-- Membership criterion for `LowerSet.forallMap f I`. -/
@[simp, grind =] theorem mem_forallMap {f : α →o β} {I : LowerSet α} {q : β} :
    q ∈ forallMap f I ↔ ∀ p : α, f p ≤ q → p ∈ I := Iff.rfl

/-- Left Galois connection `f_! ⊣ f^*` between `LowerSet.existsMap` and `LowerSet.comap`. -/
theorem gc_existsMap_comap (f : α →o β) : GaloisConnection (existsMap f) (comap f) :=
  fun _ _ ↦ lowerClosure_le.trans Set.image_subset_iff

/-- Right Galois connection `f^* ⊣ f_*` between `LowerSet.comap` and `LowerSet.forallMap`. -/
theorem gc_comap_forallMap (f : α →o β) : GaloisConnection (comap f) (forallMap f) :=
  fun J _ ↦ ⟨fun h _ hq _ hfp ↦ h (J.lower hfp hq), fun h p hp ↦ h hp p le_rfl⟩

/-- Existential pushforward along the identity is the identity on `LowerSet α`. -/
@[simp, grind =] theorem existsMap_id :
    existsMap (OrderHom.id : α →o α) = sSupHom.id (LowerSet α) := by
  ext I x; simp only [SetLike.mem_coe, mem_existsMap, sSupHom.id_apply]
  exact ⟨fun ⟨p, hp, hxp⟩ ↦ I.lower hxp hp, fun hx ↦ ⟨x, hx, le_rfl⟩⟩

/-- Covariant composition identity `(g ∘ f)_! = g_! ∘ f_!` for `LowerSet.existsMap`. -/
theorem existsMap_comp (g : β →o γ) (f : α →o β) :
    existsMap (g.comp f) = (existsMap g).comp (existsMap f) := by
  ext I r; simp only [SetLike.mem_coe, mem_existsMap, sSupHom.comp_apply]
  exact ⟨fun ⟨p, hp, hrg⟩ ↦ ⟨f p, ⟨p, hp, le_rfl⟩, hrg⟩,
    fun ⟨_, ⟨p, hp, hqf⟩, hrg⟩ ↦ ⟨p, hp, hrg.trans (g.monotone hqf)⟩⟩

/-- Pointwise covariant composition identity for `LowerSet.existsMap`. -/
@[simp, grind =] theorem existsMap_comp_apply (g : β →o γ) (f : α →o β) (I : LowerSet α) :
    existsMap (g.comp f) I = existsMap g (existsMap f I) := by
  rw [existsMap_comp, sSupHom.comp_apply]

/-- Universal pushforward along the identity is the identity on `LowerSet α`. -/
@[simp, grind =] theorem forallMap_id :
    forallMap (OrderHom.id : α →o α) = sInfHom.id (LowerSet α) := by
  ext I x; simp only [SetLike.mem_coe, mem_forallMap, sInfHom.id_apply]
  exact ⟨fun h ↦ h x le_rfl, fun hx _ hpx ↦ I.lower hpx hx⟩

/-- Covariant composition identity `(g ∘ f)_* = g_* ∘ f_*` for `LowerSet.forallMap`. -/
theorem forallMap_comp (g : β →o γ) (f : α →o β) :
    forallMap (g.comp f) = (forallMap g).comp (forallMap f) := by
  ext I r; simp only [SetLike.mem_coe, mem_forallMap, sInfHom.comp_apply]
  exact ⟨fun h q hqr p hfp ↦ h p ((g.monotone hfp).trans hqr), fun h p hgf ↦ h (f p) hgf p le_rfl⟩

/-- Pointwise covariant composition identity for `LowerSet.forallMap`. -/
@[simp, grind =] theorem forallMap_comp_apply (g : β →o γ) (f : α →o β) (I : LowerSet α) :
    forallMap (g.comp f) I = forallMap g (forallMap f I) := by
  rw [forallMap_comp, sInfHom.comp_apply]

/-- Existential pushforward maps principal lower cones to principal lower cones:
`f_! (↓ p) = ↓ f(p)`. -/
@[simp, grind =] theorem existsMap_Iic (f : α →o β) (p : α) :
    existsMap f (LowerSet.Iic p) = LowerSet.Iic (f p) := by
  ext q; simp only [SetLike.mem_coe, mem_existsMap, LowerSet.mem_Iic_iff]
  exact ⟨fun ⟨x, hxp, hqfx⟩ ↦ hqfx.trans (f.monotone hxp), fun hq ↦ ⟨p, le_rfl, hq⟩⟩
end KanExtensions
end LowerSet

namespace UpperSet
section KanExtensions
variable {α β γ : Type*} [Preorder α] [Preorder β] [Preorder γ]

/-- Universal upper-set pushforward `f_∀ : sSupHom (UpperSet α) (UpperSet β)` (preserving arbitrary
suprema, i.e., arbitrary intersections, under reverse inclusion) sending `U` to
`{q : β | ∀ p : α, q ≤ f p → p ∈ U}`. -/
def forallMap (f : α →o β) : sSupHom (UpperSet α) (UpperSet β) where
  toFun U := ⟨{q : β | ∀ p : α, q ≤ f p → p ∈ U},
    fun _ _ hq₁₂ hq₁ p hq₂f ↦ hq₁ p (hq₁₂.trans hq₂f)⟩
  map_sSup' S := by
    have hgc : GaloisConnection
        (fun U : UpperSet α ↦ (⟨{q : β | ∀ p : α, q ≤ f p → p ∈ U},
          fun _ _ hq₁₂ hq₁ p hq₂f ↦ hq₁ p (hq₁₂.trans hq₂f)⟩ : UpperSet β))
        (comap f) :=
      fun _ V ↦ ⟨fun h p hp ↦ h hp p le_rfl, fun h _ hq _ hqfp ↦ h (V.upper hqfp hq)⟩
    simpa only [sSup_image] using hgc.l_sSup

/-- Explicit constructor presentation of `UpperSet.forallMap`. -/
theorem forallMap_def (f : α →o β) (U : UpperSet α) :
    forallMap f U = ⟨{q : β | ∀ p : α, q ≤ f p → p ∈ U},
      fun _ _ hq₁₂ hq₁ p hq₂f ↦ hq₁ p (hq₁₂.trans hq₂f)⟩ := rfl

/-- Underlying carrier set of `UpperSet.forallMap`. -/
@[simp, grind =] theorem coe_forallMap (f : α →o β) (U : UpperSet α) :
    (forallMap f U : Set β) = {q : β | ∀ p : α, q ≤ f p → p ∈ U} := rfl

/-- Membership criterion for `UpperSet.forallMap f U`. -/
@[simp, grind =] theorem mem_forallMap {f : α →o β} {U : UpperSet α} {q : β} :
    q ∈ forallMap f U ↔ ∀ p : α, q ≤ f p → p ∈ U := Iff.rfl

/-- Existential upper-set pushforward `f_∃ : sInfHom (UpperSet α) (UpperSet β)` (preserving
arbitrary infima, i.e., arbitrary unions, under reverse inclusion) sending `U` to
`upperClosure (f '' U)`. -/
def existsMap (f : α →o β) : sInfHom (UpperSet α) (UpperSet β) where
  toFun U := upperClosure (f '' U)
  map_sInf' S := by
    have hgc : GaloisConnection (comap f)
        (fun U : UpperSet α ↦ upperClosure (f '' (U : Set α))) :=
      fun _ _ ↦ Set.image_subset_iff.symm.trans le_upperClosure.symm
    simpa only [sInf_image] using hgc.u_sInf

/-- Explicit formula for `UpperSet.existsMap`. -/
theorem existsMap_def (f : α →o β) (U : UpperSet α) :
    existsMap f U = upperClosure (f '' (U : Set α)) := rfl

/-- Membership criterion for `UpperSet.existsMap f U`. -/
@[simp, grind =] theorem mem_existsMap {f : α →o β} {U : UpperSet α} {q : β} :
    q ∈ existsMap f U ↔ ∃ p ∈ U, f p ≤ q := by
  change q ∈ upperClosure (f '' (U : Set α)) ↔ _; simp

/-- Left Galois connection `f_∀ ⊣ f^#` on `UpperSet` (ordered by reverse inclusion). -/
theorem gc_forallMap_comap (f : α →o β) : GaloisConnection (forallMap f) (comap f) :=
  fun _ V ↦ ⟨fun h p hp ↦ h hp p le_rfl, fun h _ hq _ hqfp ↦ h (V.upper hqfp hq)⟩

/-- Right Galois connection `f^# ⊣ f_∃` on `UpperSet` (ordered by reverse inclusion). -/
theorem gc_comap_existsMap (f : α →o β) : GaloisConnection (comap f) (existsMap f) :=
  fun _ _ ↦ Set.image_subset_iff.symm.trans le_upperClosure.symm

/-- Universal pushforward along the identity is the identity on `UpperSet α`. -/
@[simp, grind =] theorem forallMap_id :
    forallMap (OrderHom.id : α →o α) = sSupHom.id (UpperSet α) := by
  ext U x; simp only [SetLike.mem_coe, mem_forallMap, sSupHom.id_apply]
  exact ⟨fun h ↦ h x le_rfl, fun hx _ hxp ↦ U.upper hxp hx⟩

/-- Covariant composition identity `(g ∘ f)_∀ = g_∀ ∘ f_∀` for `UpperSet.forallMap`. -/
theorem forallMap_comp (g : β →o γ) (f : α →o β) :
    forallMap (g.comp f) = (forallMap g).comp (forallMap f) := by
  ext U r; simp only [SetLike.mem_coe, mem_forallMap, sSupHom.comp_apply]
  exact ⟨fun h q hrq p hqf ↦ h p (hrq.trans (g.monotone hqf)), fun h p hrgf ↦ h (f p) hrgf p le_rfl⟩

/-- Pointwise covariant composition identity for `UpperSet.forallMap`. -/
@[simp, grind =] theorem forallMap_comp_apply (g : β →o γ) (f : α →o β) (U : UpperSet α) :
    forallMap (g.comp f) U = forallMap g (forallMap f U) := by
  rw [forallMap_comp, sSupHom.comp_apply]

/-- Existential pushforward along the identity is the identity on `UpperSet α`. -/
@[simp, grind =] theorem existsMap_id :
    existsMap (OrderHom.id : α →o α) = sInfHom.id (UpperSet α) := by
  ext U x; simp only [SetLike.mem_coe, mem_existsMap, sInfHom.id_apply]
  exact ⟨fun ⟨p, hp, hpx⟩ ↦ U.upper hpx hp, fun hx ↦ ⟨x, hx, le_rfl⟩⟩

/-- Covariant composition identity `(g ∘ f)_∃ = g_∃ ∘ f_∃` for `UpperSet.existsMap`. -/
theorem existsMap_comp (g : β →o γ) (f : α →o β) :
    existsMap (g.comp f) = (existsMap g).comp (existsMap f) := by
  ext U r; simp only [SetLike.mem_coe, mem_existsMap, sInfHom.comp_apply]
  exact ⟨fun ⟨p, hp, hgfr⟩ ↦ ⟨f p, ⟨p, hp, le_rfl⟩, hgfr⟩,
    fun ⟨_, ⟨p, hp, hfpq⟩, hgqr⟩ ↦ ⟨p, hp, (g.monotone hfpq).trans hgqr⟩⟩

/-- Pointwise covariant composition identity for `UpperSet.existsMap`. -/
@[simp, grind =] theorem existsMap_comp_apply (g : β →o γ) (f : α →o β) (U : UpperSet α) :
    existsMap (g.comp f) U = existsMap g (existsMap f U) := by
  rw [existsMap_comp, sInfHom.comp_apply]

/-- Existential upper pushforward maps principal upper cones to principal upper cones:
`f_∃ (↑ p) = ↑ f(p)`. -/
@[simp, grind =] theorem existsMap_Ici (f : α →o β) (p : α) :
    existsMap f (UpperSet.Ici p) = UpperSet.Ici (f p) := by
  ext q; simp only [SetLike.mem_coe, mem_existsMap, UpperSet.mem_Ici_iff]
  exact ⟨fun ⟨x, hpx, hfxq⟩ ↦ (f.monotone hpx).trans hfxq, fun hq ↦ ⟨p, le_rfl, hq⟩⟩

/-- De Morgan complementation duality `(f_∃ U)^c = f_* (U^c)` between `UpperSet.existsMap` and
`LowerSet.forallMap`. -/
@[simp, grind =] theorem compl_existsMap (f : α →o β) (U : UpperSet α) :
    (existsMap f U).compl = LowerSet.forallMap f U.compl := by
  ext q; simp only [SetLike.mem_coe, mem_compl_iff, mem_existsMap, LowerSet.mem_forallMap]; push Not
  exact ⟨fun h p hfpq hpU ↦ h p hpU hfpq, fun h p hpU hfpq ↦ h p hfpq hpU⟩

/-- De Morgan complementation duality `(f_∀ U)^c = f_! (U^c)` between `UpperSet.forallMap` and
`LowerSet.existsMap`. -/
@[simp, grind =] theorem compl_forallMap (f : α →o β) (U : UpperSet α) :
    (forallMap f U).compl = LowerSet.existsMap f U.compl := by
  ext q; simp only [SetLike.mem_coe, mem_compl_iff, mem_forallMap, LowerSet.mem_existsMap]; push Not
  exact ⟨fun ⟨p, hqfp, hpU⟩ ↦ ⟨p, hpU, hqfp⟩, fun ⟨p, hpU, hqfp⟩ ↦ ⟨p, hqfp, hpU⟩⟩
end KanExtensions
end UpperSet

namespace LowerSet
section Retractions
variable {α β : Type*} [Preorder α] [Preorder β]

/-- Dual De Morgan complementation identity `(f_! I)^c = f_∀ (I^c)` on `LowerSet`. -/
@[simp, grind =] theorem compl_existsMap (f : α →o β) (I : LowerSet α) :
    (existsMap f I).compl = UpperSet.forallMap f I.compl := by
  simpa only [compl_compl, UpperSet.compl_compl] using
    congrArg LowerSet.compl (UpperSet.compl_forallMap f I.compl).symm

/-- Dual De Morgan complementation identity `(f_* I)^c = f_∃ (I^c)` on `LowerSet`. -/
@[simp, grind =] theorem compl_forallMap (f : α →o β) (I : LowerSet α) :
    (forallMap f I).compl = UpperSet.existsMap f I.compl := by
  simpa only [compl_compl, UpperSet.compl_compl] using
    congrArg LowerSet.compl (UpperSet.compl_existsMap f I.compl).symm

/-- When `f : α →o β` is order-reflecting, `f^* ∘ f_! = id` on `LowerSet α`. -/
theorem comap_existsMap_of_le_imp_le {f : α →o β} (hf : ∀ ⦃x y : α⦄, f x ≤ f y → x ≤ y)
    (I : LowerSet α) : comap f (existsMap f I) = I := by
  ext x; simp only [SetLike.mem_coe, mem_comap, mem_existsMap]
  exact ⟨fun ⟨p, hp, hfxp⟩ ↦ I.lower (hf hfxp) hp, fun hx ↦ ⟨x, hx, le_rfl⟩⟩

/-- When `f : α →o β` is order-reflecting, `f^* ∘ f_* = id` on `LowerSet α`. -/
theorem comap_forallMap_of_le_imp_le {f : α →o β} (hf : ∀ ⦃x y : α⦄, f x ≤ f y → x ≤ y)
    (I : LowerSet α) : comap f (forallMap f I) = I := by
  ext x; simp only [SetLike.mem_coe, mem_comap, mem_forallMap]
  exact ⟨fun h ↦ h x le_rfl, fun hx p hfp ↦ I.lower (hf hfp) hx⟩

/-- For an order embedding `e : α ↪o β`, `e^* ∘ e_! = id` on `LowerSet α`. -/
@[simp, grind =] theorem comap_existsMap_orderEmbedding (e : α ↪o β) (I : LowerSet α) :
    comap e.toOrderHom (existsMap e.toOrderHom I) = I :=
  comap_existsMap_of_le_imp_le (fun _ _ h ↦ e.le_iff_le.mp h) I

/-- For an order embedding `e : α ↪o β`, `e^* ∘ e_* = id` on `LowerSet α`. -/
@[simp, grind =] theorem comap_forallMap_orderEmbedding (e : α ↪o β) (I : LowerSet α) :
    comap e.toOrderHom (forallMap e.toOrderHom I) = I :=
  comap_forallMap_of_le_imp_le (fun _ _ h ↦ e.le_iff_le.mp h) I

/-- `GaloisCoinsertion` between `LowerSet.existsMap f` and `LowerSet.comap f` for order-reflecting
`f`. -/
def gciExistsMapComap {f : α →o β} (hf : ∀ ⦃x y : α⦄, f x ≤ f y → x ≤ y) :
    GaloisCoinsertion (existsMap f) (comap f) :=
  (gc_existsMap_comap f).toGaloisCoinsertion fun I ↦ (comap_existsMap_of_le_imp_le hf I).le

/-- `GaloisInsertion` between `LowerSet.comap f` and `LowerSet.forallMap f` for order-reflecting
`f`. -/
def giComapForallMap {f : α →o β} (hf : ∀ ⦃x y : α⦄, f x ≤ f y → x ≤ y) :
    GaloisInsertion (comap f) (forallMap f) :=
  (gc_comap_forallMap f).toGaloisInsertion fun I ↦ (comap_forallMap_of_le_imp_le hf I).ge
end Retractions
end LowerSet

namespace UpperSet
section Retractions
variable {α β : Type*} [Preorder α] [Preorder β]

/-- When `f : α →o β` is order-reflecting, `f^# ∘ f_∀ = id` on `UpperSet α`. -/
theorem comap_forallMap_of_le_imp_le {f : α →o β} (hf : ∀ ⦃x y : α⦄, f x ≤ f y → x ≤ y)
    (U : UpperSet α) : comap f (forallMap f U) = U := by
  have h : (comap f (forallMap f U)).compl = U.compl := by
    rw [compl_comap, compl_forallMap, LowerSet.comap_existsMap_of_le_imp_le hf]
  simpa only [compl_compl] using congrArg LowerSet.compl h

/-- When `f : α →o β` is order-reflecting, `f^# ∘ f_∃ = id` on `UpperSet α`. -/
theorem comap_existsMap_of_le_imp_le {f : α →o β} (hf : ∀ ⦃x y : α⦄, f x ≤ f y → x ≤ y)
    (U : UpperSet α) : comap f (existsMap f U) = U := by
  have h : (comap f (existsMap f U)).compl = U.compl := by
    rw [compl_comap, compl_existsMap, LowerSet.comap_forallMap_of_le_imp_le hf]
  simpa only [compl_compl] using congrArg LowerSet.compl h

/-- For an order embedding `e : α ↪o β`, `e^# ∘ e_∀ = id` on `UpperSet α`. -/
@[simp, grind =] theorem comap_forallMap_orderEmbedding (e : α ↪o β) (U : UpperSet α) :
    comap e.toOrderHom (forallMap e.toOrderHom U) = U :=
  comap_forallMap_of_le_imp_le (fun _ _ h ↦ e.le_iff_le.mp h) U

/-- For an order embedding `e : α ↪o β`, `e^# ∘ e_∃ = id` on `UpperSet α`. -/
@[simp, grind =] theorem comap_existsMap_orderEmbedding (e : α ↪o β) (U : UpperSet α) :
    comap e.toOrderHom (existsMap e.toOrderHom U) = U :=
  comap_existsMap_of_le_imp_le (fun _ _ h ↦ e.le_iff_le.mp h) U

/-- `GaloisCoinsertion` between `UpperSet.forallMap f` and `UpperSet.comap f` for order-reflecting
`f`. -/
def gciForallMapComap {f : α →o β} (hf : ∀ ⦃x y : α⦄, f x ≤ f y → x ≤ y) :
    GaloisCoinsertion (forallMap f) (comap f) :=
  (gc_forallMap_comap f).toGaloisCoinsertion fun U ↦ (comap_forallMap_of_le_imp_le hf U).le

/-- `GaloisInsertion` between `UpperSet.comap f` and `UpperSet.existsMap f` for order-reflecting
`f`. -/
def giComapExistsMap {f : α →o β} (hf : ∀ ⦃x y : α⦄, f x ≤ f y → x ≤ y) :
    GaloisInsertion (comap f) (existsMap f) :=
  (gc_comap_existsMap f).toGaloisInsertion fun U ↦ (comap_existsMap_of_le_imp_le hf U).ge
end Retractions
end UpperSet

/-! ### Free complete join-completion and meet-completion universal properties -/

namespace LowerSet
section FreeJoinCompletion
variable {α : Type*} [Preorder α] {L : Type*} [CompleteLattice L]

/-- Covariant principal lower-cone monotone map `p ↦ ↓ p` from `α` to `LowerSet α`. -/
def iicOrderHom : α →o LowerSet α where
  toFun := LowerSet.Iic
  monotone' _ _ hab := LowerSet.coe_subset_coe.mp (Set.Iic_subset_Iic.mpr hab)

/-- Explicit constructor formula for `LowerSet.iicOrderHom`. -/
theorem iicOrderHom_def :
    (iicOrderHom : α →o LowerSet α) =
      ⟨LowerSet.Iic, fun _ _ hab ↦ LowerSet.coe_subset_coe.mp (Set.Iic_subset_Iic.mpr hab)⟩ := rfl

/-- Coercion of `LowerSet.iicOrderHom` to a function is `LowerSet.Iic`. -/
@[simp, grind =] theorem coe_iicOrderHom : ⇑(iicOrderHom : α →o LowerSet α) = LowerSet.Iic := rfl

/-- Evaluation of `LowerSet.iicOrderHom` at `p : α`. -/
@[simp, grind =] theorem iicOrderHom_apply (p : α) : iicOrderHom p = LowerSet.Iic p := rfl

/-- Canonical `sSup`-preserving Kan lift `Φ_g : sSupHom (LowerSet α) L` of `g : α →o L`, sending
`I` to `sSup (g '' I) = ⨆ p ∈ I, g p`. -/
def liftSup (g : α →o L) : sSupHom (LowerSet α) L where
  toFun I := sSup (g '' (I : Set α))
  map_sSup' S := by
    have hgc : GaloisConnection (fun I : LowerSet α ↦ sSup (g '' (I : Set α)))
        (fun x : L ↦ (⟨{p : α | g p ≤ x}, fun _ _ hp₁₂ hp₂ ↦ (g.monotone hp₁₂).trans hp₂⟩ :
          LowerSet α)) :=
      fun _ _ ↦ sSup_le_iff.trans Set.forall_mem_image
    simpa only [sSup_image] using hgc.l_sSup

/-- Explicit evaluation formula `liftSup g I = sSup (g '' I)` for `LowerSet.liftSup`. -/
theorem liftSup_def (g : α →o L) (I : LowerSet α) : liftSup g I = sSup (g '' (I : Set α)) := rfl

/-- Indexed supremum formula for `LowerSet.liftSup g I`. -/
@[grind =] theorem liftSup_apply (g : α →o L) (I : LowerSet α) :
    liftSup g I = ⨆ p ∈ I, g p := by
  change sSup (g '' (I : Set α)) = ⨆ p ∈ I, g p; rw [sSup_image]; rfl

/-- Monotone nerve `N_g : L →o LowerSet α` of `g : α →o L`, sending `x : L` to
`{p : α | g p ≤ x}`. -/
def nerve (g : α →o L) : L →o LowerSet α where
  toFun x := ⟨{p : α | g p ≤ x}, fun _ _ hp₁₂ hp₂ ↦ (g.monotone hp₁₂).trans hp₂⟩
  monotone' _ _ hxy _ hp := hp.trans hxy

/-- Explicit constructor presentation of `LowerSet.nerve`. -/
theorem nerve_def (g : α →o L) (x : L) :
    nerve g x = ⟨{p : α | g p ≤ x}, fun _ _ hp₁₂ hp₂ ↦ (g.monotone hp₁₂).trans hp₂⟩ := rfl

/-- Underlying carrier set of `LowerSet.nerve`. -/
@[simp, grind =] theorem coe_nerve (g : α →o L) (x : L) : (nerve g x : Set α) = {p : α | g p ≤ x} :=
  rfl

/-- Membership criterion for `LowerSet.nerve g x`. -/
@[simp, grind =] theorem mem_nerve {g : α →o L} {x : L} {p : α} : p ∈ nerve g x ↔ g p ≤ x :=
  Iff.rfl

/-- Galois connection `Φ_g ⊣ N_g` between `LowerSet.liftSup g` and `LowerSet.nerve g`. -/
theorem gc_liftSup_nerve (g : α →o L) : GaloisConnection (liftSup g) (nerve g) :=
  fun _ _ ↦ sSup_le_iff.trans Set.forall_mem_image

/-- `LowerSet.liftSup g` extends `g` along principal lower cones `LowerSet.Iic`. -/
@[simp, grind =] theorem liftSup_Iic (g : α →o L) (p : α) : liftSup g (LowerSet.Iic p) = g p := by
  apply le_antisymm
  · exact sSup_le <| Set.forall_mem_image.mpr fun _ hq ↦ g.monotone hq
  · exact le_sSup ⟨p, LowerSet.mem_Iic_iff.mpr le_rfl, rfl⟩

/-- Two `sSup`-preserving homomorphisms out of `LowerSet α` are equal when they agree on all
principal lower cones `LowerSet.Iic p`. -/
theorem sSupHom_ext_Iic {Φ₁ Φ₂ : sSupHom (LowerSet α) L}
    (h : ∀ p : α, Φ₁ (LowerSet.Iic p) = Φ₂ (LowerSet.Iic p)) : Φ₁ = Φ₂ := by
  ext I
  have hI : I = sSup (LowerSet.Iic '' (I : Set α)) := by
    rw [sSup_image]; exact ((LowerSet.iSup_Iic (I : Set α)).trans I.lowerClosure).symm
  rw [hI, map_sSup, map_sSup, Set.image_image, Set.image_image]
  congr 1; ext; simp only [Set.mem_image]
  exact exists_congr fun p ↦ and_congr_right fun _ ↦ by rw [h p]

/-- Universal property of `LowerSet α` as the free complete join-completion of a preorder `α`:
`g ↦ liftSup g` is an order isomorphism `(α →o L) ≃o sSupHom (LowerSet α) L` with inverse
`Φ ↦ Φ ∘ LowerSet.Iic`. -/
def sSupHomOrderIso : (α →o L) ≃o sSupHom (LowerSet α) L where
  toFun := liftSup
  invFun Φ := ⟨fun p ↦ Φ (LowerSet.Iic p), fun _ _ hab ↦
    OrderHomClass.mono Φ (iicOrderHom.monotone hab)⟩
  left_inv g := by ext p; exact liftSup_Iic g p
  right_inv Φ := sSupHom_ext_Iic fun p ↦ liftSup_Iic _ p
  map_rel_iff' {g₁ g₂} := by
    refine ⟨fun h p ↦ ?_, fun h I ↦ ?_⟩
    · have hp : liftSup g₁ (LowerSet.Iic p) ≤ liftSup g₂ (LowerSet.Iic p) := h (LowerSet.Iic p)
      rwa [liftSup_Iic, liftSup_Iic] at hp
    · exact sSup_le <| Set.forall_mem_image.mpr fun p hp ↦
        (h p).trans (le_sSup (s := g₂ '' (I : Set α)) ⟨p, hp, rfl⟩)

/-- Explicit evaluation of `LowerSet.sSupHomOrderIso`. -/
@[simp, grind =] theorem sSupHomOrderIso_apply (g : α →o L) (I : LowerSet α) :
    sSupHomOrderIso g I = liftSup g I := rfl

/-- Explicit evaluation of `LowerSet.sSupHomOrderIso.symm`. -/
@[simp, grind =] theorem sSupHomOrderIso_symm_apply (Φ : sSupHom (LowerSet α) L) (p : α) :
    sSupHomOrderIso.symm Φ p = Φ (LowerSet.Iic p) := rfl
end FreeJoinCompletion
end LowerSet

namespace UpperSet
section FreeMeetCompletion
variable {α : Type*} [Preorder α] {L : Type*} [CompleteLattice L]

/-- Covariant principal upper-cone monotone map `p ↦ ↑ p` from `α` to `UpperSet α`. -/
def iciOrderHom : α →o UpperSet α where
  toFun := UpperSet.Ici
  monotone' _ _ hab := UpperSet.coe_subset_coe.mp (Set.Ici_subset_Ici.mpr hab)

/-- Explicit constructor formula for `UpperSet.iciOrderHom`. -/
theorem iciOrderHom_def :
    (iciOrderHom : α →o UpperSet α) =
      ⟨UpperSet.Ici, fun _ _ hab ↦ UpperSet.coe_subset_coe.mp (Set.Ici_subset_Ici.mpr hab)⟩ := rfl

/-- Coercion of `UpperSet.iciOrderHom` to a function is `UpperSet.Ici`. -/
@[simp, grind =] theorem coe_iciOrderHom : ⇑(iciOrderHom : α →o UpperSet α) = UpperSet.Ici := rfl

/-- Evaluation of `UpperSet.iciOrderHom` at `p : α`. -/
@[simp, grind =] theorem iciOrderHom_apply (p : α) : iciOrderHom p = UpperSet.Ici p := rfl

/-- Canonical `sInf`-preserving Kan lift `Ψ_g : sInfHom (UpperSet α) L` of `g : α →o L`, sending
`U` to `sInf (g '' U) = ⨅ p ∈ U, g p`. -/
def liftInf (g : α →o L) : sInfHom (UpperSet α) L where
  toFun U := sInf (g '' (U : Set α))
  map_sInf' S := by
    have hgc : GaloisConnection
        (fun x : L ↦ (⟨{p : α | x ≤ g p}, fun _ _ hp₁₂ hp₁ ↦ hp₁.trans (g.monotone hp₁₂)⟩ :
          UpperSet α))
        (fun U : UpperSet α ↦ sInf (g '' (U : Set α))) :=
      fun _ _ ↦ ⟨fun h ↦ le_sInf <| Set.forall_mem_image.mpr fun _ hp ↦ h hp,
        fun h p hp ↦ h.trans (sInf_le ⟨p, hp, rfl⟩)⟩
    simpa only [sInf_image] using hgc.u_sInf

/-- Explicit evaluation formula `liftInf g U = sInf (g '' U)` for `UpperSet.liftInf`. -/
theorem liftInf_def (g : α →o L) (U : UpperSet α) : liftInf g U = sInf (g '' (U : Set α)) := rfl

/-- Indexed infimum formula for `UpperSet.liftInf g U`. -/
@[grind =] theorem liftInf_apply (g : α →o L) (U : UpperSet α) :
    liftInf g U = ⨅ p ∈ U, g p := by
  change sInf (g '' (U : Set α)) = ⨅ p ∈ U, g p; rw [sInf_image]; rfl

/-- Monotone co-nerve `M_g : L →o UpperSet α` of `g : α →o L`, sending `x : L` to
`{p : α | x ≤ g p}` (monotone under reverse inclusion on `UpperSet α`). -/
def coNerve (g : α →o L) : L →o UpperSet α where
  toFun x := ⟨{p : α | x ≤ g p}, fun _ _ hp₁₂ hp₁ ↦ hp₁.trans (g.monotone hp₁₂)⟩
  monotone' _ _ hxy _ hp := hxy.trans hp

/-- Explicit constructor presentation of `UpperSet.coNerve`. -/
theorem coNerve_def (g : α →o L) (x : L) :
    coNerve g x = ⟨{p : α | x ≤ g p}, fun _ _ hp₁₂ hp₁ ↦ hp₁.trans (g.monotone hp₁₂)⟩ := rfl

/-- Underlying carrier set of `UpperSet.coNerve`. -/
@[simp, grind =] theorem coe_coNerve (g : α →o L) (x : L) :
    (coNerve g x : Set α) = {p : α | x ≤ g p} := rfl

/-- Membership criterion for `UpperSet.coNerve g x`. -/
@[simp, grind =] theorem mem_coNerve {g : α →o L} {x : L} {p : α} :
    p ∈ coNerve g x ↔ x ≤ g p := Iff.rfl

/-- Galois connection `M_g ⊣ Ψ_g` between `UpperSet.coNerve g` and `UpperSet.liftInf g`. -/
theorem gc_coNerve_liftInf (g : α →o L) : GaloisConnection (coNerve g) (liftInf g) :=
  fun _ _ ↦ ⟨fun h ↦ le_sInf <| Set.forall_mem_image.mpr fun _ hp ↦ h hp,
    fun h p hp ↦ h.trans (sInf_le ⟨p, hp, rfl⟩)⟩

/-- `UpperSet.liftInf g` extends `g` along principal upper cones `UpperSet.Ici`. -/
@[simp, grind =] theorem liftInf_Ici (g : α →o L) (p : α) : liftInf g (UpperSet.Ici p) = g p := by
  apply le_antisymm
  · exact sInf_le ⟨p, UpperSet.mem_Ici_iff.mpr le_rfl, rfl⟩
  · exact le_sInf <| Set.forall_mem_image.mpr fun _ hq ↦ g.monotone hq

/-- Two `sInf`-preserving homomorphisms out of `UpperSet α` are equal when they agree on all
principal upper cones `UpperSet.Ici p`. -/
theorem sInfHom_ext_Ici {Ψ₁ Ψ₂ : sInfHom (UpperSet α) L}
    (h : ∀ p : α, Ψ₁ (UpperSet.Ici p) = Ψ₂ (UpperSet.Ici p)) : Ψ₁ = Ψ₂ := by
  ext U
  have hU : U = sInf (UpperSet.Ici '' (U : Set α)) := by
    rw [sInf_image]; exact ((UpperSet.iInf_Ici (U : Set α)).trans U.upperClosure).symm
  rw [hU, map_sInf, map_sInf, Set.image_image, Set.image_image]
  congr 1; ext; simp only [Set.mem_image]
  exact exists_congr fun p ↦ and_congr_right fun _ ↦ by rw [h p]

/-- Universal property of `UpperSet α` as the free complete meet-completion of a preorder `α`:
`g ↦ liftInf g` is an order isomorphism `(α →o L) ≃o sInfHom (UpperSet α) L` with inverse
`Ψ ↦ Ψ ∘ UpperSet.Ici`. -/
def sInfHomOrderIso : (α →o L) ≃o sInfHom (UpperSet α) L where
  toFun := liftInf
  invFun Ψ := ⟨fun p ↦ Ψ (UpperSet.Ici p), fun _ _ hab ↦
    OrderHomClass.mono Ψ (iciOrderHom.monotone hab)⟩
  left_inv g := by ext p; exact liftInf_Ici g p
  right_inv Ψ := sInfHom_ext_Ici fun p ↦ liftInf_Ici _ p
  map_rel_iff' {g₁ g₂} := by
    refine ⟨fun h p ↦ ?_, fun h U ↦ ?_⟩
    · have hp : liftInf g₁ (UpperSet.Ici p) ≤ liftInf g₂ (UpperSet.Ici p) := h (UpperSet.Ici p)
      rwa [liftInf_Ici, liftInf_Ici] at hp
    · exact le_sInf <| Set.forall_mem_image.mpr fun p hp ↦
        (sInf_le (s := g₁ '' (U : Set α)) ⟨p, hp, rfl⟩).trans (h p)

/-- Explicit evaluation of `UpperSet.sInfHomOrderIso`. -/
@[simp, grind =] theorem sInfHomOrderIso_apply (g : α →o L) (U : UpperSet α) :
    sInfHomOrderIso g U = liftInf g U := rfl

/-- Explicit evaluation of `UpperSet.sInfHomOrderIso.symm`. -/
@[simp, grind =] theorem sInfHomOrderIso_symm_apply (Ψ : sInfHom (UpperSet α) L) (p : α) :
    sInfHomOrderIso.symm Ψ p = Ψ (UpperSet.Ici p) := rfl
end FreeMeetCompletion
end UpperSet

/-! ### Heyting implication on lower sets and Kripke–Esakia downward fibrations -/

namespace LowerSet
section HeytingPreorder
variable {α β : Type*} [Preorder α] [Preorder β]

/-- Pointwise Kripke characterization of Heyting implication `I ⇨ J` in `LowerSet α`:
`x ∈ I ⇨ J` if and only if every `y ≤ x` in `I` also belongs to `J`. -/
@[simp, grind =] theorem mem_himp_iff {I J : LowerSet α} {x : α} :
    x ∈ I ⇨ J ↔ ∀ ⦃y : α⦄, y ≤ x → y ∈ I → y ∈ J := by
  rw [← Iic_le, le_himp_iff, ← coe_subset_coe]
  simp only [coe_inf, coe_Iic, Set.subset_def, Set.mem_inter_iff, Set.mem_Iic, SetLike.mem_coe,
    and_imp]

/-- Pointwise formula for `I ⇨ ⊥` in `LowerSet α`. -/
theorem mem_himp_bot_iff {I : LowerSet α} {x : α} :
    x ∈ I ⇨ ⊥ ↔ ∀ ⦃y : α⦄, y ≤ x → y ∉ I := by
  rw [mem_himp_iff]; simp only [notMem_bot, imp_false]

/-- Pointwise Kripke characterization of the Heyting pseudocomplement `Iᶜ = I ⇨ ⊥` in `LowerSet α`
(distinct from the set-complement `LowerSet.compl : LowerSet α → UpperSet α`). -/
@[simp, grind =] theorem mem_compl_iff_forall {I : LowerSet α} {x : α} :
    x ∈ Iᶜ ↔ ∀ ⦃y : α⦄, y ≤ x → y ∉ I := by
  rw [← himp_bot, mem_himp_bot_iff]

/-- Unconditional lax Heyting morphism inequality `f^* (I ⇨ J) ≤ f^* I ⇨ f^* J` for any monotone
map `f : α →o β`. -/
theorem comap_himp_le (f : α →o β) (I J : LowerSet β) :
    comap f (I ⇨ J) ≤ comap f I ⇨ comap f J := by
  intro p hp
  rw [SetLike.mem_coe, mem_comap, mem_himp_iff] at hp; rw [SetLike.mem_coe, mem_himp_iff]
  exact fun _ hp'p hp'I ↦ hp (f.monotone hp'p) hp'I

/-- Exact preorder characterization of Heyting-implication preservation by `LowerSet.comap f`:
`f^* (I ⇨ J) = f^* I ⇨ f^* J` holds for all `I, J : LowerSet β` iff every downward step `q ≤ f p`
lifts to some `p' ≤ p` in `α` satisfying `f p' ≤ q ∧ q ≤ f p'`. -/
theorem forall_comap_himp_eq_iff {f : α →o β} :
    (∀ I J : LowerSet β, comap f (I ⇨ J) = comap f I ⇨ comap f J) ↔
      ∀ p : α, ∀ q : β, q ≤ f p → ∃ p' : α, p' ≤ p ∧ f p' ≤ q ∧ q ≤ f p' := by
  refine ⟨fun h p q hqfp ↦ ?_, fun hlift I J ↦ le_antisymm (comap_himp_le f I J) fun p hp ↦ ?_⟩
  · let I : LowerSet β := LowerSet.Iic q
    let J : LowerSet β := lowerClosure {y : β | ∃ p' : α, p' ≤ p ∧ f p' ≤ q ∧ y = f p'}
    have hp_rhs : p ∈ comap f I ⇨ comap f J := by
      rw [mem_himp_iff]; intro p' hp'p hp'I; rw [mem_comap] at hp'I ⊢
      exact subset_lowerClosure ⟨p', hp'p, LowerSet.mem_Iic_iff.mp hp'I, rfl⟩
    rw [← h I J, mem_comap, mem_himp_iff] at hp_rhs
    obtain ⟨_, ⟨p', hp'p, hfp'q, rfl⟩, hqfp'⟩ :=
      mem_lowerClosure.mp (hp_rhs hqfp (LowerSet.mem_Iic_iff.mpr le_rfl))
    exact ⟨p', hp'p, hfp'q, hqfp'⟩
  · rw [SetLike.mem_coe, mem_himp_iff] at hp; rw [SetLike.mem_coe, mem_comap, mem_himp_iff]
    intro q hqfp hqI; obtain ⟨p', hp'p, hfp'q, hqfp'⟩ := hlift p q hqfp
    exact J.lower hqfp' (hp hp'p (I.lower hfp'q hqI))
end HeytingPreorder

section HeytingPartialOrder
variable {α β : Type*} [Preorder α] [PartialOrder β]

/-- On a partially ordered target `β`, five Kripke–Esakia conditions on `f : α →o β` are
equivalent (`List.TFAE`): (1) `comap f` preserves `⇨`; (2) `f` is a downward fibration;
(3) `f '' Set.Iic p = Set.Iic (f p)`; (4) `IsLowerSet (f '' s)` for lower sets `s`;
(5) `(existsMap f I : Set β) = f '' I`. -/
theorem comap_heyting_tfae (f : α →o β) :
    List.TFAE [
      ∀ I J : LowerSet β, comap f (I ⇨ J) = comap f I ⇨ comap f J,
      Relation.Fibration (· ≤ ·) (· ≤ ·) f,
      ∀ p : α, f '' Set.Iic p = Set.Iic (f p),
      ∀ s : Set α, IsLowerSet s → IsLowerSet (f '' s),
      ∀ I : LowerSet α, (existsMap f I : Set β) = f '' (I : Set α)] := by
  tfae_have 1 ↔ 2 := by
    rw [forall_comap_himp_eq_iff]
    refine ⟨fun h p q hqfp ↦ ?_, fun h p q hqfp ↦ ?_⟩
    · obtain ⟨p', hp'p, hfp'q, hqfp'⟩ := h p q hqfp
      exact ⟨p', hp'p, le_antisymm hfp'q hqfp'⟩
    · obtain ⟨p', hp'p, rfl⟩ := h hqfp; exact ⟨p', hp'p, le_rfl, le_rfl⟩
  tfae_have 2 ↔ 3 := Relation.fibration_iff_image_Iic f.monotone
  tfae_have 2 ↔ 4 := Relation.fibration_iff_isLowerSet_image
  tfae_have 4 → 5 := fun h I ↦ by rw [existsMap_def]; exact (h I I.lower).lowerClosure
  tfae_have 5 → 3 := fun h p ↦ by
    have hp := h (LowerSet.Iic p); rw [existsMap_Iic, coe_Iic, coe_Iic] at hp; exact hp.symm
  tfae_finish

/-- Contravariant `HeytingHom` pullback `f^* : HeytingHom (LowerSet β) (LowerSet α)` induced by a
monotone downward fibration `f : α →o β` into a partially ordered set `β`. -/
def comapHeytingHom (f : α →o β) (hf : Relation.Fibration (· ≤ ·) (· ≤ ·) f) :
    HeytingHom (LowerSet β) (LowerSet α) where
  toFun := comap f
  map_sup' := map_sup (comap f)
  map_inf' := map_inf (comap f)
  map_bot' := map_bot (comap f)
  map_himp' := ((comap_heyting_tfae f).out 1 2).mpr hf

/-- Explicit evaluation equation for `LowerSet.comapHeytingHom`. -/
@[simp, grind =] theorem comapHeytingHom_apply (f : α →o β)
    (hf : Relation.Fibration (· ≤ ·) (· ≤ ·) f) (J : LowerSet β) :
    comapHeytingHom f hf J = comap f J := rfl

/-- `LowerSet.comapHeytingHom` along the identity fibration is the identity `HeytingHom`. -/
@[simp, grind =] theorem comapHeytingHom_id {γ : Type*} [PartialOrder γ] :
    comapHeytingHom (OrderHom.id : γ →o γ) (fun {_ q} hq ↦ ⟨q, hq, rfl⟩) =
      HeytingHom.id (LowerSet γ) := by ext; rfl
end HeytingPartialOrder
end LowerSet

/-! ### Nontrivial positive and negative witnesses for downward fibrations -/

namespace Relation
/-- For any preorders `α` and `β`, the first projection `OrderHom.fst : α × β →o α` is a downward
fibration (`Relation.Fibration (· ≤ ·) (· ≤ ·) OrderHom.fst`). -/
theorem fibration_orderHom_fst {α β : Type*} [Preorder α] [Preorder β] :
    Fibration (· ≤ ·) (· ≤ ·) (OrderHom.fst : α × β →o α) :=
  fun {p _} hq ↦ ⟨(_, p.2), ⟨hq, le_rfl⟩, rfl⟩
end Relation

namespace LowerSet
/-- Nontrivial positive witness on `ℤ × ℤ →o ℤ`: `OrderHom.fst` is a downward fibration on
nontrivial posets whose `LowerSet.comap` preserves Heyting implication identically. -/
theorem comap_orderHom_fst_himp (I J : LowerSet ℤ) :
    comap (OrderHom.fst : ℤ × ℤ →o ℤ) (I ⇨ J) =
      comap (OrderHom.fst : ℤ × ℤ →o ℤ) I ⇨ comap (OrderHom.fst : ℤ × ℤ →o ℤ) J :=
  map_himp (comapHeytingHom (OrderHom.fst : ℤ × ℤ →o ℤ) Relation.fibration_orderHom_fst) I J

/-- Existential non-vacuity witness for downward fibrations and Heyting pullback preservation on
`ℤ × ℤ` and `ℤ`. -/
theorem exists_nontrivial_fibration_comap_himp :
    ∃ f : ℤ × ℤ →o ℤ, Relation.Fibration (· ≤ ·) (· ≤ ·) f ∧
      ∀ I J : LowerSet ℤ, comap f (I ⇨ J) = comap f I ⇨ comap f J :=
  ⟨OrderHom.fst, Relation.fibration_orderHom_fst, comap_orderHom_fst_himp⟩

/-- Monotone step map `σ : Fin 2 →o Fin 3` sending `0 ↦ 0` and `1 ↦ 2` on finite chains. -/
def finTwoToFinThreeStep : Fin 2 →o Fin 3 where
  toFun i := if i = 0 then 0 else 2
  monotone' := by decide

/-- Explicit evaluation formula for `LowerSet.finTwoToFinThreeStep`. -/
theorem finTwoToFinThreeStep_def (i : Fin 2) :
    finTwoToFinThreeStep i = if i = 0 then 0 else 2 := rfl

/-- Evaluation of `LowerSet.finTwoToFinThreeStep` at `0`. -/
@[simp, grind =] theorem finTwoToFinThreeStep_zero : finTwoToFinThreeStep 0 = 0 := rfl

/-- Evaluation of `LowerSet.finTwoToFinThreeStep` at `1`. -/
@[simp, grind =] theorem finTwoToFinThreeStep_one : finTwoToFinThreeStep 1 = 2 := rfl

/-- Negative witness: `LowerSet.finTwoToFinThreeStep : Fin 2 →o Fin 3` (`0 ↦ 0`, `1 ↦ 2`) is not a
downward fibration because `1 ≤ 2 = σ(1)` has no preimage in `Fin 2`. -/
theorem not_fibration_finTwoToFinThreeStep :
    ¬ Relation.Fibration (· ≤ ·) (· ≤ ·) finTwoToFinThreeStep := by
  intro hf; obtain ⟨p, _, hp⟩ := @hf (1 : Fin 2) (1 : Fin 3) (by decide); revert p hp; decide

/-- Negative witness: `LowerSet.comap finTwoToFinThreeStep` fails to preserve Heyting implication
at `I = ↓ 1` and `J = ↓ 0` in `LowerSet (Fin 3)`. -/
theorem exists_comap_himp_ne_finTwoToFinThreeStep :
    ∃ I J : LowerSet (Fin 3),
      comap finTwoToFinThreeStep (I ⇨ J) ≠
        comap finTwoToFinThreeStep I ⇨ comap finTwoToFinThreeStep J := by
  refine ⟨LowerSet.Iic 1, LowerSet.Iic 0, fun h ↦ ?_⟩
  have hmem : (1 : Fin 2) ∈
      comap finTwoToFinThreeStep (LowerSet.Iic 1) ⇨
        comap finTwoToFinThreeStep (LowerSet.Iic 0) := by
    rw [mem_himp_iff]; intro y _ hy; rw [mem_comap, mem_Iic_iff] at hy ⊢; revert y hy; decide
  rw [← h, mem_comap, mem_himp_iff] at hmem
  have h0 : (1 : Fin 3) ∈ LowerSet.Iic (0 : Fin 3) :=
    hmem (y := 1) (by decide) (mem_Iic_iff.mpr (by decide))
  exact absurd (mem_Iic_iff.mp h0) (by decide)
end LowerSet
