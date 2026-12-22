module

public import PaperLib.SetTheory.Forcing.BooleanValued
public import Mathlib.Order.Heyting.Hom
public import Mathlib.Order.Hom.CompleteLattice

/-!
# Heyting-Valued Set Universes, Powerset, Check Absoluteness, and Refinable Frames

This module develops Heyting-valued truth values (`hvEq`, `hvMem`) on the Scott–Solovay name
universe `Forcing.BVSet` over any complete Heyting algebra (`Order.Frame A`), complete Heyting
homomorphisms (`CompleteHeytingHom`) and induced name transport (`hvMap`), set-theoretic operations
including the Heyting powerset name (`hvPower`), small collection witness extraction
(`hvCollectionWitness`), Russell's separation contradiction (`iInf_hvMem_eq_bot`), two-valued
check-name absoluteness (`check`, `checkZF`, including unique check representation in
`BVSet Bool`), the Mixing Lemma (`le_hvEq_mix`), and refinable frames (`Order.Frame.IsRefinable`,
proved for all complete Boolean algebras and finite linear frames).

## Main declarations

- `Order.CompleteHeytingHom`, `Order.CompleteHeytingHom.bool`,
  `Order.CompleteHeytingHom.bool_injective`.
- `Forcing.BVSet.hvEq`, `Forcing.BVSet.hvMem`, `Forcing.BVSet.hvEq_refl`, `Forcing.BVSet.hvEq_symm`,
  `Forcing.BVSet.hvEq_trans`, `Forcing.BVSet.val_le_hvMem_elem`,
  `Forcing.BVSet.hvMem_congr_left`, `Forcing.BVSet.hvMem_congr_right`,
  `Forcing.BVSet.IsHVExtensional`, `Forcing.BVSet.hvEq_eq_iInf_himp`,
  `Forcing.BVSet.hvEq_eq_iInf_bihimp`.
- `Forcing.BVSet.hvMem_empty`, `Forcing.BVSet.hvMem_pair`, `Forcing.BVSet.hvMem_singleton`,
  `Forcing.BVSet.hvMem_bvUnion`, `Forcing.BVSet.hvMem_bvUnion_eq_iSup`,
  `Forcing.BVSet.hvMem_bvSep_of_isHVExtensional`, `Forcing.BVSet.hvPower`,
  `Forcing.BVSet.hvMem_hvPower`, `Forcing.BVSet.hvCollectionWitness`,
  `Forcing.BVSet.hvMem_self_eq_bot`, `Forcing.BVSet.iInf_hvMem_eq_bot`.
- `Forcing.BVSet.hvEq_eq_bvEq`, `Forcing.BVSet.hvMem_eq_bvMem`, `Forcing.BVSet.hvMap`,
  `Forcing.BVSet.hvEq_hvMap`, `Forcing.BVSet.hvMem_hvMap`, `Forcing.BVSet.hvMem_checkZF_eq_iSup`,
  `Forcing.BVSet.hvEq_checkZF_eq_top_iff`, `Forcing.BVSet.hvMem_checkZF_eq_top_iff`,
  `Forcing.BVSet.exists_unique_checkZF_of_bool`, `Forcing.BVSet.le_hvEq_mix`.
- `Order.Frame.IsRefinable`, `Order.Frame.isRefinable_of_completeBooleanAlgebra`,
  `Order.Frame.isRefinable_of_finite_linearOrder`, `Order.Frame.isRefinable_fin_three`.

## References

* Aldo Figallo-Orellano, Juan Sebastián Slagter, *Paraconsistent models of Zermelo-Fraenkel set
  theory*, arXiv:2210.08070 (2022) (source licensed under CC0 1.0).
-/

universe u v w

@[expose] public section

open Function Set

/-! ### Complete Heyting Homomorphisms -/

namespace Order

/-- A **complete Heyting homomorphism** `f : A' → A` between frames preserves arbitrary suprema,
arbitrary infima, and Heyting implication `⇨`. -/
structure CompleteHeytingHom (α : Type u) (β : Type v) [Order.Frame α] [Order.Frame β] extends
    CompleteLatticeHom α β where
  /-- Preservation of Heyting implication `⇨`. -/
  protected map_himp' : ∀ a b : α, toFun (a ⇨ b) = toFun a ⇨ toFun b

namespace CompleteHeytingHom

section Basic

variable {α : Type u} {β : Type v} {γ : Type w} [Order.Frame α] [Order.Frame β] [Order.Frame γ]

instance instFunLike : FunLike (CompleteHeytingHom α β) α β where
  coe f := f.toFun
  coe_injective f g h := by
    cases f with | mk f₁ _ =>
    cases g with | mk g₁ _ =>
    congr
    exact DFunLike.coe_injective h

instance instCompleteLatticeHomClass :
    CompleteLatticeHomClass (CompleteHeytingHom α β) α β where
  map_sSup f := f.map_sSup'
  map_sInf f := f.map_sInf'

instance instHeytingHomClass : HeytingHomClass (CompleteHeytingHom α β) α β where
  map_bot f := map_bot f.toCompleteLatticeHom
  map_himp f := f.map_himp'

@[simp, grind =] theorem toCompleteLatticeHom_apply (f : CompleteHeytingHom α β) (a : α) :
    f.toCompleteLatticeHom a = f a := rfl

@[ext] theorem ext {f g : CompleteHeytingHom α β} (h : ∀ a, f a = g a) : f = g :=
  DFunLike.ext f g h

/-- Identity complete Heyting homomorphism. -/
protected def id (A : Type u) [Order.Frame A] : CompleteHeytingHom A A where
  toCompleteLatticeHom := CompleteLatticeHom.id A
  map_himp' _ _ := rfl

@[simp, grind =] theorem id_apply {A : Type u} [Order.Frame A] (a : A) :
    CompleteHeytingHom.id A a = a := rfl

/-- Composition of complete Heyting homomorphisms. -/
def comp (g : CompleteHeytingHom β γ) (f : CompleteHeytingHom α β) :
    CompleteHeytingHom α γ where
  toCompleteLatticeHom := g.toCompleteLatticeHom.comp f.toCompleteLatticeHom
  map_himp' a b := by
    change g (f (a ⇨ b)) = g (f a) ⇨ g (f b)
    rw [map_himp, map_himp]

@[simp, grind =] theorem comp_apply (g : CompleteHeytingHom β γ) (f : CompleteHeytingHom α β)
    (a : α) : g.comp f a = g (f a) := rfl

/-- Canonical complete Heyting homomorphism `Bool → A` into any frame `A`, sending
`false ↦ ⊥` and `true ↦ ⊤`. -/
def bool (A : Type v) [Order.Frame A] : CompleteHeytingHom Bool A where
  toFun b := cond b ⊤ ⊥
  map_sInf' s := by
    change cond (sInf s) ⊤ ⊥ = sInf ((fun b : Bool ↦ cond b ⊤ ⊥) '' s)
    by_cases hf : false ∈ s
    · have hs : sInf s = false := le_bot_iff.mp (sInf_le hf)
      rw [hs, Bool.cond_false]
      have hmem : (⊥ : A) ∈ (fun b : Bool ↦ cond b ⊤ ⊥) '' s := ⟨false, hf, rfl⟩
      exact (le_bot_iff.mp (sInf_le hmem)).symm
    · have hs : sInf s = true := top_unique <| le_sInf fun b hb ↦ by
        cases b
        · exact absurd hb hf
        · exact le_rfl
      rw [hs, Bool.cond_true]
      refine (top_unique <| le_sInf ?_).symm
      rintro _ ⟨b, hb, rfl⟩
      cases b
      · exact absurd hb hf
      · exact le_rfl
  map_sSup' s := by
    change cond (sSup s) ⊤ ⊥ = sSup ((fun b : Bool ↦ cond b ⊤ ⊥) '' s)
    by_cases ht : true ∈ s
    · have hs : sSup s = true := top_unique (le_sSup ht)
      rw [hs, Bool.cond_true]
      have hmem : (⊤ : A) ∈ (fun b : Bool ↦ cond b ⊤ ⊥) '' s := ⟨true, ht, rfl⟩
      exact (top_unique (le_sSup hmem)).symm
    · have hs : sSup s = false := le_bot_iff.mp <| sSup_le fun b hb ↦ by
        cases b
        · exact le_rfl
        · exact absurd hb ht
      rw [hs, Bool.cond_false]
      refine (le_bot_iff.mp <| sSup_le ?_).symm
      rintro _ ⟨b, hb, rfl⟩
      cases b
      · exact le_rfl
      · exact absurd hb ht
  map_himp' a b := by cases a <;> cases b <;> simp

@[simp, grind =] theorem bool_apply (A : Type v) [Order.Frame A] (b : Bool) :
    bool A b = cond b ⊤ ⊥ := rfl

/-- When `A` is nontrivial, `CompleteHeytingHom.bool A` is injective. -/
theorem bool_injective (A : Type v) [Order.Frame A] [Nontrivial A] :
    Function.Injective (bool A) := by
  intro a b hab
  cases a <;> cases b
  · rfl
  · simp only [bool_apply, Bool.cond_false, Bool.cond_true] at hab
    exact absurd hab bot_ne_top
  · simp only [bool_apply, Bool.cond_false, Bool.cond_true] at hab
    exact absurd hab.symm bot_ne_top
  · rfl

end Basic

end CompleteHeytingHom

end Order

/-! ### Heyting-Valued Truth Values, Operations, and Check Absoluteness -/

namespace Forcing.BVSet

open Order

section TruthValues

variable {A : Type v} [Order.Frame A]

/-- Recursive Heyting-valued equality truth value `⟦x = y⟧_A` for names in `Forcing.BVSet A`. -/
def hvEq : BVSet.{u, v} A → BVSet.{u, v} A → A
  | ⟨α, f, w⟩, ⟨β, g, r⟩ =>
    (⨅ i : α, w i ⇨ ⨆ j : β, r j ⊓ hvEq (f i) (g j)) ⊓
      (⨅ j : β, r j ⇨ ⨆ i : α, w i ⊓ hvEq (f i) (g j))

/-- Heyting-valued membership truth value `⟦x ∈ y⟧_A` for names in `Forcing.BVSet A`. -/
def hvMem (x : BVSet.{u, v} A) : BVSet.{u, v} A → A
  | ⟨β, g, r⟩ => ⨆ j : β, r j ⊓ hvEq x (g j)

@[simp, grind =]
theorem hvMem_mk (x : BVSet.{u, v} A) (β : Type u) (g : β → BVSet.{u, v} A) (r : β → A) :
    hvMem x (mk β g r) = ⨆ j : β, r j ⊓ hvEq x (g j) := rfl

/-- Membership expands as the supremum over constituents of `y`. -/
theorem hvMem_eq_iSup (x y : BVSet.{u, v} A) :
    hvMem x y = ⨆ j : y.dom, y.val j ⊓ hvEq x (y.elem j) := by
  cases y; rfl

/-- Unfolding equation for `hvEq` on explicit `BVSet.mk` constructors. -/
theorem hvEq_mk (α : Type u) (f : α → BVSet.{u, v} A) (w : α → A)
    (β : Type u) (g : β → BVSet.{u, v} A) (r : β → A) :
    hvEq (mk α f w) (mk β g r) =
      (⨅ i : α, w i ⇨ ⨆ j : β, r j ⊓ hvEq (f i) (g j)) ⊓
        (⨅ j : β, r j ⇨ ⨆ i : α, w i ⊓ hvEq (f i) (g j)) := rfl

/-- Symmetry of Heyting equality: `⟦x = y⟧_A = ⟦y = x⟧_A`. -/
theorem hvEq_symm (x y : BVSet.{u, v} A) : hvEq x y = hvEq y x := by
  induction x generalizing y with
  | mk α f w ih =>
    cases y with
    | mk β g r =>
      simp only [hvEq_mk, ih]
      exact inf_comm _ _

/-- Heyting equality expressed via mutual inclusion over constituent domains. -/
theorem hvEq_eq_inf (x y : BVSet.{u, v} A) :
    hvEq x y =
      (⨅ i : x.dom, x.val i ⇨ hvMem (x.elem i) y) ⊓
        (⨅ j : y.dom, y.val j ⇨ hvMem (y.elem j) x) := by
  cases x with
  | mk α f w =>
    cases y with
    | mk β g r =>
      simp only [dom_mk, elem_mk, val_mk, hvEq_mk, hvMem_mk]
      refine congrArg₂ (· ⊓ ·) rfl
        (iInf_congr fun j ↦ congrArg (r j ⇨ ·) (iSup_congr fun i ↦ ?_))
      rw [hvEq_symm (f i) (g j)]

/-- Reflexivity of Heyting equality: `⟦x = x⟧_A = ⊤`. -/
@[simp, grind =]
theorem hvEq_refl (x : BVSet.{u, v} A) : hvEq x x = ⊤ := by
  induction x with
  | mk α f w ih =>
    rw [hvEq_mk, eq_top_iff, le_inf_iff]
    refine ⟨le_iInf fun i ↦ le_himp_iff.2 ?_, le_iInf fun j ↦ le_himp_iff.2 ?_⟩
    · rw [top_inf_eq]; exact le_iSup_of_le i (by rw [ih i, inf_top_eq])
    · rw [top_inf_eq]; exact le_iSup_of_le j (by rw [ih j, inf_top_eq])

/-- Every constituent weight `x.val i` bounds `⟦x.elem i ∈ x⟧_A` from below. -/
theorem val_le_hvMem_elem (x : BVSet.{u, v} A) (i : x.dom) :
    x.val i ≤ hvMem (x.elem i) x := by
  rw [hvMem_eq_iSup]
  exact le_iSup_of_le i (by rw [hvEq_refl, inf_top_eq])

private lemma hv_chain_iSup_inf {β γ : Type u} {p q w : A} {r : β → A} {u : γ → A}
    {e₁ : β → A} {e₂ : β → γ → A} {e₃ : γ → A}
    (h₁ : p ⊓ w ≤ ⨆ j : β, r j ⊓ e₁ j) (h₂ : ∀ j : β, q ⊓ r j ≤ ⨆ k : γ, u k ⊓ e₂ j k)
    (h₃ : ∀ j k, e₁ j ⊓ e₂ j k ≤ e₃ k) : (p ⊓ q) ⊓ w ≤ ⨆ k : γ, u k ⊓ e₃ k := by
  calc
    (p ⊓ q) ⊓ w = (p ⊓ w) ⊓ q := by ac_rfl
    _ ≤ (⨆ j : β, r j ⊓ e₁ j) ⊓ q := inf_le_inf_right _ h₁
    _ = ⨆ j : β, (q ⊓ r j) ⊓ e₁ j := by rw [iSup_inf_eq]; exact iSup_congr fun _ ↦ by ac_rfl
    _ ≤ ⨆ k : γ, u k ⊓ e₃ k := iSup_le fun j ↦ calc
      (q ⊓ r j) ⊓ e₁ j ≤ (⨆ k : γ, u k ⊓ e₂ j k) ⊓ e₁ j := inf_le_inf_right _ (h₂ j)
      _ = ⨆ k : γ, u k ⊓ (e₁ j ⊓ e₂ j k) := by
        rw [iSup_inf_eq]; exact iSup_congr fun _ ↦ by ac_rfl
      _ ≤ ⨆ k : γ, u k ⊓ e₃ k := iSup_mono fun k ↦ inf_le_inf_left _ (h₃ j k)

/-- Transitivity of Heyting equality: `⟦x = y⟧_A ⊓ ⟦y = z⟧_A ≤ ⟦x = z⟧_A`. -/
theorem hvEq_trans (x y z : BVSet.{u, v} A) : hvEq x y ⊓ hvEq y z ≤ hvEq x z := by
  induction x generalizing y z with
  | mk α f w ih =>
    cases y with
    | mk β g r =>
      cases z with
      | mk γ h u =>
        have hxy₁ (i : α) :
            hvEq (mk α f w) (mk β g r) ⊓ w i ≤ ⨆ j, r j ⊓ hvEq (f i) (g j) := by
          rw [hvEq_mk]; exact le_himp_iff.1 (inf_le_left.trans (iInf_le _ i))
        have hxy₂ (j : β) :
            hvEq (mk α f w) (mk β g r) ⊓ r j ≤ ⨆ i, w i ⊓ hvEq (f i) (g j) := by
          rw [hvEq_mk]; exact le_himp_iff.1 (inf_le_right.trans (iInf_le _ j))
        have hyz₁ (j : β) :
            hvEq (mk β g r) (mk γ h u) ⊓ r j ≤ ⨆ k, u k ⊓ hvEq (g j) (h k) := by
          rw [hvEq_mk]; exact le_himp_iff.1 (inf_le_left.trans (iInf_le _ j))
        have hyz₂ (k : γ) :
            hvEq (mk β g r) (mk γ h u) ⊓ u k ≤ ⨆ j, r j ⊓ hvEq (g j) (h k) := by
          rw [hvEq_mk]; exact le_himp_iff.1 (inf_le_right.trans (iInf_le _ k))
        rw [hvEq_mk α f w γ h u]
        refine le_inf (le_iInf fun i ↦ le_himp_iff.2 ?_) (le_iInf fun k ↦ le_himp_iff.2 ?_)
        · exact hv_chain_iSup_inf (hxy₁ i) hyz₁ fun j k ↦ ih i (g j) (h k)
        · rw [inf_comm (hvEq (mk α f w) (mk β g r))]
          refine hv_chain_iSup_inf (hyz₂ k) hxy₂ fun j i ↦ ?_
          rw [inf_comm]
          exact ih i (g j) (h k)

/-- Left congruence of Heyting membership: `⟦x = x'⟧_A ⊓ ⟦x ∈ y⟧_A ≤ ⟦x' ∈ y⟧_A`. -/
theorem hvMem_congr_left (x x' y : BVSet.{u, v} A) :
    hvEq x x' ⊓ hvMem x y ≤ hvMem x' y := by
  rw [hvMem_eq_iSup, hvMem_eq_iSup, inf_iSup_eq]
  refine iSup_mono fun j ↦ ?_
  calc
    hvEq x x' ⊓ (y.val j ⊓ hvEq x (y.elem j))
        = y.val j ⊓ (hvEq x' x ⊓ hvEq x (y.elem j)) := by rw [hvEq_symm x x']; ac_rfl
    _ ≤ y.val j ⊓ hvEq x' (y.elem j) := inf_le_inf_left _ (hvEq_trans x' x (y.elem j))

/-- Right congruence of Heyting membership: `⟦y = y'⟧_A ⊓ ⟦x ∈ y⟧_A ≤ ⟦x ∈ y'⟧_A`. -/
theorem hvMem_congr_right (x y y' : BVSet.{u, v} A) :
    hvEq y y' ⊓ hvMem x y ≤ hvMem x y' := by
  rw [hvMem_eq_iSup x y, inf_iSup_eq]
  refine iSup_le fun j ↦ ?_
  have hj : hvEq y y' ⊓ y.val j ≤ hvMem (y.elem j) y' := by
    rw [hvEq_eq_inf y y']; exact le_himp_iff.1 (inf_le_left.trans (iInf_le _ j))
  calc
    hvEq y y' ⊓ (y.val j ⊓ hvEq x (y.elem j))
        = hvEq (y.elem j) x ⊓ (hvEq y y' ⊓ y.val j) := by
          rw [hvEq_symm x (y.elem j)]; ac_rfl
    _ ≤ hvEq (y.elem j) x ⊓ hvMem (y.elem j) y' := inf_le_inf_left _ hj
    _ ≤ hvMem x y' := hvMem_congr_left (y.elem j) x y'

/-- A map `Φ : BVSet.{u, v} A → A` is **`A`-extensional** if
`⟦x = y⟧_A ⊓ Φ x ≤ Φ y` for all `x, y`. -/
def IsHVExtensional (Φ : BVSet.{u, v} A → A) : Prop :=
  ∀ x y, hvEq x y ⊓ Φ x ≤ Φ y

/-- Characterization of `IsHVExtensional`. -/
@[grind =] theorem isHVExtensional_iff {Φ : BVSet.{u, v} A → A} :
    IsHVExtensional Φ ↔ ∀ x y, hvEq x y ⊓ Φ x ≤ Φ y := Iff.rfl

/-- An `A`-extensional map identifies names whose Heyting equality is `⊤`. -/
theorem IsHVExtensional.congr_eq {Φ : BVSet.{u, v} A → A} (hΦ : IsHVExtensional Φ)
    {x y : BVSet.{u, v} A} (hxy : hvEq x y = ⊤) : Φ x = Φ y := by
  refine le_antisymm ?_ ?_
  · calc Φ x = hvEq x y ⊓ Φ x := by rw [hxy, top_inf_eq]
      _ ≤ Φ y := hΦ x y
  · calc Φ y = hvEq y x ⊓ Φ y := by rw [hvEq_symm, hxy, top_inf_eq]
      _ ≤ Φ x := hΦ y x

/-- Symmetric meet identity for an `A`-extensional predicate. -/
theorem IsHVExtensional.inf_eq {Φ : BVSet.{u, v} A → A} (hΦ : IsHVExtensional Φ)
    (x y : BVSet.{u, v} A) : hvEq x y ⊓ Φ x = hvEq x y ⊓ Φ y :=
  le_antisymm (le_inf inf_le_left (hΦ x y))
    (le_inf inf_le_left (by rw [hvEq_symm]; exact hΦ y x))

/-- Left-section Heyting membership is `A`-extensional. -/
theorem isHVExtensional_hvMem_left (y : BVSet.{u, v} A) :
    IsHVExtensional (fun x ↦ hvMem x y) :=
  fun x x' ↦ hvMem_congr_left x x' y

/-- Right-section Heyting membership is `A`-extensional. -/
theorem isHVExtensional_hvMem_right (x : BVSet.{u, v} A) :
    IsHVExtensional (fun y ↦ hvMem x y) :=
  fun y y' ↦ hvMem_congr_right x y y'

/-- Left-section Heyting equality is `A`-extensional. -/
theorem isHVExtensional_hvEq_left (y : BVSet.{u, v} A) :
    IsHVExtensional (fun x ↦ hvEq x y) :=
  fun x x' ↦ by rw [hvEq_symm x x']; exact hvEq_trans x' x y

/-- Right-section Heyting equality is `A`-extensional. -/
theorem isHVExtensional_hvEq_right (x : BVSet.{u, v} A) :
    IsHVExtensional (fun y ↦ hvEq x y) :=
  fun y y' ↦ by rw [inf_comm]; exact hvEq_trans x y y'

/-- **Heyting Extensionality** (explicit implication form):
`⟦x = y⟧_A = ⨅ z, (⟦z ∈ x⟧_A ⇨ ⟦z ∈ y⟧_A) ⊓ (⟦z ∈ y⟧_A ⇨ ⟦z ∈ x⟧_A)`. -/
theorem hvEq_eq_iInf_himp (x y : BVSet.{u, v} A) :
    hvEq x y =
      ⨅ z : BVSet.{u, v} A, (hvMem z x ⇨ hvMem z y) ⊓ (hvMem z y ⇨ hvMem z x) := by
  refine le_antisymm (le_iInf fun z ↦ le_inf (le_himp_iff.2 (hvMem_congr_right z x y)) ?_) ?_
  · rw [hvEq_symm x y]; exact le_himp_iff.2 (hvMem_congr_right z y x)
  · rw [hvEq_eq_inf x y]
    refine le_inf (le_iInf fun i ↦ le_himp_iff.2 ?_) (le_iInf fun j ↦ le_himp_iff.2 ?_)
    · exact (inf_le_inf ((iInf_le _ (x.elem i)).trans inf_le_left)
        (val_le_hvMem_elem x i)).trans (by simp)
    · exact (inf_le_inf ((iInf_le _ (y.elem j)).trans inf_le_right)
        (val_le_hvMem_elem y j)).trans (by simp)

/-- **Heyting Extensionality** (bi-implication form):
`⟦x = y⟧_A = ⨅ z, ⟦z ∈ x⟧_A ⇔ ⟦z ∈ y⟧_A`. -/
theorem hvEq_eq_iInf_bihimp (x y : BVSet.{u, v} A) :
    hvEq x y = ⨅ z : BVSet.{u, v} A, bihimp (hvMem z x) (hvMem z y) := by
  rw [hvEq_eq_iInf_himp]
  exact iInf_congr fun _ ↦ inf_comm _ _

/-- Membership in `empty` vanishes: `⟦z ∈ ∅_A⟧_A = ⊥`. -/
@[simp, grind =]
theorem hvMem_empty (z : BVSet.{u, v} A) : hvMem z (empty : BVSet.{u, v} A) = ⊥ := by
  simp [empty_def]

/-- Membership in unordered pairs: `⟦z ∈ {x, y}_A⟧_A = ⟦z = x⟧_A ⊔ ⟦z = y⟧_A`. -/
@[simp, grind =]
theorem hvMem_pair (x y z : BVSet.{u, v} A) : hvMem z (pair x y) = hvEq z x ⊔ hvEq z y := by
  rw [pair_def, hvMem_mk]
  simp only [top_inf_eq]
  rw [← Equiv.ulift.symm.iSup_comp, iSup_bool_eq]
  rfl

/-- Membership in singletons: `⟦z ∈ {x}_A⟧_A = ⟦z = x⟧_A`. -/
@[simp, grind =]
theorem hvMem_singleton (x z : BVSet.{u, v} A) : hvMem z (singleton x) = hvEq z x := by
  rw [singleton_def, hvMem_pair, sup_idem]

/-- Index-wise evaluation of membership in `bvUnion x`. -/
theorem hvMem_bvUnion (x z : BVSet.{u, v} A) :
    hvMem z (bvUnion x) = ⨆ i : x.dom, x.val i ⊓ hvMem z (x.elem i) := by
  rw [bvUnion_def, hvMem_mk, iSup_sigma]
  refine iSup_congr fun i ↦ ?_
  rw [hvMem_eq_iSup z (x.elem i), inf_iSup_eq]
  exact iSup_congr fun _ ↦ inf_assoc _ _ _

/-- **Heyting Union Identity**:
`⟦z ∈ ⋃_A x⟧_A = ⨆ y, ⟦y ∈ x⟧_A ⊓ ⟦z ∈ y⟧_A`. -/
theorem hvMem_bvUnion_eq_iSup (x z : BVSet.{u, v} A) :
    hvMem z (bvUnion x) = ⨆ y : BVSet.{u, v} A, hvMem y x ⊓ hvMem z y := by
  rw [hvMem_bvUnion]
  refine le_antisymm (iSup_le fun i ↦ ?_) (iSup_le fun y ↦ ?_)
  · exact le_iSup_of_le (x.elem i) (inf_le_inf_right _ (val_le_hvMem_elem x i))
  · rw [hvMem_eq_iSup y x, iSup_inf_eq]
    refine iSup_mono fun i ↦ ?_
    calc
      (x.val i ⊓ hvEq y (x.elem i)) ⊓ hvMem z y
          = x.val i ⊓ (hvEq y (x.elem i) ⊓ hvMem z y) := by ac_rfl
      _ ≤ x.val i ⊓ hvMem z (x.elem i) := inf_le_inf_left _ (hvMem_congr_right z y (x.elem i))

/-- **Heyting Separation Identity**: for every `A`-extensional `Φ`,
`⟦z ∈ {u ∈ x | Φ u}_A⟧_A = ⟦z ∈ x⟧_A ⊓ Φ z`. -/
theorem hvMem_bvSep_of_isHVExtensional {Φ : BVSet.{u, v} A → A} (hΦ : IsHVExtensional Φ)
    (x z : BVSet.{u, v} A) : hvMem z (bvSep Φ x) = hvMem z x ⊓ Φ z := by
  rw [bvSep_def, hvMem_mk, hvMem_eq_iSup z x, iSup_inf_eq]
  refine iSup_congr fun i ↦ ?_
  calc
    (x.val i ⊓ Φ (x.elem i)) ⊓ hvEq z (x.elem i)
        = x.val i ⊓ (hvEq (x.elem i) z ⊓ Φ (x.elem i)) := by
          rw [hvEq_symm z (x.elem i)]; ac_rfl
    _ = x.val i ⊓ (hvEq (x.elem i) z ⊓ Φ z) := by rw [hΦ.inf_eq (x.elem i) z]
    _ = (x.val i ⊓ hvEq z (x.elem i)) ⊓ Φ z := by rw [hvEq_symm (x.elem i) z]; ac_rfl

/-- Well-foundedness of syntactic rank forces `⟦z ∈ z⟧_A = ⊥` for every name `z`. -/
@[simp, grind =]
theorem hvMem_self_eq_bot (z : BVSet.{u, v} A) : hvMem z z = ⊥ := by
  induction z using BVSet.rec with
  | mk α f w ih =>
    rw [hvMem_mk, ← le_bot_iff]
    refine iSup_le fun i ↦ ?_
    calc
      w i ⊓ hvEq (mk α f w) (f i)
          = hvEq (mk α f w) (f i) ⊓ w i := inf_comm _ _
      _ ≤ hvEq (mk α f w) (f i) ⊓ hvMem (f i) (mk α f w) :=
        inf_le_inf_left _ (val_le_hvMem_elem (mk α f w) i)
      _ ≤ hvMem (f i) (f i) := hvMem_congr_right (f i) (mk α f w) (f i)
      _ = ⊥ := ih i

/-- The Heyting complement `z ↦ (⟦z ∈ z⟧_A)ᶜ` of self-membership is `A`-extensional. -/
theorem isHVExtensional_hvMem_compl_self :
    IsHVExtensional (fun z : BVSet.{u, v} A ↦ (hvMem z z)ᶜ) := by
  intro x y
  simp [hvMem_self_eq_bot]

/-- Every set `x : BVSet A` fails to contain all sets: `⨅ z, ⟦z ∈ x⟧_A = ⊥`. -/
theorem iInf_hvMem_eq_bot (x : BVSet.{u, v} A) :
    (⨅ z : BVSet.{u, v} A, hvMem z x) = ⊥ :=
  le_bot_iff.mp <| (iInf_le _ x).trans (hvMem_self_eq_bot x).le

/-- **Mixing Lemma** in any frame: for any pairwise disjoint `a : K → A` and `x : K → BVSet A`,
`a k ≤ ⟦mix a x = x k⟧_A`. -/
theorem le_hvEq_mix {K : Type u} {a : K → A} (ha : Pairwise (Disjoint on a))
    (x : K → BVSet.{u, v} A) (k : K) : a k ≤ hvEq (mix a x) (x k) := by
  classical
  rw [hvEq_eq_inf]
  refine le_inf (le_iInf fun ⟨m, i⟩ ↦ le_himp_iff.2 ?_) (le_iInf fun j ↦ le_himp_iff.2 ?_)
  · simp only [elem_mix, val_mix]
    by_cases hkm : k = m
    · subst hkm
      exact inf_le_right.trans (inf_le_right.trans (val_le_hvMem_elem (x k) i))
    · rw [← inf_assoc, (ha hkm).eq_bot, bot_inf_eq]
      exact bot_le
  · rw [hvMem_eq_iSup]
    exact le_iSup_of_le ⟨k, j⟩ (by simp only [val_mix, elem_mix, hvEq_refl, inf_top_eq, le_rfl])

end TruthValues

section BooleanAgreement

variable {B : Type v} [CompleteBooleanAlgebra B]

/-- Over a complete Boolean algebra, Heyting equality coincides with `bvEq`. -/
theorem hvEq_eq_bvEq (x y : BVSet.{u, v} B) : hvEq x y = bvEq x y := by
  induction x generalizing y with
  | mk α f w ih =>
    cases y with
    | mk β g r =>
      simp only [hvEq_mk, bvEq_mk, ih]

/-- Over a complete Boolean algebra, Heyting membership coincides with `bvMem`. -/
theorem hvMem_eq_bvMem (x y : BVSet.{u, v} B) : hvMem x y = bvMem x y := by
  cases y with
  | mk β g r =>
    simp only [hvMem_mk, bvMem_mk, hvEq_eq_bvEq]

/-- Equivalence between `IsHVExtensional` and `IsExtensional` over a complete Boolean algebra. -/
theorem isHVExtensional_iff_isExtensional {Φ : BVSet.{u, v} B → B} :
    IsHVExtensional Φ ↔ IsExtensional Φ := by
  simp [isHVExtensional_iff, isExtensional_iff, hvEq_eq_bvEq]

end BooleanAgreement

section HomTransport

variable {A' : Type w} {A : Type v} [Order.Frame A'] [Order.Frame A]

/-- Functorial transport `f_* : BVSet A' → BVSet A` along a complete Heyting homomorphism
`f : CompleteHeytingHom A' A`. -/
def hvMap (f : CompleteHeytingHom A' A) : BVSet.{u, w} A' → BVSet.{u, v} A
  | ⟨α, g, r⟩ => ⟨α, fun i ↦ hvMap f (g i), fun i ↦ f (r i)⟩

/-- Unfolding equation for `hvMap`. -/
theorem hvMap_mk (f : CompleteHeytingHom A' A) (α : Type u) (g : α → BVSet.{u, w} A')
    (r : α → A') : hvMap f (mk α g r) = mk α (fun i ↦ hvMap f (g i)) (fun i ↦ f (r i)) := rfl

@[simp, grind =] theorem dom_hvMap (f : CompleteHeytingHom A' A) (x : BVSet.{u, w} A') :
    (hvMap f x).dom = x.dom := by
  cases x; rfl

theorem elem_hvMap (f : CompleteHeytingHom A' A) (x : BVSet.{u, w} A') (i : x.dom) :
    (hvMap f x).elem (cast (dom_hvMap f x).symm i) = hvMap f (x.elem i) := by
  cases x; rfl

theorem val_hvMap (f : CompleteHeytingHom A' A) (x : BVSet.{u, w} A') (i : x.dom) :
    (hvMap f x).val (cast (dom_hvMap f x).symm i) = f (x.val i) := by
  cases x; rfl

private lemma hvEq_hvMap_aux (f : CompleteHeytingHom A' A) (x y : BVSet.{u, w} A') :
    hvEq (hvMap f x) (hvMap f y) = f (hvEq x y) := by
  induction x generalizing y with
  | mk α g₁ r₁ ih =>
    cases y with
    | mk β g₂ r₂ =>
      simp only [hvMap_mk, hvEq_mk, ih, map_inf, map_iInf, map_himp, map_iSup]

/-- Complete Heyting homomorphisms commute with Heyting equality along `hvMap`. -/
@[simp, grind =] theorem hvEq_hvMap (f : CompleteHeytingHom A' A) (x y : BVSet.{u, w} A') :
    hvEq (hvMap f x) (hvMap f y) = f (hvEq x y) :=
  hvEq_hvMap_aux f x y

/-- Complete Heyting homomorphisms commute with Heyting membership along `hvMap`. -/
@[simp, grind =] theorem hvMem_hvMap (f : CompleteHeytingHom A' A) (x y : BVSet.{u, w} A') :
    hvMem (hvMap f x) (hvMap f y) = f (hvMem x y) := by
  cases y with
  | mk β g r =>
    simp only [hvMap_mk, hvMem_mk, hvEq_hvMap, map_iSup, map_inf]

/-- Transport of a Boolean check name along `CompleteHeytingHom.bool A` yields
the `A`-check name. -/
@[simp, grind =] theorem hvMap_bool_check (s : PSet.{u}) :
    hvMap (CompleteHeytingHom.bool A) (check (B := Bool) s) = check (B := A) s := by
  induction s with
  | mk α F ih =>
    simp only [check_mk, hvMap_mk, map_top]
    congr 1
    exact funext ih

/-- Transport of a `ZFSet` check name along `CompleteHeytingHom.bool A`. -/
@[simp, grind =] theorem hvMap_bool_checkZF (s : ZFSet.{u}) :
    hvMap (CompleteHeytingHom.bool A) (checkZF (B := Bool) s) = checkZF (B := A) s :=
  hvMap_bool_check s.out

end HomTransport

section PowersetAndCollection

variable {A : Type u} [Order.Frame A]

/-- The **Heyting powerset name** `hvPower u : BVSet.{u, u} A` over a frame `A : Type u`. -/
def hvPower (u : BVSet.{u, u} A) : BVSet.{u, u} A :=
  ⟨u.dom → A,
   fun f ↦ ⟨u.dom, u.elem, f⟩,
   fun f ↦ ⨅ i : u.dom, f i ⇨ hvMem (u.elem i) u⟩

@[simp, grind =] theorem dom_hvPower (u : BVSet.{u, u} A) : (hvPower u).dom = (u.dom → A) := rfl

@[simp, grind =] theorem elem_hvPower (u : BVSet.{u, u} A) (f : u.dom → A) :
    (hvPower u).elem f = ⟨u.dom, u.elem, f⟩ := rfl

@[simp, grind =] theorem val_hvPower (u : BVSet.{u, u} A) (f : u.dom → A) :
    (hvPower u).val f = ⨅ i : u.dom, f i ⇨ hvMem (u.elem i) u := rfl

/-- **Powerset Axiom Evaluation**:
`⟦v ∈ hvPower u⟧_A = ⨅ i : v.dom, v.val i ⇨ ⟦v.elem i ∈ u⟧_A`. -/
theorem hvMem_hvPower (u v : BVSet.{u, u} A) :
    hvMem v (hvPower u) = ⨅ i : v.dom, v.val i ⇨ hvMem (v.elem i) u := by
  refine le_antisymm ?_ ?_
  · rw [hvPower, hvMem_mk]
    refine iSup_le fun f ↦ le_iInf fun i ↦ le_himp_iff.2 ?_
    let uf : BVSet.{u, u} A := ⟨u.dom, u.elem, f⟩
    let w : A := ⨅ k : u.dom, f k ⇨ hvMem (u.elem k) u
    calc
      (w ⊓ hvEq v uf) ⊓ v.val i
          = w ⊓ (hvEq v uf ⊓ v.val i) := by ac_rfl
      _ ≤ w ⊓ hvMem (v.elem i) uf := by
          refine inf_le_inf_left _ ?_
          rw [hvEq_eq_inf v uf]
          exact le_himp_iff.1 (inf_le_left.trans (iInf_le _ i))
      _ = w ⊓ ⨆ j : u.dom, f j ⊓ hvEq (v.elem i) (u.elem j) := by rw [hvMem_mk]
      _ = ⨆ j : u.dom, w ⊓ (f j ⊓ hvEq (v.elem i) (u.elem j)) := inf_iSup_eq _ _
      _ ≤ hvMem (v.elem i) u := by
          refine iSup_le fun j ↦ ?_
          have hj : w ⊓ f j ≤ hvMem (u.elem j) u := le_himp_iff.1 (iInf_le _ j)
          calc
            w ⊓ (f j ⊓ hvEq (v.elem i) (u.elem j))
                = hvEq (u.elem j) (v.elem i) ⊓ (w ⊓ f j) := by
                  rw [hvEq_symm (v.elem i) (u.elem j)]; ac_rfl
            _ ≤ hvEq (u.elem j) (v.elem i) ⊓ hvMem (u.elem j) u := inf_le_inf_left _ hj
            _ ≤ hvMem (v.elem i) u := hvMem_congr_left (u.elem j) (v.elem i) u
  · let a : u.dom → A := fun j ↦ hvMem (u.elem j) u ⊓ hvMem (u.elem j) v
    have hvala : (hvPower u).val a = ⊤ := by
      rw [val_hvPower, eq_top_iff]
      exact le_iInf fun j ↦ le_himp_iff.2 (inf_le_right.trans inf_le_left)
    have hle : (⨅ i : v.dom, v.val i ⇨ hvMem (v.elem i) u) ≤ hvEq v ((hvPower u).elem a) := by
      rw [hvEq_eq_inf]
      refine le_inf (le_iInf fun i ↦ le_himp_iff.2 ?_) (le_iInf fun j ↦ le_himp_iff.2 ?_)
      · rw [elem_hvPower, hvMem_mk]
        have hstep :
            (⨅ i', v.val i' ⇨ hvMem (v.elem i') u) ⊓ v.val i ≤ hvMem (v.elem i) u :=
          le_himp_iff.1 (iInf_le _ i)
        calc
          (⨅ i', v.val i' ⇨ hvMem (v.elem i') u) ⊓ v.val i
              ≤ v.val i ⊓ hvMem (v.elem i) u := le_inf inf_le_right hstep
          _ = v.val i ⊓ ⨆ j : u.dom, u.val j ⊓ hvEq (v.elem i) (u.elem j) := by
              rw [hvMem_eq_iSup]
          _ = ⨆ j : u.dom, u.val j ⊓ (v.val i ⊓ hvEq (v.elem i) (u.elem j)) := by
              rw [inf_iSup_eq]; exact iSup_congr fun _ ↦ by ac_rfl
          _ ≤ ⨆ j : u.dom, a j ⊓ hvEq (v.elem i) (u.elem j) := by
              refine iSup_mono fun j ↦ le_inf (le_inf ?_ ?_) (inf_le_right.trans inf_le_right)
              · exact inf_le_left.trans (val_le_hvMem_elem u j)
              · calc
                  u.val j ⊓ (v.val i ⊓ hvEq (v.elem i) (u.elem j))
                      ≤ hvEq (v.elem i) (u.elem j) ⊓ v.val i :=
                        inf_le_right.trans (inf_comm _ _).le
                  _ ≤ hvEq (v.elem i) (u.elem j) ⊓ hvMem (v.elem i) v :=
                        inf_le_inf_left _ (val_le_hvMem_elem v i)
                  _ ≤ hvMem (u.elem j) v := hvMem_congr_left (v.elem i) (u.elem j) v
      · exact inf_le_right.trans inf_le_right
    rw [hvMem_eq_iSup]
    exact hle.trans (le_iSup_of_le a (by rw [hvala, top_inf_eq]))

/-- **Powerset Subset Formulation**: `⟦v ∈ hvPower u⟧_A = ⨅ y, ⟦y ∈ v⟧_A ⇨ ⟦y ∈ u⟧_A`. -/
theorem hvMem_hvPower_eq_iInf (u v : BVSet.{u, u} A) :
    hvMem v (hvPower u) = ⨅ y : BVSet.{u, u} A, hvMem y v ⇨ hvMem y u := by
  rw [hvMem_hvPower]
  refine le_antisymm (le_iInf fun y ↦ le_himp_iff.2 ?_) (le_iInf fun i ↦ le_himp_iff.2 ?_)
  · rw [hvMem_eq_iSup y v, inf_iSup_eq]
    refine iSup_le fun i ↦ ?_
    have hvi : (⨅ i', v.val i' ⇨ hvMem (v.elem i') u) ⊓ v.val i ≤ hvMem (v.elem i) u :=
      le_himp_iff.1 (iInf_le _ i)
    calc
      (⨅ i', v.val i' ⇨ hvMem (v.elem i') u) ⊓ (v.val i ⊓ hvEq y (v.elem i))
          = hvEq (v.elem i) y ⊓ ((⨅ i', v.val i' ⇨ hvMem (v.elem i') u) ⊓ v.val i) := by
            rw [hvEq_symm y (v.elem i)]; ac_rfl
      _ ≤ hvEq (v.elem i) y ⊓ hvMem (v.elem i) u := inf_le_inf_left _ hvi
      _ ≤ hvMem y u := hvMem_congr_left (v.elem i) y u
  · exact le_himp_iff.1 ((iInf_le _ (v.elem i)).trans <| himp_le_himp_right (val_le_hvMem_elem v i))

/-- Small bounding witness name `w : BVSet.{u, u} A` for the Collection axiom relative to `x` and
a binary value assignment `Φ`. -/
noncomputable def hvCollectionWitness (x : BVSet.{u, u} A)
    (Φ : BVSet.{u, u} A → BVSet.{u, u} A → A) : BVSet.{u, u} A :=
  ⟨Σ i : x.dom, {a : A // ∃ y : BVSet.{u, u} A, Φ (x.elem i) y = a},
   fun p ↦ Classical.choose p.2.property,
   fun _ ↦ ⊤⟩

/-- Every `x.elem i` achieves at least as large a supremum inside `hvCollectionWitness x Φ` as over
the entire universe `BVSet.{u, u} A`. -/
theorem iSup_le_hvCollectionWitness (x : BVSet.{u, u} A)
    (Φ : BVSet.{u, u} A → BVSet.{u, u} A → A) (i : x.dom) :
    (⨆ y : BVSet.{u, u} A, Φ (x.elem i) y) ≤
      ⨆ j : (hvCollectionWitness x Φ).dom,
        (hvCollectionWitness x Φ).val j ⊓ Φ (x.elem i) ((hvCollectionWitness x Φ).elem j) := by
  refine iSup_le fun y ↦ ?_
  let p : (hvCollectionWitness x Φ).dom := ⟨i, Φ (x.elem i) y, ⟨y, rfl⟩⟩
  have hp : Φ (x.elem i) ((hvCollectionWitness x Φ).elem p) = Φ (x.elem i) y :=
    Classical.choose_spec p.2.property
  refine le_iSup_of_le p ?_
  have hval : (hvCollectionWitness x Φ).val p = ⊤ := rfl
  rw [hval, top_inf_eq, hp]

/-- Bounded implication inequality for `hvCollectionWitness`. -/
theorem iInf_himp_iSup_le_hvCollectionWitness (x : BVSet.{u, u} A)
    (Φ : BVSet.{u, u} A → BVSet.{u, u} A → A) :
    (⨅ i : x.dom, x.val i ⇨ ⨆ y : BVSet.{u, u} A, Φ (x.elem i) y) ≤
      ⨅ i : x.dom, x.val i ⇨
        ⨆ j : (hvCollectionWitness x Φ).dom,
          (hvCollectionWitness x Φ).val j ⊓ Φ (x.elem i) ((hvCollectionWitness x Φ).elem j) :=
  iInf_mono fun i ↦ himp_le_himp_left (iSup_le_hvCollectionWitness x Φ i)

end PowersetAndCollection

section CheckAbsoluteness

variable {A : Type v} [Order.Frame A]

/-- Ground pre-sets that are extensionally equivalent map to check names with `hvEq = ⊤`. -/
theorem hvEq_check_of_equiv {x y : PSet.{u}} (h : PSet.Equiv x y) :
    hvEq (check (B := A) x) (check y) = ⊤ := by
  rw [← hvMap_bool_check (A := A), ← hvMap_bool_check (A := A), hvEq_hvMap, hvEq_eq_bvEq,
    bvEq_check_of_equiv h]
  rfl

/-- Ground pre-sets that are not extensionally equivalent map to check names with `hvEq = ⊥`. -/
theorem hvEq_check_of_not_equiv {x y : PSet.{u}} (h : ¬ PSet.Equiv x y) :
    hvEq (check (B := A) x) (check y) = ⊥ := by
  rw [← hvMap_bool_check (A := A), ← hvMap_bool_check (A := A), hvEq_hvMap, hvEq_eq_bvEq,
    bvEq_check_of_not_equiv h]
  rfl

/-- Ground pre-set membership `x ∈ y` gives `⟦check x ∈ check y⟧_A = ⊤`. -/
theorem hvMem_check_of_mem {x y : PSet.{u}} (h : x ∈ y) :
    hvMem (check (B := A) x) (check y) = ⊤ := by
  rw [← hvMap_bool_check (A := A), ← hvMap_bool_check (A := A), hvMem_hvMap, hvMem_eq_bvMem,
    bvMem_check_of_mem h]
  rfl

/-- Ground pre-set non-membership `x ∉ y` gives `⟦check x ∈ check y⟧_A = ⊥`. -/
theorem hvMem_check_of_not_mem {x y : PSet.{u}} (h : x ∉ y) :
    hvMem (check (B := A) x) (check y) = ⊥ := by
  rw [← hvMap_bool_check (A := A), ← hvMap_bool_check (A := A), hvMem_hvMap, hvMem_eq_bvMem,
    bvMem_check_of_not_mem h]
  rfl

/-- In any nontrivial frame, `check` reflects and preserves `PSet.Equiv`. -/
@[simp, grind =] theorem hvEq_check_eq_top_iff [Nontrivial A] {x y : PSet.{u}} :
    hvEq (check (B := A) x) (check y) = ⊤ ↔ PSet.Equiv x y := by
  refine ⟨fun h ↦ ?_, hvEq_check_of_equiv⟩
  by_contra hne
  rw [hvEq_check_of_not_equiv hne] at h
  exact bot_ne_top h

/-- In any nontrivial frame, `check` reflects and preserves pre-set membership. -/
@[simp, grind =] theorem hvMem_check_eq_top_iff [Nontrivial A] {x y : PSet.{u}} :
    hvMem (check (B := A) x) (check y) = ⊤ ↔ x ∈ y := by
  refine ⟨fun h ↦ ?_, hvMem_check_of_mem⟩
  by_contra hnm
  rw [hvMem_check_of_not_mem hnm] at h
  exact bot_ne_top h

/-- **Technical Lemma (i)** for `checkZF`:
`⟦u ∈ checkZF v⟧_A = ⨆ x ∈ v, ⟦u = checkZF x⟧_A`. -/
theorem hvMem_checkZF_eq_iSup (u : BVSet.{u, v} A) (v : ZFSet.{u}) :
    hvMem u (checkZF (B := A) v) = ⨆ x ∈ v, hvEq u (checkZF (B := A) x) := by
  have hv : ∃ α F, v.out = PSet.mk α F := by cases v.out with | mk α F => exact ⟨α, F, rfl⟩
  rcases hv with ⟨α, F, hout⟩
  rw [checkZF_def, hout, check_mk, hvMem_mk]
  simp only [top_inf_eq]
  refine le_antisymm (iSup_le fun i ↦ ?_) (iSup₂_le fun x hx ↦ ?_)
  · let x : ZFSet.{u} := ZFSet.mk (F i)
    have hx : x ∈ v := by
      rw [← ZFSet.mk_out v, hout, ZFSet.mk_mem_iff]
      exact ⟨i, PSet.Equiv.refl _⟩
    have heq : hvEq (check (B := A) (F i)) (checkZF (B := A) x) = ⊤ := by
      rw [checkZF_def]
      refine hvEq_check_of_equiv ?_
      exact ZFSet.exact ((ZFSet.mk_out x).symm)
    refine le_iSup₂_of_le x hx ?_
    calc
      hvEq u (check (F i))
          = hvEq u (check (F i)) ⊓ hvEq (check (F i)) (checkZF x) := by rw [heq, inf_top_eq]
      _ ≤ hvEq u (checkZF x) := hvEq_trans _ _ _
  · rw [← ZFSet.mk_out v, hout, ← ZFSet.mk_out x, ZFSet.mk_mem_iff] at hx
    rcases hx with ⟨i, hi⟩
    have heq : hvEq (checkZF (B := A) x) (check (B := A) (F i)) = ⊤ := by
      rw [checkZF_def]
      exact hvEq_check_of_equiv hi
    refine le_iSup_of_le i ?_
    calc
      hvEq u (checkZF x)
          = hvEq u (checkZF x) ⊓ hvEq (checkZF x) (check (F i)) := by rw [heq, inf_top_eq]
      _ ≤ hvEq u (check (F i)) := hvEq_trans _ _ _

/-- **Technical Lemma (ii)** equality in a nontrivial frame:
`⟦checkZF x = checkZF y⟧_A = ⊤ ↔ x = y`. -/
@[simp, grind =] theorem hvEq_checkZF_eq_top_iff [Nontrivial A] {x y : ZFSet.{u}} :
    hvEq (checkZF (B := A) x) (checkZF y) = ⊤ ↔ x = y := by
  rw [checkZF_def, checkZF_def, hvEq_check_eq_top_iff, ← ZFSet.eq, ZFSet.mk_out, ZFSet.mk_out]

/-- **Technical Lemma (ii)** membership in a nontrivial frame:
`⟦checkZF x ∈ checkZF y⟧_A = ⊤ ↔ x ∈ y`. -/
@[simp, grind =] theorem hvMem_checkZF_eq_top_iff [Nontrivial A] {x y : ZFSet.{u}} :
    hvMem (checkZF (B := A) x) (checkZF y) = ⊤ ↔ x ∈ y := by
  rw [checkZF_def, checkZF_def, hvMem_check_eq_top_iff, ← ZFSet.mk_mem_iff, ZFSet.mk_out,
    ZFSet.mk_out]

/-- **Technical Lemma (iii)**: every `Bool`-name `x : BVSet.{u, 0} Bool` is equivalent in
`BVSet Bool` to `checkZF v` for a unique `v : ZFSet.{u}`. -/
theorem exists_unique_checkZF_of_bool (x : BVSet.{u, 0} Bool) :
    ∃! v : ZFSet.{u}, hvEq x (checkZF (B := Bool) v) = true := by
  induction x using BVSet.rec with
  | mk α f w ih =>
    choose g hg _ using ih
    let P : Type u := {i : α // w i = true}
    let v : ZFSet.{u} := ZFSet.range (fun p : P ↦ g p.val)
    have hv_eq : hvEq (mk α f w) (checkZF (B := Bool) v) = true := by
      have hout : ∃ γ F, v.out = PSet.mk γ F := by
        cases v.out with | mk γ F => exact ⟨γ, F, rfl⟩
      rcases hout with ⟨γ, F, hout⟩
      change hvEq (mk α f w) (checkZF (B := Bool) v) = (⊤ : Bool)
      rw [hvEq_eq_inf, eq_top_iff, le_inf_iff]
      refine ⟨le_iInf fun i ↦ le_himp_iff.2 ?_, ?_⟩
      · cases hi : w i with
        | false =>
          refine inf_le_right.trans ?_
          change w i ≤ _
          rw [hi]
          exact bot_le
        | true =>
          have hmem : g i ∈ v := ZFSet.mem_range.mpr ⟨⟨i, hi⟩, rfl⟩
          have hgi : hvMem (checkZF (B := Bool) (g i)) (checkZF v) = true :=
            hvMem_checkZF_eq_top_iff.mpr hmem
          have hfx := hvMem_congr_left (checkZF (B := Bool) (g i)) (f i) (checkZF v)
          rw [hvEq_symm (checkZF (g i)) (f i), hg i, hgi, inf_idem] at hfx
          exact inf_le_left.trans hfx
      · rw [checkZF_def, hout, check_mk]
        refine le_iInf fun j ↦ le_himp_iff.2 ?_
        let y : ZFSet.{u} := ZFSet.mk (F j)
        have hy : y ∈ v := by
          rw [← ZFSet.mk_out v, hout, ZFSet.mk_mem_iff]
          exact ⟨j, PSet.Equiv.refl _⟩
        obtain ⟨⟨i, hi⟩, hgi⟩ := ZFSet.mem_range.mp hy
        have heqf : hvEq (check (B := Bool) (F j)) (f i) = true := by
          have heq1 : hvEq (check (B := Bool) (F j)) (checkZF (B := Bool) y) = true := by
            rw [checkZF_def]
            exact hvEq_check_of_equiv (ZFSet.exact (ZFSet.mk_out y).symm)
          have heq2 : hvEq (checkZF (B := Bool) y) (f i) = true := by
            rw [← hgi, hvEq_symm]
            exact hg i
          change hvEq (check (B := Bool) (F j)) (f i) = (⊤ : Bool)
          rw [eq_top_iff]
          calc
            (⊤ : Bool) = hvEq (check (F j)) (checkZF y) ⊓ hvEq (checkZF y) (f i) := by
                  rw [heq1, heq2]; rfl
            _ ≤ hvEq (check (F j)) (f i) := hvEq_trans _ _ _
        have hmem_fi : hvMem (f i) (mk α f w) = true := by
          have hw : w i ≤ hvMem (f i) (mk α f w) := val_le_hvMem_elem (mk α f w) i
          rw [hi] at hw
          exact top_unique hw
        have hmem_elem := hvMem_congr_left (f i) (check (B := Bool) (F j)) (mk α f w)
        rw [hvEq_symm (f i) (check (F j)), heqf, hmem_fi, inf_idem] at hmem_elem
        have hmt : hvMem (check (B := Bool) (F j)) (mk α f w) = ⊤ := hmem_elem rfl
        exact inf_le_left.trans hmt.ge
    refine ⟨v, hv_eq, fun v' hv' ↦ ?_⟩
    have h12 : hvEq (checkZF (B := Bool) v') (checkZF v) = (⊤ : Bool) := by
      rw [eq_top_iff]
      calc
        (⊤ : Bool) = hvEq (checkZF v') (mk α f w) ⊓ hvEq (mk α f w) (checkZF v) := by
              rw [hvEq_symm, hv', hv_eq]; rfl
        _ ≤ hvEq (checkZF v') (checkZF v) := hvEq_trans _ _ _
    exact hvEq_checkZF_eq_top_iff.mp h12

/-- Positive benchmark witness on `Fin 3`: `z ↦ ⟦empty ∈ z⟧` is a nontrivial
`(Fin 3)`-extensional predicate taking both `⊥` and `⊤`. -/
theorem exists_isHVExtensional_nontrivial_fin_three :
    ∃ Φ : BVSet.{u, 0} (Fin 3) → Fin 3,
      IsHVExtensional Φ ∧ Φ empty = 0 ∧ Φ (singleton empty) = 2 := by
  refine ⟨fun z ↦ hvMem empty z, isHVExtensional_hvMem_right empty, hvMem_empty empty, ?_⟩
  dsimp only
  rw [hvMem_singleton, hvEq_refl]
  rfl

/-- Negative benchmark witness on `Fin 3`: inspecting `Nonempty z.dom` fails `IsHVExtensional`
because a phantom `0`-weighted element is equal to `empty` with value `2`. -/
theorem exists_not_isHVExtensional_fin_three :
    ∃ Φ : BVSet.{u, 0} (Fin 3) → Fin 3, ¬ IsHVExtensional Φ := by
  classical
  refine ⟨fun z ↦ if Nonempty z.dom then 2 else 0, fun hΦ ↦ ?_⟩
  let y : BVSet.{u, 0} (Fin 3) := ⟨PUnit.{u + 1}, fun _ ↦ empty, fun _ ↦ 0⟩
  have hyx : hvEq y empty = ⊤ := by
    rw [empty_def, hvEq_mk, eq_top_iff, le_inf_iff]
    refine ⟨le_iInf fun _ ↦ le_himp_iff.2 ?_, le_iInf fun j ↦ j.elim⟩
    exact (le_of_eq (by decide : (⊤ : Fin 3) ⊓ (0 : Fin 3) = ⊥)).trans bot_le
  have hle := hΦ y empty
  rw [hyx, top_inf_eq] at hle
  have hnp : Nonempty y.dom := ⟨PUnit.unit⟩
  have hemp : ¬ Nonempty (empty : BVSet.{u, 0} (Fin 3)).dom := fun ⟨e⟩ ↦ by
    rw [dom_empty] at e
    exact e.elim
  dsimp only at hle
  simp only [hnp, hemp, ↓reduceIte] at hle
  exact absurd hle (by decide)

end CheckAbsoluteness

end Forcing.BVSet

/-! ### Refinable Frames -/

namespace Order.Frame

/-- A frame `A` is **refinable** if every subset `S : Set A` admits a pairwise disjoint subset
`T : Set A` refining `S` (`∀ b ∈ T, ∃ a ∈ S, b ≤ a`) with `sSup T = sSup S`. -/
def IsRefinable (A : Type v) [Order.Frame A] : Prop :=
  ∀ S : Set A, ∃ T : Set A, (∀ b ∈ T, ∃ a ∈ S, b ≤ a) ∧ T.Pairwise Disjoint ∧ sSup T = sSup S

/-- Characterization of `Order.Frame.IsRefinable`. -/
@[grind =] theorem isRefinable_iff {A : Type v} [Order.Frame A] :
    IsRefinable A ↔
      ∀ S : Set A, ∃ T : Set A, (∀ b ∈ T, ∃ a ∈ S, b ≤ a) ∧ T.Pairwise Disjoint ∧ sSup T = sSup S :=
  Iff.rfl

/-- Every complete Boolean algebra is refinable (by Zorn's lemma). -/
theorem isRefinable_of_completeBooleanAlgebra (B : Type v) [CompleteBooleanAlgebra B] :
    IsRefinable B := by
  classical
  intro S
  let M : Set B := {b : B | b ≠ ⊥ ∧ ∃ a ∈ S, b ≤ a}
  let Fam : Set (Set B) := {T : Set B | T ⊆ M ∧ T.Pairwise Disjoint}
  have hZorn : ∃ T, Maximal (· ∈ Fam) T := by
    refine zorn_subset Fam fun C hCF hC ↦ ⟨⋃₀ C, ⟨?_, ?_⟩, fun _ ↦ subset_sUnion_of_mem⟩
    · rintro b ⟨T, hTC, hbT⟩
      exact (hCF hTC).1 hbT
    · rintro b₁ ⟨T₁, hT₁, hb₁⟩ b₂ ⟨T₂, hT₂, hb₂⟩ hne
      rcases hC.total hT₁ hT₂ with hsub | hsub
      · exact (hCF hT₂).2 (hsub hb₁) hb₂ hne
      · exact (hCF hT₁).2 hb₁ (hsub hb₂) hne
  obtain ⟨T, hT⟩ := hZorn
  refine ⟨T, fun b hb ↦ (hT.prop.1 hb).2, hT.prop.2, le_antisymm ?_ ?_⟩
  · exact sSup_le fun b hb ↦ let ⟨a, haS, hba⟩ := (hT.prop.1 hb).2; hba.trans (le_sSup haS)
  · by_contra hnot
    let s₀ := sSup T
    let d := sSup S ⊓ s₀ᶜ
    have hd_ne : d ≠ ⊥ := fun hd ↦ hnot (disjoint_compl_right_iff.1 (disjoint_iff.2 hd))
    have hd_sup : (⨆ a ∈ S, d ⊓ a) ≠ ⊥ := by
      have hs : (⨆ a ∈ S, a) = sSup S := le_antisymm
        (iSup₂_le fun _ ha ↦ le_sSup ha) (sSup_le fun _ ha ↦ le_iSup₂ (f := fun a _ ↦ a) _ ha)
      rwa [← inf_iSup₂_eq, hs, inf_eq_left.2 inf_le_left]
    have hex : ∃ a ∈ S, d ⊓ a ≠ ⊥ := by
      by_contra hall
      push Not at hall
      exact hd_sup (iSup₂_eq_bot.2 hall)
    obtain ⟨a₀, ha₀S, hc_ne⟩ := hex
    let c₀ := d ⊓ a₀
    have hc_disj : ∀ b ∈ T, Disjoint c₀ b := fun b hb ↦ disjoint_iff.2 <| le_antisymm
      ((inf_le_inf (inf_le_left.trans inf_le_right) (le_sSup hb)).trans compl_inf_eq_bot.le) bot_le
    have hc_notMem : c₀ ∉ T := fun hcT ↦ hc_ne (disjoint_self.1 (hc_disj c₀ hcT))
    have hins : insert c₀ T ∈ Fam :=
      ⟨insert_subset ⟨hc_ne, a₀, ha₀S, inf_le_right⟩ hT.prop.1,
        hT.prop.2.insert fun b hb _ ↦ ⟨hc_disj b hb, (hc_disj b hb).symm⟩⟩
    exact hc_notMem ((hT.eq_of_subset hins (subset_insert c₀ T)).symm ▸ mem_insert c₀ T)

/-- Every finite complete linear frame is refinable. -/
theorem isRefinable_of_finite_linearOrder (A : Type v) [CompleteLinearOrder A] [Finite A] :
    IsRefinable A := by
  intro S
  by_cases hbot : sSup S = ⊥
  · exact ⟨∅, fun _ h ↦ h.elim, pairwise_empty _, by simpa using hbot.symm⟩
  · have hne : S.Nonempty := by
      by_contra hemp
      rw [not_nonempty_iff_eq_empty.mp hemp, sSup_empty] at hbot
      exact hbot rfl
    obtain ⟨m, hm⟩ := (Set.toFinite S).exists_maximal hne
    have hms : sSup S = m := le_antisymm
      (sSup_le fun a ha ↦ le_of_not_gt fun hlt ↦ hlt.not_ge (hm.le_of_ge ha hlt.le))
      (le_sSup hm.prop)
    refine ⟨{sSup S}, fun b hb ↦ ?_, Set.pairwise_singleton _ _, sSup_singleton⟩
    rw [Set.mem_singleton_iff] at hb
    exact ⟨m, hm.prop, (hb.trans hms).le⟩

/-- The three-element chain `Fin 3` is refinable. -/
theorem isRefinable_fin_three : IsRefinable (Fin 3) :=
  isRefinable_of_finite_linearOrder (Fin 3)

end Order.Frame

end
