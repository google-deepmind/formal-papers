/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.Frame.GeneratorPresentation
public import PaperLib.Order.Frame.PartialFrame.Congruence
public import PaperLib.Order.Frame.Regular

/-!
# Join-Semilattice Free Frames, Preframes, and the Preframe Coverage Theorem

This module constructs the free bounded distributive lattice `Order.FreeBoundedDistrib S` and free
frame `Order.FreeSupFrame S` over a join-semilattice with bottom `[SemilatticeSup S] [OrderBot S]`,
defines preframe homomorphisms `Order.PreframeMorphism` and preframe congruences
`Order.PreframeCongruence`, establishes the equivalence between presented join-semilattice frames
`Order.PresentedSupFrame S R` and generator-relation frame presentations
`Order.GenPresentedFrame S (Order.PresentedSupFrame.supPresentationRel R)`, and proves the
Johnstone–Vickers preframe coverage theorem. All results are proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `Order.FreeBoundedDistrib`, `Order.FreeBoundedDistrib.mkFinset`, `Order.FreeBoundedDistrib.of`,
  `Order.FreeBoundedDistrib.liftInf`, `Order.FreeBoundedDistrib.lift`: free bounded distributive
  lattice over `[SemilatticeSup S] [OrderBot S]` and its universal extensions.
- `Order.FreeSupFrame`, `Order.FreeSupFrame.of`, `Order.FreeSupFrame.liftIdeal`,
  `Order.FreeSupFrame.lift`: join-semilattice free frame realized as the ideal completion
  `Order.Ideal (Order.FreeBoundedDistrib S)`.
- `Order.PreframeMorphism`, `FrameHom.toPreframeMorphism`, `Order.PreframeCongruence`,
  `Order.PreframeCongruence.closure`, `Order.PreframeCongruence.ker`: preframe homomorphisms
  (preserving `⊤`, `⊓`, and nonempty directed joins) and preframe congruences.
- `Order.PresentedSupFrame`, `Order.PresentedSupFrame.mkHom`, `Order.PresentedSupFrame.of`,
  `Order.PresentedSupFrame.lift`, `Order.PresentedSupFrame.supPresentationRel`,
  `Order.PresentedSupFrame.liftFreePreframe`, `Order.PresentedSupFrame.liftPreframe`:
  quotient frames modulo relations on `Order.FreeSupFrame S` and their free preframe extensions.

## Main results

- `Order.FreeBoundedDistrib.lift_unique`, `Order.FreeSupFrame.lift_unique`,
  `Order.PresentedSupFrame.lift_unique`: uniqueness in the universal properties of
  `Order.FreeBoundedDistrib`, `Order.FreeSupFrame`, and `Order.PresentedSupFrame`.
- `Order.FreeSupFrame.mem_sSup_of_directedOn`: characterization of nonempty directed joins in
  `Order.Ideal D` as set-theoretic unions.
- `Order.PreframeCongruence.exists_frame_ker_eq`: kernel realization of every preframe congruence
  on a frame via saturated Scott-closed lower sets.
- `Order.PresentedSupFrame.equivGenPresentedFrame`: order isomorphism between
  `Order.PresentedSupFrame S R` and `Order.GenPresentedFrame S (supPresentationRel R)`.
- `Order.PresentedSupFrame.preframeClosure_eq_frameClosure`: Johnstone–Vickers preframe coverage
  theorem identifying preframe congruence closure with frame congruence closure under
  generator-join stability.
- `Order.FreeSupFrame.preframeMorphism_ext`, `Order.PresentedSupFrame.liftPreframe_of`,
  `Order.PresentedSupFrame.liftPreframe_unique`: generator extensionality and universal preframe
  extension out of `Order.PresentedSupFrame S R`.

## References

- P. T. Johnstone and S. Vickers, *Preframe presentations present*, in *Category Theory (Como,
  1990)*, Lecture Notes in Mathematics **1488**, Springer, Berlin, 1991, pp. 193–212,
  `doi:10.1007/bfb0084221`.
- S. Vickers, *Topology via Logic*, Cambridge Tracts in Theoretical Computer Science **5**,
  Cambridge University Press, 1989, ISBN 0-521-57651-2.

## Tags

frame, preframe, join-semilattice, free distributive lattice, ideal completion, preframe coverage
-/

public section

universe u v w

namespace Order

/-! ### Free bounded distributive lattices over join-semilattices with bottom -/

section FreeBoundedDistrib

section SemilatticeSupPart

variable (S : Type u) [SemilatticeSup S]

/-- Preorder on finite formal meets `Finset S` generating `Order.FreeBoundedDistrib S`. -/
@[expose]
def FreeBoundedDistrib.rel (K₁ K₂ : Finset S) : Prop :=
  ∀ s₂ ∈ K₂, ∃ s₁ ∈ K₁, s₁ ≤ s₂

/-- Equivalence relation on `Finset S` identifying mutually refining finite formal meets. -/
@[expose]
def FreeBoundedDistrib.setoid : Setoid (Finset S) where
  r K₁ K₂ := FreeBoundedDistrib.rel S K₁ K₂ ∧ FreeBoundedDistrib.rel S K₂ K₁
  iseqv :=
    ⟨fun _ ↦ ⟨fun s hs ↦ ⟨s, hs, le_rfl⟩, fun s hs ↦ ⟨s, hs, le_rfl⟩⟩,
     fun h ↦ ⟨h.2, h.1⟩,
     fun h₁ h₂ ↦
       ⟨fun _ hs₃ ↦
          let ⟨_, hs₂, h23⟩ := h₂.1 _ hs₃
          let ⟨s₁, hs₁, h12⟩ := h₁.1 _ hs₂
          ⟨s₁, hs₁, h12.trans h23⟩,
        fun _ hs₁ ↦
          let ⟨_, hs₂, h12⟩ := h₁.2 _ hs₁
          let ⟨s₃, hs₃, h23⟩ := h₂.2 _ hs₂
          ⟨s₃, hs₃, h23.trans h12⟩⟩⟩

/-- Free bounded distributive lattice generated by a join-semilattice with bottom `S`. Elements are
equivalence classes of finite formal meets `K : Finset S`. -/
@[expose]
def FreeBoundedDistrib : Type u := Quotient (FreeBoundedDistrib.setoid S)

namespace FreeBoundedDistrib

variable {S}

/-- Canonical quotient map `Finset S → Order.FreeBoundedDistrib S`. -/
@[expose]
def mkFinset (K : Finset S) : FreeBoundedDistrib S := Quotient.mk (setoid S) K

/-- Embedding `S → Order.FreeBoundedDistrib S`. -/
@[expose]
def of (s : S) : FreeBoundedDistrib S := mkFinset {s}

/-- Unfolding equation for `Order.FreeBoundedDistrib.of`. -/
theorem of_def (s : S) : of s = mkFinset {s} := rfl

/-- Induction principle for `Order.FreeBoundedDistrib S` from `Finset S` meets. -/
lemma ind {motive : FreeBoundedDistrib S → Prop}
    (h : ∀ K : Finset S, motive (mkFinset K)) (q : FreeBoundedDistrib S) : motive q :=
  Quotient.ind h q

/-- Distributive lattice structure on `Order.FreeBoundedDistrib S`. -/
noncomputable instance instDistribLattice : DistribLattice (FreeBoundedDistrib S) where
  le := Quotient.lift₂ (rel S) fun _ _ _ _ h₁ h₂ ↦ propext
    ⟨fun h s₃ hs₃ ↦
        let ⟨_, hs₂, h23⟩ := h₂.1 s₃ hs₃
        let ⟨_, hs₁, h12⟩ := h _ hs₂
        let ⟨s₀, hs₀, h01⟩ := h₁.2 _ hs₁
        ⟨s₀, hs₀, (h01.trans h12).trans h23⟩,
     fun h s₃ hs₃ ↦
        let ⟨_, hs₂, h23⟩ := h₂.2 s₃ hs₃
        let ⟨_, hs₁, h12⟩ := h _ hs₂
        let ⟨s₀, hs₀, h01⟩ := h₁.1 _ hs₁
        ⟨s₀, hs₀, (h01.trans h12).trans h23⟩⟩
  le_refl := ind fun _ s hs ↦ ⟨s, hs, le_rfl⟩
  le_trans := ind fun _ ↦ ind fun _ ↦ ind fun _ h₁₂ h₂₃ s₃ hs₃ ↦
    let ⟨_, hs₂, h23⟩ := h₂₃ s₃ hs₃
    let ⟨s₁, hs₁, h12⟩ := h₁₂ _ hs₂
    ⟨s₁, hs₁, h12.trans h23⟩
  le_antisymm := ind fun _ ↦ ind fun _ h₁ h₂ ↦ Quotient.sound ⟨h₁, h₂⟩
  sup := by
    classical
    refine Quotient.map₂ (fun K₁ K₂ : Finset S ↦ (K₁ ×ˢ K₂).image (fun p ↦ p.1 ⊔ p.2)) ?_
    intro a₁ b₁ h₁ a₂ b₂ h₂
    constructor
    · rintro _ h
      obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
      obtain ⟨u, hu, hux⟩ := h₁.1 x hx
      obtain ⟨v, hv, hvy⟩ := h₂.1 y hy
      exact ⟨u ⊔ v, Finset.mem_image.mpr ⟨(u, v), Finset.mem_product.mpr ⟨hu, hv⟩, rfl⟩,
        sup_le_sup hux hvy⟩
    · rintro _ h
      obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
      obtain ⟨u, hu, hux⟩ := h₁.2 x hx
      obtain ⟨v, hv, hvy⟩ := h₂.2 y hy
      exact ⟨u ⊔ v, Finset.mem_image.mpr ⟨(u, v), Finset.mem_product.mpr ⟨hu, hv⟩, rfl⟩,
        sup_le_sup hux hvy⟩
  le_sup_left := ind fun K₁ ↦ ind fun K₂ ↦ by
    classical
    intro t ht
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp ht
    exact ⟨x, (Finset.mem_product.mp hxy).1, le_sup_left⟩
  le_sup_right := ind fun K₁ ↦ ind fun K₂ ↦ by
    classical
    intro t ht
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp ht
    exact ⟨y, (Finset.mem_product.mp hxy).2, le_sup_right⟩
  sup_le := ind fun K₁ ↦ ind fun K₂ ↦ ind fun U h₁ h₂ ↦ by
    classical
    intro u hu
    obtain ⟨x, hx, hxu⟩ := h₁ u hu
    obtain ⟨y, hy, hyu⟩ := h₂ u hu
    exact ⟨x ⊔ y, Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, rfl⟩,
      sup_le hxu hyu⟩
  inf := by
    classical
    exact Quotient.map₂ (· ∪ ·) fun _ _ h₁ _ _ h₂ ↦
      ⟨fun s hs ↦ (Finset.mem_union.mp hs).elim
         (fun h ↦ let ⟨t, ht, hts⟩ := h₁.1 s h; ⟨t, Finset.mem_union_left _ ht, hts⟩)
         (fun h ↦ let ⟨t, ht, hts⟩ := h₂.1 s h; ⟨t, Finset.mem_union_right _ ht, hts⟩),
       fun s hs ↦ (Finset.mem_union.mp hs).elim
         (fun h ↦ let ⟨t, ht, hts⟩ := h₁.2 s h; ⟨t, Finset.mem_union_left _ ht, hts⟩)
         (fun h ↦ let ⟨t, ht, hts⟩ := h₂.2 s h; ⟨t, Finset.mem_union_right _ ht, hts⟩)⟩
  inf_le_left := ind fun K₁ ↦ ind fun K₂ ↦ by
    classical
    intro x hx; exact ⟨x, Finset.mem_union_left _ hx, le_rfl⟩
  inf_le_right := ind fun K₁ ↦ ind fun K₂ ↦ by
    classical
    intro y hy; exact ⟨y, Finset.mem_union_right _ hy, le_rfl⟩
  le_inf := ind fun L ↦ ind fun K₁ ↦ ind fun K₂ h₁ h₂ ↦ by
    classical
    intro s hs
    exact (Finset.mem_union.mp hs).elim (h₁ s) (h₂ s)
  le_sup_inf := ind fun L ↦ ind fun K₁ ↦ ind fun K₂ ↦ by
    classical
    intro t ht
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
    rcases Finset.mem_union.mp hy with hy₁ | hy₂
    · exact ⟨x ⊔ y, Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy₁⟩, rfl⟩), le_rfl⟩
    · exact ⟨x ⊔ y, Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy₂⟩, rfl⟩), le_rfl⟩

/-- Inclusion-order characterization of finite formal meets in `Order.FreeBoundedDistrib S`. -/
lemma mkFinset_le_iff {K₁ K₂ : Finset S} :
    mkFinset K₁ ≤ mkFinset K₂ ↔ ∀ s₂ ∈ K₂, ∃ s₁ ∈ K₁, s₁ ≤ s₂ := Iff.rfl

/-- Meet of two `mkFinset` classes corresponds to `Finset` union. -/
lemma mkFinset_inf (K₁ K₂ : Finset S) :
    let _ := Classical.decEq S
    mkFinset K₁ ⊓ mkFinset K₂ = mkFinset (K₁ ∪ K₂) := by
  classical
  rfl

/-- Join of two `mkFinset` classes corresponds to pointwise joins over the product `K₁ ×ˢ K₂`. -/
lemma mkFinset_sup (K₁ K₂ : Finset S) :
    let _ := Classical.decEq S
    mkFinset K₁ ⊔ mkFinset K₂ = mkFinset ((K₁ ×ˢ K₂).image fun p ↦ p.1 ⊔ p.2) := by
  classical
  rfl

/-- The canonical embedding `Order.FreeBoundedDistrib.of` is an order embedding. -/
@[simp] theorem of_le_of_iff {s₁ s₂ : S} : of s₁ ≤ of s₂ ↔ s₁ ≤ s₂ := by
  simp [of_def, mkFinset_le_iff]

/-- The canonical embedding `Order.FreeBoundedDistrib.of` preserves binary joins. -/
@[simp] theorem of_sup (s₁ s₂ : S) : of (s₁ ⊔ s₂) = of s₁ ⊔ of s₂ := by
  classical
  rw [of_def, of_def, of_def, mkFinset_sup]
  refine le_antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · simp only [Finset.mem_image, Finset.mem_product, Finset.mem_singleton, Prod.exists] at hx
    rcases hx with ⟨a, b, ⟨rfl, rfl⟩, rfl⟩
    exact ⟨a ⊔ b, Finset.mem_singleton_self _, le_rfl⟩
  · rw [Finset.mem_singleton] at hx
    rcases hx with rfl
    exact ⟨s₁ ⊔ s₂, Finset.mem_image.mpr ⟨(s₁, s₂),
      Finset.mem_product.mpr ⟨Finset.mem_singleton_self _, Finset.mem_singleton_self _⟩, rfl⟩,
      le_rfl⟩

end FreeBoundedDistrib

end SemilatticeSupPart

section OrderBotPart

variable {S : Type u} [SemilatticeSup S] [OrderBot S]

namespace FreeBoundedDistrib

/-- Bounded order structure on `Order.FreeBoundedDistrib S`. -/
instance instBoundedOrder : BoundedOrder (FreeBoundedDistrib S) where
  top := mkFinset ∅
  le_top := ind fun _ s hs ↦ (Finset.notMem_empty s hs).elim
  bot := mkFinset {⊥}
  bot_le := ind fun _ _ _ ↦ ⟨⊥, Finset.mem_singleton_self ⊥, bot_le⟩

/-- The canonical embedding `Order.FreeBoundedDistrib.of` preserves `⊥`. -/
@[simp] theorem of_bot : of (⊥ : S) = ⊥ := rfl

/-- Every element `mkFinset K` equals the finite meet `K.inf of`. -/
theorem mkFinset_eq_finset_inf (K : Finset S) : mkFinset K = K.inf of := by
  classical
  induction K using Finset.induction_on with
  | empty => rfl
  | insert s K _ ih =>
    rw [Finset.inf_insert, ← ih]
    refine le_antisymm ?_ ?_ <;> rw [of_def, mkFinset_inf]
    · intro x hx
      rcases Finset.mem_union.mp hx with hx1 | hx2
      · rw [Finset.mem_singleton.mp hx1]; exact ⟨s, Finset.mem_insert_self s K, le_rfl⟩
      · exact ⟨x, Finset.mem_insert_of_mem hx2, le_rfl⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxK
      · exact ⟨x, Finset.mem_union_left _ (Finset.mem_singleton_self x), le_rfl⟩
      · exact ⟨x, Finset.mem_union_right _ hxK, le_rfl⟩

/-- Every monotone map `f : S → M` into an arbitrary `[SemilatticeInf M] [OrderTop M]` extends to
an `InfTopHom (Order.FreeBoundedDistrib S) M`. -/
@[expose]
def liftInf {M : Type v} [SemilatticeInf M] [OrderTop M] (f : S → M) (hf : Monotone f) :
    InfTopHom (FreeBoundedDistrib S) M where
  toFun := Quotient.lift (fun K : Finset S ↦ K.inf f) fun _ _ ⟨h₁, h₂⟩ ↦
    le_antisymm
      (Finset.le_inf fun _ hb ↦ let ⟨_, ha, hab⟩ := h₁ _ hb; (Finset.inf_le ha).trans (hf hab))
      (Finset.le_inf fun _ ha ↦ let ⟨_, hb, hba⟩ := h₂ _ ha; (Finset.inf_le hb).trans (hf hba))
  map_inf' := ind fun K₁ ↦ ind fun K₂ ↦ by
    classical
    change ((K₁ ∪ K₂ : Finset S).inf f) = K₁.inf f ⊓ K₂.inf f
    exact Finset.inf_union
  map_top' := Finset.inf_empty

/-- Evaluation of `Order.FreeBoundedDistrib.liftInf` on a generator `of s`. -/
@[simp] theorem liftInf_of {M : Type v} [SemilatticeInf M] [OrderTop M]
    (f : S → M) (hf : Monotone f) (s : S) : liftInf f hf (of s) = f s :=
  Finset.inf_singleton

/-- Universal property of `Order.FreeBoundedDistrib S`: any bottom- and join-preserving map
`f : S → D` into a bounded distributive lattice extends uniquely to a `BoundedLatticeHom`. -/
@[expose]
noncomputable def lift {D : Type v} [DistribLattice D] [BoundedOrder D] (f : S → D)
    (hf_bot : f ⊥ = ⊥) (hf_sup : ∀ a b, f (a ⊔ b) = f a ⊔ f b) :
    BoundedLatticeHom (FreeBoundedDistrib S) D :=
  let hf_mono : Monotone f := fun a b hab ↦ by
    have hsup : a ⊔ b = b := sup_eq_right.mpr hab
    rw [← hsup, hf_sup]
    exact le_sup_left
  let g : InfTopHom (FreeBoundedDistrib S) D := liftInf f hf_mono
  { toFun := g
    map_inf' := map_inf g
    map_top' := map_top g
    map_sup' := ind fun K₁ ↦ ind fun K₂ ↦ by
      classical
      have hdist : ∀ a : S, K₂.inf (fun b ↦ f (a ⊔ b)) = f a ⊔ K₂.inf f := fun a ↦ by
        induction K₂ using Finset.induction_on with
        | empty => simp
        | insert b K₂ _ ih =>
          rw [Finset.inf_insert, Finset.inf_insert, hf_sup a b, ih, sup_inf_left]
      rw [mkFinset_sup]
      change ((K₁ ×ˢ K₂).image (fun p ↦ p.1 ⊔ p.2)).inf f = K₁.inf f ⊔ K₂.inf f
      induction K₁ using Finset.induction_on with
      | empty => simp
      | insert a K₁ _ ih =>
        have himg : ((insert a K₁) ×ˢ K₂).image (fun p : S × S ↦ p.1 ⊔ p.2) =
            (K₂.image fun b ↦ a ⊔ b) ∪ (K₁ ×ˢ K₂).image (fun p : S × S ↦ p.1 ⊔ p.2) := by
          ext x; simp [Finset.mem_insert, or_and_right, exists_or]
        rw [himg, Finset.inf_union, Finset.inf_insert, Finset.inf_image]
        dsimp only [Function.comp_def]
        rw [hdist a, ih, sup_inf_right]
    map_bot' := by
      change ({⊥} : Finset S).inf f = ⊥
      rw [Finset.inf_singleton, hf_bot] }

/-- Evaluation of `Order.FreeBoundedDistrib.lift` on a generator `of s`. -/
@[simp] theorem lift_of {D : Type v} [DistribLattice D] [BoundedOrder D]
    (f : S → D) (hf_bot : f ⊥ = ⊥) (hf_sup : ∀ a b, f (a ⊔ b) = f a ⊔ f b) (s : S) :
    lift f hf_bot hf_sup (of s) = f s :=
  Finset.inf_singleton

/-- Uniqueness in the universal property of `Order.FreeBoundedDistrib S`. -/
theorem lift_unique {D : Type v} [DistribLattice D] [BoundedOrder D]
    (f : S → D) (hf_bot : f ⊥ = ⊥) (hf_sup : ∀ a b, f (a ⊔ b) = f a ⊔ f b)
    (h : BoundedLatticeHom (FreeBoundedDistrib S) D) (hh : ∀ s, h (of s) = f s) :
    h = lift f hf_bot hf_sup := by
  ext q
  induction q using ind with
  | h K =>
    rw [mkFinset_eq_finset_inf, map_finset_inf, map_finset_inf]
    exact Finset.inf_congr rfl fun s _ ↦ (hh s).trans (lift_of f hf_bot hf_sup s).symm

end FreeBoundedDistrib

end OrderBotPart

end FreeBoundedDistrib

/-! ### Free frames over join-semilattices and preframes -/

section FreeSupFrame

/-- Free frame generated by a join-semilattice `(S, ⊔)`, realized as the ideal
completion `Order.Ideal (Order.FreeBoundedDistrib S)`. -/
abbrev FreeSupFrame (S : Type u) [SemilatticeSup S] : Type u :=
  Order.Ideal (FreeBoundedDistrib S)

namespace FreeSupFrame

section SemilatticeSupAPI

variable {S : Type u} [SemilatticeSup S]

/-- Canonical join-semilattice embedding `S → Order.FreeSupFrame S`. -/
@[expose]
noncomputable def of (s : S) : FreeSupFrame S :=
  Order.Ideal.principal (FreeBoundedDistrib.of s)

/-- Unfolding equation for `Order.FreeSupFrame.of`. -/
theorem of_def (s : S) : of s = Order.Ideal.principal (FreeBoundedDistrib.of s) := rfl

end SemilatticeSupAPI

section API

variable {S : Type u} [SemilatticeSup S] [OrderBot S]

/-- The canonical embedding `Order.FreeSupFrame.of` preserves `⊥`. -/
@[simp] theorem of_bot : of (⊥ : S) = (⊥ : FreeSupFrame S) := by
  rw [of_def, FreeBoundedDistrib.of_bot, Order.Ideal.principal_bot]

/-- The canonical embedding `Order.FreeSupFrame.of` preserves binary joins. -/
@[simp] theorem of_sup (s₁ s₂ : S) : of (s₁ ⊔ s₂) = of s₁ ⊔ of s₂ := by
  rw [of_def, of_def, of_def, FreeBoundedDistrib.of_sup]
  refine le_antisymm
    (Order.Ideal.principal_le_iff.mpr (Order.Ideal.mem_sup.mpr
      ⟨_, Order.Ideal.mem_principal_self, _, Order.Ideal.mem_principal_self, le_rfl⟩))
    (sup_le
      (Order.Ideal.principal_le_iff.mpr (Order.Ideal.mem_principal.mpr le_sup_left))
      (Order.Ideal.principal_le_iff.mpr (Order.Ideal.mem_principal.mpr le_sup_right)))

/-- For any bounded distributive lattice `D`, joins of nonempty directed families in `Order.Ideal D`
are set-theoretic unions. -/
theorem mem_sSup_of_directedOn {D : Type*} [DistribLattice D] [BoundedOrder D]
    {𝒮 : Set (Order.Ideal D)} (hne : 𝒮.Nonempty) (hdir : DirectedOn (· ≤ ·) 𝒮) {x : D} :
    x ∈ sSup 𝒮 ↔ ∃ I ∈ 𝒮, x ∈ I := by
  refine ⟨fun hx ↦ ?_, fun ⟨I, hI, hx⟩ ↦ le_sSup hI hx⟩
  let U : Order.Ideal D :=
    { carrier := ⋃ I ∈ 𝒮, (I : Set D)
      lower' := fun _ _ hxy hy ↦ by
        rcases Set.mem_iUnion₂.mp hy with ⟨I, hI, hyI⟩
        exact Set.mem_iUnion₂.mpr ⟨I, hI, I.lower hxy hyI⟩
      nonempty' := let ⟨I, hI⟩ := hne; let ⟨a, ha⟩ := I.nonempty
        ⟨a, Set.mem_iUnion₂.mpr ⟨I, hI, ha⟩⟩
      directed' := fun _ hx _ hy ↦ by
        rcases Set.mem_iUnion₂.mp hx with ⟨I₁, hI₁, hxI⟩
        rcases Set.mem_iUnion₂.mp hy with ⟨I₂, hI₂, hyI⟩
        obtain ⟨I, hI, h₁, h₂⟩ := hdir I₁ hI₁ I₂ hI₂
        exact ⟨_ ⊔ _, Set.mem_iUnion₂.mpr ⟨I, hI, Order.Ideal.sup_mem (h₁ hxI) (h₂ hyI)⟩,
          le_sup_left, le_sup_right⟩ }
  have hle : sSup 𝒮 ≤ U := sSup_le fun I hI d hd ↦ Set.mem_iUnion₂.mpr ⟨I, hI, hd⟩
  have hmem : x ∈ ⋃ I ∈ 𝒮, (I : Set D) := hle hx
  simpa only [Set.mem_iUnion, exists_prop, SetLike.mem_coe] using hmem

private lemma ideal_eq_biSup_principal {D : Type*} [DistribLattice D] [BoundedOrder D]
    (I : Order.Ideal D) : I = ⨆ d ∈ I, Order.Ideal.principal d :=
  le_antisymm
    (fun _ hd ↦ Order.Ideal.principal_le_iff.mp (le_biSup (fun x ↦ Order.Ideal.principal x) hd))
    (iSup₂_le fun _ hd ↦ Order.Ideal.principal_le_iff.mpr hd)

private lemma nonempty_principal_image {D : Type*} [DistribLattice D] [BoundedOrder D]
    (I : Order.Ideal D) :
    ((Order.Ideal.principal : D → Order.Ideal D) '' (I : Set D)).Nonempty :=
  ⟨Order.Ideal.principal ⊥, ⊥, I.bot_mem, rfl⟩

private lemma directedOn_principal_image {D : Type*} [SemilatticeSup D]
    (I : Order.Ideal D) :
    DirectedOn (· ≤ ·) ((Order.Ideal.principal : D → Order.Ideal D) '' (I : Set D)) := by
  rintro _ ⟨d₁, hd₁, rfl⟩ _ ⟨d₂, hd₂, rfl⟩
  exact ⟨Order.Ideal.principal (d₁ ⊔ d₂), ⟨d₁ ⊔ d₂, Order.Ideal.sup_mem hd₁ hd₂, rfl⟩,
    by simp [le_sup_left], by simp [le_sup_right]⟩

private lemma sSup_principal_image {D : Type*} [DistribLattice D] [BoundedOrder D]
    (I : Order.Ideal D) :
    sSup ((Order.Ideal.principal : D → Order.Ideal D) '' (I : Set D)) = I :=
  le_antisymm (sSup_le fun _ ⟨_, hd, hdeq⟩ ↦ hdeq ▸ Order.Ideal.principal_le_iff.mpr hd)
    fun d hd ↦ Order.Ideal.principal_le_iff.mp (le_sSup ⟨d, hd, rfl⟩)

/-- Universal frame extension from `Order.Ideal D` to any frame `M` induced by a
`BoundedLatticeHom D M`. -/
@[expose]
def liftIdeal {D : Type u} [DistribLattice D] [BoundedOrder D] {M : Type v} [Order.Frame M]
    (f : BoundedLatticeHom D M) : FrameHom (Order.Ideal D) M where
  toFun I := ⨆ d ∈ I, f d
  map_inf' I J := by
    refine le_antisymm (le_inf (iSup₂_le fun d hd ↦ le_biSup f hd.1)
      (iSup₂_le fun d hd ↦ le_biSup f hd.2)) ?_
    rw [iSup₂_inf_eq]
    refine iSup₂_le fun x hxI ↦ ?_
    rw [inf_iSup₂_eq]
    refine iSup₂_le fun y hyJ ↦ ?_
    rw [← map_inf f x y]
    exact le_biSup f ⟨I.lower inf_le_left hxI, J.lower inf_le_right hyJ⟩
  map_top' := eq_top_iff.mpr ((map_top f).symm ▸ le_biSup f (by simp))
  map_sSup' 𝒮 := by
    let m : M := ⨆ I ∈ 𝒮, ⨆ d ∈ I, f d
    have hm : sSup ((fun I : Order.Ideal D ↦ ⨆ d ∈ I, f d) '' 𝒮) = m := sSup_image
    rw [hm]
    refine le_antisymm ?_ (iSup₂_le fun I hI ↦ iSup₂_le fun d hd ↦ le_biSup f (le_sSup hI hd))
    let K : Order.Ideal D :=
      { carrier := {d : D | f d ≤ m}
        lower' := fun _ _ hab hb ↦ (OrderHomClass.mono f hab).trans hb
        nonempty' := ⟨⊥, by simp [map_bot f]⟩
        directed' := fun a ha b hb ↦
          ⟨a ⊔ b, by change f (a ⊔ b) ≤ m; rw [map_sup]; exact sup_le ha hb,
            le_sup_left, le_sup_right⟩ }
    have hK : sSup 𝒮 ≤ K := sSup_le fun I hI d hd ↦
      le_trans (le_biSup f hd) (le_biSup (fun J : Order.Ideal D ↦ ⨆ y ∈ J, f y) hI)
    exact iSup₂_le fun d hd ↦ hK hd

/-- Evaluation of `Order.FreeSupFrame.liftIdeal` on a principal ideal. -/
@[simp] theorem liftIdeal_principal {D : Type u} [DistribLattice D] [BoundedOrder D]
    {M : Type v} [Order.Frame M] (f : BoundedLatticeHom D M) (d : D) :
    liftIdeal f (Order.Ideal.principal d) = f d :=
  le_antisymm (iSup₂_le fun _ hy ↦ OrderHomClass.mono f hy)
    (le_biSup f Order.Ideal.mem_principal_self)

/-- Universal property of `Order.FreeSupFrame S`: any bottom- and join-preserving map `f : S → M`
into a frame `M` extends to a frame homomorphism `Order.FreeSupFrame S → M`. -/
@[expose]
noncomputable def lift {M : Type v} [Order.Frame M] (f : S → M) (hf_bot : f ⊥ = ⊥)
    (hf_sup : ∀ a b, f (a ⊔ b) = f a ⊔ f b) : FrameHom (FreeSupFrame S) M :=
  liftIdeal (FreeBoundedDistrib.lift f hf_bot hf_sup)

/-- Evaluation of `Order.FreeSupFrame.lift` on a generator `of s`. -/
@[simp] theorem lift_of {M : Type v} [Order.Frame M] (f : S → M) (hf_bot : f ⊥ = ⊥)
    (hf_sup : ∀ a b, f (a ⊔ b) = f a ⊔ f b) (s : S) :
    lift f hf_bot hf_sup (of s) = f s := by
  rw [lift, of_def, liftIdeal_principal, FreeBoundedDistrib.lift_of]

/-- A principal ideal on `mkFinset K` equals the finite meet `K.inf of` in `FreeSupFrame S`. -/
theorem principal_mkFinset_eq_finset_inf (K : Finset S) :
    Order.Ideal.principal (FreeBoundedDistrib.mkFinset K) = K.inf (of (S := S)) := by
  classical
  rw [FreeBoundedDistrib.mkFinset_eq_finset_inf]
  induction K using Finset.induction_on with
  | empty => simp
  | insert s K _ ih =>
    rw [Finset.inf_insert, Finset.inf_insert, ← ih, of_def]
    ext x; simp [le_inf_iff]

/-- Uniqueness in the universal property of `Order.FreeSupFrame S`. -/
theorem lift_unique {M : Type v} [Order.Frame M] (f : S → M) (hf_bot : f ⊥ = ⊥)
    (hf_sup : ∀ a b, f (a ⊔ b) = f a ⊔ f b) (h : FrameHom (FreeSupFrame S) M)
    (hh : ∀ s, h (of s) = f s) : h = lift f hf_bot hf_sup := by
  have hcomp : ∀ d : FreeBoundedDistrib S,
      h (Order.Ideal.principal d) = FreeBoundedDistrib.lift f hf_bot hf_sup d := by
    intro d
    induction d using FreeBoundedDistrib.ind with
    | h K =>
      rw [principal_mkFinset_eq_finset_inf, FreeBoundedDistrib.mkFinset_eq_finset_inf,
        map_finset_inf, map_finset_inf]
      exact Finset.inf_congr rfl fun s _ ↦
        (hh s).trans (FreeBoundedDistrib.lift_of f hf_bot hf_sup s).symm
  ext I
  conv_lhs => rw [ideal_eq_biSup_principal I]
  simp only [map_iSup]
  change ⨆ d ∈ I, h (Order.Ideal.principal d) = ⨆ d ∈ I, FreeBoundedDistrib.lift f hf_bot hf_sup d
  exact iSup_congr fun d ↦ iSup_congr fun _ ↦ hcomp d

end API

end FreeSupFrame

end FreeSupFrame

/-! ### Preframe homomorphisms and preframe congruences -/

/-- A preframe homomorphism between complete lattices `L : Type u` and `M : Type v` is an
`InfTopHom L M` preserving least upper bounds of nonempty upward-directed subsets. -/
structure PreframeMorphism (L : Type u) (M : Type v) [CompleteLattice L] [CompleteLattice M]
    extends InfTopHom L M where
  /-- Preservation of joins of nonempty upward-directed subsets. -/
  map_directed_sSup' : ∀ ⦃D : Set L⦄, D.Nonempty → DirectedOn (· ≤ ·) D →
    toFun (sSup D) = sSup (toFun '' D)

namespace PreframeMorphism

section Basic

variable {L : Type u} {M : Type v} {N : Type w}
  [CompleteLattice L] [CompleteLattice M] [CompleteLattice N]

/-- `FunLike` instance coercing an `Order.PreframeMorphism L M` to a function `L → M`. -/
instance instFunLike : FunLike (PreframeMorphism L M) L M where
  coe f := f.toFun
  coe_injective f g h := by
    cases f with | mk bf hf => cases g with | mk bg hg => congr; exact DFunLike.coe_injective h

/-- `InfTopHomClass` instance witnessing preservation of `⊓` and `⊤`. -/
instance instInfTopHomClass : InfTopHomClass (PreframeMorphism L M) L M where
  map_inf f := f.map_inf'
  map_top f := f.map_top'

/-- Coercing the underlying `InfTopHom` agrees with coercing the preframe morphism. -/
@[simp] lemma coe_toInfTopHom (f : PreframeMorphism L M) : ⇑f.toInfTopHom = f := rfl

/-- Two preframe morphisms are equal if they agree pointwise. -/
@[ext] lemma ext {f g : PreframeMorphism L M} (h : ∀ a, f a = g a) : f = g := DFunLike.ext f g h

/-- Preservation of nonempty directed joins by an `Order.PreframeMorphism`. -/
theorem map_directed_sSup (f : PreframeMorphism L M) {D : Set L} (hne : D.Nonempty)
    (hdir : DirectedOn (· ≤ ·) D) : f (sSup D) = sSup (f '' D) :=
  f.map_directed_sSup' hne hdir

variable (L) in
/-- Identity preframe homomorphism. -/
@[expose]
protected def id : PreframeMorphism L L where
  toInfTopHom := InfTopHom.id L
  map_directed_sSup' _ _ := by simp

/-- Pointwise evaluation of `Order.PreframeMorphism.id`. -/
@[simp] lemma id_apply (a : L) : PreframeMorphism.id L a = a := rfl

/-- Composition of preframe homomorphisms. -/
@[expose]
def comp (g : PreframeMorphism M N) (f : PreframeMorphism L M) : PreframeMorphism L N where
  toInfTopHom := g.toInfTopHom.comp f.toInfTopHom
  map_directed_sSup' {D} hne hdir := by
    change g (f (sSup D)) = sSup ((fun x ↦ g (f x)) '' D)
    rw [f.map_directed_sSup hne hdir, g.map_directed_sSup (hne.image f)
      (hdir.mono_comp (OrderHomClass.mono f)), Set.image_image]

/-- Pointwise evaluation of `Order.PreframeMorphism.comp`. -/
@[simp] lemma comp_apply (g : PreframeMorphism M N) (f : PreframeMorphism L M) (a : L) :
    g.comp f a = g (f a) := rfl

end Basic

end PreframeMorphism

end Order

namespace FrameHom

/-- Every frame homomorphism is a preframe homomorphism. -/
@[expose]
def toPreframeMorphism {L : Type u} {M : Type v} [CompleteLattice L] [CompleteLattice M]
    (f : FrameHom L M) : Order.PreframeMorphism L M where
  toFun := f
  map_inf' := map_inf f
  map_top' := map_top f
  map_directed_sSup' := fun {D} _ _ ↦ map_sSup f D

/-- Pointwise evaluation of `FrameHom.toPreframeMorphism`. -/
@[simp] lemma toPreframeMorphism_apply {L : Type u} {M : Type v} [CompleteLattice L]
    [CompleteLattice M] (f : FrameHom L M) (a : L) : f.toPreframeMorphism a = f a := rfl

end FrameHom

namespace Order

open PaperLib.Order

/-- A preframe congruence on a complete lattice `L` is an equivalence relation compatible with
binary meets `⊓` and nonempty upward-directed joins `sSup`. -/
structure PreframeCongruence (L : Type u) [CompleteLattice L] where
  /-- Underlying equivalence relation on `L`. -/
  carrier : Set (L × L)
  /-- Reflexivity. -/
  refl' : ∀ a : L, (a, a) ∈ carrier
  /-- Symmetry. -/
  symm' : ∀ {a b : L}, (a, b) ∈ carrier → (b, a) ∈ carrier
  /-- Transitivity. -/
  trans' : ∀ {a b c : L}, (a, b) ∈ carrier → (b, c) ∈ carrier → (a, c) ∈ carrier
  /-- Compatibility with binary meets `⊓`. -/
  inf' : ∀ {a b c d : L}, (a, b) ∈ carrier → (c, d) ∈ carrier → (a ⊓ c, b ⊓ d) ∈ carrier
  /-- Compatibility with nonempty upward-directed joins `sSup`. -/
  directed_sSup' : ∀ {A : Set (L × L)}, A ⊆ carrier →
    (Prod.fst '' A).Nonempty → DirectedOn (· ≤ ·) (Prod.fst '' A) →
    (Prod.snd '' A).Nonempty → DirectedOn (· ≤ ·) (Prod.snd '' A) →
    (sSup (Prod.fst '' A), sSup (Prod.snd '' A)) ∈ carrier

namespace PreframeCongruence

variable {L : Type u} [CompleteLattice L]

/-- `SetLike` instance viewing a `PreframeCongruence L` as a subset of `L × L`. -/
instance instSetLike : SetLike (PreframeCongruence L) (L × L) where
  coe θ := θ.carrier
  coe_injective θ φ h := by cases θ; cases φ; congr

/-- Partial order on `Order.PreframeCongruence L` by inclusion of subsets of `L × L`. -/
instance instPartialOrder : PartialOrder (PreframeCongruence L) :=
  .ofSetLike (PreframeCongruence L)

/-- Two preframe congruences are equal if they relate the same pairs. -/
@[ext] lemma ext {θ φ : PreframeCongruence L} (h : ∀ a b : L, (a, b) ∈ θ ↔ (a, b) ∈ φ) :
    θ = φ := SetLike.ext fun p ↦ h p.1 p.2

/-- Reflexivity of an `Order.PreframeCongruence`. -/
lemma refl (θ : PreframeCongruence L) (a : L) : (a, a) ∈ θ := θ.refl' a

/-- Symmetry of an `Order.PreframeCongruence`. -/
lemma symm {θ : PreframeCongruence L} {a b : L} (h : (a, b) ∈ θ) : (b, a) ∈ θ := θ.symm' h

/-- Transitivity of an `Order.PreframeCongruence`. -/
lemma trans {θ : PreframeCongruence L} {a b c : L} (h₁ : (a, b) ∈ θ) (h₂ : (b, c) ∈ θ) :
    (a, c) ∈ θ := θ.trans' h₁ h₂

/-- Compatibility of an `Order.PreframeCongruence` with binary meets `⊓`. -/
lemma inf_mem {θ : PreframeCongruence L} {a b c d : L}
    (h₁ : (a, b) ∈ θ) (h₂ : (c, d) ∈ θ) : (a ⊓ c, b ⊓ d) ∈ θ := θ.inf' h₁ h₂

/-- Compatibility of an `Order.PreframeCongruence` with nonempty upward-directed joins. -/
lemma directed_sSup_mem {θ : PreframeCongruence L} {A : Set (L × L)} (hA : A ⊆ θ)
    (hne₁ : (Prod.fst '' A).Nonempty) (hdir₁ : DirectedOn (· ≤ ·) (Prod.fst '' A))
    (hne₂ : (Prod.snd '' A).Nonempty) (hdir₂ : DirectedOn (· ≤ ·) (Prod.snd '' A)) :
    (sSup (Prod.fst '' A), sSup (Prod.snd '' A)) ∈ θ :=
  θ.directed_sSup' hA hne₁ hdir₁ hne₂ hdir₂

/-- Arbitrary infimum (intersection) of a set of `Order.PreframeCongruence`s. -/
instance instInfSet : InfSet (PreframeCongruence L) where
  sInf T :=
    { carrier := {p : L × L | ∀ θ ∈ T, p ∈ θ}
      refl' := fun a θ _ ↦ θ.refl a
      symm' := fun h θ hθ ↦ θ.symm (h θ hθ)
      trans' := fun h₁ h₂ θ hθ ↦ θ.trans (h₁ θ hθ) (h₂ θ hθ)
      inf' := fun h₁ h₂ θ hθ ↦ θ.inf_mem (h₁ θ hθ) (h₂ θ hθ)
      directed_sSup' := fun hA hne₁ hdir₁ hne₂ hdir₂ θ hθ ↦
        θ.directed_sSup_mem (fun _ hp ↦ hA hp θ hθ) hne₁ hdir₁ hne₂ hdir₂ }

/-- Membership in `sInf T` is membership in every `θ ∈ T`. -/
@[simp] lemma mem_sInf {T : Set (PreframeCongruence L)} {a b : L} :
    (a, b) ∈ sInf T ↔ ∀ θ ∈ T, (a, b) ∈ θ := Iff.rfl

/-- The least preframe congruence on `L` containing `R : Set (L × L)`. -/
@[expose]
def closure (R : Set (L × L)) : PreframeCongruence L :=
  sInf {θ : PreframeCongruence L | R ⊆ θ}

/-- Every generating pair in `R` lies in `closure R`. -/
theorem subset_closure (R : Set (L × L)) : R ⊆ closure R :=
  fun _ hp _ hθ ↦ hθ hp

/-- `closure R` is the least preframe congruence containing `R`. -/
theorem closure_min {R : Set (L × L)} {θ : PreframeCongruence L} (h : R ⊆ θ) : closure R ≤ θ :=
  fun _ hp ↦ mem_sInf.mp hp θ h

/-- Preframe congruence kernel of a cross-universe `Order.PreframeMorphism L M`. -/
@[expose]
def ker {M : Type v} [CompleteLattice M] (f : PreframeMorphism L M) : PreframeCongruence L where
  carrier := {p : L × L | f p.1 = f p.2}
  refl' _ := rfl
  symm' := Eq.symm
  trans' := Eq.trans
  inf' h₁ h₂ := by change f (_ ⊓ _) = f (_ ⊓ _); rw [map_inf, map_inf, h₁, h₂]
  directed_sSup' {A} hA hne₁ hdir₁ hne₂ hdir₂ := by
    change f (sSup (Prod.fst '' A)) = f (sSup (Prod.snd '' A))
    rw [f.map_directed_sSup hne₁ hdir₁, f.map_directed_sSup hne₂ hdir₂]
    congr 1; ext z
    exact ⟨by rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨p.2, ⟨p, hp, rfl⟩, (hA hp).symm⟩,
      by rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨p.1, ⟨p, hp, rfl⟩, hA hp⟩⟩

/-- Membership characterization for `Order.PreframeCongruence.ker`. -/
@[simp] lemma mem_ker {M : Type v} [CompleteLattice M] {f : PreframeMorphism L M} {a b : L} :
    (a, b) ∈ ker f ↔ f a = f b := Iff.rfl

private structure SatScottLower (θ : PreframeCongruence L) : Type u where
  toLowerSet : LowerSet L
  scottClosed' : ∀ {D : Set L}, D.Nonempty → DirectedOn (· ≤ ·) D →
    D ⊆ (toLowerSet : Set L) → sSup D ∈ toLowerSet
  saturated' : ∀ {a b : L}, (a, b) ∈ θ → a ∈ toLowerSet → b ∈ toLowerSet

private lemma SatScottLower.ext {θ : PreframeCongruence L} {U V : SatScottLower θ}
    (h : (U.toLowerSet : Set L) = V.toLowerSet) : U = V := by
  cases U; cases V; congr 1; exact SetLike.coe_injective h

private instance instPartialOrderSatScottLower (θ : PreframeCongruence L) :
    PartialOrder (SatScottLower θ) :=
  PartialOrder.lift (fun I : SatScottLower θ ↦ I.toLowerSet)
    fun _ _ h ↦ SatScottLower.ext (congrArg SetLike.coe h)

private noncomputable instance instCompleteLatticeSatScottLower (θ : PreframeCongruence L) :
    CompleteLattice (SatScottLower θ) :=
  let _ : InfSet (SatScottLower θ) :=
    ⟨fun 𝒮 ↦
      { toLowerSet := sInf (SatScottLower.toLowerSet '' 𝒮)
        scottClosed' := fun {D} hne hdir hD ↦ by
          rw [LowerSet.mem_sInf_iff]
          rintro _ ⟨I, hI, rfl⟩
          exact I.scottClosed' hne hdir fun d hd ↦
            (LowerSet.mem_sInf_iff.mp (hD hd)) I.toLowerSet ⟨I, hI, rfl⟩
        saturated' := fun {a b} hab ha ↦ by
          rw [LowerSet.mem_sInf_iff] at ha ⊢
          rintro _ ⟨I, hI, rfl⟩
          exact I.saturated' hab (ha I.toLowerSet ⟨I, hI, rfl⟩) }⟩
  completeLatticeOfInf (SatScottLower θ) fun 𝒮 ↦
    ⟨fun I hI x hx ↦ (LowerSet.mem_sInf_iff.mp hx) I.toLowerSet ⟨I, hI, rfl⟩,
     fun J hJ x hx ↦ LowerSet.mem_sInf_iff.mpr fun _ ⟨I, hI, hEq⟩ ↦ hEq ▸ hJ hI hx⟩

private lemma SatScottLower.mem_inf_iff {θ : PreframeCongruence L}
    {U V : SatScottLower θ} {x : L} :
    x ∈ (U ⊓ V).toLowerSet ↔ x ∈ U.toLowerSet ∧ x ∈ V.toLowerSet := by
  change x ∈ (sInf {U, V} : SatScottLower θ).toLowerSet ↔ _
  change x ∈ (sInf (SatScottLower.toLowerSet '' {U, V}) : LowerSet L) ↔ _
  rw [LowerSet.mem_sInf_iff]
  exact ⟨fun h ↦ ⟨h U.toLowerSet ⟨U, Or.inl rfl, rfl⟩, h V.toLowerSet ⟨V, Or.inr rfl, rfl⟩⟩,
    fun ⟨hU, hV⟩ _ ⟨W, hW, hEq⟩ ↦ hEq ▸ hW.elim (· ▸ hU) (· ▸ hV)⟩

/-- Every preframe congruence `θ` on a frame `L` is the kernel of a preframe morphism from `L`
into a frame `M` in the same universe `Type u`. -/
theorem exists_frame_ker_eq {L : Type u} [Order.Frame L] (θ : PreframeCongruence L) :
    ∃ (M : Type u) (_ : Order.Frame M) (q : PreframeMorphism L M), ker q = θ := by
  let _ : Order.Frame (SatScottLower θ) := Order.Frame.ofMinimalAxioms
    { inf_sSup_le_iSup_inf := fun U 𝒮 ↦ by
        let M := ⨆ W ∈ 𝒮, U ⊓ W
        let res : SatScottLower θ :=
          { toLowerSet :=
              ⟨{q : L | ∀ u ∈ U.toLowerSet, u ⊓ q ∈ M.toLowerSet},
               fun _ _ hq'q hq u hu ↦ M.toLowerSet.lower (inf_le_inf_left u hq'q) (hq u hu)⟩
            scottClosed' := fun {D} hne hdir hD u hu ↦ by
              rw [inf_sSup_eq, ← sSup_image]
              exact M.scottClosed' (hne.image _)
                (hdir.mono_comp fun _ _ h ↦ inf_le_inf_left u h)
                (by rintro _ ⟨d, hd, rfl⟩; exact hD hd u hu)
            saturated' := fun {a b} hab ha u hu ↦
              M.saturated' (θ.inf_mem (θ.refl u) hab) (ha u hu) }
        have hres : sSup 𝒮 ≤ res := sSup_le fun W hW w hw u hu ↦
          (le_biSup (fun X : SatScottLower θ ↦ U ⊓ X) hW)
            (SatScottLower.mem_inf_iff.mpr
              ⟨U.toLowerSet.lower inf_le_left hu, W.toLowerSet.lower inf_le_right hw⟩)
        intro x hx
        obtain ⟨hxU, hxS⟩ := SatScottLower.mem_inf_iff.mp hx
        exact (by simpa only [inf_idem] using hres hxS x hxU : x ∈ M.toLowerSet) }
  let sat : L → SatScottLower θ := fun x ↦
    { toLowerSet :=
        ⟨{y : L | (y, y ⊓ x) ∈ θ},
         fun {a b} hab ha ↦ by
           have h := θ.inf_mem (θ.refl b) ha
           have h1 : b ⊓ a = b := inf_eq_left.mpr hab
           have h2 : b ⊓ (a ⊓ x) = b ⊓ x := by rw [← inf_assoc, h1]
           rwa [h1, h2] at h⟩
      scottClosed' := fun {D} hne hdir hD ↦ by
        let A : Set (L × L) := (fun d ↦ (d, d ⊓ x)) '' D
        have hA : A ⊆ θ := by rintro _ ⟨d, hd, rfl⟩; exact hD hd
        have hfst : Prod.fst '' A = D := by ext z; simp [A]
        have hsnd : Prod.snd '' A = (· ⊓ x) '' D := by ext z; simp [A]
        have hm := θ.directed_sSup_mem hA (hfst ▸ hne) (hfst ▸ hdir)
          (hsnd ▸ hne.image _) (hsnd ▸ hdir.mono_comp fun _ _ h ↦ inf_le_inf_right x h)
        rw [hfst, hsnd] at hm
        have hzx : sSup ((· ⊓ x) '' D) ≤ x := sSup_le fun _ ⟨_, _, hEq⟩ ↦ hEq ▸ inf_le_right
        have hinf := θ.inf_mem hm (θ.refl x)
        rw [inf_eq_left.mpr hzx] at hinf
        exact θ.trans hm (θ.symm hinf)
      saturated' := fun {a b} hab ha ↦
        θ.trans (θ.symm hab) (θ.trans ha (θ.inf_mem hab (θ.refl x))) }
  have hsat_mono : Monotone sat := fun x₁ x₂ hx y hy ↦ by
    have hinf := θ.inf_mem (θ.symm hy) (θ.refl x₂)
    rw [inf_assoc, inf_eq_left.mpr hx] at hinf
    exact θ.trans hy hinf
  let q : PreframeMorphism L (SatScottLower θ) :=
    { toFun := sat
      map_inf' := fun x₁ x₂ ↦ le_antisymm
        (le_inf (hsat_mono inf_le_left) (hsat_mono inf_le_right))
        (fun y hy ↦ by
          obtain ⟨h₁, h₂⟩ := SatScottLower.mem_inf_iff.mp hy
          have h := θ.inf_mem h₁ h₂
          change (y, y ⊓ (x₁ ⊓ x₂)) ∈ θ
          have heq : (y ⊓ x₁) ⊓ (y ⊓ x₂) = (y ⊓ y) ⊓ (x₁ ⊓ x₂) := by ac_rfl
          rwa [heq, inf_idem] at h)
      map_top' := eq_top_iff.mpr fun y _ ↦ by
        change (y, y ⊓ ⊤) ∈ θ; rw [inf_top_eq]; exact θ.refl y
      map_directed_sSup' := fun {D} hne hdir ↦ by
        refine le_antisymm ?_ (sSup_le fun _ ⟨d, hd, hEq⟩ ↦ hEq ▸ hsat_mono (le_sSup hd))
        let u := sSup (sat '' D)
        have hDu : D ⊆ (u.toLowerSet : Set L) := fun d hd ↦
          (le_sSup ⟨d, hd, rfl⟩ : sat d ≤ u)
            (by change (d, d ⊓ d) ∈ θ; rw [inf_idem]; exact θ.refl d)
        have hsu : sSup D ∈ u.toLowerSet := u.scottClosed' hne hdir hDu
        intro y hy
        exact u.saturated' (θ.symm hy) (u.toLowerSet.lower inf_le_right hsu) }
  refine ⟨SatScottLower θ, inferInstance, q,
    PreframeCongruence.ext fun a b ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · have ha : a ∈ (q a).toLowerSet := by change (a, a ⊓ a) ∈ θ; rw [inf_idem]; exact θ.refl a
    have hb : b ∈ (q b).toLowerSet := by change (b, b ⊓ b) ∈ θ; rw [inf_idem]; exact θ.refl b
    rw [h] at ha
    rw [← h] at hb
    exact θ.trans ha (by rw [inf_comm]; exact θ.symm hb)
  · refine le_antisymm ?_ ?_
    · intro y hy; exact θ.trans hy (θ.inf_mem (θ.refl y) h)
    · intro y hy; exact θ.trans hy (θ.inf_mem (θ.refl y) (θ.symm h))

end PreframeCongruence

namespace FreeSupFrame

/-- Two preframe morphisms out of `Order.FreeSupFrame S` that agree on all generators
`FreeSupFrame.of s` are equal. -/
theorem preframeMorphism_ext {S : Type u} [SemilatticeSup S] [OrderBot S]
    {M : Type v} [Order.Frame M] {h₁ h₂ : PreframeMorphism (FreeSupFrame S) M}
    (hh : ∀ s, h₁ (of s) = h₂ (of s)) : h₁ = h₂ := by
  have hprinc : ∀ d : FreeBoundedDistrib S,
      h₁ (Order.Ideal.principal d) = h₂ (Order.Ideal.principal d) := by
    intro d
    induction d using FreeBoundedDistrib.ind with
    | h K =>
      rw [principal_mkFinset_eq_finset_inf, map_finset_inf, map_finset_inf]
      exact Finset.inf_congr rfl fun s _ ↦ hh s
  ext I
  let D : Set (FreeSupFrame S) :=
    (Order.Ideal.principal : FreeBoundedDistrib S → FreeSupFrame S) ''
      (I : Set (FreeBoundedDistrib S))
  have hD_ne : D.Nonempty := nonempty_principal_image I
  have hD_dir : DirectedOn (· ≤ ·) D := directedOn_principal_image I
  have hI_sup : sSup D = I := sSup_principal_image I
  calc h₁ I = h₁ (sSup D) := by rw [hI_sup]
    _ = sSup (h₁ '' D) := h₁.map_directed_sSup hD_ne hD_dir
    _ = sSup (h₂ '' D) := by
      congr 1; ext m; simp only [Set.mem_image, D]
      exact ⟨by rintro ⟨_, ⟨d, hd, rfl⟩, rfl⟩; exact ⟨_, ⟨d, hd, rfl⟩, (hprinc d).symm⟩,
        by rintro ⟨_, ⟨d, hd, rfl⟩, rfl⟩; exact ⟨_, ⟨d, hd, rfl⟩, hprinc d⟩⟩
    _ = h₂ (sSup D) := (h₂.map_directed_sSup hD_ne hD_dir).symm
    _ = h₂ I := by rw [hI_sup]

end FreeSupFrame

/-- Binary join distributes on the right over nonempty suprema in a complete lattice. -/
theorem sSup_sup_of_nonempty {M : Type*} [CompleteLattice M] {B : Set M}
    (hB : B.Nonempty) (c : M) : sSup B ⊔ c = sSup ((· ⊔ c) '' B) := by
  obtain ⟨b₀, hb₀⟩ := hB
  refine le_antisymm (sup_le (sSup_le fun b hb ↦ le_sup_left.trans (le_sSup ⟨b, hb, rfl⟩))
    (le_sup_right.trans (le_sSup ⟨b₀, hb₀, rfl⟩))) (sSup_le ?_)
  rintro _ ⟨b, hb, rfl⟩
  exact sup_le_sup_right (le_sSup hb) c

/-- Binary join distributes on the left over nonempty suprema in a complete lattice. -/
theorem sup_sSup_of_nonempty {M : Type*} [CompleteLattice M] (a : M) {B : Set M}
    (hB : B.Nonempty) : a ⊔ sSup B = sSup ((a ⊔ ·) '' B) := by
  rw [sup_comm, sSup_sup_of_nonempty hB a]
  congr 1; ext x; simp only [Set.mem_image, sup_comm]

/-! ### Presented join-semilattice frames and the preframe coverage theorem -/

section PresentedSupFrame

variable (S : Type u) [SemilatticeSup S] [OrderBot S]

/-- Frame congruence on `Order.FreeSupFrame S` generated by `R`. -/
@[expose]
noncomputable def FreeSupFrame.relCongr (R : Set (FreeSupFrame S × FreeSupFrame S)) :
    SCongruence SelectionFunction.all (FreeSupFrame S) :=
  SCongruence.closure R

/-- Quotient of the free frame over a join-semilattice with bottom `(S, ⊔, ⊥)` by a relation set
`R`. -/
@[expose]
def PresentedSupFrame (R : Set (FreeSupFrame S × FreeSupFrame S)) : Type u :=
  (FreeSupFrame.relCongr S R).Quotient

namespace PresentedSupFrame

variable {S}

/-- Full frame structure on `Order.PresentedSupFrame S R`. -/
noncomputable instance instOrderFrame (R : Set (FreeSupFrame S × FreeSupFrame S)) :
    Order.Frame (PresentedSupFrame S R) :=
  let _ : DistribLattice (PresentedSupFrame S R) :=
    SCongruence.instDistribLatticeQuotient (FreeSupFrame.relCongr S R)
  let _ : BoundedOrder (PresentedSupFrame S R) :=
    SCongruence.instBoundedOrderQuotient (FreeSupFrame.relCongr S R)
  let _ : PartialFrame SelectionFunction.all (PresentedSupFrame S R) :=
    SCongruence.instPartialFrameQuotient (FreeSupFrame.relCongr S R)
  PartialFrame.toFrameOfAll

/-- Canonical quotient frame homomorphism `Order.FreeSupFrame S → Order.PresentedSupFrame S R`. -/
@[expose]
noncomputable def mkHom (R : Set (FreeSupFrame S × FreeSupFrame S)) :
    FrameHom (FreeSupFrame S) (PresentedSupFrame S R) where
  toFun := SCongruence.mkHom (FreeSupFrame.relCongr S R)
  map_inf' _ _ := rfl
  map_top' := rfl
  map_sSup' B := by
    let _ : DistribLattice (PresentedSupFrame S R) :=
      SCongruence.instDistribLatticeQuotient (FreeSupFrame.relCongr S R)
    let _ : BoundedOrder (PresentedSupFrame S R) :=
      SCongruence.instBoundedOrderQuotient (FreeSupFrame.relCongr S R)
    let _ : PartialFrame SelectionFunction.all (PresentedSupFrame S R) :=
      SCongruence.instPartialFrameQuotient (FreeSupFrame.relCongr S R)
    have hjoin := (SCongruence.mkHom (FreeSupFrame.relCongr S R)).map_sJoin
      (SelectionFunction.mem_all_selected B)
    rw [PartialFrame.sJoin_eq_sSup] at hjoin
    exact hjoin

/-- Surjectivity of `Order.PresentedSupFrame.mkHom R`. -/
theorem mkHom_surjective (R : Set (FreeSupFrame S × FreeSupFrame S)) :
    Function.Surjective (mkHom R) :=
  SCongruence.mkHom_surjective (FreeSupFrame.relCongr S R)

/-- Generator embedding `S → Order.PresentedSupFrame S R`. -/
@[expose]
noncomputable def of (R : Set (FreeSupFrame S × FreeSupFrame S)) (s : S) :
    PresentedSupFrame S R :=
  mkHom R (FreeSupFrame.of s)

/-- The generator embedding `Order.PresentedSupFrame.of R` preserves `⊥`. -/
@[simp] theorem of_bot (R : Set (FreeSupFrame S × FreeSupFrame S)) :
    of R (⊥ : S) = ⊥ := by
  rw [of, FreeSupFrame.of_bot, map_bot]

/-- The generator embedding `Order.PresentedSupFrame.of R` preserves binary joins. -/
@[simp] theorem of_sup (R : Set (FreeSupFrame S × FreeSupFrame S)) (s₁ s₂ : S) :
    of R (s₁ ⊔ s₂) = of R s₁ ⊔ of R s₂ := by
  rw [of, FreeSupFrame.of_sup, map_sup]; rfl

/-- The quotient homomorphism `mkHom R` identifies every pair in `R`. -/
theorem mkHom_eq_of_mem {R : Set (FreeSupFrame S × FreeSupFrame S)}
    {p : FreeSupFrame S × FreeSupFrame S} (hp : p ∈ R) :
    mkHom R p.1 = mkHom R p.2 := by
  change (FreeSupFrame.relCongr S R).mkQuotient p.1 = (FreeSupFrame.relCongr S R).mkQuotient p.2
  rw [SCongruence.mkQuotient_eq_iff]
  exact SCongruence.subset_closure R hp

/-- Cross-universe frame universal property of `Order.PresentedSupFrame S R`. -/
@[expose]
noncomputable def lift (R : Set (FreeSupFrame S × FreeSupFrame S)) {M : Type v} [Order.Frame M]
    (f : S → M) (hf_bot : f ⊥ = ⊥) (hf_sup : ∀ a b, f (a ⊔ b) = f a ⊔ f b)
    (hf_rel : ∀ p ∈ R, FreeSupFrame.lift f hf_bot hf_sup p.1 =
      FreeSupFrame.lift f hf_bot hf_sup p.2) :
    FrameHom (PresentedSupFrame S R) M :=
  let φ := FreeSupFrame.lift f hf_bot hf_sup
  let hker : SCongruence SelectionFunction.all (FreeSupFrame S) :=
    { carrier := {p : FreeSupFrame S × FreeSupFrame S | φ p.1 = φ p.2}
      refl' := fun _ ↦ rfl
      symm' := Eq.symm
      trans' := Eq.trans
      inf' := fun h₁ h₂ ↦ by change φ (_ ⊓ _) = φ (_ ⊓ _); rw [map_inf, map_inf, h₁, h₂]
      sJoin' := fun {A} hA _ _ ↦ by
        change φ (PartialFrame.sJoin (Prod.fst '' A)) = φ (PartialFrame.sJoin (Prod.snd '' A))
        rw [PartialFrame.sJoin_eq_sSup, PartialFrame.sJoin_eq_sSup, map_sSup, map_sSup]
        congr 1; ext z
        exact ⟨by rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨p.2, ⟨p, hp, rfl⟩, (hA hp).symm⟩,
          by rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨p.1, ⟨p, hp, rfl⟩, hA hp⟩⟩ }
  let θ := FreeSupFrame.relCongr S R
  let hθ : θ ≤ hker := SCongruence.closure_min hf_rel
  let g : PresentedSupFrame S R → M :=
    _root_.Quotient.lift φ fun _ _ h ↦ hθ (SCongruence.mem_toSetoid.mp h)
  { toFun := g
    map_inf' := SCongruence.Quotient.ind fun a ↦ SCongruence.Quotient.ind fun b ↦ map_inf φ a b
    map_top' := map_top φ
    map_sSup' := fun B ↦ by
      have hpre : mkHom R '' (mkHom R ⁻¹' B) = B :=
        Set.image_preimage_eq B (mkHom_surjective R)
      have hsup : sSup B = mkHom R (sSup (mkHom R ⁻¹' B)) := by
        conv_lhs => rw [← hpre, ← map_sSup (mkHom R)]
      rw [hsup]
      have hgmk : ∀ x : FreeSupFrame S, g (mkHom R x) = φ x := fun _ ↦ rfl
      have himg : φ '' (mkHom R ⁻¹' B) = g '' B := by
        ext z
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact ⟨mkHom R x, hx, (hgmk x).symm⟩
        · rintro ⟨q, hq, rfl⟩
          obtain ⟨x, rfl⟩ := mkHom_surjective R q
          exact ⟨x, hq, hgmk x⟩
      rw [hgmk, map_sSup, himg] }

/-- Evaluation of `Order.PresentedSupFrame.lift` on a generator `of R s`. -/
@[simp] theorem lift_of (R : Set (FreeSupFrame S × FreeSupFrame S)) {M : Type v} [Order.Frame M]
    (f : S → M) (hf_bot : f ⊥ = ⊥) (hf_sup : ∀ a b, f (a ⊔ b) = f a ⊔ f b)
    (hf_rel : ∀ p ∈ R, FreeSupFrame.lift f hf_bot hf_sup p.1 =
      FreeSupFrame.lift f hf_bot hf_sup p.2) (s : S) :
    lift R f hf_bot hf_sup hf_rel (of R s) = f s :=
  FreeSupFrame.lift_of f hf_bot hf_sup s

/-- Uniqueness in the universal frame property of `Order.PresentedSupFrame S R`. -/
theorem lift_unique (R : Set (FreeSupFrame S × FreeSupFrame S)) {M : Type v} [Order.Frame M]
    (f : S → M) (hf_bot : f ⊥ = ⊥) (hf_sup : ∀ a b, f (a ⊔ b) = f a ⊔ f b)
    (hf_rel : ∀ p ∈ R, FreeSupFrame.lift f hf_bot hf_sup p.1 =
      FreeSupFrame.lift f hf_bot hf_sup p.2)
    (h : FrameHom (PresentedSupFrame S R) M) (hh : ∀ s, h (of R s) = f s) :
    h = lift R f hf_bot hf_sup hf_rel := by
  have hcomp : h.comp (mkHom R) = FreeSupFrame.lift f hf_bot hf_sup :=
    FreeSupFrame.lift_unique f hf_bot hf_sup (h.comp (mkHom R)) hh
  ext q
  obtain ⟨x, rfl⟩ := mkHom_surjective R q
  exact DFunLike.congr_fun hcomp x

/-- Presentation relations on `Order.FreeGenFrame S` expressing that `Order.PresentedSupFrame S R`
is the frame presented by generators `S` qua join-semilattice with bottom subject to `R`. -/
@[expose]
def supPresentationRel (R : Set (FreeSupFrame S × FreeSupFrame S)) :
    Set (FreeGenFrame S × FreeGenFrame S) :=
  {(FreeGenFrame.of (⊥ : S), ⊥)} ∪
    (Set.range fun p : S × S ↦ (FreeGenFrame.of (p.1 ⊔ p.2),
      FreeGenFrame.of p.1 ⊔ FreeGenFrame.of p.2)) ∪
    {q : FreeGenFrame S × FreeGenFrame S |
      ∃ p ∈ R, FreeGenFrame.lift (FreeSupFrame.of (S := S)) q.1 = p.1 ∧
        FreeGenFrame.lift (FreeSupFrame.of (S := S)) q.2 = p.2}

/-- `Order.PresentedSupFrame S R` is order-isomorphic to
`Order.GenPresentedFrame S (supPresentationRel R)`. -/
@[expose]
noncomputable def equivGenPresentedFrame (R : Set (FreeSupFrame S × FreeSupFrame S)) :
    PresentedSupFrame S R ≃o GenPresentedFrame S (supPresentationRel R) :=
  -- Step 1: Surjectivity of the canonical frame quotient `FreeGenFrame S → FreeSupFrame S`.
  have hsurj : Function.Surjective (FreeGenFrame.lift (FreeSupFrame.of (S := S))) := by
    intro I
    have hI : I = ⨆ d ∈ I, Order.Ideal.principal d := le_antisymm
      (fun d hd ↦ Order.Ideal.principal_le_iff.mp (le_biSup (fun x ↦ Order.Ideal.principal x) hd))
      (iSup₂_le fun _ hd ↦ Order.Ideal.principal_le_iff.mpr hd)
    classical
    have hf : ∀ d : FreeBoundedDistrib S, ∃ x : FreeGenFrame S,
        FreeGenFrame.lift (FreeSupFrame.of (S := S)) x = Order.Ideal.principal d := by
      intro d
      induction d using FreeBoundedDistrib.ind with
      | h K =>
        rw [FreeSupFrame.principal_mkFinset_eq_finset_inf]
        refine ⟨K.inf FreeGenFrame.of, ?_⟩
        rw [map_finset_inf]
        exact Finset.inf_congr rfl fun s _ ↦ FreeGenFrame.lift_of _ s
    choose sec hsec using hf
    refine ⟨⨆ d ∈ I, sec d, ?_⟩
    simp only [map_iSup]
    conv_rhs => rw [hI]
    exact iSup_congr fun d ↦ iSup_congr fun _ ↦ hsec d
  -- Step 2: Forward frame homomorphism `PresentedSupFrame S R → GenPresentedFrame S _`.
  let hbot : GenPresentedFrame.of (supPresentationRel R) (⊥ : S) = ⊥ := by
    rw [GenPresentedFrame.of_def, ← map_bot (GenPresentedFrame.mkHom (supPresentationRel R))]
    exact GenPresentedFrame.mkHom_eq_of_mem (p :=
      (FreeGenFrame.of (⊥ : S), ⊥)) (Or.inl (Or.inl rfl))
  let hsup : ∀ a b : S, GenPresentedFrame.of (supPresentationRel R) (a ⊔ b) =
      GenPresentedFrame.of (supPresentationRel R) a ⊔
        GenPresentedFrame.of (supPresentationRel R) b :=
    fun a b ↦ by
      rw [GenPresentedFrame.of_def, GenPresentedFrame.of_def, GenPresentedFrame.of_def,
        ← map_sup (GenPresentedFrame.mkHom (supPresentationRel R))]
      exact GenPresentedFrame.mkHom_eq_of_mem
        (p := (FreeGenFrame.of (a ⊔ b), FreeGenFrame.of a ⊔ FreeGenFrame.of b))
        (Or.inl (Or.inr ⟨(a, b), rfl⟩))
  let hrel : ∀ p ∈ R,
    FreeSupFrame.lift (GenPresentedFrame.of (supPresentationRel R)) hbot hsup p.1 =
      FreeSupFrame.lift (GenPresentedFrame.of (supPresentationRel R)) hbot hsup p.2 := by
    intro p hp
    obtain ⟨q₁, hq₁⟩ := hsurj p.1
    obtain ⟨q₂, hq₂⟩ := hsurj p.2
    have hcomp : FreeGenFrame.lift (GenPresentedFrame.of (supPresentationRel R)) =
        (FreeSupFrame.lift (GenPresentedFrame.of (supPresentationRel R)) hbot hsup).comp
          (FreeGenFrame.lift (FreeSupFrame.of (S := S))) :=
      FreeGenFrame.frameHom_ext fun s ↦ by simp
    have hqrel := GenPresentedFrame.mkHom_eq_of_mem (R := supPresentationRel R) (p := (q₁, q₂))
      (Or.inr ⟨p, hp, hq₁, hq₂⟩)
    have hqrel' : FreeGenFrame.lift (GenPresentedFrame.of (supPresentationRel R)) q₁ =
        FreeGenFrame.lift (GenPresentedFrame.of (supPresentationRel R)) q₂ := by
      have hmk : (GenPresentedFrame.mkHom (supPresentationRel R)) =
          FreeGenFrame.lift (GenPresentedFrame.of (supPresentationRel R)) :=
        FreeGenFrame.frameHom_ext fun _ ↦ by simp
      rw [← hmk]; exact hqrel
    rw [hcomp] at hqrel'
    simpa [hq₁, hq₂] using hqrel'
  let f : FrameHom (PresentedSupFrame S R) (GenPresentedFrame S (supPresentationRel R)) :=
    lift R (GenPresentedFrame.of (supPresentationRel R)) hbot hsup hrel
  -- Step 3: Backward frame homomorphism `GenPresentedFrame S _ → PresentedSupFrame S R`.
  have hf_rel : ∀ q ∈ supPresentationRel R,
      FreeGenFrame.lift (of R) q.1 = FreeGenFrame.lift (of R) q.2 := by
    rintro q ((h0 | ⟨⟨a, b⟩, h⟩) | ⟨p, hp, h₁, h₂⟩)
    · cases h0; simp
    · cases h; simp
    · have hcomp : FreeGenFrame.lift (of R) =
          (mkHom R).comp (FreeGenFrame.lift (FreeSupFrame.of (S := S))) :=
        FreeGenFrame.frameHom_ext fun s ↦ by simp [of]
      rw [hcomp]; dsimp; rw [h₁, h₂]; exact mkHom_eq_of_mem hp
  let g : FrameHom (GenPresentedFrame S (supPresentationRel R)) (PresentedSupFrame S R) :=
    GenPresentedFrame.lift (supPresentationRel R) (of R) hf_rel
  -- Step 4: Mutual invertibility on generators and order-isomorphism assembly.
  have hof_rel : ∀ p ∈ R, FreeSupFrame.lift (of R) (of_bot R) (of_sup R) p.1 =
      FreeSupFrame.lift (of R) (of_bot R) (of_sup R) p.2 := fun _ hp ↦ by
    have hmk : (mkHom R) = FreeSupFrame.lift (of R) (of_bot R) (of_sup R) :=
      FreeSupFrame.lift_unique (of R) (of_bot R) (of_sup R) (mkHom R) fun _ ↦ rfl
    rw [← hmk]; exact mkHom_eq_of_mem hp
  have hgf : g.comp f = FrameHom.id (PresentedSupFrame S R) :=
    (lift_unique R (of R) (of_bot R) (of_sup R) hof_rel (g.comp f) (fun s ↦ by simp [g, f])).trans
      (lift_unique R (of R) (of_bot R) (of_sup R) hof_rel (FrameHom.id _) fun _ ↦ rfl).symm
  have hfg : f.comp g = FrameHom.id (GenPresentedFrame S (supPresentationRel R)) :=
    GenPresentedFrame.frameHom_ext fun s ↦ by simp [g, f]
  { toFun := f
    invFun := g
    left_inv := DFunLike.congr_fun hgf
    right_inv := DFunLike.congr_fun hfg
    map_rel_iff' {a b} :=
      ⟨fun hab ↦ calc
        a = g (f a) := (DFunLike.congr_fun hgf a).symm
        _ ≤ g (f b) := OrderHomClass.mono g hab
        _ = b := DFunLike.congr_fun hgf b,
       fun hab ↦ OrderHomClass.mono f hab⟩ }

private lemma fst_image_prodMap {α β : Type*} (f g : α → β) (A : Set (α × α)) :
    Prod.fst '' (Prod.map f g '' A) = f '' (Prod.fst '' A) := by
  ext x
  exact ⟨by rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨p.1, ⟨p, hp, rfl⟩, rfl⟩,
    by rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨_, ⟨p, hp, rfl⟩, rfl⟩⟩

private lemma snd_image_prodMap {α β : Type*} (f g : α → β) (A : Set (α × α)) :
    Prod.snd '' (Prod.map f g '' A) = g '' (Prod.snd '' A) := by
  ext x
  exact ⟨by rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨p.2, ⟨p, hp, rfl⟩, rfl⟩,
    by rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨_, ⟨p, hp, rfl⟩, rfl⟩⟩

private def joinRightCongr {L : Type u} [CompleteLattice L]
    (hdist : ∀ a d c : L, (a ⊓ d) ⊔ c = (a ⊔ c) ⊓ (d ⊔ c))
    (θ : PreframeCongruence L) : PreframeCongruence L where
  carrier := {p : L × L | ∀ c : L, (p.1 ⊔ c, p.2 ⊔ c) ∈ θ}
  refl' a c := θ.refl (a ⊔ c)
  symm' h c := θ.symm (h c)
  trans' h₁ h₂ c := θ.trans (h₁ c) (h₂ c)
  inf' {a b d e} h₁ h₂ c := by
    change ((a ⊓ d) ⊔ c, (b ⊓ e) ⊔ c) ∈ θ
    rw [hdist a d c, hdist b e c]
    exact θ.inf_mem (h₁ c) (h₂ c)
  directed_sSup' {A} hA hne₁ hdir₁ hne₂ hdir₂ c := by
    change (sSup (Prod.fst '' A) ⊔ c, sSup (Prod.snd '' A) ⊔ c) ∈ θ
    rw [sSup_sup_of_nonempty hne₁ c, sSup_sup_of_nonempty hne₂ c]
    let B : Set (L × L) := Prod.map (· ⊔ c) (· ⊔ c) '' A
    have hB : B ⊆ θ := by rintro _ ⟨p, hp, rfl⟩; exact hA hp c
    have hm : Monotone (· ⊔ c : L → L) := fun _ _ h ↦ sup_le_sup_right h c
    have hmem := θ.directed_sSup_mem hB
      (fst_image_prodMap (· ⊔ c) (· ⊔ c) A ▸ hne₁.image _)
      (fst_image_prodMap (· ⊔ c) (· ⊔ c) A ▸ hdir₁.mono_comp hm)
      (snd_image_prodMap (· ⊔ c) (· ⊔ c) A ▸ hne₂.image _)
      (snd_image_prodMap (· ⊔ c) (· ⊔ c) A ▸ hdir₂.mono_comp hm)
    rwa [fst_image_prodMap, snd_image_prodMap] at hmem

private lemma subset_joinRightCongr_of_stable (R : Set (FreeSupFrame S × FreeSupFrame S))
    (hstable : ∀ p ∈ R, ∀ s : S,
      (p.1 ⊔ FreeSupFrame.of s, p.2 ⊔ FreeSupFrame.of s) ∈ PreframeCongruence.closure R) :
    R ⊆ joinRightCongr (fun a d c ↦ sup_inf_right a d c) (PreframeCongruence.closure R) := by
  let θ := PreframeCongruence.closure R
  intro p hp c
  have hK : ∀ K : Finset S,
      (p.1 ⊔ Order.Ideal.principal (FreeBoundedDistrib.mkFinset K),
       p.2 ⊔ Order.Ideal.principal (FreeBoundedDistrib.mkFinset K)) ∈ θ := by
    intro K
    classical
    induction K using Finset.induction_on with
    | empty =>
      change (p.1 ⊔ Order.Ideal.principal ⊤, p.2 ⊔ Order.Ideal.principal ⊤) ∈ θ
      rw [Order.Ideal.principal_top, sup_top_eq, sup_top_eq]
      exact θ.refl ⊤
    | insert s K _ ih =>
      have hmk : Order.Ideal.principal (FreeBoundedDistrib.mkFinset (insert s K)) =
          FreeSupFrame.of s ⊓ Order.Ideal.principal (FreeBoundedDistrib.mkFinset K) := by
        rw [FreeSupFrame.principal_mkFinset_eq_finset_inf, Finset.inf_insert,
          ← FreeSupFrame.principal_mkFinset_eq_finset_inf]
      rw [hmk, sup_inf_left, sup_inf_left]
      exact θ.inf_mem (hstable p hp s) ih
  have hk : ∀ k : FreeBoundedDistrib S,
      (p.1 ⊔ Order.Ideal.principal k, p.2 ⊔ Order.Ideal.principal k) ∈ θ :=
    FreeBoundedDistrib.ind hK
  let D : Set (FreeSupFrame S) :=
    (Order.Ideal.principal : FreeBoundedDistrib S → FreeSupFrame S) ''
      (c : Set (FreeBoundedDistrib S))
  let A : Set (FreeSupFrame S × FreeSupFrame S) :=
    (fun k ↦ (p.1 ⊔ Order.Ideal.principal k, p.2 ⊔ Order.Ideal.principal k)) ''
      (c : Set (FreeBoundedDistrib S))
  have hA : A ⊆ θ := by rintro _ ⟨k, _, rfl⟩; exact hk k
  have hD_ne : D.Nonempty := FreeSupFrame.nonempty_principal_image c
  have hD_dir : DirectedOn (· ≤ ·) D := FreeSupFrame.directedOn_principal_image c
  have hc_sup : sSup D = c := FreeSupFrame.sSup_principal_image c
  have hfst : Prod.fst '' A = (· ⊔ p.1) '' D := by ext z; simp [A, D, sup_comm]
  have hsnd : Prod.snd '' A = (· ⊔ p.2) '' D := by ext z; simp [A, D, sup_comm]
  have hm₁ : Monotone (· ⊔ p.1 : FreeSupFrame S → FreeSupFrame S) :=
    fun _ _ h ↦ sup_le_sup_right h p.1
  have hm₂ : Monotone (· ⊔ p.2 : FreeSupFrame S → FreeSupFrame S) :=
    fun _ _ h ↦ sup_le_sup_right h p.2
  have hmem := θ.directed_sSup_mem hA (hfst ▸ hD_ne.image _) (hfst ▸ hD_dir.mono_comp hm₁)
    (hsnd ▸ hD_ne.image _) (hsnd ▸ hD_dir.mono_comp hm₂)
  rw [hfst, hsnd, ← sSup_sup_of_nonempty hD_ne p.1, ← sSup_sup_of_nonempty hD_ne p.2, hc_sup,
    sup_comm c p.1, sup_comm c p.2] at hmem
  exact hmem

private lemma finsetSup_proj_directed {L : Type u} [CompleteLattice L]
    (A : Set (L × L)) (π : L × L → L)
    (hπ : ∀ F : Finset (L × L), π (F.sup Prod.fst, F.sup Prod.snd) = F.sup π) :
    DirectedOn (· ≤ ·) (π '' {q : L × L | ∃ F : Finset (L × L), (F : Set _) ⊆ A ∧
      q = (F.sup Prod.fst, F.sup Prod.snd)}) := by
  classical
  rintro _ ⟨_, ⟨F₁, hF₁, rfl⟩, rfl⟩ _ ⟨_, ⟨F₂, hF₂, rfl⟩, rfl⟩
  refine ⟨π ((F₁ ∪ F₂).sup Prod.fst, (F₁ ∪ F₂).sup Prod.snd),
    ⟨_, ⟨F₁ ∪ F₂, by rw [Finset.coe_union]; exact Set.union_subset hF₁ hF₂, rfl⟩, rfl⟩, ?_, ?_⟩
  · rw [hπ, hπ]; exact Finset.sup_mono Finset.subset_union_left
  · rw [hπ, hπ]; exact Finset.sup_mono Finset.subset_union_right

private lemma sSup_finsetSup_proj_eq {L : Type u} [CompleteLattice L]
    (A : Set (L × L)) (π : L × L → L)
    (hπ : ∀ F : Finset (L × L), π (F.sup Prod.fst, F.sup Prod.snd) = F.sup π) :
    sSup (π '' {q : L × L | ∃ F : Finset (L × L), (F : Set _) ⊆ A ∧
      q = (F.sup Prod.fst, F.sup Prod.snd)}) = sSup (π '' A) := by
  classical
  refine le_antisymm (sSup_le ?_) (sSup_le ?_)
  · rintro _ ⟨_, ⟨F, hF, rfl⟩, rfl⟩
    rw [hπ]
    exact Finset.sup_le fun p hp ↦ le_sSup ⟨p, hF hp, rfl⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact le_sSup ⟨(p.1, p.2), ⟨{p}, by simpa using hp, by simp⟩, rfl⟩

private def toSCongruenceOfSupClosed {L : Type u} [Order.Frame L] (θ : PreframeCongruence L)
    (hθ_sup : ∀ {a b c d : L}, (a, b) ∈ θ → (c, d) ∈ θ → (a ⊔ c, b ⊔ d) ∈ θ) :
    SCongruence SelectionFunction.all L where
  carrier := (θ : Set (L × L))
  refl' := θ.refl
  symm' := θ.symm
  trans' := θ.trans
  inf' := θ.inf_mem
  sJoin' := fun {A} hA _ _ ↦ by
    rw [PartialFrame.sJoin_eq_sSup, PartialFrame.sJoin_eq_sSup]
    classical
    let Afin : Set (L × L) :=
      {q : L × L | ∃ F : Finset (L × L), (F : Set _) ⊆ A ∧ q = (F.sup Prod.fst, F.sup Prod.snd)}
    have hAfin_sub : Afin ⊆ θ := by
      rintro _ ⟨F, hF, rfl⟩
      induction F using Finset.induction_on with
      | empty => simpa using θ.refl ⊥
      | insert p F _ ih =>
        rw [Finset.sup_insert, Finset.sup_insert]
        exact hθ_sup (hA (hF (Finset.mem_insert_self p F)))
          (ih ((Finset.coe_subset.mpr (Finset.subset_insert p F)).trans hF))
    have hne₁ : (Prod.fst '' Afin).Nonempty := ⟨⊥, (⊥, ⊥), ⟨∅, by simp, by simp⟩, rfl⟩
    have hne₂ : (Prod.snd '' Afin).Nonempty := ⟨⊥, (⊥, ⊥), ⟨∅, by simp, by simp⟩, rfl⟩
    have hdir₁ := finsetSup_proj_directed A Prod.fst fun _ ↦ rfl
    have hdir₂ := finsetSup_proj_directed A Prod.snd fun _ ↦ rfl
    have hs₁ := sSup_finsetSup_proj_eq A Prod.fst fun _ ↦ rfl
    have hs₂ := sSup_finsetSup_proj_eq A Prod.snd fun _ ↦ rfl
    have hmem := θ.directed_sSup_mem hAfin_sub hne₁ hdir₁ hne₂ hdir₂
    rwa [hs₁, hs₂] at hmem

/-- The Johnstone–Vickers Preframe Coverage Theorem (Johnstone and Vickers, 1991): whenever a
relation set `R` on `Order.FreeSupFrame S` is generator-join-stable (`∀ p ∈ R, ∀ s : S,
(p.1 ⊔ of s, p.2 ⊔ of s) ∈ PreframeCongruence.closure R`), the preframe congruence generated by `R`
coincides with the full frame congruence generated by `R`. -/
theorem preframeClosure_eq_frameClosure (R : Set (FreeSupFrame S × FreeSupFrame S))
    (hstable : ∀ p ∈ R, ∀ s : S,
      (p.1 ⊔ FreeSupFrame.of s, p.2 ⊔ FreeSupFrame.of s) ∈ PreframeCongruence.closure R) :
    (PreframeCongruence.closure R : Set (FreeSupFrame S × FreeSupFrame S)) =
      (FreeSupFrame.relCongr S R : Set (FreeSupFrame S × FreeSupFrame S)) := by
  let θ : PreframeCongruence (FreeSupFrame S) := PreframeCongruence.closure R
  -- Step 1: Closure of `θ` under binary joins follows from generator-join stability.
  have hRθ' := subset_joinRightCongr_of_stable R hstable
  have hθ_sup_right : ∀ {a b : FreeSupFrame S}, (a, b) ∈ θ → ∀ c : FreeSupFrame S,
      (a ⊔ c, b ⊔ c) ∈ θ :=
    fun hab c ↦ PreframeCongruence.closure_min hRθ' hab c
  have hθ_sup : ∀ {a b c d : FreeSupFrame S}, (a, b) ∈ θ → (c, d) ∈ θ → (a ⊔ c, b ⊔ d) ∈ θ :=
    fun {a b c d} hab hcd ↦ θ.trans (hθ_sup_right hab c)
      (by rw [sup_comm b c, sup_comm b d]; exact hθ_sup_right hcd b)
  -- Step 2: Arbitrary joins reduce to directed joins of finite joins, so `θ` is a frame congruence.
  let θ_frm := toSCongruenceOfSupClosed θ hθ_sup
  -- Step 3: Conversely, every frame congruence is a preframe congruence.
  let θ_rel := FreeSupFrame.relCongr S R
  let θ_rel_pre : PreframeCongruence (FreeSupFrame S) :=
    { carrier := (θ_rel : Set (FreeSupFrame S × FreeSupFrame S))
      refl' := θ_rel.refl
      symm' := θ_rel.symm
      trans' := θ_rel.trans
      inf' := θ_rel.inf_mem
      directed_sSup' := fun {A} hA _ _ _ _ ↦ by
        have hmem := θ_rel.sJoin' hA (SelectionFunction.mem_all_selected _)
          (SelectionFunction.mem_all_selected _)
        rwa [PartialFrame.sJoin_eq_sSup, PartialFrame.sJoin_eq_sSup] at hmem }
  -- Step 4: Minimality of both closures yields equality.
  have hpre_le_rel : θ ≤ θ_rel_pre := PreframeCongruence.closure_min (SCongruence.subset_closure R)
  have hrel_le_pre : θ_rel ≤ θ_frm := SCongruence.closure_min (PreframeCongruence.subset_closure R)
  exact Set.Subset.antisymm hpre_le_rel hrel_le_pre

/-- Free preframe extension of a monotone map `f₀ : S → M` to `Order.FreeSupFrame S → M`. -/
@[expose]
def liftFreePreframe {M : Type v} [Order.Frame M] (f₀ : S → M) (hf₀ : Monotone f₀) :
    PreframeMorphism (FreeSupFrame S) M where
  toFun I := ⨆ d ∈ I, FreeBoundedDistrib.liftInf f₀ hf₀ d
  map_inf' I J := by
    refine le_antisymm (le_inf (iSup₂_le fun d hd ↦ le_biSup _ hd.1)
      (iSup₂_le fun d hd ↦ le_biSup _ hd.2)) ?_
    rw [iSup₂_inf_eq]
    refine iSup₂_le fun x hx ↦ ?_
    rw [inf_iSup₂_eq]
    refine iSup₂_le fun y hy ↦ ?_
    rw [← map_inf (FreeBoundedDistrib.liftInf f₀ hf₀) x y]
    exact le_biSup _ ⟨I.lower inf_le_left hx, J.lower inf_le_right hy⟩
  map_top' := eq_top_iff.mpr
    ((map_top (FreeBoundedDistrib.liftInf f₀ hf₀)).symm ▸ le_biSup _ (by simp))
  map_directed_sSup' {𝒮} hne hdir := by
    refine le_antisymm (iSup₂_le fun d hd ↦ ?_) (sSup_le ?_)
    · obtain ⟨I, hI, hdI⟩ := (FreeSupFrame.mem_sSup_of_directedOn hne hdir).mp hd
      exact le_trans (le_biSup _ hdI) (le_sSup ⟨I, hI, rfl⟩)
    · rintro _ ⟨I, hI, rfl⟩
      exact iSup₂_le fun d hd ↦ le_biSup _ (le_sSup hI hd)

/-- Evaluation of `Order.PresentedSupFrame.liftFreePreframe` on a principal ideal. -/
@[simp] theorem liftFreePreframe_principal {M : Type v} [Order.Frame M] (f₀ : S → M)
    (hf₀ : Monotone f₀) (d : FreeBoundedDistrib S) :
    liftFreePreframe f₀ hf₀ (Order.Ideal.principal d) = FreeBoundedDistrib.liftInf f₀ hf₀ d := by
  refine le_antisymm (iSup₂_le fun e he ↦ ?_) ?_
  · exact OrderHomClass.mono (FreeBoundedDistrib.liftInf f₀ hf₀) he
  · change FreeBoundedDistrib.liftInf f₀ hf₀ d ≤
        ⨆ e ∈ Order.Ideal.principal d, FreeBoundedDistrib.liftInf f₀ hf₀ e
    exact le_biSup (fun e ↦ FreeBoundedDistrib.liftInf f₀ hf₀ e) Order.Ideal.mem_principal_self

/-- Evaluation of `Order.PresentedSupFrame.liftFreePreframe` on a generator `FreeSupFrame.of s`. -/
@[simp] theorem liftFreePreframe_of {M : Type v} [Order.Frame M] (f₀ : S → M)
    (hf₀ : Monotone f₀) (s : S) :
    liftFreePreframe f₀ hf₀ (FreeSupFrame.of s) = f₀ s := by
  rw [FreeSupFrame.of_def, liftFreePreframe_principal, FreeBoundedDistrib.liftInf_of]

/-- Preframe Coverage Theorem (universal preframe extension): if `R` is generator-join-stable,
then any monotone map `f₀ : S → M` into a frame `M` that respects `R` under
`liftFreePreframe f₀ hf₀` descends uniquely to an `Order.PreframeMorphism (PresentedSupFrame S R) M`
extending `f₀`. -/
@[expose]
noncomputable def liftPreframe (R : Set (FreeSupFrame S × FreeSupFrame S))
    (hstable : ∀ p ∈ R, ∀ s : S,
      (p.1 ⊔ FreeSupFrame.of s, p.2 ⊔ FreeSupFrame.of s) ∈ PreframeCongruence.closure R)
    {M : Type v} [Order.Frame M] (f₀ : S → M) (hf₀ : Monotone f₀)
    (hf_rel : ∀ p ∈ R, liftFreePreframe f₀ hf₀ p.1 = liftFreePreframe f₀ hf₀ p.2) :
    PreframeMorphism (PresentedSupFrame S R) M :=
  let φ := liftFreePreframe f₀ hf₀
  -- Step 1: The preframe kernel of `φ` contains `R` and hence the full frame congruence.
  have hθ : ∀ ⦃a b : FreeSupFrame S⦄, (a, b) ∈ FreeSupFrame.relCongr S R → φ a = φ b := by
    intro a b hab
    have hmem : (a, b) ∈ PreframeCongruence.closure R := by
      rw [← SetLike.mem_coe, preframeClosure_eq_frameClosure R hstable]
      exact hab
    exact (PreframeCongruence.closure_min hf_rel : PreframeCongruence.closure R ≤
      PreframeCongruence.ker φ) hmem
  let g : PresentedSupFrame S R → M :=
    _root_.Quotient.lift φ fun _ _ h ↦ hθ (SCongruence.mem_toSetoid.mp h)
  have hgmk : ∀ x : FreeSupFrame S, g (mkHom R x) = φ x := fun _ ↦ rfl
  have hg_mono : Monotone g := by
    intro q₁ q₂ hq
    obtain ⟨a, rfl⟩ := mkHom_surjective R q₁
    obtain ⟨b, rfl⟩ := mkHom_surjective R q₂
    have hsup : mkHom R (a ⊔ b) = mkHom R b := by
      rw [map_sup, sup_eq_right]; exact hq
    have hφ : φ (a ⊔ b) = φ b := by rw [← hgmk, hsup, hgmk]
    calc φ a ≤ φ (a ⊔ b) := OrderHomClass.mono φ le_sup_left
      _ = φ b := hφ
  -- Step 2: Assemble the descended map and verify directed-join preservation via lower-ideal lifts.
  { toFun := g
    map_inf' := SCongruence.Quotient.ind fun a ↦ SCongruence.Quotient.ind fun b ↦
      map_inf φ a b
    map_top' := map_top φ
    map_directed_sSup' := fun {D} hne hdir ↦ by
      refine le_antisymm ?_ (sSup_le ?_)
      · let E : Set (FreeSupFrame S) := {x : FreeSupFrame S | ∃ q ∈ D, mkHom R x ≤ q}
        obtain ⟨q₀, hq₀⟩ := hne
        obtain ⟨x₀, hx₀⟩ := mkHom_surjective R q₀
        have hE_ne : E.Nonempty := ⟨x₀, q₀, hq₀, hx₀.le⟩
        have hE_dir : DirectedOn (· ≤ ·) E := by
          rintro x₁ ⟨q₁, hq₁, hx₁⟩ x₂ ⟨q₂, hq₂, hx₂⟩
          obtain ⟨q, hqD, h₁q, h₂q⟩ := hdir q₁ hq₁ q₂ hq₂
          refine ⟨x₁ ⊔ x₂, ⟨q, hqD, ?_⟩, le_sup_left, le_sup_right⟩
          rw [map_sup]
          exact sup_le (hx₁.trans h₁q) (hx₂.trans h₂q)
        have hsSup : sSup D ≤ mkHom R (sSup E) := by
          refine sSup_le fun q hqD ↦ ?_
          obtain ⟨x, rfl⟩ := mkHom_surjective R q
          exact OrderHomClass.mono (mkHom R) (le_sSup ⟨mkHom R x, hqD, le_rfl⟩)
        calc g (sSup D) ≤ g (mkHom R (sSup E)) := hg_mono hsSup
          _ = φ (sSup E) := hgmk (sSup E)
          _ = sSup (φ '' E) := φ.map_directed_sSup hE_ne hE_dir
          _ ≤ sSup (g '' D) := by
            refine sSup_le ?_
            rintro _ ⟨x, ⟨q, hqD, hxq⟩, rfl⟩
            exact (hg_mono hxq).trans (le_sSup ⟨q, hqD, rfl⟩)
      · rintro _ ⟨q, hq, rfl⟩; exact hg_mono (le_sSup hq) }

/-- Evaluation of `Order.PresentedSupFrame.liftPreframe` on a generator `of R s`. -/
@[simp] theorem liftPreframe_of (R : Set (FreeSupFrame S × FreeSupFrame S))
    (hstable : ∀ p ∈ R, ∀ s : S,
      (p.1 ⊔ FreeSupFrame.of s, p.2 ⊔ FreeSupFrame.of s) ∈ PreframeCongruence.closure R)
    {M : Type v} [Order.Frame M] (f₀ : S → M) (hf₀ : Monotone f₀)
    (hf_rel : ∀ p ∈ R, liftFreePreframe f₀ hf₀ p.1 = liftFreePreframe f₀ hf₀ p.2) (s : S) :
    liftPreframe R hstable f₀ hf₀ hf_rel (of R s) = f₀ s :=
  liftFreePreframe_of f₀ hf₀ s

/-- Uniqueness in the Preframe Coverage Theorem for preframe homomorphisms out of
`Order.PresentedSupFrame S R`. -/
theorem liftPreframe_unique (R : Set (FreeSupFrame S × FreeSupFrame S))
    (hstable : ∀ p ∈ R, ∀ s : S,
      (p.1 ⊔ FreeSupFrame.of s, p.2 ⊔ FreeSupFrame.of s) ∈ PreframeCongruence.closure R)
    {M : Type v} [Order.Frame M] (f₀ : S → M) (hf₀ : Monotone f₀)
    (hf_rel : ∀ p ∈ R, liftFreePreframe f₀ hf₀ p.1 = liftFreePreframe f₀ hf₀ p.2)
    (h : PreframeMorphism (PresentedSupFrame S R) M) (hh : ∀ s, h (of R s) = f₀ s) :
    h = liftPreframe R hstable f₀ hf₀ hf_rel := by
  have hk_eq := FreeSupFrame.preframeMorphism_ext
    (h₁ := h.comp (mkHom R).toPreframeMorphism) (h₂ := liftFreePreframe f₀ hf₀)
    fun s ↦ (hh s).trans (liftFreePreframe_of f₀ hf₀ s).symm
  ext q
  obtain ⟨x, rfl⟩ := mkHom_surjective R q
  exact DFunLike.congr_fun hk_eq x

end PresentedSupFrame

end PresentedSupFrame

end Order
