/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Finset.Lattice.Fold

import Mathlib.Data.EReal.Operations
import Mathlib.Data.Set.Lattice.Bounded
import Mathlib.Order.ConditionallyCompleteLattice.Indexed

/-!
# Abstract Convexity: Vertical Closure, Envelopes, Support Sets, and Supremal Generators

Foundational definitions, totalization-free APIs, and basic calculus for abstract convexity
(Kutateladze–Rubinov, Rubinov, Singer) over arbitrary domains `X`:

1. **Vertical closure**: `Convex.verticalClosure` (adding real constants to functions in
   `L : Set (X → ℝ)`) and `Convex.IsVerticallyClosed`.
2. **Real and extended-real abstract convexity**: `Convex.IsRealAbstractConvex` and
   `Convex.IsDirectAbstractConvex` (phrased via `IsLUB` to avoid totalized `sSup` defaults on
   `ℝ`), `Convex.erealEnvelope`, `Convex.IsERealAbstractConvex`, `Convex.realCoeSet`, closure under
   constant shifts, finite suprema, and pointwise bounded suprema, and the exact equivalence
   between real-valued and `EReal`-valued abstract convexity.
3. **Support sets and strict support sets**: `Convex.abstractSupp`, `Convex.IsAbstractConvexSet`,
   `Convex.IsERealAbstractConvexSet`, `Convex.strictAbstractSupp`, `Convex.erealRealSupp`, and
   `Convex.erealRealStrictSupp`, together with the `dom(f)` characterization of strict support,
   Galois adjunction between `erealEnvelope` and `abstractSupp`, idempotence of support sets, and
   commutation with infima.
4. **Supremal generators**: `Convex.IsSupremalGenerator` and `Convex.IsERealSupremalGenerator`,
   reflexivity, transitivity, support-set characterizations, and concrete positive/negative
   benchmark witnesses on `ℝ` (`x ↦ |x|`, `x ↦ x ^ 2`, and constant functions failing to generate
   `x ↦ x`).

## Main declarations

* `Convex.verticalClosure`, `Convex.verticalClosure_def`, `Convex.mem_verticalClosure_iff`,
  `Convex.subset_verticalClosure`, `Convex.verticalClosure_empty`, `Convex.verticalClosure_idem`,
  `Convex.verticalClosure_mono`, `Convex.IsVerticallyClosed`, `Convex.isVerticallyClosed_def`,
  `Convex.isVerticallyClosed_iff`, `Convex.isVerticallyClosed_verticalClosure`.
* `Convex.IsRealAbstractConvex`, `Convex.IsDirectAbstractConvex`,
  `Convex.isRealAbstractConvex_iff_isDirectAbstractConvex_verticalClosure`,
  `Convex.IsVerticallyClosed.isRealAbstractConvex_iff`, `Convex.isRealAbstractConvex_of_mem`,
  `Convex.isRealAbstractConvex_of_mem_verticalClosure`, `Convex.IsRealAbstractConvex.add_const`,
  `Convex.IsRealAbstractConvex.sup`, `Convex.IsRealAbstractConvex.finset_sup'`,
  `Convex.IsRealAbstractConvex.of_forall_isLUB`, `Convex.IsRealAbstractConvex.iSup`,
  `Convex.erealEnvelope`, `Convex.IsERealAbstractConvex`, `Convex.realCoeSet`,
  `Convex.isDirectAbstractConvex_iff_isERealAbstractConvex_realCoeSet`,
  `Convex.isRealAbstractConvex_iff_isERealAbstractConvex_realCoeSet_verticalClosure`.
* `Convex.abstractSupp`, `Convex.IsAbstractConvexSet`, `Convex.IsERealAbstractConvexSet`,
  `Convex.strictAbstractSupp`, `Convex.erealRealSupp`, `Convex.erealRealStrictSupp`,
  `Convex.mem_erealRealStrictSupp_iff_forall_ne_top`, `Convex.subset_abstractSupp_erealEnvelope`,
  `Convex.erealEnvelope_abstractSupp_le`, `Convex.erealEnvelope_abstractSupp_eq_iff`,
  `Convex.abstractSupp_erealEnvelope_abstractSupp`, `Convex.isERealAbstractConvexSet_abstractSupp`,
  `Convex.abstractSupp_iInf`.
* `Convex.IsSupremalGenerator`, `Convex.IsERealSupremalGenerator`,
  `Convex.isSupremalGenerator_refl`, `Convex.isERealSupremalGenerator_refl`,
  `Convex.IsSupremalGenerator.trans`, `Convex.IsERealSupremalGenerator.trans`,
  `Convex.isSupremalGenerator_iff_forall_isLUB_abstractSupp`,
  `Convex.isSupremalGenerator_iff_forall_erealEnvelope_abstractSupp`,
  `Convex.isERealSupremalGenerator_iff_forall_erealEnvelope_abstractSupp`,
  `Convex.isRealAbstractConvex_classicalAffine_abs`,
  `Convex.isRealAbstractConvex_classicalAffine_sq`,
  `Convex.not_isRealAbstractConvex_const_id`.

## References

* Reinier Díaz Millán, Nadezda Sukhorukova, Julien Ugon, *Application and issues in abstract
  convexity*, arXiv:2202.09959 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set

namespace Convex

/-! ### 1. Vertical Closure -/

section VerticalClosure

variable {X : Type*} {L L₁ L₂ : Set (X → ℝ)} {u l : X → ℝ}

/-- The vertical closure of a family `L : Set (X → ℝ)` of abstract linear functions, consisting
of all constant vertical translates `fun x ↦ l x + c` with `l ∈ L` and `c : ℝ`. -/
def verticalClosure {X : Type*} (L : Set (X → ℝ)) : Set (X → ℝ) :=
  {u | ∃ l ∈ L, ∃ c : ℝ, u = fun x ↦ l x + c}

theorem verticalClosure_def (L : Set (X → ℝ)) :
    verticalClosure L = {u | ∃ l ∈ L, ∃ c : ℝ, u = fun x ↦ l x + c} := rfl

@[simp, grind =] theorem mem_verticalClosure_iff :
    u ∈ verticalClosure L ↔ ∃ l ∈ L, ∃ c : ℝ, u = fun x ↦ l x + c := Iff.rfl

/-- Every family of real-valued functions is contained in its vertical closure. -/
theorem subset_verticalClosure (L : Set (X → ℝ)) : L ⊆ verticalClosure L :=
  fun l hl ↦ ⟨l, hl, 0, by ext x; simp⟩

/-- Adding a constant to a member of `L` yields an element of `verticalClosure L`. -/
theorem add_const_mem_verticalClosure (hl : l ∈ L) (c : ℝ) :
    (fun x ↦ l x + c) ∈ verticalClosure L := ⟨l, hl, c, rfl⟩

/-- Adding a constant preserves membership in `verticalClosure L`. -/
theorem add_const_mem_verticalClosure_of_mem (hu : u ∈ verticalClosure L) (c : ℝ) :
    (fun x ↦ u x + c) ∈ verticalClosure L := by
  rcases hu with ⟨l, hl, d, rfl⟩
  exact ⟨l, hl, d + c, by ext x; simp [add_assoc]⟩

@[simp] theorem verticalClosure_empty : verticalClosure (∅ : Set (X → ℝ)) = ∅ := by ext u; simp

@[simp] theorem verticalClosure_idem (L : Set (X → ℝ)) :
    verticalClosure (verticalClosure L) = verticalClosure L := by
  refine Subset.antisymm ?_ (subset_verticalClosure _)
  rintro u ⟨v, hv, c, rfl⟩
  exact add_const_mem_verticalClosure_of_mem hv c

/-- Vertical closure is monotone with respect to set inclusion. -/
theorem verticalClosure_mono (h : L₁ ⊆ L₂) : verticalClosure L₁ ⊆ verticalClosure L₂ :=
  fun _ ⟨l, hl, c, hu⟩ ↦ ⟨l, h hl, c, hu⟩

/-- A family `L : Set (X → ℝ)` is vertically closed if it is invariant under adding real
constants, i.e., `verticalClosure L = L`. -/
def IsVerticallyClosed {X : Type*} (L : Set (X → ℝ)) : Prop :=
  verticalClosure L = L

theorem isVerticallyClosed_def (L : Set (X → ℝ)) :
    IsVerticallyClosed L ↔ verticalClosure L = L := Iff.rfl

@[simp, grind =] theorem isVerticallyClosed_iff :
    IsVerticallyClosed L ↔ ∀ l ∈ L, ∀ c : ℝ, (fun x ↦ l x + c) ∈ L := by
  constructor
  · intro h l hl c; rw [← h]; exact add_const_mem_verticalClosure hl c
  · intro h
    refine Subset.antisymm ?_ (subset_verticalClosure L)
    rintro u ⟨l, hl, c, rfl⟩
    exact h l hl c

/-- For a vertically closed family `L`, `verticalClosure L` equals `L`. -/
theorem IsVerticallyClosed.verticalClosure_eq (h : IsVerticallyClosed L) :
    verticalClosure L = L := h

/-- A vertically closed family is closed under adding real constants. -/
theorem IsVerticallyClosed.add_const_mem (h : IsVerticallyClosed L) (hl : l ∈ L) (c : ℝ) :
    (fun x ↦ l x + c) ∈ L := isVerticallyClosed_iff.mp h l hl c

/-- The vertical closure of any family `L` is vertically closed. -/
theorem isVerticallyClosed_verticalClosure (L : Set (X → ℝ)) :
    IsVerticallyClosed (verticalClosure L) := verticalClosure_idem L

end VerticalClosure

/-! ### 2. Real-Valued and Extended-Real Abstract Convexity -/

section AbstractConvex

variable {X : Type*} {L L₁ L₂ : Set (X → ℝ)} {f g : X → ℝ}

/-- A real-valued function `f : X → ℝ` is abstract convex with respect to `L` (`L`-convex) if it
is the pointwise least upper bound of a subset `U` of the vertical closure `verticalClosure L`.
Using `IsLUB` avoids totalized `sSup` defaults on `ℝ`. -/
def IsRealAbstractConvex {X : Type*} (L : Set (X → ℝ)) (f : X → ℝ) : Prop :=
  ∃ U ⊆ verticalClosure L, ∀ x : X, IsLUB ((fun u : X → ℝ ↦ u x) '' U) (f x)

/-- A real-valued function `f : X → ℝ` is directly abstract convex with respect to `L` if it is
the pointwise least upper bound of a subset `U ⊆ L` without vertical translation. -/
def IsDirectAbstractConvex {X : Type*} (L : Set (X → ℝ)) (f : X → ℝ) : Prop :=
  ∃ U ⊆ L, ∀ x : X, IsLUB ((fun u : X → ℝ ↦ u x) '' U) (f x)

theorem isRealAbstractConvex_def (L : Set (X → ℝ)) (f : X → ℝ) : IsRealAbstractConvex L f ↔
    ∃ U ⊆ verticalClosure L, ∀ x : X, IsLUB ((fun u : X → ℝ ↦ u x) '' U) (f x) := Iff.rfl

theorem isDirectAbstractConvex_def (L : Set (X → ℝ)) (f : X → ℝ) : IsDirectAbstractConvex L f ↔
    ∃ U ⊆ L, ∀ x : X, IsLUB ((fun u : X → ℝ ↦ u x) '' U) (f x) := Iff.rfl

/-- `L`-convexity is equivalent to direct abstract convexity with respect to `verticalClosure L`. -/
theorem isRealAbstractConvex_iff_isDirectAbstractConvex_verticalClosure :
    IsRealAbstractConvex L f ↔ IsDirectAbstractConvex (verticalClosure L) f := Iff.rfl

/-- For a vertically closed family `L`, `L`-convexity and direct `L`-convexity coincide. -/
theorem IsVerticallyClosed.isRealAbstractConvex_iff (hL : IsVerticallyClosed L) :
    IsRealAbstractConvex L f ↔ IsDirectAbstractConvex L f := by
  rw [isRealAbstractConvex_iff_isDirectAbstractConvex_verticalClosure, hL.verticalClosure_eq]

/-- Every directly `L`-convex function is `L`-convex. -/
theorem IsDirectAbstractConvex.isRealAbstractConvex (hf : IsDirectAbstractConvex L f) :
    IsRealAbstractConvex L f := by
  rcases hf with ⟨U, hU, hlub⟩; exact ⟨U, hU.trans (subset_verticalClosure L), hlub⟩

/-- Direct abstract convexity is monotone in the generating family `L`. -/
theorem IsDirectAbstractConvex.mono (hL : L₁ ⊆ L₂) (hf : IsDirectAbstractConvex L₁ f) :
    IsDirectAbstractConvex L₂ f := by
  rcases hf with ⟨U, hU, hlub⟩; exact ⟨U, hU.trans hL, hlub⟩

/-- Abstract convexity is monotone in the generating family `L`. -/
theorem IsRealAbstractConvex.mono (hL : L₁ ⊆ L₂) (hf : IsRealAbstractConvex L₁ f) :
    IsRealAbstractConvex L₂ f := IsDirectAbstractConvex.mono (verticalClosure_mono hL) hf

/-- Every member of `L` is directly `L`-convex. -/
theorem isDirectAbstractConvex_of_mem (hf : f ∈ L) : IsDirectAbstractConvex L f := by
  refine ⟨{f}, singleton_subset_iff.mpr hf, fun x ↦ ?_⟩; simp

/-- Every member of `L` is `L`-convex. -/
theorem isRealAbstractConvex_of_mem (hf : f ∈ L) : IsRealAbstractConvex L f :=
  (isDirectAbstractConvex_of_mem hf).isRealAbstractConvex

/-- Every member of `verticalClosure L` is `L`-convex. -/
theorem isRealAbstractConvex_of_mem_verticalClosure (hf : f ∈ verticalClosure L) :
    IsRealAbstractConvex L f := isDirectAbstractConvex_of_mem hf

/-- Adding a real constant preserves `L`-convexity. -/
theorem IsRealAbstractConvex.add_const (hf : IsRealAbstractConvex L f) (c : ℝ) :
    IsRealAbstractConvex L (fun x ↦ f x + c) := by
  rcases hf with ⟨U, hU, hlub⟩
  refine ⟨{v | ∃ u ∈ U, v = fun x ↦ u x + c}, ?_, fun x ↦ ?_⟩
  · rintro v ⟨u, hu, rfl⟩; exact add_const_mem_verticalClosure_of_mem (hU hu) c
  · refine ⟨?_, fun b hb ↦ ?_⟩
    · rintro _ ⟨v, ⟨u, hu, rfl⟩, rfl⟩; linarith [(hlub x).1 ⟨u, hu, rfl⟩]
    · have hle : f x ≤ b - c := (hlub x).2 ?_
      · linarith
      rintro _ ⟨u, hu, rfl⟩; have hmem : u x + c ≤ b := hb ⟨_, ⟨u, hu, rfl⟩, rfl⟩; linarith

/-- Adding a real constant preserves direct `L`-convexity when `L` is vertically closed. -/
theorem IsDirectAbstractConvex.add_const (hL : IsVerticallyClosed L)
    (hf : IsDirectAbstractConvex L f) (c : ℝ) :
    IsDirectAbstractConvex L (fun x ↦ f x + c) :=
  hL.isRealAbstractConvex_iff.mp (hf.isRealAbstractConvex.add_const c)

/-- Direct `L`-convexity is closed under arbitrary families whose pointwise least upper bounds are
attained by `f`. -/
theorem IsDirectAbstractConvex.of_forall_isLUB {S : Set (X → ℝ)}
    (hS : ∀ g ∈ S, IsDirectAbstractConvex L g)
    (hsup : ∀ x : X, IsLUB ((fun g : X → ℝ ↦ g x) '' S) (f x)) :
    IsDirectAbstractConvex L f := by
  refine ⟨{u : X → ℝ | ∃ g ∈ S, ∃ U_g ⊆ L,
      (∀ x : X, IsLUB ((fun v : X → ℝ ↦ v x) '' U_g) (g x)) ∧ u ∈ U_g}, ?_, fun x ↦ ?_⟩
  · rintro u ⟨_, _, _, hUg, _, hu⟩; exact hUg hu
  · refine ⟨?_, fun b hb ↦ (hsup x).2 ?_⟩
    · rintro y ⟨u, ⟨g, hg, U_g, _, hlub_g, hu⟩, rfl⟩
      exact ((hlub_g x).1 ⟨u, hu, rfl⟩).trans ((hsup x).1 ⟨g, hg, rfl⟩)
    · rintro y ⟨g, hg, rfl⟩
      rcases hS g hg with ⟨U_g, hUg, hlub_g⟩
      refine (hlub_g x).2 ?_
      rintro z ⟨u, hu, rfl⟩
      exact hb ⟨u, ⟨g, hg, U_g, hUg, hlub_g, hu⟩, rfl⟩

/-- `L`-convexity is closed under arbitrary families whose pointwise least upper bounds are attained
by `f`. -/
theorem IsRealAbstractConvex.of_forall_isLUB {S : Set (X → ℝ)}
    (hS : ∀ g ∈ S, IsRealAbstractConvex L g)
    (hsup : ∀ x : X, IsLUB ((fun g : X → ℝ ↦ g x) '' S) (f x)) :
    IsRealAbstractConvex L f := IsDirectAbstractConvex.of_forall_isLUB hS hsup

/-- Direct `L`-convexity is closed under binary pointwise suprema. -/
theorem IsDirectAbstractConvex.sup (hf : IsDirectAbstractConvex L f)
    (hg : IsDirectAbstractConvex L g) : IsDirectAbstractConvex L (fun x ↦ f x ⊔ g x) := by
  rcases hf with ⟨U₁, hU₁, hlub₁⟩
  rcases hg with ⟨U₂, hU₂, hlub₂⟩
  refine ⟨U₁ ∪ U₂, union_subset hU₁ hU₂, fun x ↦ ?_⟩
  rw [image_union]; exact (hlub₁ x).union (hlub₂ x)

/-- `L`-convexity is closed under binary pointwise suprema. -/
theorem IsRealAbstractConvex.sup (hf : IsRealAbstractConvex L f) (hg : IsRealAbstractConvex L g) :
    IsRealAbstractConvex L (fun x ↦ f x ⊔ g x) := IsDirectAbstractConvex.sup hf hg

/-- Direct `L`-convexity is closed under nonempty finite pointwise suprema. -/
theorem IsDirectAbstractConvex.finset_sup' {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {F : ι → X → ℝ} (hF : ∀ i ∈ s, IsDirectAbstractConvex L (F i)) :
    IsDirectAbstractConvex L (fun x ↦ s.sup' hs fun i ↦ F i x) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simpa using hF i (Finset.mem_singleton_self i)
  | cons i s hi hs ih =>
    have hcons :
        (fun x ↦ (s.cons i hi).sup' (Finset.cons_nonempty hi) fun j ↦ F j x) =
          fun x ↦ F i x ⊔ s.sup' hs fun j ↦ F j x := by
      ext x; exact Finset.sup'_cons hs (fun j ↦ F j x)
    rw [hcons]
    exact (hF i (Finset.mem_cons_self i s)).sup
      (ih fun j hj ↦ hF j (Finset.mem_cons_of_mem hj))

/-- `L`-convexity is closed under nonempty finite pointwise suprema. -/
theorem IsRealAbstractConvex.finset_sup' {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {F : ι → X → ℝ} (hF : ∀ i ∈ s, IsRealAbstractConvex L (F i)) :
    IsRealAbstractConvex L (fun x ↦ s.sup' hs fun i ↦ F i x) :=
  IsDirectAbstractConvex.finset_sup' hs hF

/-- Direct `L`-convexity is closed under nonempty pointwise bounded-above suprema. -/
theorem IsDirectAbstractConvex.iSup {ι : Type*} [Nonempty ι] {F : ι → X → ℝ}
    (hF : ∀ i, IsDirectAbstractConvex L (F i))
    (hbdd : ∀ x : X, BddAbove (Set.range fun i ↦ F i x)) :
    IsDirectAbstractConvex L (fun x ↦ ⨆ i, F i x) := by
  refine IsDirectAbstractConvex.of_forall_isLUB (S := Set.range F) ?_ fun x ↦ ?_
  · rintro _ ⟨i, rfl⟩; exact hF i
  · have himg : (fun g : X → ℝ ↦ g x) '' Set.range F = Set.range (fun i ↦ F i x) := by
      ext y; simp
    rw [himg]; exact isLUB_ciSup (hbdd x)

/-- `L`-convexity is closed under nonempty pointwise bounded-above suprema. -/
theorem IsRealAbstractConvex.iSup {ι : Type*} [Nonempty ι] {F : ι → X → ℝ}
    (hF : ∀ i, IsRealAbstractConvex L (F i))
    (hbdd : ∀ x : X, BddAbove (Set.range fun i ↦ F i x)) :
    IsRealAbstractConvex L (fun x ↦ ⨆ i, F i x) :=
  IsDirectAbstractConvex.iSup hF hbdd

/-- `L`-convexity is closed under nonempty pointwise bounded-above set suprema. -/
theorem IsRealAbstractConvex.sSup {S : Set (X → ℝ)} (hne : S.Nonempty)
    (hS : ∀ g ∈ S, IsRealAbstractConvex L g)
    (hbdd : ∀ x : X, BddAbove ((fun g : X → ℝ ↦ g x) '' S)) :
    IsRealAbstractConvex L (fun x ↦ sSup ((fun g : X → ℝ ↦ g x) '' S)) :=
  IsRealAbstractConvex.of_forall_isLUB hS fun x ↦ isLUB_csSup (hne.image _) (hbdd x)

end AbstractConvex

/-! ### 3. Extended-Real Envelopes and Real-to-Extended-Real Bridge -/

section ERealEnvelope

variable {X : Type*} {L L₁ L₂ : Set (X → EReal)} {U U₁ U₂ : Set (X → EReal)} {f g : X → EReal}

/-- The pointwise extended-real supremal envelope of `U : Set (X → EReal)`. -/
noncomputable def erealEnvelope {X : Type*} (U : Set (X → EReal)) (x : X) : EReal :=
  ⨆ u ∈ U, u x

theorem erealEnvelope_def (U : Set (X → EReal)) :
    erealEnvelope U = fun x ↦ ⨆ u ∈ U, u x := rfl

@[simp, grind =] theorem erealEnvelope_apply (U : Set (X → EReal)) (x : X) :
    erealEnvelope U x = ⨆ u ∈ U, u x := rfl

@[simp] theorem erealEnvelope_empty : erealEnvelope (∅ : Set (X → EReal)) = ⊥ := by ext x; simp

@[simp] theorem erealEnvelope_singleton (u : X → EReal) :
    erealEnvelope ({u} : Set (X → EReal)) = u := by ext x; simp

/-- Every member of `U` minorizes `erealEnvelope U` pointwise. -/
theorem le_erealEnvelope {u : X → EReal} (hu : u ∈ U) : u ≤ erealEnvelope U :=
  fun x ↦ le_iSup₂ (f := fun u _ ↦ u x) u hu

theorem le_erealEnvelope_apply {u : X → EReal} (hu : u ∈ U) (x : X) : u x ≤ erealEnvelope U x :=
  le_iSup₂ (f := fun u _ ↦ u x) u hu

@[simp, grind =] theorem erealEnvelope_le_iff : erealEnvelope U ≤ f ↔ ∀ u ∈ U, u ≤ f :=
  ⟨fun h _ hu ↦ (le_erealEnvelope hu).trans h, fun h x ↦ iSup₂_le fun u hu ↦ h u hu x⟩

/-- The extended-real envelope operator is monotone in the generating subset `U`. -/
theorem erealEnvelope_mono (hU : U₁ ⊆ U₂) : erealEnvelope U₁ ≤ erealEnvelope U₂ :=
  erealEnvelope_le_iff.mpr fun _ hu ↦ le_erealEnvelope (hU hu)

/-- The envelope of a union equals the pointwise supremum of the envelopes. -/
theorem erealEnvelope_union (U₁ U₂ : Set (X → EReal)) :
    erealEnvelope (U₁ ∪ U₂) = erealEnvelope U₁ ⊔ erealEnvelope U₂ := by
  refine le_antisymm ?_
    (sup_le (erealEnvelope_mono subset_union_left) (erealEnvelope_mono subset_union_right))
  rw [erealEnvelope_le_iff]
  rintro u (hu | hu)
  · exact (le_erealEnvelope hu).trans le_sup_left
  · exact (le_erealEnvelope hu).trans le_sup_right

/-- An extended-real function `f : X → EReal` is `L`-convex if it equals `erealEnvelope U` for
some subset `U ⊆ L`. -/
def IsERealAbstractConvex {X : Type*} (L : Set (X → EReal)) (f : X → EReal) : Prop :=
  ∃ U ⊆ L, f = erealEnvelope U

theorem isERealAbstractConvex_def (L : Set (X → EReal)) (f : X → EReal) :
    IsERealAbstractConvex L f ↔ ∃ U ⊆ L, f = erealEnvelope U := Iff.rfl

@[simp] theorem isERealAbstractConvex_bot (L : Set (X → EReal)) :
    IsERealAbstractConvex L (⊥ : X → EReal) := ⟨∅, empty_subset L, erealEnvelope_empty.symm⟩

/-- Every member of `L` is extended-real `L`-convex. -/
theorem isERealAbstractConvex_of_mem {u : X → EReal} (hu : u ∈ L) : IsERealAbstractConvex L u :=
  ⟨{u}, singleton_subset_iff.mpr hu, (erealEnvelope_singleton u).symm⟩

/-- The envelope `erealEnvelope U` of any subset `U ⊆ L` is extended-real `L`-convex. -/
theorem isERealAbstractConvex_erealEnvelope (hU : U ⊆ L) :
    IsERealAbstractConvex L (erealEnvelope U) := ⟨U, hU, rfl⟩

/-- Extended-real abstract convexity is monotone in `L`. -/
theorem IsERealAbstractConvex.mono (hL : L₁ ⊆ L₂) (hf : IsERealAbstractConvex L₁ f) :
    IsERealAbstractConvex L₂ f := by rcases hf with ⟨U, hU, rfl⟩; exact ⟨U, hU.trans hL, rfl⟩

/-- Extended-real `L`-convexity is closed under binary pointwise suprema. -/
theorem IsERealAbstractConvex.sup (hf : IsERealAbstractConvex L f)
    (hg : IsERealAbstractConvex L g) : IsERealAbstractConvex L (f ⊔ g) := by
  rcases hf with ⟨U₁, hU₁, rfl⟩; rcases hg with ⟨U₂, hU₂, rfl⟩
  exact ⟨U₁ ∪ U₂, union_subset hU₁ hU₂, (erealEnvelope_union U₁ U₂).symm⟩

/-- Extended-real `L`-convexity is closed under arbitrary indexed suprema. -/
theorem IsERealAbstractConvex.iSup {ι : Sort*} {F : ι → X → EReal}
    (hF : ∀ i, IsERealAbstractConvex L (F i)) : IsERealAbstractConvex L (⨆ i, F i) := by
  refine ⟨{u ∈ L | ∃ i, u ≤ F i}, sep_subset _ _, ?_⟩
  refine le_antisymm (iSup_le fun i ↦ ?_) (erealEnvelope_le_iff.mpr fun u ⟨_, i, hi⟩ ↦
    hi.trans (le_iSup F i))
  rcases hF i with ⟨U_i, hUi, hFi⟩
  rw [hFi, erealEnvelope_le_iff]
  exact fun u hu ↦ le_erealEnvelope ⟨hUi hu, i, hFi ▸ le_erealEnvelope hu⟩

/-- Extended-real `L`-convexity is closed under arbitrary set suprema. -/
theorem IsERealAbstractConvex.sSup {S : Set (X → EReal)}
    (hS : ∀ g ∈ S, IsERealAbstractConvex L g) : IsERealAbstractConvex L (sSup S) := by
  rw [sSup_eq_iSup]
  exact IsERealAbstractConvex.iSup fun g ↦ IsERealAbstractConvex.iSup fun hg ↦ hS g hg

/-- The image in `X → EReal` of a family `L : Set (X → ℝ)` under pointwise coercion `ℝ → EReal`. -/
def realCoeSet {X : Type*} (L : Set (X → ℝ)) : Set (X → EReal) :=
  (fun (l : X → ℝ) x ↦ (l x : EReal)) '' L

theorem realCoeSet_def (L : Set (X → ℝ)) :
    realCoeSet L = (fun (l : X → ℝ) x ↦ (l x : EReal)) '' L := rfl

@[simp, grind =] theorem mem_realCoeSet_iff {v : X → EReal} {L : Set (X → ℝ)} :
    v ∈ realCoeSet L ↔ ∃ l ∈ L, (fun x ↦ (l x : EReal)) = v := Iff.rfl

@[simp] theorem realCoeSet_empty : realCoeSet (∅ : Set (X → ℝ)) = ∅ := image_empty _

/-- Coercion to `EReal` commutes with singletons. -/
theorem realCoeSet_singleton (l : X → ℝ) :
    realCoeSet ({l} : Set (X → ℝ)) = {fun x ↦ (l x : EReal)} := image_singleton

/-- `realCoeSet` is monotone with respect to set inclusion. -/
theorem realCoeSet_mono {L₁ L₂ : Set (X → ℝ)} (h : L₁ ⊆ L₂) :
    realCoeSet L₁ ⊆ realCoeSet L₂ := image_mono h

/-- `realCoeSet` commutes with binary unions. -/
theorem realCoeSet_union (L₁ L₂ : Set (X → ℝ)) :
    realCoeSet (L₁ ∪ L₂) = realCoeSet L₁ ∪ realCoeSet L₂ := image_union _ L₁ L₂

private theorem isLUB_image_iff_iSup_coe {α : Type*} (U : Set α) (g : α → ℝ) (a : ℝ) :
    IsLUB (g '' U) a ↔ (⨆ u ∈ U, (g u : EReal)) = (a : EReal) := by
  constructor
  · intro h
    refine le_antisymm (iSup₂_le fun u hu ↦ EReal.coe_le_coe (h.1 ⟨u, hu, rfl⟩)) ?_
    rcases U.eq_empty_or_nonempty with rfl | ⟨u₀, hu₀⟩
    · exfalso; have hle : a ≤ a - 1 := h.2 fun y hy ↦ by simp at hy
      linarith
    · set y : EReal := ⨆ u ∈ U, (g u : EReal)
      have hy_top : y ≠ ⊤ :=
        (lt_of_le_of_lt (iSup₂_le fun u hu ↦ EReal.coe_le_coe (h.1 ⟨u, hu, rfl⟩))
          (EReal.coe_lt_top a)).ne
      have hy_bot : y ≠ ⊥ :=
        (lt_of_lt_of_le (EReal.bot_lt_coe (g u₀))
          (le_iSup₂ (f := fun u _ ↦ (g u : EReal)) u₀ hu₀)).ne'
      have hy_coe : (y.toReal : EReal) = y := EReal.coe_toReal hy_top hy_bot
      rw [← hy_coe, EReal.coe_le_coe_iff]
      refine h.2 ?_
      rintro _ ⟨u, hu, rfl⟩
      rw [← EReal.coe_le_coe_iff, hy_coe]
      exact le_iSup₂ (f := fun u _ ↦ (g u : EReal)) u hu
  · intro h
    refine ⟨?_, fun b hb ↦ ?_⟩
    · rintro _ ⟨u, hu, rfl⟩; rw [← EReal.coe_le_coe_iff, ← h]
      exact le_iSup₂ (f := fun u _ ↦ (g u : EReal)) u hu
    · rw [← EReal.coe_le_coe_iff, ← h]
      exact iSup₂_le fun u hu ↦ EReal.coe_le_coe (hb ⟨u, hu, rfl⟩)

private theorem erealEnvelope_realCoeSet_apply {U : Set (X → ℝ)} (x : X) :
    erealEnvelope (realCoeSet U) x = ⨆ u ∈ U, (u x : EReal) := by
  rw [erealEnvelope_apply]
  refine le_antisymm (iSup₂_le fun v hv ↦ ?_) (iSup₂_le fun u hu ↦ ?_)
  · rcases hv with ⟨u, hu, rfl⟩; exact le_iSup₂ (f := fun u _ ↦ (u x : EReal)) u hu
  · have hmem : (fun y ↦ (u y : EReal)) ∈ realCoeSet U := ⟨u, hu, rfl⟩
    exact le_iSup₂ (f := fun v _ ↦ v x) (fun y ↦ (u y : EReal)) hmem

/-- A real-valued function `f : X → ℝ` is directly `L`-convex if and only if `fun x ↦ (f x : EReal)`
is extended-real abstract convex with respect to `realCoeSet L`. -/
theorem isDirectAbstractConvex_iff_isERealAbstractConvex_realCoeSet {L : Set (X → ℝ)}
    {f : X → ℝ} :
    IsDirectAbstractConvex L f ↔ IsERealAbstractConvex (realCoeSet L) (fun x ↦ (f x : EReal)) := by
  constructor
  · rintro ⟨U, hU, hlub⟩
    refine ⟨realCoeSet U, realCoeSet_mono hU, funext fun x ↦ ?_⟩
    rw [erealEnvelope_realCoeSet_apply]
    exact ((isLUB_image_iff_iSup_coe U (fun u ↦ u x) (f x)).mp (hlub x)).symm
  · rintro ⟨U', hU', hf⟩
    refine ⟨{l ∈ L | (fun x ↦ (l x : EReal)) ∈ U'}, sep_subset _ _, fun x ↦ ?_⟩
    have hUeq : realCoeSet {l ∈ L | (fun x ↦ (l x : EReal)) ∈ U'} = U' := by
      ext v; simp only [mem_realCoeSet_iff, mem_ofPred_eq]
      constructor
      · rintro ⟨l, ⟨_, hl⟩, rfl⟩; exact hl
      · intro hv; rcases hU' hv with ⟨l, hl, rfl⟩; exact ⟨l, ⟨hl, hv⟩, rfl⟩
    rw [isLUB_image_iff_iSup_coe, ← erealEnvelope_realCoeSet_apply, hUeq]
    exact (congrFun hf x).symm

/-- A real-valued function `f : X → ℝ` is `L`-convex if and only if `fun x ↦ (f x : EReal)` is
extended-real abstract convex with respect to `realCoeSet (verticalClosure L)`. -/
theorem isRealAbstractConvex_iff_isERealAbstractConvex_realCoeSet_verticalClosure
    {L : Set (X → ℝ)} {f : X → ℝ} :
    IsRealAbstractConvex L f ↔
      IsERealAbstractConvex (realCoeSet (verticalClosure L)) (fun x ↦ (f x : EReal)) :=
  isDirectAbstractConvex_iff_isERealAbstractConvex_realCoeSet

/-- For vertically closed `L`, `f : X → ℝ` is `L`-convex if and only if `fun x ↦ (f x : EReal)` is
extended-real abstract convex with respect to `realCoeSet L`. -/
theorem IsVerticallyClosed.isRealAbstractConvex_iff_isERealAbstractConvex {L : Set (X → ℝ)}
    (hL : IsVerticallyClosed L) {f : X → ℝ} :
    IsRealAbstractConvex L f ↔ IsERealAbstractConvex (realCoeSet L) (fun x ↦ (f x : EReal)) := by
  rw [hL.isRealAbstractConvex_iff, isDirectAbstractConvex_iff_isERealAbstractConvex_realCoeSet]

end ERealEnvelope

/-! ### 4. Support Sets and Strict Support Sets -/

section SupportSets

variable {X β : Type*}

/-- The `L`-support set of `f : X → β`, consisting of all `l ∈ L` minorizing `f` pointwise. -/
def abstractSupp [LE β] (L : Set (X → β)) (f : X → β) : Set (X → β) :=
  {l ∈ L | l ≤ f}

theorem abstractSupp_def [LE β] (L : Set (X → β)) (f : X → β) :
    abstractSupp L f = {l ∈ L | l ≤ f} := rfl

@[simp, grind =] theorem mem_abstractSupp_iff [LE β] {L : Set (X → β)} {f l : X → β} :
    l ∈ abstractSupp L f ↔ l ∈ L ∧ l ≤ f := Iff.rfl

/-- Every `L`-support set is a subset of `L`. -/
theorem abstractSupp_subset [LE β] (L : Set (X → β)) (f : X → β) :
    abstractSupp L f ⊆ L := sep_subset _ _

/-- `abstractSupp` is monotone in the family `L`. -/
theorem abstractSupp_mono_left [LE β] {L₁ L₂ : Set (X → β)} (h : L₁ ⊆ L₂) (f : X → β) :
    abstractSupp L₁ f ⊆ abstractSupp L₂ f := fun _ hl ↦ ⟨h hl.1, hl.2⟩

/-- `abstractSupp` is monotone in the function `f`. -/
theorem abstractSupp_mono_right [Preorder β] (L : Set (X → β)) {f g : X → β} (h : f ≤ g) :
    abstractSupp L f ⊆ abstractSupp L g := fun _ hl ↦ ⟨hl.1, hl.2.trans h⟩

@[simp] theorem abstractSupp_top [Preorder β] [OrderTop β] (L : Set (X → β)) :
    abstractSupp L (⊤ : X → β) = L := by ext l; simp

/-- Support sets commute with binary infima. -/
theorem abstractSupp_inf [SemilatticeInf β] (L : Set (X → β)) (f g : X → β) :
    abstractSupp L (f ⊓ g) = abstractSupp L f ∩ abstractSupp L g := by
  ext l; simp [and_left_comm, and_assoc]

/-- Support set of an arbitrary indexed infimum, intersecting with `L` for possibly empty index
types. -/
theorem abstractSupp_iInf_eq_inter [CompleteLattice β] {ι : Sort*} (L : Set (X → β))
    (F : ι → X → β) :
    abstractSupp L (⨅ i, F i) = L ∩ ⋂ i, abstractSupp L (F i) := by
  ext l
  simp only [mem_abstractSupp_iff, le_iInf_iff, mem_inter_iff, mem_iInter]
  exact ⟨fun ⟨hl, hle⟩ ↦ ⟨hl, fun i ↦ ⟨hl, hle i⟩⟩, fun ⟨hl, hle⟩ ↦ ⟨hl, fun i ↦ (hle i).2⟩⟩

/-- Support sets commute with nonempty indexed infima. -/
theorem abstractSupp_iInf [CompleteLattice β] {ι : Sort*} [Nonempty ι] (L : Set (X → β))
    (F : ι → X → β) :
    abstractSupp L (⨅ i, F i) = ⋂ i, abstractSupp L (F i) := by
  rw [abstractSupp_iInf_eq_inter]
  ext l
  simp only [mem_inter_iff, mem_iInter, mem_abstractSupp_iff]
  exact ⟨fun h i ↦ h.2 i, fun h ↦ ⟨(h (Classical.arbitrary ι)).1, h⟩⟩

/-- Support sets commute with nonempty set infima. -/
theorem abstractSupp_sInf_of_nonempty [CompleteLattice β] (L : Set (X → β))
    {F : Set (X → β)} (hne : F.Nonempty) :
    abstractSupp L (sInf F) = ⋂ f ∈ F, abstractSupp L f := by
  ext l
  simp only [mem_abstractSupp_iff, le_sInf_iff, mem_iInter]
  refine ⟨fun ⟨hl, hle⟩ f hf ↦ ⟨hl, hle f hf⟩, fun h ↦ ?_⟩
  rcases hne with ⟨f₀, hf₀⟩
  exact ⟨(h f₀ hf₀).1, fun f hf ↦ (h f hf).2⟩

/-- A subset `S : Set (X → ℝ)` is an `L`-convex set if it is the `L`-support set of some
`L`-convex function `f : X → ℝ`. -/
def IsAbstractConvexSet {X : Type*} (L : Set (X → ℝ)) (S : Set (X → ℝ)) : Prop :=
  ∃ f : X → ℝ, IsRealAbstractConvex L f ∧ abstractSupp L f = S

theorem isAbstractConvexSet_def (L S : Set (X → ℝ)) :
    IsAbstractConvexSet L S ↔
      ∃ f : X → ℝ, IsRealAbstractConvex L f ∧ abstractSupp L f = S := Iff.rfl

/-- A subset `S : Set (X → EReal)` is an extended-real `L`-convex set if it is the `L`-support
set of some extended-real `L`-convex function `f : X → EReal`. -/
def IsERealAbstractConvexSet {X : Type*} (L : Set (X → EReal)) (S : Set (X → EReal)) : Prop :=
  ∃ f : X → EReal, IsERealAbstractConvex L f ∧ abstractSupp L f = S

theorem isERealAbstractConvexSet_def (L S : Set (X → EReal)) :
    IsERealAbstractConvexSet L S ↔
      ∃ f : X → EReal, IsERealAbstractConvex L f ∧ abstractSupp L f = S := Iff.rfl

/-- The strict `L`-support set of `f : X → β`, consisting of functions in `L` strictly below `f`
at every point of `X`. -/
def strictAbstractSupp [LT β] (L : Set (X → β)) (f : X → β) : Set (X → β) :=
  {l ∈ L | ∀ x : X, l x < f x}

theorem strictAbstractSupp_def [LT β] (L : Set (X → β)) (f : X → β) :
    strictAbstractSupp L f = {l ∈ L | ∀ x : X, l x < f x} := rfl

@[simp, grind =] theorem mem_strictAbstractSupp_iff [LT β] {L : Set (X → β)} {f l : X → β} :
    l ∈ strictAbstractSupp L f ↔ l ∈ L ∧ ∀ x : X, l x < f x := Iff.rfl

/-- Every strict `L`-support set is a subset of `L`. -/
theorem strictAbstractSupp_subset [LT β] (L : Set (X → β)) (f : X → β) :
    strictAbstractSupp L f ⊆ L := sep_subset _ _

/-- Every strict `L`-support set is contained in the non-strict `L`-support set. -/
theorem strictAbstractSupp_subset_abstractSupp [Preorder β] (L : Set (X → β)) (f : X → β) :
    strictAbstractSupp L f ⊆ abstractSupp L f := fun _ ⟨hl, hlt⟩ ↦ ⟨hl, fun x ↦ (hlt x).le⟩

/-- `strictAbstractSupp` is monotone in `L`. -/
theorem strictAbstractSupp_mono_left [LT β] {L₁ L₂ : Set (X → β)} (h : L₁ ⊆ L₂) (f : X → β) :
    strictAbstractSupp L₁ f ⊆ strictAbstractSupp L₂ f := fun _ ⟨hl, hlt⟩ ↦ ⟨h hl, hlt⟩

/-- `strictAbstractSupp` is monotone in `f`. -/
theorem strictAbstractSupp_mono_right [Preorder β] (L : Set (X → β)) {f g : X → β} (h : f ≤ g) :
    strictAbstractSupp L f ⊆ strictAbstractSupp L g :=
  fun _ ⟨hl, hlt⟩ ↦ ⟨hl, fun x ↦ (hlt x).trans_le (h x)⟩

/-- The support set of an extended-real function `f : X → EReal` inside a real-valued family
`L : Set (X → ℝ)`. -/
def erealRealSupp {X : Type*} (L : Set (X → ℝ)) (f : X → EReal) : Set (X → ℝ) :=
  {l ∈ L | ∀ x : X, (l x : EReal) ≤ f x}

theorem erealRealSupp_def (L : Set (X → ℝ)) (f : X → EReal) :
    erealRealSupp L f = {l ∈ L | ∀ x : X, (l x : EReal) ≤ f x} := rfl

@[simp, grind =] theorem mem_erealRealSupp_iff {L : Set (X → ℝ)} {f : X → EReal} {l : X → ℝ} :
    l ∈ erealRealSupp L f ↔ l ∈ L ∧ ∀ x : X, (l x : EReal) ≤ f x := Iff.rfl

/-- `erealRealSupp L f` is a subset of `L`. -/
theorem erealRealSupp_subset (L : Set (X → ℝ)) (f : X → EReal) :
    erealRealSupp L f ⊆ L := sep_subset _ _

/-- `erealRealSupp` is monotone in `L`. -/
theorem erealRealSupp_mono_left {L₁ L₂ : Set (X → ℝ)} (h : L₁ ⊆ L₂) (f : X → EReal) :
    erealRealSupp L₁ f ⊆ erealRealSupp L₂ f := fun _ ⟨hl, hle⟩ ↦ ⟨h hl, hle⟩

/-- `erealRealSupp` is monotone in `f`. -/
theorem erealRealSupp_mono_right (L : Set (X → ℝ)) {f g : X → EReal} (h : f ≤ g) :
    erealRealSupp L f ⊆ erealRealSupp L g :=
  fun _ ⟨hl, hle⟩ ↦ ⟨hl, fun x ↦ (hle x).trans (h x)⟩

@[simp] theorem erealRealSupp_top (L : Set (X → ℝ)) : erealRealSupp L (⊤ : X → EReal) = L := by
  ext l; simp

@[simp] theorem erealRealSupp_bot [Nonempty X] (L : Set (X → ℝ)) :
    erealRealSupp L (⊥ : X → EReal) = ∅ := by
  ext l
  simp only [mem_erealRealSupp_iff, Pi.bot_apply, le_bot_iff, EReal.coe_ne_bot,
    mem_empty_iff_false, iff_false, not_and, not_forall, not_false_eq_true]
  intro _; exact ⟨Classical.arbitrary X, trivial⟩

/-- `erealRealSupp` commutes with nonempty indexed infima. -/
theorem erealRealSupp_iInf {ι : Sort*} [Nonempty ι] (L : Set (X → ℝ)) (F : ι → X → EReal) :
    erealRealSupp L (⨅ i, F i) = ⋂ i, erealRealSupp L (F i) := by
  ext l
  simp only [mem_erealRealSupp_iff, iInf_apply, le_iInf_iff, mem_iInter]
  exact ⟨fun h i ↦ ⟨h.1, fun x ↦ h.2 x i⟩,
    fun h ↦ ⟨(h (Classical.arbitrary ι)).1, fun x i ↦ (h i).2 x⟩⟩

/-- Embedding `erealRealSupp L f` into `X → EReal` yields `abstractSupp (realCoeSet L) f`. -/
theorem realCoeSet_erealRealSupp (L : Set (X → ℝ)) (f : X → EReal) :
    realCoeSet (erealRealSupp L f) = abstractSupp (realCoeSet L) f := by
  ext v
  simp only [mem_realCoeSet_iff, mem_erealRealSupp_iff, mem_abstractSupp_iff]
  constructor
  · rintro ⟨l, ⟨hl, hle⟩, rfl⟩; exact ⟨⟨l, hl, rfl⟩, hle⟩
  · rintro ⟨⟨l, hl, rfl⟩, hle⟩; exact ⟨l, ⟨hl, hle⟩, rfl⟩

/-- The strict support set of an extended-real function `f : X → EReal` inside a real-valued
family `L : Set (X → ℝ)`. Since `(l x : EReal) < ⊤` holds unconditionally, quantifying over all
`x : X` is equivalent to quantifying over the effective domain `{x : X | f x ≠ ⊤}`. -/
def erealRealStrictSupp {X : Type*} (L : Set (X → ℝ)) (f : X → EReal) : Set (X → ℝ) :=
  {l ∈ L | ∀ x : X, (l x : EReal) < f x}

theorem erealRealStrictSupp_def (L : Set (X → ℝ)) (f : X → EReal) :
    erealRealStrictSupp L f = {l ∈ L | ∀ x : X, (l x : EReal) < f x} := rfl

@[simp, grind =] theorem mem_erealRealStrictSupp_iff {L : Set (X → ℝ)} {f : X → EReal}
    {l : X → ℝ} :
    l ∈ erealRealStrictSupp L f ↔ l ∈ L ∧ ∀ x : X, (l x : EReal) < f x := Iff.rfl

/-- Since every real number lies strictly below `⊤`, strict minorization on all of `X` agrees
with strict minorization on the effective domain `{x : X | f x ≠ ⊤}`. -/
theorem mem_erealRealStrictSupp_iff_forall_ne_top {L : Set (X → ℝ)} {f : X → EReal}
    {l : X → ℝ} :
    l ∈ erealRealStrictSupp L f ↔ l ∈ L ∧ ∀ x ∈ {x : X | f x ≠ ⊤}, (l x : EReal) < f x := by
  simp only [mem_erealRealStrictSupp_iff, mem_ofPred_eq, ne_eq]
  refine and_congr_right fun _ ↦ ⟨fun h x _ ↦ h x, fun h x ↦ ?_⟩
  by_cases hx : f x = ⊤
  · rw [hx]; exact EReal.coe_lt_top _
  · exact h x hx

/-- `erealRealStrictSupp L f` is a subset of `L`. -/
theorem erealRealStrictSupp_subset (L : Set (X → ℝ)) (f : X → EReal) :
    erealRealStrictSupp L f ⊆ L := sep_subset _ _

/-- Strict extended-real support is contained in non-strict extended-real support. -/
theorem erealRealStrictSupp_subset_erealRealSupp (L : Set (X → ℝ)) (f : X → EReal) :
    erealRealStrictSupp L f ⊆ erealRealSupp L f :=
  fun _ ⟨hl, hlt⟩ ↦ ⟨hl, fun x ↦ (hlt x).le⟩

/-- `erealRealStrictSupp` is monotone in `L`. -/
theorem erealRealStrictSupp_mono_left {L₁ L₂ : Set (X → ℝ)} (h : L₁ ⊆ L₂) (f : X → EReal) :
    erealRealStrictSupp L₁ f ⊆ erealRealStrictSupp L₂ f := fun _ ⟨hl, hlt⟩ ↦ ⟨h hl, hlt⟩

/-- `erealRealStrictSupp` is monotone in `f`. -/
theorem erealRealStrictSupp_mono_right (L : Set (X → ℝ)) {f g : X → EReal} (h : f ≤ g) :
    erealRealStrictSupp L f ⊆ erealRealStrictSupp L g :=
  fun _ ⟨hl, hlt⟩ ↦ ⟨hl, fun x ↦ (hlt x).trans_le (h x)⟩

@[simp] theorem erealRealStrictSupp_top (L : Set (X → ℝ)) :
    erealRealStrictSupp L (⊤ : X → EReal) = L := by ext l; simp [EReal.coe_lt_top]

@[simp] theorem erealRealStrictSupp_bot [Nonempty X] (L : Set (X → ℝ)) :
    erealRealStrictSupp L (⊥ : X → EReal) = ∅ :=
  eq_empty_of_subset_empty ((erealRealStrictSupp_subset_erealRealSupp L ⊥).trans
    (erealRealSupp_bot L).subset)

/-- Embedding `erealRealStrictSupp L f` into `X → EReal` yields
`strictAbstractSupp (realCoeSet L) f`. -/
theorem realCoeSet_erealRealStrictSupp (L : Set (X → ℝ)) (f : X → EReal) :
    realCoeSet (erealRealStrictSupp L f) = strictAbstractSupp (realCoeSet L) f := by
  ext v
  simp only [mem_realCoeSet_iff, mem_erealRealStrictSupp_iff, mem_strictAbstractSupp_iff]
  constructor
  · rintro ⟨l, ⟨hl, hlt⟩, rfl⟩; exact ⟨⟨l, hl, rfl⟩, hlt⟩
  · rintro ⟨⟨l, hl, rfl⟩, hlt⟩; exact ⟨l, ⟨hl, hlt⟩, rfl⟩

/-! #### Galois adjunction and support calculus in `EReal` -/

section GaloisCalculus

variable {L : Set (X → EReal)} {U : Set (X → EReal)} {f : X → EReal}

/-- Galois unit: any subset `U ⊆ L` is contained in the support set of its envelope. -/
theorem subset_abstractSupp_erealEnvelope (hU : U ⊆ L) :
    U ⊆ abstractSupp L (erealEnvelope U) := fun _ hu ↦ ⟨hU hu, le_erealEnvelope hu⟩

/-- Galois adjunction between `erealEnvelope` and `abstractSupp` on subsets of `L`. -/
theorem subset_abstractSupp_iff_erealEnvelope_le :
    U ⊆ abstractSupp L f ↔ U ⊆ L ∧ erealEnvelope U ≤ f := by
  rw [erealEnvelope_le_iff]
  exact ⟨fun h ↦ ⟨h.trans (abstractSupp_subset L f), fun u hu ↦ (h hu).2⟩,
    fun ⟨hUL, hle⟩ u hu ↦ ⟨hUL hu, hle u hu⟩⟩

/-- Galois counit: the envelope of the `L`-support set of `f` minorizes `f`. -/
theorem erealEnvelope_abstractSupp_le (L : Set (X → EReal)) (f : X → EReal) :
    erealEnvelope (abstractSupp L f) ≤ f := erealEnvelope_le_iff.mpr fun _ hl ↦ hl.2

/-- An extended-real function `f` is `L`-convex if and only if it equals the envelope of its
`L`-support set. -/
theorem erealEnvelope_abstractSupp_eq_iff :
    erealEnvelope (abstractSupp L f) = f ↔ IsERealAbstractConvex L f := by
  constructor
  · intro h; exact ⟨abstractSupp L f, abstractSupp_subset L f, h.symm⟩
  · rintro ⟨U, hU, rfl⟩
    exact le_antisymm (erealEnvelope_abstractSupp_le L _)
      (erealEnvelope_mono (subset_abstractSupp_erealEnvelope hU))

/-- An extended-real `L`-convex function equals the envelope of its `L`-support set. -/
theorem IsERealAbstractConvex.erealEnvelope_abstractSupp_eq (hf : IsERealAbstractConvex L f) :
    erealEnvelope (abstractSupp L f) = f := erealEnvelope_abstractSupp_eq_iff.mpr hf

/-- The support set of any function `f : X → EReal` equals the support set of its lower
`L`-convex envelope `erealEnvelope (abstractSupp L f)`. -/
@[simp] theorem abstractSupp_erealEnvelope_abstractSupp (L : Set (X → EReal)) (f : X → EReal) :
    abstractSupp L (erealEnvelope (abstractSupp L f)) = abstractSupp L f :=
  Subset.antisymm (abstractSupp_mono_right L (erealEnvelope_abstractSupp_le L f))
    (subset_abstractSupp_erealEnvelope (abstractSupp_subset L f))

/-- Every support set `abstractSupp L f` is an extended-real `L`-convex set. -/
theorem isERealAbstractConvexSet_abstractSupp (L : Set (X → EReal)) (f : X → EReal) :
    IsERealAbstractConvexSet L (abstractSupp L f) :=
  ⟨erealEnvelope (abstractSupp L f), isERealAbstractConvex_erealEnvelope (abstractSupp_subset L f),
    abstractSupp_erealEnvelope_abstractSupp L f⟩

/-- The full family `L` is an extended-real `L`-convex set. -/
theorem isERealAbstractConvexSet_self (L : Set (X → EReal)) : IsERealAbstractConvexSet L L := by
  simpa using isERealAbstractConvexSet_abstractSupp L ⊤

/-- Whenever `⊥ ∉ L`, the empty set is an extended-real `L`-convex set. -/
theorem isERealAbstractConvexSet_empty {L : Set (X → EReal)} (hbot : (⊥ : X → EReal) ∉ L) :
    IsERealAbstractConvexSet L ∅ := by
  refine ⟨⊥, isERealAbstractConvex_bot L, ?_⟩
  ext u
  simp only [mem_abstractSupp_iff, le_bot_iff, mem_empty_iff_false, iff_false, not_and]
  rintro hu rfl; exact hbot hu

/-- For a nonempty domain `X`, `∅` is an extended-real `(realCoeSet L)`-convex set. -/
theorem isERealAbstractConvexSet_realCoeSet_empty [Nonempty X] (L : Set (X → ℝ)) :
    IsERealAbstractConvexSet (realCoeSet L) ∅ := by
  refine isERealAbstractConvexSet_empty ?_
  rintro ⟨l, _, hbot⟩
  exact EReal.coe_ne_bot _ (congrFun hbot (Classical.arbitrary X))

/-- Extended-real `L`-convex sets are closed under nonempty indexed intersections. -/
theorem isERealAbstractConvexSet_iInter {ι : Sort*} [Nonempty ι] {L : Set (X → EReal)}
    {S : ι → Set (X → EReal)} (hS : ∀ i, IsERealAbstractConvexSet L (S i)) :
    IsERealAbstractConvexSet L (⋂ i, S i) := by
  classical
  choose F hF using hS
  rw [← show ⋂ i, abstractSupp L (F i) = ⋂ i, S i by simp [fun i ↦ (hF i).2], ← abstractSupp_iInf]
  exact isERealAbstractConvexSet_abstractSupp L (⨅ i, F i)

/-- Extended-real `L`-convex sets are closed under nonempty set intersections. -/
theorem isERealAbstractConvexSet_sInter {D : Set (Set (X → EReal))} (hne : D.Nonempty)
    (hD : ∀ S ∈ D, IsERealAbstractConvexSet L S) :
    IsERealAbstractConvexSet L (⋂₀ D) := by
  rw [sInter_eq_iInter]; have : Nonempty D := hne.to_subtype
  exact isERealAbstractConvexSet_iInter fun S ↦ hD S.val S.property

/-- Galois adjunction between `erealEnvelope ∘ realCoeSet` and `erealRealSupp`. -/
theorem subset_erealRealSupp_iff_erealEnvelope_le {L U : Set (X → ℝ)} {f : X → EReal} :
    U ⊆ erealRealSupp L f ↔ U ⊆ L ∧ erealEnvelope (realCoeSet U) ≤ f := by
  rw [erealEnvelope_le_iff]
  refine ⟨fun h ↦ ⟨h.trans (erealRealSupp_subset L f), fun _ ⟨u, hu, hu_eq⟩ x ↦
    hu_eq ▸ (h hu).2 x⟩, fun ⟨hUL, hle⟩ u hu ↦ ⟨hUL hu, fun x ↦ hle _ ⟨u, hu, rfl⟩ x⟩⟩

/-- The envelope of `realCoeSet (erealRealSupp L f)` minorizes `f`. -/
theorem erealEnvelope_realCoeSet_erealRealSupp_le (L : Set (X → ℝ)) (f : X → EReal) :
    erealEnvelope (realCoeSet (erealRealSupp L f)) ≤ f :=
  (subset_erealRealSupp_iff_erealEnvelope_le.mp Subset.rfl).2

/-- Taking `erealRealSupp` of the lower envelope of `erealRealSupp L f` recovers
`erealRealSupp L f`. -/
@[simp] theorem erealRealSupp_erealEnvelope_realCoeSet_erealRealSupp (L : Set (X → ℝ))
    (f : X → EReal) :
    erealRealSupp L (erealEnvelope (realCoeSet (erealRealSupp L f))) = erealRealSupp L f :=
  Subset.antisymm (erealRealSupp_mono_right L (erealEnvelope_realCoeSet_erealRealSupp_le L f))
    (subset_erealRealSupp_iff_erealEnvelope_le.mpr ⟨erealRealSupp_subset L f, le_rfl⟩)

/-- `f : X → EReal` equals `erealEnvelope (realCoeSet (erealRealSupp L f))` if and only if
`f` is extended-real `(realCoeSet L)`-convex. -/
theorem erealEnvelope_realCoeSet_erealRealSupp_eq_iff {L : Set (X → ℝ)} {f : X → EReal} :
    erealEnvelope (realCoeSet (erealRealSupp L f)) = f ↔
      IsERealAbstractConvex (realCoeSet L) f := by
  rw [← erealEnvelope_abstractSupp_eq_iff, realCoeSet_erealRealSupp]

end GaloisCalculus

end SupportSets

/-! ### 5. Supremal Generators and Concrete Real-Line Benchmarks -/

section SupremalGenerator

variable {X : Type*}

/-- A family `L : Set (X → ℝ)` is a supremal generator of `G : Set (X → ℝ)` if `L ⊆ G` and every
`f ∈ G` is abstract convex with respect to `L`. -/
def IsSupremalGenerator {X : Type*} (L G : Set (X → ℝ)) : Prop :=
  L ⊆ G ∧ ∀ ⦃f : X → ℝ⦄, f ∈ G → IsRealAbstractConvex L f

theorem isSupremalGenerator_def (L G : Set (X → ℝ)) :
    IsSupremalGenerator L G ↔ L ⊆ G ∧ ∀ ⦃f : X → ℝ⦄, f ∈ G → IsRealAbstractConvex L f := Iff.rfl

/-- An extended-real family `L : Set (X → EReal)` is a supremal generator of
`G : Set (X → EReal)` if `L ⊆ G` and every `f ∈ G` is extended-real abstract convex with respect
to `L`. -/
def IsERealSupremalGenerator {X : Type*} (L G : Set (X → EReal)) : Prop :=
  L ⊆ G ∧ ∀ ⦃f : X → EReal⦄, f ∈ G → IsERealAbstractConvex L f

theorem isERealSupremalGenerator_def (L G : Set (X → EReal)) :
    IsERealSupremalGenerator L G ↔
      L ⊆ G ∧ ∀ ⦃f : X → EReal⦄, f ∈ G → IsERealAbstractConvex L f := Iff.rfl

/-- Every family of real-valued functions is a supremal generator of itself. -/
theorem isSupremalGenerator_refl (L : Set (X → ℝ)) : IsSupremalGenerator L L :=
  ⟨Subset.rfl, fun _ hf ↦ isRealAbstractConvex_of_mem hf⟩

/-- Every family of extended-real functions is a supremal generator of itself. -/
theorem isERealSupremalGenerator_refl (L : Set (X → EReal)) : IsERealSupremalGenerator L L :=
  ⟨Subset.rfl, fun _ hf ↦ isERealAbstractConvex_of_mem hf⟩

/-- Supremal generation is transitive for real-valued function families. -/
theorem IsSupremalGenerator.trans {L₁ L₂ L₃ : Set (X → ℝ)}
    (h₁₂ : IsSupremalGenerator L₁ L₂) (h₂₃ : IsSupremalGenerator L₂ L₃) :
    IsSupremalGenerator L₁ L₃ := by
  refine ⟨h₁₂.1.trans h₂₃.1, fun f hf ↦ ?_⟩
  rcases h₂₃.2 hf with ⟨U, hU, hlub⟩
  refine IsRealAbstractConvex.of_forall_isLUB (S := U) (fun u hu ↦ ?_) fun x ↦ ?_
  · rcases hU hu with ⟨g, hg, c, rfl⟩; exact (h₁₂.2 hg).add_const c
  · simpa [image_image] using hlub x

/-- Supremal generation is transitive for extended-real function families. -/
theorem IsERealSupremalGenerator.trans {L₁ L₂ L₃ : Set (X → EReal)}
    (h₁₂ : IsERealSupremalGenerator L₁ L₂) (h₂₃ : IsERealSupremalGenerator L₂ L₃) :
    IsERealSupremalGenerator L₁ L₃ := by
  refine ⟨h₁₂.1.trans h₂₃.1, fun f hf ↦ ?_⟩
  rcases h₂₃.2 hf with ⟨U, hU, rfl⟩
  rw [erealEnvelope_def]
  have hsup : (fun x ↦ ⨆ u ∈ U, u x) = ⨆ u : U, u.val := by ext x; simp [iSup_subtype]
  rw [hsup]
  exact IsERealAbstractConvex.iSup fun u ↦ h₁₂.2 (hU u.property)

/-- Enlarging a supremal generator inside `G` preserves supremal generation. -/
theorem IsSupremalGenerator.mono_left {L₁ L₂ G : Set (X → ℝ)} (h₁₂ : L₁ ⊆ L₂) (h₂G : L₂ ⊆ G)
    (h : IsSupremalGenerator L₁ G) : IsSupremalGenerator L₂ G :=
  ⟨h₂G, fun _ hf ↦ (h.2 hf).mono h₁₂⟩

/-- Restricting the target family preserves supremal generation. -/
theorem IsSupremalGenerator.mono_right {L G₁ G₂ : Set (X → ℝ)} (hLG₁ : L ⊆ G₁) (h₁₂ : G₁ ⊆ G₂)
    (h : IsSupremalGenerator L G₂) : IsSupremalGenerator L G₁ :=
  ⟨hLG₁, fun _ hf ↦ h.2 (h₁₂ hf)⟩

/-- Direct `L`-convexity of `f : X → ℝ` is equivalent to `f` being the pointwise least upper
bound of its `L`-support set `abstractSupp L f`. -/
theorem isDirectAbstractConvex_iff_forall_isLUB_abstractSupp {L : Set (X → ℝ)} {f : X → ℝ} :
    IsDirectAbstractConvex L f ↔
      ∀ x : X, IsLUB ((fun u : X → ℝ ↦ u x) '' abstractSupp L f) (f x) := by
  constructor
  · rintro ⟨U, hU, hlub⟩ x
    have hUsub : U ⊆ abstractSupp L f := fun u hu ↦ ⟨hU hu, fun y ↦ (hlub y).1 ⟨u, hu, rfl⟩⟩
    exact ⟨fun _ ⟨_, hu, h⟩ ↦ h ▸ hu.2 x,
      fun b hb ↦ (hlub x).2 fun _ ⟨u, hu, h⟩ ↦ h ▸ hb ⟨u, hUsub hu, rfl⟩⟩
  · intro h; exact ⟨abstractSupp L f, abstractSupp_subset L f, h⟩

/-- `L`-convexity of `f : X → ℝ` is equivalent to `f` being the pointwise least upper bound of
its vertically closed support set `abstractSupp (verticalClosure L) f`. -/
theorem isRealAbstractConvex_iff_forall_isLUB_abstractSupp {L : Set (X → ℝ)} {f : X → ℝ} :
    IsRealAbstractConvex L f ↔
      ∀ x : X, IsLUB ((fun u : X → ℝ ↦ u x) '' abstractSupp (verticalClosure L) f) (f x) :=
  isDirectAbstractConvex_iff_forall_isLUB_abstractSupp

/-- A family `L : Set (X → ℝ)` is a supremal generator of `G` if and only if `L ⊆ G` and every
`f ∈ G` is the pointwise least upper bound of `abstractSupp (verticalClosure L) f`. -/
theorem isSupremalGenerator_iff_forall_isLUB_abstractSupp {L G : Set (X → ℝ)} :
    IsSupremalGenerator L G ↔
      L ⊆ G ∧ ∀ f ∈ G,
        ∀ x : X, IsLUB ((fun u : X → ℝ ↦ u x) '' abstractSupp (verticalClosure L) f) (f x) := by
  simp only [isSupremalGenerator_def, isRealAbstractConvex_iff_forall_isLUB_abstractSupp]

/-- Characterization of real-valued supremal generators via `EReal` envelopes of support sets. -/
theorem isSupremalGenerator_iff_forall_erealEnvelope_abstractSupp {L G : Set (X → ℝ)} :
    IsSupremalGenerator L G ↔
      L ⊆ G ∧ ∀ f ∈ G,
        (fun x ↦ (f x : EReal)) =
          erealEnvelope (realCoeSet (abstractSupp (verticalClosure L) f)) := by
  rw [isSupremalGenerator_iff_forall_isLUB_abstractSupp]
  refine and_congr_right fun _ ↦ forall₂_congr fun f _ ↦ ?_
  constructor
  · intro h; ext x; rw [erealEnvelope_realCoeSet_apply]
    exact ((isLUB_image_iff_iSup_coe (abstractSupp (verticalClosure L) f)
      (fun u ↦ u x) (f x)).mp (h x)).symm
  · intro h x; rw [isLUB_image_iff_iSup_coe, ← erealEnvelope_realCoeSet_apply]
    exact (congrFun h x).symm

/-- An extended-real family `L` is a supremal generator of `G` if and only if `L ⊆ G` and every
`f ∈ G` equals the envelope of its `L`-support set. -/
theorem isERealSupremalGenerator_iff_forall_erealEnvelope_abstractSupp {L G : Set (X → EReal)} :
    IsERealSupremalGenerator L G ↔
      L ⊆ G ∧ ∀ f ∈ G, erealEnvelope (abstractSupp L f) = f := by
  simp only [isERealSupremalGenerator_def, erealEnvelope_abstractSupp_eq_iff]

/-! #### Concrete real-line positive and negative benchmark witnesses -/

/-- The family of linear functions `{x ↦ a * x | a : ℝ}` is not vertically closed. -/
theorem not_isVerticallyClosed_classicalLinear :
    ¬ IsVerticallyClosed {u : ℝ → ℝ | ∃ a : ℝ, u = fun x ↦ a * x} := by
  rw [isVerticallyClosed_iff]; push Not
  refine ⟨fun _ ↦ 0, ⟨0, by ext; simp⟩, 1, ?_⟩
  rintro ⟨a, ha⟩; have h0 := congrFun ha 0; simp at h0

/-- The family of affine functions `{x ↦ a * x + b | a, b : ℝ}` is vertically closed. -/
theorem isVerticallyClosed_classicalAffine :
    IsVerticallyClosed {u : ℝ → ℝ | ∃ a b : ℝ, u = fun x ↦ a * x + b} := by
  rw [isVerticallyClosed_iff]; rintro _ ⟨a, b, rfl⟩ c; exact ⟨a, b + c, by ext x; ring⟩

/-- The vertical closure of the linear functions on `ℝ` is the family of affine functions on
`ℝ`. -/
theorem verticalClosure_classicalLinear :
    verticalClosure {u : ℝ → ℝ | ∃ a : ℝ, u = fun x ↦ a * x} =
      {u : ℝ → ℝ | ∃ a b : ℝ, u = fun x ↦ a * x + b} := by
  ext u; simp only [mem_verticalClosure_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, c, rfl⟩; exact ⟨a, c, rfl⟩
  · rintro ⟨a, b, rfl⟩; exact ⟨fun x ↦ a * x, ⟨a, rfl⟩, b, rfl⟩

/-- The absolute value function `x ↦ |x|` is abstract convex with respect to classical affine
functions on `ℝ`. -/
theorem isRealAbstractConvex_classicalAffine_abs :
    IsRealAbstractConvex {u : ℝ → ℝ | ∃ a b : ℝ, u = fun x ↦ a * x + b} (fun x ↦ |x|) := by
  refine IsDirectAbstractConvex.isRealAbstractConvex ⟨{fun x ↦ x, fun x ↦ -x}, ?_, fun x ↦ ?_⟩
  · rintro u (rfl | rfl)
    · exact ⟨1, 0, by ext y; simp⟩
    · exact ⟨-1, 0, by ext y; simp⟩
  · have himg : (fun u : ℝ → ℝ ↦ u x) '' {fun y ↦ y, fun y ↦ -y} = {x, -x} := by ext r; simp
    rw [himg]; change IsLUB {x, -x} |x|; rw [abs_eq_max_neg]; exact isLUB_pair

/-- The quadratic function `x ↦ x ^ 2` is abstract convex with respect to classical affine
functions on `ℝ`. -/
theorem isRealAbstractConvex_classicalAffine_sq :
    IsRealAbstractConvex {u : ℝ → ℝ | ∃ a b : ℝ, u = fun x ↦ a * x + b} (fun x ↦ x ^ 2) := by
  refine IsDirectAbstractConvex.isRealAbstractConvex
    ⟨{u | ∃ t : ℝ, u = fun x ↦ (2 * t) * x - t ^ 2}, ?_, fun x ↦ ?_⟩
  · rintro u ⟨t, rfl⟩; exact ⟨2 * t, -(t ^ 2), by ext y; ring⟩
  · refine ⟨?_, fun b hb ↦ hb ⟨fun y ↦ (2 * x) * y - x ^ 2, ⟨x, rfl⟩, by ring⟩⟩
    rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩; have hsq : 0 ≤ (x - t) ^ 2 := sq_nonneg (x - t); linarith

/-- Classical affine functions form a supremal generator of `{x ↦ |x|, x ↦ x ^ 2}` together with
themselves. -/
theorem isSupremalGenerator_classicalAffine_abs_sq :
    IsSupremalGenerator {u : ℝ → ℝ | ∃ a b : ℝ, u = fun x ↦ a * x + b}
      ({u : ℝ → ℝ | ∃ a b : ℝ, u = fun x ↦ a * x + b} ∪ {fun x ↦ |x|, fun x ↦ x ^ 2}) := by
  refine ⟨subset_union_left, fun f hf ↦ ?_⟩
  rcases hf with hf | (rfl | rfl)
  · exact isRealAbstractConvex_of_mem hf
  · exact isRealAbstractConvex_classicalAffine_abs
  · exact isRealAbstractConvex_classicalAffine_sq

/-- Constant functions on `ℝ` do not generate `x ↦ x`. -/
theorem not_isRealAbstractConvex_const_id :
    ¬ IsRealAbstractConvex {u : ℝ → ℝ | ∃ c : ℝ, u = fun _ : ℝ ↦ c} (fun x : ℝ ↦ x) := by
  have hvc : IsVerticallyClosed {u : ℝ → ℝ | ∃ c : ℝ, u = fun _ : ℝ ↦ c} := by
    rw [isVerticallyClosed_iff]; rintro _ ⟨c, rfl⟩ d; exact ⟨c + d, rfl⟩
  rw [hvc.isRealAbstractConvex_iff]
  rintro ⟨U, hU, hlub⟩
  have hnot : ¬ (0 : ℝ) ∈ upperBounds ((fun u : ℝ → ℝ ↦ u 1) '' U) := by
    intro hmem; have hle : (1 : ℝ) ≤ 0 := (hlub 1).2 hmem; linarith
  rw [mem_upperBounds] at hnot; push Not at hnot
  rcases hnot with ⟨y, ⟨u, hu, rfl⟩, hy⟩; rcases hU hu with ⟨c, rfl⟩
  have hle0 : c ≤ 0 := (hlub 0).1 ⟨fun _ ↦ c, hu, rfl⟩; linarith

/-- Constant functions on `ℝ` are not a supremal generator of constants together with `x ↦ x`. -/
theorem not_isSupremalGenerator_const_id :
    ¬ IsSupremalGenerator {u : ℝ → ℝ | ∃ c : ℝ, u = fun _ : ℝ ↦ c}
      ({u : ℝ → ℝ | ∃ c : ℝ, u = fun _ : ℝ ↦ c} ∪ {fun x : ℝ ↦ x}) :=
  fun hgen ↦ not_isRealAbstractConvex_const_id (hgen.2 (subset_union_right rfl))

end SupremalGenerator

end Convex
