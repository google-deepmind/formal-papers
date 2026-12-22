/-
Copyright (c) 2026 Farzan Ahmed Hossain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Farzan Ahmed Hossain
-/
module

public import PaperLib.Order.LinearOrder.Laver.Condense
public import PaperLib.Order.LinearOrder.Laver.Scattered
public import Mathlib.Order.Category.LinOrd
public import PaperLib.Order.LinearOrder.HausdorffScatteredHierarchy
import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Data.Rat.Encodable

/-!
# Hausdorff's theorem on scattered linear orders

`HS` is the class of linear orders generated from orders with at most one point by
isomorphism, well-ordered sums and reverse well-ordered sums (Hausdorff's hierarchy of
scattered order types). Hausdorff's theorem: every scattered linear order lies in `HS`.

PaperLib already contains Hausdorff's theorem for the ordinal-indexed hierarchy
`PaperLib.Order.LinearOrder.HausdorffScatteredHierarchy.IsHausdorffVD`
(`hausdorffTheorem_scatteredEq_vdHierarchy`). The unranked inductive class `HS` is the form
used by the induction in Laver's proof (`PaperLib.Order.LinearOrder.Laver.Galvin`); the bridge
`PaperLib.Order.Laver.hs_iff_isHausdorffVD` identifies the two. The proof below is
independent of that module.

The proof applies the generic condensation of `PaperLib.Order.Laver.Condense` with
`Good K := HS K`: if there are at least two condensation classes, the class order is dense and
nontrivial, so `ℚ` embeds into it and hence into `L`; otherwise the whole order is good.

## Main declarations

- `PaperLib.Order.Laver.HS`: Hausdorff's hierarchy.
- `PaperLib.Order.Laver.hausdorff`: every scattered linear order lies in `HS`.
- `PaperLib.Order.Laver.hs_iff_isScattered`, `PaperLib.Order.Laver.hs_iff_isHausdorffVD`:
  `HS` is exactly the class of scattered orders, and agrees with the library hierarchy.

## References

- F. Hausdorff, *Grundzüge einer Theorie der geordneten Mengen*, Math. Ann. 65 (1908),
  435–505, DOI: 10.1007/BF01451165.
- R. Laver, *On Fraïssé's order type conjecture*, Ann. of Math. (2) 93 (1971), 89–111,
  DOI: 10.2307/1970754.
- J. G. Rosenstein, *Linear Orderings*, Pure and Applied Mathematics 98, Academic Press,
  New York, 1982.
-/

public section

universe u v w

namespace PaperLib.Order.Laver



/-- Hausdorff's hierarchy of scattered orders (Laver 3.1). -/
inductive HS : LinOrd.{u} → Prop
  /-- Orders with at most one point. -/
  | sub (S : LinOrd.{u}) : Subsingleton S → HS S
  /-- Closure under order isomorphism. -/
  | iso {S S' : LinOrd.{u}} : (S ≃o S') → HS S → HS S'
  /-- Closure under well-ordered sums. -/
  | wsum (W : Type u) [LinearOrder W] [WellFoundedLT W] (A : W → LinOrd.{u}) :
      (∀ w, HS (A w)) → HS (LinOrd.of (Σₗ w, A w))
  /-- Closure under reverse well-ordered sums. -/
  | rsum (W : Type u) [LinearOrder W] [WellFoundedGT W] (A : W → LinOrd.{u}) :
      (∀ w, HS (A w)) → HS (LinOrd.of (Σₗ w, A w))

/-- A union of blocks ordered along `W` is isomorphic to the lexicographic sum of the blocks. -/
private noncomputable def sigmaIsoUnion {L : Type u} [LinearOrder L] (W : Type u) [LinearOrder W]
    (P : W → Set L) (hlt : ∀ w w', w < w' → ∀ x ∈ P w, ∀ y ∈ P w', x < y) :
    (Σₗ w, P w) ≃o (⋃ w, P w : Set L) :=
  StrictMono.orderIsoOfSurjective
    (fun a : Σₗ w, P w ↦ (⟨(ofLex a).2.val, Set.mem_iUnion_of_mem (ofLex a).1
        (ofLex a).2.property⟩ :
      (⋃ w, P w : Set L)))
    (by
      intro a b hab
      rcases a with ⟨i, x⟩
      rcases b with ⟨j, y⟩
      rcases (Sigma.Lex.lt_def).1 hab with h | ⟨h, h'⟩
      · exact hlt i j h x.val x.property y.val y.property
      · dsimp only at h
        subst h
        exact h')
    (by
      rintro ⟨x, hx⟩
      obtain ⟨w, hw⟩ := Set.mem_iUnion.1 hx
      exact ⟨toLex ⟨w, ⟨x, hw⟩⟩, rfl⟩)

private theorem hs_iUnion_w {L : Type u} [LinearOrder L] (W : Type u) [LinearOrder W]
    [WellFoundedLT W] (P : W → Set L) (hg : ∀ w, HS (LinOrd.of (P w)))
    (hlt : ∀ w w', w < w' → ∀ x ∈ P w, ∀ y ∈ P w', x < y) :
    HS (LinOrd.of (⋃ w, P w : Set L)) :=
  HS.iso (S := LinOrd.of (Σₗ w, LinOrd.of (P w))) (sigmaIsoUnion W P hlt)
    (HS.wsum W (fun w ↦ LinOrd.of (P w)) hg)

private theorem hs_iUnion_r {L : Type u} [LinearOrder L] (W : Type u) [LinearOrder W]
    [WellFoundedGT W] (P : W → Set L) (hg : ∀ w, HS (LinOrd.of (P w)))
    (hlt : ∀ w w', w < w' → ∀ x ∈ P w, ∀ y ∈ P w', x < y) :
    HS (LinOrd.of (⋃ w, P w : Set L)) :=
  HS.iso (S := LinOrd.of (Σₗ w, LinOrd.of (P w))) (sigmaIsoUnion W P hlt)
    (HS.rsum W (fun w ↦ LinOrd.of (P w)) hg)

private theorem hs_goodSys (L : Type u) [LinearOrder L] :
    GoodSys (fun K : Set L ↦ HS (LinOrd.of K)) where
  empty := HS.sub _ (by
    change Subsingleton (∅ : Set L)
    infer_instance)
  single x := HS.sub _ (by
    change Subsingleton ({x} : Set L)
    infer_instance)
  union K₁ K₂ h₁ h₂ hlt := by
    let P : ULift.{u} Bool → Set L := fun b ↦ if b.down then K₂ else K₁
    have hU : K₁ ∪ K₂ = ⋃ b, P b := by
      ext z
      simp only [Set.mem_union, Set.mem_iUnion, P]
      constructor
      · rintro (hz | hz)
        · exact ⟨⟨false⟩, by simpa using hz⟩
        · exact ⟨⟨true⟩, by simpa using hz⟩
      · rintro ⟨⟨b⟩, hb⟩
        cases b
        · exact Or.inl (by simpa using hb)
        · exact Or.inr (by simpa using hb)
    rw [hU]
    have : WellFoundedLT (ULift.{u} Bool) := Finite.to_wellFoundedLT
    refine hs_iUnion_w _ P (fun ⟨b⟩ ↦ ?_) ?_
    · cases b
      · simpa [P] using h₁
      · simpa [P] using h₂
    · rintro ⟨b⟩ ⟨b'⟩ hbb' x hx y hy
      have hb : b < b' := hbb'
      cases b <;> cases b'
      · exact absurd hb (lt_irrefl _)
      · simp only [P] at hx hy
        exact hlt x (by simpa using hx) y (by simpa using hy)
      · exact absurd hb (by decide)
      · exact absurd hb (lt_irrefl _)
  wsum W _ _ P _ hg hlt := hs_iUnion_w W P hg hlt
  rsum W _ _ P _ hg hlt := hs_iUnion_r W P hg hlt

/-- Hausdorff's theorem (Laver 3.1): every scattered linear order is in `HS`. -/
theorem hausdorff (L : Type u) [LinearOrder L] (h : IsScattered L) : HS (LinOrd.of L) := by
  have hG := hs_goodSys L
  rcases subsingleton_or_nontrivial (Classes _ hG) with hs | hn
  · have := good_univ_of_subsingleton _ hG hs
    exact HS.iso (S := LinOrd.of (Set.univ : Set L)) (OrderIso.Set.univ (α := L)) this
  · exfalso
    obtain ⟨f⟩ := emb_classes _ hG
    exact (isScattered_iff.1 h).false
      ((Order.embedding_from_countable_to_dense ℚ (Classes _ hG)).some.trans f)

/-- Every order in Hausdorff's hierarchy `HS` is scattered. -/
theorem HS.isScattered {S : LinOrd.{u}} (h : HS S) : IsScattered S := by
  induction h with
  | sub S hS =>
    have : Finite S := Finite.of_subsingleton
    infer_instance
  | iso e _ ih => exact (OrderIso.isScattered_iff e).1 ih
  | wsum W A _ ih => exact instIsScatteredSigmaLex (hα := ih)
  | rsum W A _ ih => exact instIsScatteredSigmaLex (hα := ih)

/-- Hausdorff's theorem as a characterization: a linear order lies in `HS` iff it is
scattered. -/
theorem hs_iff_isScattered (L : Type u) [LinearOrder L] : HS (LinOrd.of L) ↔ IsScattered L :=
  ⟨HS.isScattered, hausdorff L⟩

/-- `HS` agrees with the library's ordinal-indexed Hausdorff hierarchy
`PaperLib.Order.LinearOrder.HausdorffScatteredHierarchy.IsHausdorffVD`. -/
theorem hs_iff_isHausdorffVD (L : Type u) [LinearOrder L] :
    HS (LinOrd.of L) ↔ LinearOrder.HausdorffScatteredHierarchy.IsHausdorffVD L :=
  (hs_iff_isScattered L).trans
    (LinearOrder.HausdorffScatteredHierarchy.hausdorffTheorem_scatteredEq_vdHierarchy L)

end PaperLib.Order.Laver
