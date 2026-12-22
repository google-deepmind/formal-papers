module

public import Mathlib.AlgebraicTopology.SimplicialSet.Subdivision
public import Mathlib.Order.Interval.Finset.Fin
public import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence

/-!
# Barycentric Subdivision and Barratt's Last-Vertex Transformation

This module develops the order-theoretic combinatorics and homotopical properties of barycentric
subdivision `SSet.sd : SSet.{u} ⥤ SSet.{u}` and Barratt's natural last-vertex transformation
`SSet.lastVertex : SSet.sd ⟶ 𝟭 SSet`:

1. **Chain maxima and initial-segment Galois insertions** (`PartialOrder.NonemptyFiniteChains`):
   every element `p : P` determines a singleton chain `singleton p`, making `NonemptyFiniteChains P`
   nontrivial whenever `P` is nontrivial. On a linearly ordered set `L`,
   `maxOrderHom : NonemptyFiniteChains L →o L` sends each nonempty finite chain to its greatest
   element naturally in `L`; when `L` has a least element and finite principal initial segments,
   `initialSegmentOrderEmbedding` (`x ↦ Finset.Iic x`) forms a `GaloisInsertion`
   (`galoisInsertionMaxInitialSegment`).
2. **Simplicial homotopies on poset nerves** (`CategoryTheory.nerve.homotopyOfLE`):
   pointwise inequality `∀ p, f p ≤ g p` between order-preserving maps `f g : P →o Q` induces an
   explicit `SSet.Homotopy` between `nerveMap f.monotone.functor` and `nerveMap g.monotone.functor`,
   yielding a simplicial deformation retraction of `nerve (NonemptyFiniteChains L)` onto `nerve L`
   (`homotopyIdMaxInitialSegment`).
3. **Barratt's last-vertex transformation and `π₀` invariance**:
   `SimplexCategory.sdLastVertex` admits section `SimplexCategory.sdInitialSection n` (an
   isomorphism at `n = 0`, `SimplexCategory.sdZeroIso`) and is a weak homotopy equivalence, making
   `SimplexCategory.sd.obj ⦋n⦌` and `SSet.sd.obj Δ[n]` weakly contractible and connected; left Kan
   extension yields `SSet.lastVertex : SSet.sd ⟶ 𝟭 SSet`, nonemptiness preservation
   `SSet.nonempty_sd_obj_iff`, and the connected-component equivalence
   `SSet.π₀SdEquiv : π₀ (SSet.sd.obj X) ≃ π₀ X` (`SSet.bijective_mapπ₀_lastVertex`).

## Main declarations

- `PartialOrder.NonemptyFiniteChains.singleton`,
  `PartialOrder.NonemptyFiniteChains.maxOrderHom`,
  `PartialOrder.NonemptyFiniteChains.initialSegmentOrderEmbedding`,
  `PartialOrder.NonemptyFiniteChains.galoisInsertionMaxInitialSegment`.
- `CategoryTheory.nerve.homotopyOfLE`,
  `CategoryTheory.nerve.nerveMap_initialSegment_comp_maxOrderHom`,
  `CategoryTheory.nerve.homotopyIdMaxInitialSegment`.
- `SimplexCategory.sdLastVertex`, `SimplexCategory.sdInitialSection`, `SimplexCategory.sdZeroIso`,
  `SimplexCategory.sdHomotopyIdLastVertexInitialSection`,
  `SimplexCategory.isWeaklyContractible_sd_obj`, `SimplexCategory.isConnected_sd_obj`.
- `SSet.isWeaklyContractible_sd_stdSimplex`, `SSet.isConnected_sd_stdSimplex`,
  `SSet.lastVertex`, `SSet.sdVertexLift`, `SSet.nonempty_sd_obj_iff`,
  `SSet.π₀SdEquiv`, `SSet.bijective_mapπ₀_lastVertex`.
-/

@[expose] public section

universe v u

open CategoryTheory Opposite Limits MonoidalCategory CartesianMonoidalCategory Simplicial

namespace ULift

/-- Lifting a preordered type with finite principal initial segments to a higher universe preserves
`LocallyFiniteOrderBot`. -/
instance instLocallyFiniteOrderBot {α : Type*} [Preorder α] [LocallyFiniteOrderBot α] :
    LocallyFiniteOrderBot (ULift.{v} α) :=
  ULift.orderIso.locallyFiniteOrderBot

end ULift

namespace PartialOrder.NonemptyFiniteChains

section Basic

variable {P : Type*} [PartialOrder P]

/-- Every element of a partially ordered set determines a singleton nonempty finite chain. -/
def singleton (p : P) : NonemptyFiniteChains P where
  finset := {p}
  nonempty := Finset.singleton_nonempty p
  comparable a b := Or.inl (Subtype.ext
    ((Finset.mem_singleton.1 a.property).trans (Finset.mem_singleton.1 b.property).symm)).le

/-- Unfolding formula for the singleton chain `singleton p`. -/
lemma singleton_def (p : P) :
    singleton p = ⟨{p}, Finset.singleton_nonempty p, fun a b ↦ Or.inl (Subtype.ext
      ((Finset.mem_singleton.1 a.property).trans (Finset.mem_singleton.1 b.property).symm)).le⟩ :=
        rfl

/-- The underlying `Finset` of `singleton p` is `{p}`. -/
@[simp, grind =]
lemma finset_singleton (p : P) : (singleton p).finset = {p} := rfl

/-- The singleton chain constructor `singleton` is injective. -/
lemma singleton_injective : Function.Injective (singleton (P := P)) :=
  fun _ _ h ↦ Finset.singleton_injective (congrArg finset h)

/-- Two singleton chains `singleton p` and `singleton q` coincide if and only if `p = q`. -/
@[simp, grind =]
lemma singleton_inj {p q : P} : singleton p = singleton q ↔ p = q :=
  singleton_injective.eq_iff

/-- When `P` is inhabited, `NonemptyFiniteChains P` is inhabited by the singleton chain. -/
instance instInhabited [Inhabited P] : Inhabited (NonemptyFiniteChains P) :=
  ⟨singleton default⟩

/-- When `P` is a subsingleton, `NonemptyFiniteChains P` has at most one element. -/
instance instSubsingleton [Subsingleton P] : Subsingleton (NonemptyFiniteChains P) where
  allEq A B := by
    ext x
    obtain ⟨a, ha⟩ := A.nonempty
    obtain ⟨b, hb⟩ := B.nonempty
    exact ⟨fun _ ↦ Subsingleton.elim x b ▸ hb, fun _ ↦ Subsingleton.elim x a ▸ ha⟩

/-- Whenever `P` has at least two distinct elements, `NonemptyFiniteChains P` is nontrivial. -/
instance instNontrivial [Nontrivial P] : Nontrivial (NonemptyFiniteChains P) :=
  singleton_injective.nontrivial

end Basic

section LinearOrder

variable {L L' : Type*} [LinearOrder L] [LinearOrder L']

/-- On a linearly ordered set `L`, the chain maximum map `NonemptyFiniteChains L →o L` sends each
nonempty finite chain `A` to its greatest element `A.finset.max' A.nonempty`. -/
def maxOrderHom : NonemptyFiniteChains L →o L where
  toFun A := A.finset.max' A.nonempty
  monotone' _ _ h := Finset.max'_subset _ h

/-- Unfolding formula for `maxOrderHom A` as `A.finset.max' A.nonempty`. -/
lemma maxOrderHom_def (A : NonemptyFiniteChains L) :
    maxOrderHom A = A.finset.max' A.nonempty := rfl

/-- Evaluation of `maxOrderHom` on a chain constructed from a nonempty `Finset`. -/
@[simp, grind =]
lemma maxOrderHom_apply (s : Finset L) (hs : s.Nonempty) (hc : ∀ a b : s, a ≤ b ∨ b ≤ a) :
    maxOrderHom ⟨s, hs, hc⟩ = s.max' hs := rfl

/-- The chain maximum of a singleton chain `singleton x` is `x`. -/
@[simp, grind =]
lemma maxOrderHom_singleton (x : L) : maxOrderHom (singleton x) = x :=
  Finset.max'_singleton x

/-- The maximum of a nonempty finite chain belongs to the chain. -/
lemma maxOrderHom_mem (A : NonemptyFiniteChains L) : maxOrderHom A ∈ A.finset :=
  Finset.max'_mem A.finset A.nonempty

/-- Every member of a nonempty finite chain is bounded above by `maxOrderHom A`. -/
lemma le_maxOrderHom {A : NonemptyFiniteChains L} {a : L} (ha : a ∈ A.finset) :
    a ≤ maxOrderHom A :=
  Finset.le_max' A.finset a ha

/-- The chain maximum `maxOrderHom A` is bounded above by `x` if and only if every element of `A`
is bounded above by `x`. -/
lemma maxOrderHom_le_iff {A : NonemptyFiniteChains L} {x : L} :
    maxOrderHom A ≤ x ↔ ∀ a ∈ A.finset, a ≤ x :=
  Finset.max'_le_iff A.finset A.nonempty

/-- Naturality of chain maxima: pushing a nonempty finite chain forward along an order-preserving
map `f : L →o L'` commutes with taking chain maxima. -/
@[simp, grind =]
lemma maxOrderHom_map (A : NonemptyFiniteChains L) (f : L →o L') :
    maxOrderHom (A.map f) = f (maxOrderHom A) := by
  apply le_antisymm
  · rw [maxOrderHom_le_iff]
    intro y hy
    obtain ⟨a, ha, rfl⟩ := (mem_map_iff A f y).1 hy
    exact f.monotone (le_maxOrderHom ha)
  · exact le_maxOrderHom ((mem_map_iff A f _).2 ⟨maxOrderHom A, maxOrderHom_mem A, rfl⟩)

/-- Bundled naturality of `maxOrderHom` with respect to `orderHomMap`. -/
@[simp]
lemma maxOrderHom_comp_orderHomMap (f : L →o L') :
    maxOrderHom.comp (orderHomMap f) = f.comp maxOrderHom := by
  ext A
  exact maxOrderHom_map A f

end LinearOrder

section InitialSegment

variable {L : Type*} [LinearOrder L] [OrderBot L] [LocallyFiniteOrderBot L]

/-- On a linearly ordered set `L` with a least element and finite principal initial segments,
`initialSegmentOrderEmbedding` embeds `L` into `NonemptyFiniteChains L` via `x ↦ Finset.Iic x`. -/
def initialSegmentOrderEmbedding : L ↪o NonemptyFiniteChains L where
  toFun x := ⟨Finset.Iic x, ⟨⊥, Finset.mem_Iic.2 bot_le⟩, fun a b ↦ le_total a.val b.val⟩
  inj' x y h := by
    have hfs : Finset.Iic x = Finset.Iic y := congrArg finset h
    exact le_antisymm
      (Finset.mem_Iic.1 (hfs ▸ Finset.mem_Iic.2 le_rfl))
      (Finset.mem_Iic.1 (hfs.symm ▸ Finset.mem_Iic.2 le_rfl))
  map_rel_iff' :=
    ⟨fun h ↦ Finset.mem_Iic.1 (h (Finset.mem_Iic.2 le_rfl)),
      fun h _ hz ↦ Finset.mem_Iic.2 ((Finset.mem_Iic.1 hz).trans h)⟩

/-- Unfolding formula for `initialSegmentOrderEmbedding x`. -/
lemma initialSegmentOrderEmbedding_def (x : L) :
    initialSegmentOrderEmbedding x =
      ⟨Finset.Iic x, ⟨⊥, Finset.mem_Iic.2 bot_le⟩, fun a b ↦ le_total a.val b.val⟩ := rfl

/-- The underlying `Finset` of `initialSegmentOrderEmbedding x` is `Finset.Iic x`. -/
@[simp, grind =]
lemma finset_initialSegmentOrderEmbedding (x : L) :
    (initialSegmentOrderEmbedding x).finset = Finset.Iic x := rfl

/-- An element `y` belongs to `initialSegmentOrderEmbedding x` if and only if `y ≤ x`. -/
@[grind =]
lemma mem_initialSegmentOrderEmbedding_iff {x y : L} :
    y ∈ (initialSegmentOrderEmbedding x).finset ↔ y ≤ x :=
  Finset.mem_Iic

/-- At the bottom element `⊥ : L`, `initialSegmentOrderEmbedding ⊥` is `singleton ⊥`. -/
@[simp]
lemma initialSegmentOrderEmbedding_bot :
    initialSegmentOrderEmbedding (⊥ : L) = singleton ⊥ := by
  ext x
  simp

/-- Taking the maximum of the principal initial-segment chain `Finset.Iic x` recovers `x`. -/
@[simp, grind =]
lemma maxOrderHom_initialSegmentOrderEmbedding (x : L) :
    maxOrderHom (initialSegmentOrderEmbedding x) = x :=
  le_antisymm (maxOrderHom_le_iff.2 fun _ hy ↦ Finset.mem_Iic.1 hy)
    (le_maxOrderHom (Finset.mem_Iic.2 le_rfl))

/-- Every nonempty finite chain is contained in the principal initial segment of its maximum. -/
lemma le_initialSegmentOrderEmbedding_maxOrderHom (A : NonemptyFiniteChains L) :
    A ≤ initialSegmentOrderEmbedding (maxOrderHom A) :=
  fun _ ha ↦ Finset.mem_Iic.2 (le_maxOrderHom ha)

/-- Galois adjunction equivalence between `maxOrderHom` and `initialSegmentOrderEmbedding`. -/
lemma maxOrderHom_le_iff_le_initialSegment {A : NonemptyFiniteChains L} {x : L} :
    maxOrderHom A ≤ x ↔ A ≤ initialSegmentOrderEmbedding x := by
  rw [maxOrderHom_le_iff, le_iff]
  exact ⟨fun h a ha ↦ Finset.mem_Iic.2 (h a ha),
    fun h a ha ↦ Finset.mem_Iic.1 (h ha)⟩

/-- Bundled `GaloisInsertion` between the chain maximum `maxOrderHom` and the principal
initial-segment embedding `initialSegmentOrderEmbedding`. -/
def galoisInsertionMaxInitialSegment :
    GaloisInsertion (maxOrderHom (L := L)) initialSegmentOrderEmbedding :=
  GaloisInsertion.monotoneIntro initialSegmentOrderEmbedding.monotone maxOrderHom.monotone
    le_initialSegmentOrderEmbedding_maxOrderHom maxOrderHom_initialSegmentOrderEmbedding

end InitialSegment

end PartialOrder.NonemptyFiniteChains

namespace CategoryTheory.nerve

section OrderHomotopy

variable {P Q : Type u} [Preorder P] [Preorder Q]

/-- Given preordered sets `P` and `Q` and order-preserving maps `f g : P →o Q` satisfying
`∀ p, f p ≤ g p`, `homotopyOfLE` constructs the explicit simplicial homotopy
`nerve P ⊗ Δ[1] ⟶ nerve Q` from `nerveMap f.monotone.functor` to `nerveMap g.monotone.functor`
sending `(σ, τ)` at vertex `k` to `f (σ k)` if `τ k = 0` and `g (σ k)` otherwise. -/
def homotopyOfLE {f g : P →o Q} (hfg : ∀ p, f p ≤ g p) :
    SSet.Homotopy (nerveMap f.monotone.functor) (nerveMap g.monotone.functor) :=
  SSet.Homotopy.mk'
    { app m := ↾fun p ↦
        (show Monotone fun k : Fin (m.unop.len + 1) ↦
            if SSet.stdSimplex.asOrderHom p.2 k = 0 then f (p.1.obj k) else g (p.1.obj k) from
          fun k l hkl ↦ by
            dsimp only
            split_ifs with hk hl hl
            · exact f.monotone (p.1.monotone hkl)
            · exact (f.monotone (p.1.monotone hkl)).trans (hfg (p.1.obj l))
            · exact absurd
                (Fin.le_zero_iff.1 (hl ▸ (SSet.stdSimplex.asOrderHom p.2).monotone hkl)) hk
            · exact g.monotone (p.1.monotone hkl)).functor
      naturality _ _ _ := by
        ext p : 3
        exact ext_of_isThin (C := Q) rfl }
    (by
      ext ⟨⟨m⟩⟩ σ : 4
      exact ext_of_isThin (C := Q) rfl)
    (by
      ext ⟨⟨m⟩⟩ σ : 4
      exact ext_of_isThin (C := Q) (funext fun k ↦ by
        change (if (1 : Fin 2) = 0 then f (σ.obj k) else g (σ.obj k)) = g (σ.obj k)
        simp))

/-- Pointwise vertex formula for the cylinder morphism underlying `homotopyOfLE`: at vertex `k` of
an `m`-simplex `(p.1, p.2)` of `nerve P ⊗ Δ[1]`, `homotopyOfLE hfg` evaluates to `f (p.1.obj k)`
when `p.2` takes value `0` at `k` and `g (p.1.obj k)` otherwise. -/
@[simp, grind =]
lemma homotopyOfLE_h_app_obj {f g : P →o Q} (hfg : ∀ p, f p ≤ g p) {m : ℕ}
    (p : (nerve P ⊗ (Δ[1] : SSet.{u})) _⦋m⦌) (k : Fin (m + 1)) :
    dsimp% (((homotopyOfLE hfg).h.app (op ⦋m⦌) p).obj k) =
      if SSet.stdSimplex.asOrderHom p.2 k = 0 then f (p.1.obj k) else g (p.1.obj k) := rfl

end OrderHomotopy

section ChainsDeformationRetract

open PartialOrder

variable {L : Type u} [LinearOrder L] [OrderBot L] [LocallyFiniteOrderBot L]

/-- On a linearly ordered set `L` with least element and finite principal initial segments,
`nerveMap` of `initialSegmentOrderEmbedding` is a section of `nerveMap` of `maxOrderHom`. -/
@[reassoc (attr := simp)]
lemma nerveMap_initialSegment_comp_maxOrderHom :
    nerveMap
        (NonemptyFiniteChains.initialSegmentOrderEmbedding (L := L)).toOrderHom.monotone.functor ≫
      nerveMap (NonemptyFiniteChains.maxOrderHom (L := L)).monotone.functor = 𝟙 (nerve L) := by
  refine (nerveFunctor.map_comp (X := Cat.of L) (Y := Cat.of (NonemptyFiniteChains L))
    (Z := Cat.of L)
    (Cat.Hom.ofFunctor (NonemptyFiniteChains.initialSegmentOrderEmbedding
      (L := L)).toOrderHom.monotone.functor)
    (Cat.Hom.ofFunctor (NonemptyFiniteChains.maxOrderHom (L := L)).monotone.functor)).symm.trans ?_
  ext m σ : 4
  exact ext_of_isThin (C := L) (funext fun k ↦
    NonemptyFiniteChains.maxOrderHom_initialSegmentOrderEmbedding (L := L) (σ.obj k))

variable (L) in
/-- Simplicial homotopy on `nerve (NonemptyFiniteChains L)` from the identity to the composite of
`nerveMap` of `maxOrderHom` followed by `nerveMap` of `initialSegmentOrderEmbedding`. -/
@[no_expose]
def homotopyIdMaxInitialSegment :
    SSet.Homotopy (𝟙 (nerve (NonemptyFiniteChains L)))
      (nerveMap (NonemptyFiniteChains.maxOrderHom (L := L)).monotone.functor ≫
        nerveMap (NonemptyFiniteChains.initialSegmentOrderEmbedding
          (L := L)).toOrderHom.monotone.functor) := by
  have h1 : nerveMap (OrderHom.id (α := NonemptyFiniteChains L)).monotone.functor =
      𝟙 (nerve (NonemptyFiniteChains L)) :=
    nerveFunctor.map_id (Cat.of (NonemptyFiniteChains L))
  have h2 : nerveMap ((NonemptyFiniteChains.initialSegmentOrderEmbedding (L := L)).toOrderHom.comp
        NonemptyFiniteChains.maxOrderHom).monotone.functor =
      nerveMap (NonemptyFiniteChains.maxOrderHom (L := L)).monotone.functor ≫
        nerveMap (NonemptyFiniteChains.initialSegmentOrderEmbedding
          (L := L)).toOrderHom.monotone.functor :=
    nerveFunctor.map_comp (X := Cat.of (NonemptyFiniteChains L)) (Y := Cat.of L)
      (Z := Cat.of (NonemptyFiniteChains L))
      (Cat.Hom.ofFunctor (NonemptyFiniteChains.maxOrderHom (L := L)).monotone.functor)
      (Cat.Hom.ofFunctor (NonemptyFiniteChains.initialSegmentOrderEmbedding
        (L := L)).toOrderHom.monotone.functor)
  exact h1 ▸ h2 ▸ homotopyOfLE NonemptyFiniteChains.le_initialSegmentOrderEmbedding_maxOrderHom

end ChainsDeformationRetract

end CategoryTheory.nerve

namespace SimplexCategory

open PartialOrder

/-- Barratt's model last-vertex natural transformation `SimplexCategory.sd ⟶ SSet.stdSimplex`,
induced at each `⦋n⦌` by the chain maximum on `NonemptyFiniteChains (ULift (Fin (n + 1)))` and
`SSet.stdSimplex.isoNerve`. -/
noncomputable def sdLastVertex : SimplexCategory.sd.{u} ⟶ SSet.stdSimplex.{u} where
  app m := PartOrd.nerveFunctor.map
    (PartOrd.ofHom (X := NonemptyFiniteChains (ULift.{u} (Fin (m.len + 1))))
      (Y := ULift.{u} (Fin (m.len + 1)))
      (NonemptyFiniteChains.maxOrderHom (L := ULift.{u} (Fin (m.len + 1))))) ≫
    (SSet.stdSimplex.isoNerve m.len).inv
  naturality m n φ := by
    ext ⟨⟨d⟩⟩ σ : 4
    exact SSet.stdSimplex.ext _ _ fun i ↦
      congrArg ULift.down (NonemptyFiniteChains.maxOrderHom_map
        (L := ULift.{u} (Fin (m.len + 1))) (L' := ULift.{u} (Fin (n.len + 1)))
        (σ.obj i) (toPartOrd.{u}.map φ).hom)

/-- Unfolding formula for `sdLastVertex.app ⦋n⦌`. -/
lemma sdLastVertex_def (n : ℕ) :
    sdLastVertex.{u}.app ⦋n⦌ =
      PartOrd.nerveFunctor.map (PartOrd.ofHom
        (X := NonemptyFiniteChains (ULift.{u} (Fin (n + 1))))
        (Y := ULift.{u} (Fin (n + 1)))
        NonemptyFiniteChains.maxOrderHom) ≫ (SSet.stdSimplex.isoNerve n).inv := rfl

/-- Evaluation of `sdLastVertex.app ⦋n⦌` on a `d`-simplex `σ` at vertex `i` returns the chain
maximum of `σ.obj i`. -/
@[simp, grind =]
lemma sdLastVertex_app_app_apply {n d : ℕ} (σ : (SimplexCategory.sd.{u}.obj ⦋n⦌) _⦋d⦌)
    (i : Fin (d + 1)) :
    ((sdLastVertex.{u}.app ⦋n⦌).app (op ⦋d⦌) σ) i =
      (NonemptyFiniteChains.maxOrderHom (L := ULift.{u} (Fin (n + 1))) (σ.obj i)).down := rfl

/-- The simplicial section `Δ[n] ⟶ SimplexCategory.sd.obj ⦋n⦌` of `sdLastVertex.app ⦋n⦌` induced
by the principal initial-segment order embedding `k ↦ {0, ..., k}`. -/
noncomputable def sdInitialSection (n : ℕ) :
    (Δ[n] : SSet.{u}) ⟶ SimplexCategory.sd.{u}.obj ⦋n⦌ :=
  (SSet.stdSimplex.isoNerve n).hom ≫
    PartOrd.nerveFunctor.map (PartOrd.ofHom (X := ULift.{u} (Fin (n + 1)))
      (Y := NonemptyFiniteChains (ULift.{u} (Fin (n + 1))))
      (NonemptyFiniteChains.initialSegmentOrderEmbedding
        (L := ULift.{u} (Fin (n + 1)))).toOrderHom)

/-- Unfolding formula for `sdInitialSection n`. -/
lemma sdInitialSection_def (n : ℕ) :
    sdInitialSection.{u} n =
      (SSet.stdSimplex.isoNerve n).hom ≫
        PartOrd.nerveFunctor.map (PartOrd.ofHom (X := ULift.{u} (Fin (n + 1)))
          (Y := NonemptyFiniteChains (ULift.{u} (Fin (n + 1))))
          NonemptyFiniteChains.initialSegmentOrderEmbedding.toOrderHom) := rfl

/-- Evaluation of `sdInitialSection n` on a `d`-simplex `s` of `Δ[n]` at vertex `i` yields the
initial-segment chain `{0, ..., s i}`. -/
@[simp, grind =]
lemma sdInitialSection_app_obj {n d : ℕ} (s : (Δ[n] : SSet.{u}) _⦋d⦌) (i : Fin (d + 1)) :
    ((sdInitialSection.{u} n).app (op ⦋d⦌) s).obj i =
      NonemptyFiniteChains.initialSegmentOrderEmbedding (ULift.up (s i)) := rfl

/-- The initial-segment map `sdInitialSection n` is a section of `sdLastVertex.app ⦋n⦌`. -/
@[reassoc (attr := simp)]
lemma sdInitialSection_sdLastVertex (n : ℕ) :
    sdInitialSection.{u} n ≫ sdLastVertex.app ⦋n⦌ = 𝟙 (Δ[n] : SSet.{u}) := by
  ext ⟨⟨d⟩⟩ s : 4
  exact SSet.stdSimplex.ext _ _ fun i ↦
    congrArg ULift.down (NonemptyFiniteChains.maxOrderHom_initialSegmentOrderEmbedding
      (ULift.up (s i)))

/-- At dimension `0`, `sdLastVertex.app ⦋0⦌` followed by `sdInitialSection 0` is the identity on
`SimplexCategory.sd.obj ⦋0⦌`. -/
@[reassoc (attr := simp)]
lemma sdLastVertex_zero_sdInitialSection :
    sdLastVertex.{u}.app ⦋0⦌ ≫ sdInitialSection 0 = 𝟙 (SimplexCategory.sd.{u}.obj ⦋0⦌) := by
  ext ⟨⟨d⟩⟩ σ : 4
  exact nerve.ext_of_isThin (C := NonemptyFiniteChains (ULift.{u} (Fin 1)))
    (funext fun _ ↦ @Subsingleton.elim (NonemptyFiniteChains (ULift.{u} (Fin 1))) inferInstance _ _)

/-- The canonical isomorphism `SimplexCategory.sd.obj ⦋0⦌ ≅ Δ[0]` given by `sdLastVertex.app ⦋0⦌`
and `sdInitialSection 0`. -/
noncomputable def sdZeroIso : SimplexCategory.sd.{u}.obj ⦋0⦌ ≅ (Δ[0] : SSet.{u}) where
  hom := sdLastVertex.app ⦋0⦌
  inv := sdInitialSection 0
  hom_inv_id := sdLastVertex_zero_sdInitialSection
  inv_hom_id := sdInitialSection_sdLastVertex 0

/-- The forward component `sdZeroIso.hom` is `sdLastVertex.app ⦋0⦌`. -/
@[simp]
lemma sdZeroIso_hom : sdZeroIso.{u}.hom = sdLastVertex.app ⦋0⦌ := rfl

/-- The inverse component `sdZeroIso.inv` is `sdInitialSection 0`. -/
@[simp]
lemma sdZeroIso_inv : sdZeroIso.{u}.inv = sdInitialSection 0 := rfl

/-- At `⦋0⦌`, the model last-vertex morphism `sdLastVertex.app ⦋0⦌` is an isomorphism. -/
instance isIso_sdLastVertex_zero : IsIso (sdLastVertex.{u}.app ⦋0⦌) :=
  sdZeroIso.isIso_hom

/-- At `0`, the initial-segment section `sdInitialSection 0` is an isomorphism. -/
instance isIso_sdInitialSection_zero : IsIso (sdInitialSection.{u} 0) :=
  sdZeroIso.isIso_inv

/-- Explicit simplicial homotopy on `SimplexCategory.sd.obj ⦋n⦌` from the identity to
`sdLastVertex.app ⦋n⦌ ≫ sdInitialSection n`. -/
@[no_expose]
noncomputable def sdHomotopyIdLastVertexInitialSection (n : ℕ) :
    SSet.Homotopy (𝟙 (SimplexCategory.sd.{u}.obj ⦋n⦌))
      (sdLastVertex.app ⦋n⦌ ≫ sdInitialSection n) := by
  have h :
      (nerveMap
          (NonemptyFiniteChains.maxOrderHom (L := ULift.{u} (Fin (n + 1)))).monotone.functor ≫
        nerveMap (NonemptyFiniteChains.initialSegmentOrderEmbedding
          (L := ULift.{u} (Fin (n + 1)))).toOrderHom.monotone.functor :
        SimplexCategory.sd.{u}.obj ⦋n⦌ ⟶ SimplexCategory.sd.{u}.obj ⦋n⦌) =
      sdLastVertex.app ⦋n⦌ ≫ sdInitialSection n := by
    ext ⟨⟨d⟩⟩ σ : 4
    exact nerve.ext_of_isThin (C := NonemptyFiniteChains (ULift.{u} (Fin (n + 1)))) rfl
  exact h ▸ nerve.homotopyIdMaxInitialSegment (ULift.{u} (Fin (n + 1)))

/-- For every `n : ℕ`, the model last-vertex map `sdLastVertex.app ⦋n⦌` is a weak homotopy
equivalence of simplicial sets. -/
instance isWeakHomotopyEquivalence_sdLastVertex_app (n : ℕ) :
    SSet.IsWeakHomotopyEquivalence (sdLastVertex.{u}.app ⦋n⦌) := by
  rw [SSet.isWeakHomotopyEquivalence_iff_homotopy]
  intro Z _
  refine ⟨fun g ↦ ⟨sdInitialSection n ≫ g, ?_⟩, fun h h' ⟨K⟩ ↦ ?_⟩
  · have H := (sdHomotopyIdLastVertexInitialSection.{u} n).postcomp g
    rw [Category.id_comp, Category.assoc] at H
    exact H.nonempty_symm
  · have K' := K.precomp (sdInitialSection n)
    rw [← Category.assoc, ← Category.assoc, sdInitialSection_sdLastVertex,
      Category.id_comp, Category.id_comp] at K'
    exact ⟨K'⟩

/-- The model barycentric subdivision `SimplexCategory.sd.obj ⦋n⦌` is weakly contractible for
every `n : ℕ`. -/
instance isWeaklyContractible_sd_obj (n : ℕ) :
    SSet.IsWeaklyContractible (SimplexCategory.sd.{u}.obj ⦋n⦌) := by
  let p : (Δ[n] : SSet.{u}) ⟶ Δ[0] := SSet.stdSimplex.isTerminalObj₀.from _
  exact (SSet.isWeaklyContractible_iff_isWeakHomotopyEquivalence
    (sdLastVertex.{u}.app ⦋n⦌ ≫ p)).2 inferInstance

/-- The model barycentric subdivision `SimplexCategory.sd.obj ⦋n⦌` has a single connected
component for every `n : ℕ`. -/
instance isConnected_sd_obj (n : ℕ) : (SimplexCategory.sd.{u}.obj ⦋n⦌).IsConnected :=
  inferInstance

end SimplexCategory

namespace SSet

section LastVertex

/-- The barycentric subdivision `sd.obj Δ[n]` of every standard simplex is weakly contractible. -/
instance isWeaklyContractible_sd_stdSimplex (n : ℕ) :
    IsWeaklyContractible (sd.obj (Δ[n] : SSet.{u})) :=
  .of_iso (stdSimplex.sdIso.{u}.app ⦋n⦌).symm

/-- The barycentric subdivision `sd.obj Δ[n]` of every standard simplex is connected. -/
instance isConnected_sd_stdSimplex (n : ℕ) : (sd.obj (Δ[n] : SSet.{u})).IsConnected :=
  inferInstance

/-- Barratt's natural last-vertex transformation `SSet.sd ⟶ 𝟭 SSet`, obtained by left Kan
extending `SimplexCategory.sdLastVertex` along the Yoneda embedding `SSet.stdSimplex`. -/
noncomputable def lastVertex : SSet.sd.{u} ⟶ 𝟭 SSet.{u} :=
  SSet.sd.descOfIsLeftKanExtension SSet.stdSimplex.sdIso.inv (𝟭 SSet.{u})
    SimplexCategory.sdLastVertex

/-- Unfolding formula for `SSet.lastVertex` as a left Kan extension. -/
lemma lastVertex_def :
    lastVertex.{u} =
      SSet.sd.descOfIsLeftKanExtension SSet.stdSimplex.sdIso.inv (𝟭 SSet.{u})
        SimplexCategory.sdLastVertex := rfl

/-- On standard simplices, `lastVertex` restricts via `stdSimplex.sdIso.inv` to
`SimplexCategory.sdLastVertex`. -/
@[reassoc]
lemma stdSimplex_sdIso_inv_lastVertex_app (n : SimplexCategory) :
    SSet.stdSimplex.sdIso.inv.app n ≫ lastVertex.{u}.app (SSet.stdSimplex.obj n) =
      SimplexCategory.sdLastVertex.app n :=
  SSet.sd.descOfIsLeftKanExtension_fac_app SSet.stdSimplex.sdIso.inv (𝟭 SSet.{u})
    SimplexCategory.sdLastVertex n

/-- On every standard simplex `stdSimplex.obj n`, `lastVertex.app` factors as
`stdSimplex.sdIso.hom.app n` followed by `SimplexCategory.sdLastVertex.app n`. -/
@[simp, reassoc]
lemma lastVertex_app_stdSimplex (n : SimplexCategory) :
    lastVertex.{u}.app (SSet.stdSimplex.obj n) =
      SSet.stdSimplex.sdIso.hom.app n ≫ SimplexCategory.sdLastVertex.app n := by
  rw [← stdSimplex_sdIso_inv_lastVertex_app, Iso.hom_inv_id_app_assoc]

/-- On every standard simplex `Δ[n]`, `lastVertex.app Δ[n]` is a weak homotopy equivalence. -/
instance isWeakHomotopyEquivalence_lastVertex_stdSimplex (n : ℕ) :
    IsWeakHomotopyEquivalence (lastVertex.{u}.app Δ[n]) := by
  rw [lastVertex_app_stdSimplex]
  infer_instance

/-- At `Δ[0]`, the last-vertex map `lastVertex.app Δ[0]` is an isomorphism. -/
instance isIso_lastVertex_stdSimplex_zero : IsIso (lastVertex.{u}.app Δ[0]) := by
  rw [lastVertex_app_stdSimplex]
  infer_instance

/-- Canonical lift of a `0`-simplex `x : X _⦋0⦌` to a `0`-simplex of `sd.obj X` via the `0`-simplex
initial-segment isomorphism `Δ[0] ≅ sd.obj Δ[0]`. -/
noncomputable def sdVertexLift {X : SSet.{u}} (x : X _⦋0⦌) : (sd.obj X) _⦋0⦌ :=
  yonedaEquiv (SimplexCategory.sdInitialSection 0 ≫
    stdSimplex.sdIso.inv.app ⦋0⦌ ≫ sd.map (yonedaEquiv.symm x))

/-- Unfolding formula for `sdVertexLift x`. -/
lemma sdVertexLift_def {X : SSet.{u}} (x : X _⦋0⦌) :
    sdVertexLift x =
      yonedaEquiv (SimplexCategory.sdInitialSection 0 ≫
        stdSimplex.sdIso.inv.app ⦋0⦌ ≫ sd.map (yonedaEquiv.symm x)) := rfl

/-- Evaluating `lastVertex.app X` at degree `0` on `sdVertexLift x` recovers `x`. -/
@[simp, grind =]
lemma lastVertex_app_sdVertexLift {X : SSet.{u}} (x : X _⦋0⦌) :
    dsimp% (lastVertex.app X).app (op ⦋0⦌) (sdVertexLift x) = x := by
  rw [sdVertexLift, ← yonedaEquiv_comp, Category.assoc, Category.assoc,
    lastVertex.naturality, Functor.id_map, stdSimplex_sdIso_inv_lastVertex_app_assoc,
    SimplexCategory.sdInitialSection_sdLastVertex_assoc, Equiv.apply_symm_apply]

/-- The canonical vertex lift `sdVertexLift : X _⦋0⦌ → (sd.obj X) _⦋0⦌` is injective. -/
lemma sdVertexLift_injective {X : SSet.{u}} :
    Function.Injective (sdVertexLift (X := X)) :=
  Function.LeftInverse.injective lastVertex_app_sdVertexLift

/-- In degree `0`, `lastVertex.app X` is surjective for every simplicial set `X`. -/
lemma surjective_lastVertex_app_zero (X : SSet.{u}) :
    Function.Surjective ((lastVertex.app X).app (op ⦋0⦌)) :=
  Function.RightInverse.surjective lastVertex_app_sdVertexLift

/-- Naturality of `sdVertexLift` with respect to morphisms `f : X ⟶ Y` in `SSet`. -/
@[simp, grind =]
lemma sd_map_app_sdVertexLift {X Y : SSet.{u}} (f : X ⟶ Y) (x : X _⦋0⦌) :
    (sd.map f).app (op ⦋0⦌) (sdVertexLift x) = sdVertexLift (f.app (op ⦋0⦌) x) := by
  rw [sdVertexLift, ← yonedaEquiv_comp, Category.assoc, Category.assoc, ← sd.map_comp,
    yonedaEquiv_symm_comp, sdVertexLift]

/-- Barycentric subdivision preserves nontriviality of `0`-simplices. -/
instance instNontrivialSdObjZero (X : SSet.{u}) [Nontrivial (X _⦋0⦌)] :
    Nontrivial ((sd.obj X) _⦋0⦌) :=
  sdVertexLift_injective.nontrivial

/-- For any simplicial set `X`, `sd.obj X` is nonempty if and only if `X` is nonempty. -/
@[simp, grind =]
lemma nonempty_sd_obj_iff (X : SSet.{u}) : (sd.obj X).Nonempty ↔ X.Nonempty :=
  ⟨fun ⟨u⟩ ↦ ⟨(lastVertex.app X).app (op ⦋0⦌) u⟩, fun ⟨x⟩ ↦ ⟨sdVertexLift x⟩⟩

/-- Barycentric subdivision preserves nonemptiness of simplicial sets. -/
instance instNonemptySdObj (X : SSet.{u}) [X.Nonempty] : (sd.obj X).Nonempty :=
  (nonempty_sd_obj_iff X).2 ‹_›

/-- An edge in `X` identifies the connected components of the lifted endpoints `sdVertexLift x₀`
and `sdVertexLift x₁` in `π₀ (sd.obj X)`. -/
lemma π₀_mk_sdVertexLift_eq_of_edge {X : SSet.{u}} {x₀ x₁ : X _⦋0⦌} (e : X.Edge x₀ x₁) :
    π₀.mk (sdVertexLift x₀) = π₀.mk (sdVertexLift x₁) := by
  let g : sd.obj Δ[1] ⟶ sd.obj X := sd.map (yonedaEquiv.symm e.edge)
  let u₀ : (sd.obj Δ[1]) _⦋0⦌ := yonedaEquiv (SimplexCategory.sdInitialSection 0 ≫
    stdSimplex.sdIso.inv.app ⦋0⦌ ≫ sd.map (stdSimplex.δ 1))
  let u₁ : (sd.obj Δ[1]) _⦋0⦌ := yonedaEquiv (SimplexCategory.sdInitialSection 0 ≫
    stdSimplex.sdIso.inv.app ⦋0⦌ ≫ sd.map (stdSimplex.δ 0))
  have hu₀ : g.app (op ⦋0⦌) u₀ = sdVertexLift x₀ := by
    simp only [g, u₀, sdVertexLift, ← yonedaEquiv_comp, Category.assoc, ← sd.map_comp,
      Edge.δ_one_yonedaEquiv_symm]
  have hu₁ : g.app (op ⦋0⦌) u₁ = sdVertexLift x₁ := by
    simp only [g, u₁, sdVertexLift, ← yonedaEquiv_comp, Category.assoc, ← sd.map_comp,
      Edge.δ_zero_yonedaEquiv_symm]
  simpa only [mapπ₀_mk, hu₀, hu₁] using congrArg (mapπ₀ g) (Subsingleton.elim (π₀.mk u₀) (π₀.mk u₁))

private lemma exists_π₀_mk_eq_sdVertexLift {X : SSet.{u}} (w : (sd.obj X) _⦋0⦌) :
    ∃ x : X _⦋0⦌, π₀.mk w = π₀.mk (sdVertexLift x) := by
  let hc₀ := isColimitOfPreserves ((evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋0⦌))
    (isColimitOfPreserves sd.{u} (Functor.Elements.isColimitUliftYonedaCocone.{u, 0, 0} X))
  obtain ⟨j, u, rfl⟩ := Types.jointly_surjective _ hc₀ w
  induction j using Opposite.rec with | op e =>
  cases e with | @mk d σ =>
  induction d using Opposite.rec with | op m =>
  induction m using SimplexCategory.rec with | _ n =>
  let c₀ : (Δ[0] : SSet.{u}) ⟶ Δ[n] := stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0)
  let u' : (sd.obj Δ[n]) _⦋0⦌ := yonedaEquiv (SimplexCategory.sdInitialSection 0 ≫
    stdSimplex.sdIso.inv.app ⦋0⦌ ≫ sd.map c₀)
  refine ⟨yonedaEquiv (c₀ ≫ yonedaEquiv.symm σ), ?_⟩
  let u₀ : (sd.obj Δ[n]) _⦋0⦌ := u
  change π₀.mk ((sd.map (yonedaEquiv.symm σ)).app (op ⦋0⦌) u₀) = _
  have hmap := congrArg (mapπ₀ (sd.map (yonedaEquiv.symm σ)))
    (Subsingleton.elim (π₀.mk u₀) (π₀.mk u'))
  simpa only [mapπ₀_mk, u', sdVertexLift, ← yonedaEquiv_comp, Category.assoc, ← sd.map_comp,
    Equiv.symm_apply_apply] using hmap

/-- The canonical equivalence `π₀ (SSet.sd.obj X) ≃ π₀ X` induced on connected components by
Barratt's last-vertex map `SSet.lastVertex.app X`. -/
noncomputable def π₀SdEquiv (X : SSet.{u}) : π₀ (sd.obj X) ≃ π₀ X where
  toFun := mapπ₀ (lastVertex.app X)
  invFun := π₀.lift (fun x ↦ π₀.mk (sdVertexLift x)) fun _ _ e ↦ π₀_mk_sdVertexLift_eq_of_edge e
  left_inv c := by
    refine π₀.rec (fun w ↦ ?_) c
    obtain ⟨x, hx⟩ := exists_π₀_mk_eq_sdVertexLift w
    rw [hx, mapπ₀_mk, lastVertex_app_sdVertexLift, π₀.lift_mk]
  right_inv c := by
    refine π₀.rec (fun x ↦ ?_) c
    rw [π₀.lift_mk, mapπ₀_mk, lastVertex_app_sdVertexLift]

/-- Forward evaluation of `π₀SdEquiv X` as `mapπ₀ (lastVertex.app X)`. -/
@[simp, grind =]
lemma π₀SdEquiv_apply (X : SSet.{u}) (c : π₀ (sd.obj X)) :
    π₀SdEquiv X c = mapπ₀ (lastVertex.app X) c := rfl

/-- Backward evaluation of `(π₀SdEquiv X).symm` on a vertex class `π₀.mk x`. -/
@[simp, grind =]
lemma π₀SdEquiv_symm_mk (X : SSet.{u}) (x : X _⦋0⦌) :
    (π₀SdEquiv X).symm (π₀.mk x) = π₀.mk (sdVertexLift x) := rfl

/-- Naturality of `π₀SdEquiv` with respect to morphisms of simplicial sets. -/
lemma π₀SdEquiv_naturality {X Y : SSet.{u}} (f : X ⟶ Y) (c : π₀ (sd.obj X)) :
    mapπ₀ f (π₀SdEquiv X c) = π₀SdEquiv Y (mapπ₀ (sd.map f) c) := by
  rw [π₀SdEquiv_apply, π₀SdEquiv_apply, ← mapπ₀_comp_apply, ← mapπ₀_comp_apply,
    lastVertex.naturality f, Functor.id_map]

/-- Naturality of `(π₀SdEquiv ·).symm` with respect to morphisms of simplicial sets. -/
lemma π₀SdEquiv_symm_naturality {X Y : SSet.{u}} (f : X ⟶ Y) (c : π₀ X) :
    mapπ₀ (sd.map f) ((π₀SdEquiv X).symm c) = (π₀SdEquiv Y).symm (mapπ₀ f c) := by
  induction c using π₀.rec with | mk x =>
  rw [mapπ₀_mk, π₀SdEquiv_symm_mk, π₀SdEquiv_symm_mk, mapπ₀_mk, sd_map_app_sdVertexLift]

/-- For every simplicial set `X`, the last-vertex map `lastVertex.app X` induces a bijection on
connected components `π₀`. -/
theorem bijective_mapπ₀_lastVertex (X : SSet.{u}) :
    Function.Bijective (mapπ₀ (lastVertex.app X)) :=
  (π₀SdEquiv X).bijective

/-- Barycentric subdivision preserves nontriviality of connected components `π₀`. -/
instance instNontrivialπ₀SdObj (X : SSet.{u}) [Nontrivial (π₀ X)] :
    Nontrivial (π₀ (sd.obj X)) :=
  (π₀SdEquiv X).symm.injective.nontrivial

/-- Barycentric subdivision preserves and reflects preconnectedness of simplicial sets. -/
lemma isPreconnected_sd_obj_iff (X : SSet.{u}) :
    (sd.obj X).IsPreconnected ↔ X.IsPreconnected :=
  (π₀SdEquiv X).subsingleton_congr

/-- Barycentric subdivision preserves and reflects connectedness of simplicial sets. -/
@[simp, grind =]
lemma isConnected_sd_obj_iff (X : SSet.{u}) :
    (sd.obj X).IsConnected ↔ X.IsConnected := by
  rw [isConnected_iff, isConnected_iff, isPreconnected_sd_obj_iff, nonempty_sd_obj_iff]

/-- Barycentric subdivision preserves connectedness of simplicial sets. -/
instance instIsConnectedSdObj (X : SSet.{u}) [X.IsConnected] : (sd.obj X).IsConnected :=
  (isConnected_sd_obj_iff X).2 ‹_›

/-- Non-vacuity witness: `(sd.obj Δ[1])` has nontrivial `0`-simplices while remaining connected and
weakly contractible, whereas on the discrete two-vertex simplicial set `(Functor.const _).obj Bool`,
`sd.obj` has nontrivial `π₀` (hence is not preconnected) and `mapπ₀ (lastVertex.app _)` is
bijective. -/
theorem exists_nontrivial_sd_connected_and_disconnected :
    (Nontrivial ((sd.obj (Δ[1] : SSet.{0})) _⦋0⦌) ∧
      IsWeaklyContractible (sd.obj (Δ[1] : SSet.{0})) ∧
      (sd.obj (Δ[1] : SSet.{0})).IsConnected) ∧
    (Nontrivial (π₀ (sd.obj ((Functor.const SimplexCategoryᵒᵖ).obj Bool))) ∧
      ¬ (sd.obj ((Functor.const SimplexCategoryᵒᵖ).obj Bool)).IsPreconnected ∧
      Function.Bijective
        (mapπ₀ (lastVertex.app ((Functor.const SimplexCategoryᵒᵖ).obj Bool)))) := by
  have h1 : Nontrivial ((Δ[1] : SSet.{0}) _⦋0⦌) :=
    ⟨⟨stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 1,
      fun h ↦ absurd (congrArg stdSimplex.obj₀Equiv h) (by decide)⟩⟩
  have hbool : Nontrivial (π₀ ((Functor.const SimplexCategoryᵒᵖ).obj Bool)) :=
    (constπ₀Equiv Bool).symm.injective.nontrivial
  exact ⟨⟨inferInstance, inferInstance, inferInstance⟩,
    ⟨inferInstance, fun hsub ↦ not_subsingleton _ hsub, bijective_mapπ₀_lastVertex _⟩⟩

end LastVertex

end SSet
