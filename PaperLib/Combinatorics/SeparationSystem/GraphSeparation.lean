module

public import PaperLib.Combinatorics.GraphMinor.InfiniteEnds.Tangles
public import PaperLib.Combinatorics.GraphMinor.InfiniteQuasiTransitive.TightSeparations
public import PaperLib.Combinatorics.SeparationSystem.Defs
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Set.Card

/-!
# Graph Vertex Separations and Robertson–Seymour Tangles

Universe structure, lattice operations, isomorphism functoriality, separator order identity,
bounded-order structural submodularity, Robertson–Seymour graph $k$-tangles
(`SimpleGraph.IsTangle`), and clique tangles on simple graphs, built directly on canonical
`SimpleGraph.IsSeparation`, `SimpleGraph.TSepLe`, `SimpleGraph.sepSup`, `SimpleGraph.sepInf`,
`SimpleGraph.sepMap`, and `SimpleGraph.IsTangle` carriers.

## Main declarations

- `SimpleGraph.OrientedSep`, `SimpleGraph.OrientedSep.toProd`, `SimpleGraph.OrientedSep.fromProd`,
  `SimpleGraph.IsSeparation.toOrientedSep`, `SimpleGraph.orientedSepEquivIsSeparation`,
  `SimpleGraph.OrientedSep.mem_fst_or_snd`, `SimpleGraph.OrientedSep.adj_mem_fst_or_snd`,
  `SimpleGraph.OrientedSep.le_iff`, `SimpleGraph.OrientedSep.toProd_le_toProd_iff`,
  `SimpleGraph.OrientedSep.botSep`, `SimpleGraph.OrientedSep.topSep`,
  `SimpleGraph.OrientedSep.degSep`, `SimpleGraph.OrientedSep.isDegenerate_degSep`,
  `SimpleGraph.OrientedSep.botSep_ne_topSep`.
- `SimpleGraph.OrientedSep.mapIso`, `SimpleGraph.Iso.orientedSepIso`,
  `SimpleGraph.OrientedSep.separator`, `SimpleGraph.OrientedSep.order`,
  `SimpleGraph.OrientedSep.separator_sup_union_separator_inf`,
  `SimpleGraph.OrientedSep.separator_sup_inter_separator_inf`,
  `SimpleGraph.OrientedSep.order_sup_add_order_inf`.
- `SimpleGraph.boundedOrderSep`, `SimpleGraph.isSepClosed_boundedOrderSep`,
  `SimpleGraph.isStructurallySubmodular_boundedOrderSep`,
  `SimpleGraph.Iso.image_orientedSepIso_boundedOrderSep`, `SimpleGraph.Iso.boundedOrderSepIso`.
- `SimpleGraph.OrientedSep.preimage_isTangle_iff`,
  `SimpleGraph.IsTangle.isOrientationOn_orientedSep`,
  `SimpleGraph.IsTangle.isProfileOn_orientedSep`,
  `SimpleGraph.Iso.isTangle_sepMap_image_iff`,
  `SimpleGraph.cliqueTangle`, `SimpleGraph.Iso.image_sepMap_cliqueTangle`,
  `SimpleGraph.Iso.image_orientedSepIso_cliqueTangle`,
  `SimpleGraph.isTangle_cliqueTangle`, `SimpleGraph.distinguishesTangles_cliqueTangle_of_subset`,
  `SimpleGraph.distinguishes_orientedSep_cliqueTangle_of_subset`.

## References

* Christian Elbracht, Jay Lilian Kneip, *A canonical tree-of-tangles theorem for structurally
  submodular separation systems*, arXiv:2009.02091 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

open Separation

/-! ### Oriented Vertex Separations (`SimpleGraph.IsSeparation`) and Universe Structure -/

/-- An *oriented vertex separation* of a simple graph `G` is a pair `(fst, snd)` satisfying the
canonical separation predicate `G.IsSeparation fst snd`. -/
@[ext] structure OrientedSep {V : Type*} (G : SimpleGraph V) where
  /-- The left vertex side `A` of the oriented separation `(A, B)`. -/
  fst : Set V
  /-- The right vertex side `B` of the oriented separation `(A, B)`. -/
  snd : Set V
  /-- The pair `(fst, snd)` satisfies the canonical `SimpleGraph.IsSeparation` predicate. -/
  isSeparation : G.IsSeparation fst snd

section Universe

variable {V : Type*} {G : SimpleGraph V}

/-- Every oriented separation satisfies `fst ∪ snd = Set.univ`. -/
@[simp] theorem OrientedSep.union_eq_univ (s : G.OrientedSep) : s.fst ∪ s.snd = Set.univ :=
  s.isSeparation.1

/-- No edge of `G` joins `s.fst \ s.snd` to `s.snd \ s.fst`. -/
theorem OrientedSep.not_adj (s : G.OrientedSep) {u : V} (hu : u ∈ s.fst \ s.snd) {v : V}
    (hv : v ∈ s.snd \ s.fst) : ¬ G.Adj u v :=
  s.isSeparation.2 hu hv

/-- Canonical pair projection `(s.fst, s.snd)` into `Set V × Set V`. -/
def OrientedSep.toProd (s : G.OrientedSep) : Set V × Set V := (s.fst, s.snd)

theorem OrientedSep.toProd_def (s : G.OrientedSep) : s.toProd = (s.fst, s.snd) := rfl

@[simp, grind =] theorem OrientedSep.fst_toProd (s : G.OrientedSep) : s.toProd.1 = s.fst := rfl

@[simp, grind =] theorem OrientedSep.snd_toProd (s : G.OrientedSep) : s.toProd.2 = s.snd := rfl

theorem OrientedSep.toProd_injective : Function.Injective (OrientedSep.toProd (G := G)) :=
  fun _ _ h ↦ OrientedSep.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

@[simp] theorem OrientedSep.toProd_inj {s t : G.OrientedSep} : s.toProd = t.toProd ↔ s = t :=
  OrientedSep.toProd_injective.eq_iff

/-- Constructor lifting a canonical `G.IsSeparation p.1 p.2` witness into `G.OrientedSep`. -/
def OrientedSep.fromProd {p : Set V × Set V} (hp : G.IsSeparation p.1 p.2) : G.OrientedSep where
  fst := p.1
  snd := p.2
  isSeparation := hp

/-- Dot-notation constructor lifting `G.IsSeparation A B` into `G.OrientedSep`. -/
def IsSeparation.toOrientedSep {A B : Set V} (h : G.IsSeparation A B) : G.OrientedSep where
  fst := A
  snd := B
  isSeparation := h

@[simp, grind =] theorem OrientedSep.fst_fromProd {p : Set V × Set V}
    (hp : G.IsSeparation p.1 p.2) : (OrientedSep.fromProd hp).fst = p.1 :=
  rfl

@[simp, grind =] theorem OrientedSep.snd_fromProd {p : Set V × Set V}
    (hp : G.IsSeparation p.1 p.2) : (OrientedSep.fromProd hp).snd = p.2 :=
  rfl

@[simp, grind =] theorem OrientedSep.toProd_fromProd {p : Set V × Set V}
    (hp : G.IsSeparation p.1 p.2) : (OrientedSep.fromProd hp).toProd = p :=
  Prod.ext rfl rfl

@[simp, grind =] theorem OrientedSep.fromProd_toProd (s : G.OrientedSep) :
    OrientedSep.fromProd (p := s.toProd) s.isSeparation = s :=
  OrientedSep.ext rfl rfl

@[simp, grind =] theorem OrientedSep.fst_toOrientedSep {A B : Set V} (h : G.IsSeparation A B) :
    h.toOrientedSep.fst = A :=
  rfl

@[simp, grind =] theorem OrientedSep.snd_toOrientedSep {A B : Set V} (h : G.IsSeparation A B) :
    h.toOrientedSep.snd = B :=
  rfl

@[simp] theorem OrientedSep.toProd_toOrientedSep {A B : Set V} (h : G.IsSeparation A B) :
    h.toOrientedSep.toProd = (A, B) :=
  rfl

/-- Canonical equivalence between `G.OrientedSep` and
`{p : Set V × Set V // G.IsSeparation p.1 p.2}`. -/
def orientedSepEquivIsSeparation (G : SimpleGraph V) :
    G.OrientedSep ≃ {p : Set V × Set V // G.IsSeparation p.1 p.2} where
  toFun s := ⟨s.toProd, s.isSeparation⟩
  invFun p := OrientedSep.fromProd p.property
  left_inv _ := OrientedSep.ext rfl rfl
  right_inv _ := Subtype.ext (Prod.ext rfl rfl)

@[simp] theorem orientedSepEquivIsSeparation_apply {G : SimpleGraph V} (s : G.OrientedSep) :
    ((G.orientedSepEquivIsSeparation s : {p : Set V × Set V // G.IsSeparation p.1 p.2}) :
      Set V × Set V) = s.toProd :=
  rfl

@[simp] theorem orientedSepEquivIsSeparation_symm_apply {G : SimpleGraph V}
    (p : {p : Set V × Set V // G.IsSeparation p.1 p.2}) :
    (G.orientedSepEquivIsSeparation.symm p).toProd = p.val :=
  Prod.ext rfl rfl

/-- Every vertex of `G` belongs to `s.fst` or `s.snd`. -/
theorem OrientedSep.mem_fst_or_snd (s : G.OrientedSep) (v : V) : v ∈ s.fst ∨ v ∈ s.snd :=
  s.isSeparation.mem_left_or_right v

/-- Any vertex outside `s.fst` belongs to `s.snd`. -/
theorem OrientedSep.mem_snd_of_notMem_fst {s : G.OrientedSep} {v : V} (hv : v ∉ s.fst) :
    v ∈ s.snd :=
  (s.mem_fst_or_snd v).resolve_left hv

/-- Any vertex outside `s.snd` belongs to `s.fst`. -/
theorem OrientedSep.mem_fst_of_notMem_snd {s : G.OrientedSep} {v : V} (hv : v ∉ s.snd) :
    v ∈ s.fst :=
  (s.mem_fst_or_snd v).resolve_right hv

/-- For every edge `G.Adj u v` and separation `s`, both endpoints lie in `s.fst` or both lie in
`s.snd`. -/
theorem OrientedSep.adj_mem_fst_or_snd (s : G.OrientedSep) {u v : V} (hadj : G.Adj u v) :
    (u ∈ s.fst ∧ v ∈ s.fst) ∨ (u ∈ s.snd ∧ v ∈ s.snd) := by
  by_cases hu : u ∈ s.fst <;> by_cases hv : v ∈ s.fst
  · exact Or.inl ⟨hu, hv⟩
  · have hvs : v ∈ s.snd := s.mem_snd_of_notMem_fst hv
    exact (em (u ∈ s.snd)).elim (fun hus ↦ Or.inr ⟨hus, hvs⟩)
      fun hus ↦ (s.not_adj ⟨hu, hus⟩ ⟨hvs, hv⟩ hadj).elim
  · have hus : u ∈ s.snd := s.mem_snd_of_notMem_fst hu
    exact (em (v ∈ s.snd)).elim (fun hvs ↦ Or.inr ⟨hus, hvs⟩)
      fun hvs ↦ (s.not_adj ⟨hv, hvs⟩ ⟨hus, hu⟩ hadj.symm).elim
  · exact Or.inr ⟨s.mem_snd_of_notMem_fst hu, s.mem_snd_of_notMem_fst hv⟩

/-- Partial order on `G.OrientedSep` induced by `SimpleGraph.TSepLe` on `toProd`. -/
instance instPartialOrderOrientedSep : PartialOrder G.OrientedSep where
  le s t := TSepLe s.toProd t.toProd
  le_refl s := TSepLe.refl s.toProd
  le_trans _ _ _ h₁ h₂ := TSepLe.trans h₁ h₂
  le_antisymm _ _ h₁ h₂ := OrientedSep.toProd_injective (TSepLe.antisymm h₁ h₂)

/-- `SimpleGraph.TSepLe` on `toProd` coincides with the partial order on `G.OrientedSep`. -/
theorem OrientedSep.toProd_le_toProd_iff {s t : G.OrientedSep} :
    TSepLe s.toProd t.toProd ↔ s ≤ t :=
  Iff.rfl

theorem OrientedSep.le_iff {s t : G.OrientedSep} : s ≤ t ↔ s.fst ⊆ t.fst ∧ t.snd ⊆ s.snd :=
  Iff.rfl

/-- Lattice structure on `G.OrientedSep` given by `SimpleGraph.sepSup` and `SimpleGraph.sepInf`. -/
instance instLatticeOrientedSep : Lattice G.OrientedSep where
  le := instPartialOrderOrientedSep.le
  lt := instPartialOrderOrientedSep.lt
  le_refl := instPartialOrderOrientedSep.le_refl
  le_trans := instPartialOrderOrientedSep.le_trans
  lt_iff_le_not_ge := instPartialOrderOrientedSep.lt_iff_le_not_ge
  le_antisymm := instPartialOrderOrientedSep.le_antisymm
  sup s t :=
    { fst := s.fst ∪ t.fst
      snd := s.snd ∩ t.snd
      isSeparation := s.isSeparation.sepSup (s := s.toProd) (t := t.toProd) t.isSeparation }
  le_sup_left s t := le_sepSup_left s.toProd t.toProd
  le_sup_right s t := le_sepSup_right s.toProd t.toProd
  sup_le _ _ _ h₁ h₂ := sepSup_le h₁ h₂
  inf s t :=
    { fst := s.fst ∩ t.fst
      snd := s.snd ∪ t.snd
      isSeparation := s.isSeparation.sepInf (s := s.toProd) (t := t.toProd) t.isSeparation }
  inf_le_left s t := sepInf_le_left s.toProd t.toProd
  inf_le_right s t := sepInf_le_right s.toProd t.toProd
  le_inf _ _ _ h₁ h₂ := le_sepInf h₁ h₂

@[simp, grind =] theorem OrientedSep.toProd_sup (s t : G.OrientedSep) :
    (s ⊔ t).toProd = sepSup s.toProd t.toProd :=
  rfl

@[simp, grind =] theorem OrientedSep.toProd_inf (s t : G.OrientedSep) :
    (s ⊓ t).toProd = sepInf s.toProd t.toProd :=
  rfl

@[simp, grind =] theorem OrientedSep.fst_sup (s t : G.OrientedSep) :
    (s ⊔ t).fst = s.fst ∪ t.fst :=
  rfl

@[simp, grind =] theorem OrientedSep.snd_sup (s t : G.OrientedSep) :
    (s ⊔ t).snd = s.snd ∩ t.snd :=
  rfl

@[simp, grind =] theorem OrientedSep.fst_inf (s t : G.OrientedSep) :
    (s ⊓ t).fst = s.fst ∩ t.fst :=
  rfl

@[simp, grind =] theorem OrientedSep.snd_inf (s t : G.OrientedSep) :
    (s ⊓ t).snd = s.snd ∪ t.snd :=
  rfl

/-- Separation involution `(A, B)^* = (B, A)` on `G.OrientedSep`. -/
instance instSepInvolutionOrientedSep : SepInvolution G.OrientedSep where
  sepInv s :=
    { fst := s.snd
      snd := s.fst
      isSeparation := s.isSeparation.symm }
  sepInv_sepInv _ := rfl

@[simp, grind =] theorem OrientedSep.toProd_sepInv (s : G.OrientedSep) :
    (sepInv s).toProd = s.toProd.swap :=
  rfl

@[simp, grind =] theorem OrientedSep.fst_sepInv (s : G.OrientedSep) : (sepInv s).fst = s.snd :=
  rfl

@[simp, grind =] theorem OrientedSep.snd_sepInv (s : G.OrientedSep) : (sepInv s).snd = s.fst :=
  rfl

/-- Coordinate swapping `sepInv` reverses the partial order on `G.OrientedSep`. -/
instance instIsOrderReversingInvolutionOrientedSep :
    IsOrderReversingInvolution G.OrientedSep where
  sepInv_le_sepInv_iff s t := sepLe_swap_iff (s := s.toProd) (t := t.toProd)

/-- Bridge between `Separation.AreNested` on `G.OrientedSep` and `SimpleGraph.TSepNested` on
`toProd`. -/
theorem OrientedSep.areNested_iff_tsepNested {s t : G.OrientedSep} :
    AreNested s t ↔ TSepNested s.toProd t.toProd := by
  rw [areNested_iff, tsepNested_iff, le_iff, le_iff, le_iff, le_iff]
  simp only [tsepLe_iff, fst_toProd, snd_toProd, Prod.fst_swap, Prod.snd_swap, fst_sepInv,
    snd_sepInv]
  tauto

/-- When the vertex type `V` is finite, `G.OrientedSep` is finite. -/
instance instFiniteOrientedSep [Finite V] : Finite G.OrientedSep :=
  Finite.of_injective OrientedSep.toProd OrientedSep.toProd_injective

/-- The minimum oriented separation `(∅, Set.univ)` of `G`. -/
def OrientedSep.botSep (G : SimpleGraph V) : G.OrientedSep where
  fst := ∅
  snd := Set.univ
  isSeparation := ⟨Set.empty_union Set.univ, fun _ hu ↦ (hu.1).elim⟩

/-- The maximum oriented separation `(Set.univ, ∅)` of `G`. -/
def OrientedSep.topSep (G : SimpleGraph V) : G.OrientedSep where
  fst := Set.univ
  snd := ∅
  isSeparation := ⟨Set.union_empty Set.univ, fun _ _ _ hv ↦ (hv.1).elim⟩

/-- The unique degenerate oriented separation `(Set.univ, Set.univ)` of `G`. -/
def OrientedSep.degSep (G : SimpleGraph V) : G.OrientedSep where
  fst := Set.univ
  snd := Set.univ
  isSeparation := ⟨Set.union_self Set.univ, fun _ hu ↦ (hu.2 (Set.mem_univ _)).elim⟩

@[simp, grind =] theorem OrientedSep.fst_botSep (G : SimpleGraph V) :
    (OrientedSep.botSep G).fst = ∅ :=
  rfl

@[simp, grind =] theorem OrientedSep.snd_botSep (G : SimpleGraph V) :
    (OrientedSep.botSep G).snd = Set.univ :=
  rfl

@[simp, grind =] theorem OrientedSep.fst_topSep (G : SimpleGraph V) :
    (OrientedSep.topSep G).fst = Set.univ :=
  rfl

@[simp, grind =] theorem OrientedSep.snd_topSep (G : SimpleGraph V) :
    (OrientedSep.topSep G).snd = ∅ :=
  rfl

@[simp, grind =] theorem OrientedSep.fst_degSep (G : SimpleGraph V) :
    (OrientedSep.degSep G).fst = Set.univ :=
  rfl

@[simp, grind =] theorem OrientedSep.snd_degSep (G : SimpleGraph V) :
    (OrientedSep.degSep G).snd = Set.univ :=
  rfl

/-- The bottom separation `botSep G = (∅, Set.univ)` is less than or equal to every oriented
separation of `G`. -/
theorem OrientedSep.botSep_le (s : G.OrientedSep) : OrientedSep.botSep G ≤ s :=
  ⟨Set.empty_subset _, Set.subset_univ _⟩

/-- Every oriented separation of `G` is less than or equal to the top separation
`topSep G = (Set.univ, ∅)`. -/
theorem OrientedSep.le_topSep (s : G.OrientedSep) : s ≤ OrientedSep.topSep G :=
  ⟨Set.subset_univ _, Set.empty_subset _⟩

@[simp, grind =] theorem OrientedSep.sepInv_botSep (G : SimpleGraph V) :
    sepInv (OrientedSep.botSep G) = OrientedSep.topSep G :=
  rfl

@[simp, grind =] theorem OrientedSep.sepInv_topSep (G : SimpleGraph V) :
    sepInv (OrientedSep.topSep G) = OrientedSep.botSep G :=
  rfl

@[simp, grind =] theorem OrientedSep.sepInv_degSep (G : SimpleGraph V) :
    sepInv (OrientedSep.degSep G) = OrientedSep.degSep G :=
  rfl

/-- `OrientedSep.degSep G` is degenerate (`sepInv (degSep G) = degSep G`). -/
theorem OrientedSep.isDegenerate_degSep (G : SimpleGraph V) :
    IsDegenerate (OrientedSep.degSep G) := by
  simp

/-- An oriented separation of `G` is degenerate if and only if it equals `OrientedSep.degSep G`. -/
theorem OrientedSep.isDegenerate_iff_eq_degSep {s : G.OrientedSep} :
    IsDegenerate s ↔ s = OrientedSep.degSep G := by
  rw [isDegenerate_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hfst : s.snd = s.fst := congrArg OrientedSep.fst h
  have huniv : s.fst = Set.univ := by
    have hu := s.union_eq_univ
    rwa [hfst, Set.union_self] at hu
  exact OrientedSep.ext huniv (hfst.trans huniv)

/-- On any nonempty vertex type, `botSep G` and `topSep G` are distinct separations. -/
theorem OrientedSep.botSep_ne_topSep (G : SimpleGraph V) [Nonempty V] :
    OrientedSep.botSep G ≠ OrientedSep.topSep G := by
  intro h
  have hfst : (∅ : Set V) = Set.univ := congrArg OrientedSep.fst h
  exact Set.empty_ne_univ hfst

end Universe

/-! ### Graph Isomorphism Functoriality, Separator Order, and Bounded-Order Submodularity -/

section IsoAndOrder

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Pushforward of an oriented vertex separation along a graph isomorphism `e : G ≃g H` via
`SimpleGraph.IsSeparation.sepMap`. -/
def OrientedSep.mapIso (e : G ≃g H) (s : G.OrientedSep) : H.OrientedSep where
  fst := e '' s.fst
  snd := e '' s.snd
  isSeparation := s.isSeparation.sepMap e (s := s.toProd)

@[simp, grind =] theorem OrientedSep.toProd_mapIso (e : G ≃g H) (s : G.OrientedSep) :
    (s.mapIso e).toProd = sepMap e s.toProd :=
  rfl

@[simp, grind =] theorem OrientedSep.fst_mapIso (e : G ≃g H) (s : G.OrientedSep) :
    (s.mapIso e).fst = e '' s.fst :=
  rfl

@[simp, grind =] theorem OrientedSep.snd_mapIso (e : G ≃g H) (s : G.OrientedSep) :
    (s.mapIso e).snd = e '' s.snd :=
  rfl

/-- Separation system isomorphism `G.OrientedSep ≃ H.OrientedSep` induced by a graph isomorphism
`e : G ≃g H` via `SimpleGraph.sepMap e`. -/
def Iso.orientedSepIso (e : G ≃g H) : SepIso G.OrientedSep H.OrientedSep where
  toFun := OrientedSep.mapIso e
  invFun := OrientedSep.mapIso e.symm
  left_inv s := OrientedSep.toProd_injective (sepMap_symm_apply e s.toProd)
  right_inv s := OrientedSep.toProd_injective (sepMap_apply_symm e s.toProd)
  map_rel_iff' {s t} := sepMap_le_iff e (s := s.toProd) (t := t.toProd)
  map_sepInv' _ := rfl

@[simp, grind =] theorem Iso.toProd_orientedSepIso (e : G ≃g H) (s : G.OrientedSep) :
    (e.orientedSepIso s).toProd = sepMap e s.toProd :=
  rfl

@[simp, grind =] theorem Iso.fst_orientedSepIso (e : G ≃g H) (s : G.OrientedSep) :
    (e.orientedSepIso s).fst = e '' s.fst :=
  rfl

@[simp, grind =] theorem Iso.snd_orientedSepIso (e : G ≃g H) (s : G.OrientedSep) :
    (e.orientedSepIso s).snd = e '' s.snd :=
  rfl

@[simp] theorem Iso.orientedSepIso_symm (e : G ≃g H) :
    e.orientedSepIso.symm = e.symm.orientedSepIso :=
  SepIso.ext fun _ ↦ rfl

/-- The *separator* `s.fst ∩ s.snd` of an oriented separation `s`. -/
def OrientedSep.separator (s : G.OrientedSep) : Set V := s.fst ∩ s.snd

theorem OrientedSep.separator_def (s : G.OrientedSep) : s.separator = s.fst ∩ s.snd := rfl

@[simp, grind =] theorem OrientedSep.mem_separator_iff {s : G.OrientedSep} {v : V} :
    v ∈ s.separator ↔ v ∈ s.fst ∧ v ∈ s.snd :=
  Iff.rfl

@[simp, grind =] theorem OrientedSep.separator_sepInv (s : G.OrientedSep) :
    (sepInv s).separator = s.separator :=
  Set.inter_comm s.snd s.fst

@[simp, grind =] theorem OrientedSep.separator_botSep (G : SimpleGraph V) :
    (OrientedSep.botSep G).separator = ∅ :=
  Set.empty_inter Set.univ

@[simp, grind =] theorem OrientedSep.separator_topSep (G : SimpleGraph V) :
    (OrientedSep.topSep G).separator = ∅ :=
  Set.univ_inter ∅

@[simp, grind =] theorem OrientedSep.separator_degSep (G : SimpleGraph V) :
    (OrientedSep.degSep G).separator = Set.univ :=
  Set.univ_inter Set.univ

@[simp] theorem OrientedSep.separator_orientedSepIso (e : G ≃g H) (s : G.OrientedSep) :
    (e.orientedSepIso s).separator = e '' s.separator :=
  (sepMap_inter e s.toProd).symm.symm

/-- The *order* `|s.fst ∩ s.snd| ∈ ℕ∞` of an oriented separation `s`. -/
noncomputable def OrientedSep.order (s : G.OrientedSep) : ℕ∞ := s.separator.encard

theorem OrientedSep.order_def (s : G.OrientedSep) : s.order = s.separator.encard := rfl

@[simp, grind =] theorem OrientedSep.order_sepInv (s : G.OrientedSep) :
    (sepInv s).order = s.order := by
  rw [order_def, order_def, separator_sepInv]

@[simp, grind =] theorem OrientedSep.order_botSep (G : SimpleGraph V) :
    (OrientedSep.botSep G).order = 0 := by
  simp [order_def]

@[simp, grind =] theorem OrientedSep.order_topSep (G : SimpleGraph V) :
    (OrientedSep.topSep G).order = 0 := by
  simp [order_def]

@[simp, grind =] theorem OrientedSep.order_degSep (G : SimpleGraph V) :
    (OrientedSep.degSep G).order = ENat.card V := by
  simp [order_def]

@[simp] theorem OrientedSep.order_orientedSepIso (e : G ≃g H) (s : G.OrientedSep) :
    (e.orientedSepIso s).order = s.order :=
  sepMap_encard_inter e s.toProd

/-- The union of the separators of `s ⊔ t` and `s ⊓ t` equals `s.separator ∪ t.separator`. -/
theorem OrientedSep.separator_sup_union_separator_inf (s t : G.OrientedSep) :
    (s ⊔ t).separator ∪ (s ⊓ t).separator = s.separator ∪ t.separator := by
  ext x
  simp only [Set.mem_union, mem_separator_iff, fst_sup, snd_sup, fst_inf, snd_inf,
    Set.mem_inter_iff]
  have hs := s.mem_fst_or_snd x
  have ht := t.mem_fst_or_snd x
  tauto

/-- The intersection of the separators of `s ⊔ t` and `s ⊓ t` equals
`s.separator ∩ t.separator`. -/
theorem OrientedSep.separator_sup_inter_separator_inf (s t : G.OrientedSep) :
    (s ⊔ t).separator ∩ (s ⊓ t).separator = s.separator ∩ t.separator := by
  ext x
  simp only [Set.mem_inter_iff, mem_separator_iff, fst_sup, snd_sup, fst_inf, snd_inf,
    Set.mem_union]
  tauto

/-- Exact modular order identity `(s ⊔ t).order + (s ⊓ t).order = s.order + t.order` in `ℕ∞`,
inherited directly from `SimpleGraph.IsSeparation.encard_sepSup_add_encard_sepInf`. -/
theorem OrientedSep.order_sup_add_order_inf (s t : G.OrientedSep) :
    (s ⊔ t).order + (s ⊓ t).order = s.order + t.order :=
  s.isSeparation.encard_sepSup_add_encard_sepInf (s := s.toProd) (t := t.toProd) t.isSeparation

/-- The bounded-order separation system `{s : G.OrientedSep | s.order < k}` of order `< k`. -/
def boundedOrderSep (G : SimpleGraph V) (k : ℕ) : Set G.OrientedSep :=
  {s | s.order < k}

theorem boundedOrderSep_def (G : SimpleGraph V) (k : ℕ) :
    G.boundedOrderSep k = {s : G.OrientedSep | s.order < k} :=
  rfl

@[simp, grind =] theorem mem_boundedOrderSep_iff {k : ℕ} {s : G.OrientedSep} :
    s ∈ G.boundedOrderSep k ↔ s.order < k :=
  Iff.rfl

/-- For `1 ≤ k`, an oriented separation has order `< k` if and only if its order is `≤ k - 1`. -/
theorem mem_boundedOrderSep_iff_order_le_sub_one {k : ℕ} (hk : 1 ≤ k) {s : G.OrientedSep} :
    s ∈ G.boundedOrderSep k ↔ s.order ≤ (k - 1 : ℕ) := by
  rw [mem_boundedOrderSep_iff, ← Nat.sub_add_cancel hk, Nat.cast_add, Nat.cast_one]
  exact ENat.lt_add_one_iff (ENat.natCast_ne_top _)

/-- `G.boundedOrderSep k` is closed under `sepInv`. -/
theorem isSepClosed_boundedOrderSep (G : SimpleGraph V) (k : ℕ) :
    IsSepClosed (G.boundedOrderSep k) :=
  (isSepClosed_iff _).mpr fun _ hs ↦ by simpa using hs

/-- `G.boundedOrderSep k` is structurally submodular inside the universe `G.OrientedSep`. -/
theorem isStructurallySubmodular_boundedOrderSep (G : SimpleGraph V) (k : ℕ) :
    IsStructurallySubmodular (G.boundedOrderSep k) := by
  rw [isStructurallySubmodular_iff]
  intro s t hs ht
  rw [mem_boundedOrderSep_iff] at hs ht ⊢
  rw [mem_boundedOrderSep_iff]
  by_contra! hnot
  have hfs : s.separator.Finite := Set.finite_of_encard_le_coe hs.le
  have hft : t.separator.Finite := Set.finite_of_encard_le_coe ht.le
  have hms : (s.separator.ncard : ℕ∞) = s.order := hfs.cast_ncard_eq
  have hmt : (t.separator.ncard : ℕ∞) = t.order := hft.cast_ncard_eq
  have hsk : s.separator.ncard < k := Nat.cast_lt.mp (hms.trans_lt hs)
  have htk : t.separator.ncard < k := Nat.cast_lt.mp (hmt.trans_lt ht)
  have hsum : ((k + k : ℕ) : ℕ∞) ≤ ((s.separator.ncard + t.separator.ncard : ℕ) : ℕ∞) := by
    calc
      ((k + k : ℕ) : ℕ∞) = (k : ℕ∞) + (k : ℕ∞) := by norm_cast
      _ ≤ (s ⊔ t).order + (s ⊓ t).order := add_le_add hnot.1 hnot.2
      _ = s.order + t.order := OrientedSep.order_sup_add_order_inf s t
      _ = ((s.separator.ncard + t.separator.ncard : ℕ) : ℕ∞) := by
        rw [← hms, ← hmt]
        norm_cast
  have hnat : k + k ≤ s.separator.ncard + t.separator.ncard := Nat.cast_le.mp hsum
  omega

@[simp] theorem Iso.image_orientedSepIso_boundedOrderSep (e : G ≃g H) (k : ℕ) :
    e.orientedSepIso '' G.boundedOrderSep k = H.boundedOrderSep k := by
  ext t
  refine ⟨?_, fun ht ↦ ⟨e.symm.orientedSepIso t, by simpa using ht, ?_⟩⟩
  · rintro ⟨s, hs, rfl⟩
    simpa using hs
  · rw [← Iso.orientedSepIso_symm, SepIso.apply_symm_apply]

/-- Restriction of `e.orientedSepIso` to an isomorphism of bounded-order separation systems
`SepSub (G.boundedOrderSep k) _ ≃ SepSub (H.boundedOrderSep k) _`. -/
def Iso.boundedOrderSepIso (e : G ≃g H) (k : ℕ) :
    SepIso (SepSub (G.boundedOrderSep k) (G.isSepClosed_boundedOrderSep k))
      (SepSub (H.boundedOrderSep k) (H.isSepClosed_boundedOrderSep k)) where
  toFun x := ⟨e.orientedSepIso x.val, by simpa using x.mem⟩
  invFun y := ⟨e.symm.orientedSepIso y.val, by simpa using y.mem⟩
  left_inv x := SepSub.ext (show e.symm.orientedSepIso (e.orientedSepIso x.val) = x.val by
    rw [← Iso.orientedSepIso_symm, SepIso.symm_apply_apply])
  right_inv y := SepSub.ext (show e.orientedSepIso (e.symm.orientedSepIso y.val) = y.val by
    rw [← Iso.orientedSepIso_symm, SepIso.apply_symm_apply])
  map_rel_iff' {x y} := map_le_map_iff e.orientedSepIso
  map_sepInv' x := SepSub.ext
    (show e.orientedSepIso (sepInv x.val) = sepInv (e.orientedSepIso x.val) by simp)

@[simp] theorem Iso.val_boundedOrderSepIso (e : G ≃g H) (k : ℕ)
    (x : SepSub (G.boundedOrderSep k) (G.isSepClosed_boundedOrderSep k)) :
    (e.boundedOrderSepIso k x).val = e.orientedSepIso x.val :=
  rfl

@[simp] theorem Iso.boundedOrderSepIso_symm (e : G ≃g H) (k : ℕ) :
    (e.boundedOrderSepIso k).symm = e.symm.boundedOrderSepIso k :=
  SepIso.ext fun _ ↦ rfl

end IsoAndOrder

/-! ### Bridging Canonical `SimpleGraph.IsTangle` to Separation Profiles and Clique Tangles -/

section Tangles

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Canonical equivalence between Robertson–Seymour `G.IsTangle k 𝒯` on `Set V × Set V` and
oriented-separation sets `T ⊆ G.boundedOrderSep k` orienting all order-`< k` separations and
forbidding 3-side graph covers. -/
theorem OrientedSep.preimage_isTangle_iff {k : ℕ} {𝒯 : Set (Set V × Set V)}
    (h𝒯 : ∀ p ∈ 𝒯, G.IsSeparation p.1 p.2) :
    G.IsTangle k 𝒯 ↔
      IsOrientationOn (G.boundedOrderSep k) (OrientedSep.toProd ⁻¹' 𝒯) ∧
        ∀ ⦃s₁ : G.OrientedSep⦄, s₁ ∈ OrientedSep.toProd ⁻¹' 𝒯 →
          ∀ ⦃s₂ : G.OrientedSep⦄, s₂ ∈ OrientedSep.toProd ⁻¹' 𝒯 →
            ∀ ⦃s₃ : G.OrientedSep⦄, s₃ ∈ OrientedSep.toProd ⁻¹' 𝒯 →
              ¬ (s₁.fst ∪ s₂.fst ∪ s₃.fst = Set.univ ∧
                ∀ ⦃u v : V⦄, G.Adj u v →
                  (u ∈ s₁.fst ∧ v ∈ s₁.fst) ∨ (u ∈ s₂.fst ∧ v ∈ s₂.fst) ∨
                    (u ∈ s₃.fst ∧ v ∈ s₃.fst)) := by
  rw [isTangle_iff, isOrientationOn_iff]
  constructor
  · rintro ⟨hmem, hcov, h3⟩
    refine ⟨⟨fun s hs ↦ ?_, fun s hs ↦ ?_, fun s _ _ ⟨hs₁, hs₂⟩ ↦ ?_⟩,
      fun s₁ hs₁ s₂ hs₂ s₃ hs₃ hcover ↦ h3 s₁.toProd hs₁ s₂.toProd hs₂ s₃.toProd hs₃ hcover⟩
    · exact (hmem s.toProd hs).2
    · exact hcov s.fst s.snd s.isSeparation hs
    · have hT : G.IsTangle k 𝒯 := isTangle_iff.mpr ⟨hmem, hcov, h3⟩
      exact hT.not_swap_mem hs₁ hs₂
  · rintro ⟨⟨hsub, hor, _⟩, h3⟩
    refine ⟨fun p hp ↦ ⟨h𝒯 p hp, hsub (a := (h𝒯 p hp).toOrientedSep) (by simpa using hp)⟩,
      fun A B hAB hord ↦ hor hAB.toOrientedSep hord, ?_⟩
    intro p₁ hp₁ p₂ hp₂ p₃ hp₃ hcover
    exact h3 (s₁ := (h𝒯 p₁ hp₁).toOrientedSep) (by simpa using hp₁)
      (s₂ := (h𝒯 p₂ hp₂).toOrientedSep) (by simpa using hp₂)
      (s₃ := (h𝒯 p₃ hp₃).toOrientedSep) (by simpa using hp₃) hcover

/-- Every canonical graph `k`-tangle `G.IsTangle k 𝒯` restricts via `OrientedSep.toProd ⁻¹' 𝒯` to
an orientation of `G.boundedOrderSep k`. -/
theorem IsTangle.isOrientationOn_orientedSep {k : ℕ} {𝒯 : Set (Set V × Set V)}
    (hT : G.IsTangle k 𝒯) :
    IsOrientationOn (G.boundedOrderSep k) (OrientedSep.toProd ⁻¹' 𝒯) :=
  ((OrientedSep.preimage_isTangle_iff fun _ hp ↦ (hT.1 _ hp).1).mp hT).1

/-- Every canonical graph `k`-tangle `G.IsTangle k 𝒯` induces a separation profile
`OrientedSep.toProd ⁻¹' 𝒯` of `G.boundedOrderSep k` inside the universe `G.OrientedSep`. -/
theorem IsTangle.isProfileOn_orientedSep {k : ℕ} {𝒯 : Set (Set V × Set V)}
    (hT : G.IsTangle k 𝒯) :
    IsProfileOn (G.boundedOrderSep k) (OrientedSep.toProd ⁻¹' 𝒯) := by
  have hpre := (OrientedSep.preimage_isTangle_iff fun _ hp ↦ (hT.1 _ hp).1).mp hT
  rw [isProfileOn_iff]
  refine ⟨hpre.1, isConsistent_iff.mpr fun ⦃s₁ s₂⦄ hs₁ hs₂ hle ↦ ?_,
    hasProfileProperty_iff.mpr fun ⦃s₁ s₂⦄ hs₁ hs₂ hmem ↦ ?_⟩
  · have hsub : s₁.snd ⊆ s₂.fst := (OrientedSep.le_iff.mp hle).1
    refine False.elim (hpre.2 hs₁ hs₂ hs₂ ⟨?_, fun u v hadj ↦ ?_⟩)
    · ext x
      simp only [Set.mem_union, Set.mem_univ, iff_true]
      exact (s₁.mem_fst_or_snd x).elim (fun h ↦ Or.inl (Or.inl h))
        fun h ↦ Or.inl (Or.inr (hsub h))
    · exact (s₁.adj_mem_fst_or_snd hadj).elim Or.inl
        fun h ↦ Or.inr (Or.inl ⟨hsub h.1, hsub h.2⟩)
  · refine hpre.2 hs₁ hs₂ hmem ⟨?_, fun u v hadj ↦ ?_⟩
    · ext x
      simp only [Set.mem_union, OrientedSep.fst_inf, OrientedSep.fst_sepInv, Set.mem_inter_iff,
        Set.mem_univ, iff_true]
      have h₁ := s₁.mem_fst_or_snd x
      have h₂ := s₂.mem_fst_or_snd x
      tauto
    · simp only [OrientedSep.fst_inf, OrientedSep.fst_sepInv, Set.mem_inter_iff]
      have h₁ := s₁.adj_mem_fst_or_snd hadj
      have h₂ := s₂.adj_mem_fst_or_snd hadj
      tauto

private lemma isTangle_sepMap_image (e : G ≃g H) {k : ℕ} {𝒯 : Set (Set V × Set V)}
    (hT : G.IsTangle k 𝒯) : H.IsTangle k (sepMap e '' 𝒯) := by
  rw [isTangle_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨hsep, hord⟩ := hT.1 p hp
    refine ⟨hsep.sepMap e, ?_⟩
    rwa [sepMap_encard_inter]
  · intro A B hAB hord
    have hpre : G.IsSeparation (sepMap e.symm (A, B)).1 (sepMap e.symm (A, B)).2 :=
      hAB.sepMap e.symm
    have hord' : ((sepMap e.symm (A, B)).1 ∩ (sepMap e.symm (A, B)).2).encard < k := by
      rwa [sepMap_encard_inter]
    rcases hT.2.1 _ _ hpre hord' with h | h
    · exact Or.inl ⟨sepMap e.symm (A, B), h, sepMap_apply_symm e (A, B)⟩
    · refine Or.inr ⟨(sepMap e.symm (A, B)).swap, h, ?_⟩
      rw [sepMap_swap, sepMap_apply_symm]
      rfl
  · rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ _ ⟨p₃, hp₃, rfl⟩ ⟨hcov, hedg⟩
    refine hT.2.2 p₁ hp₁ p₂ hp₂ p₃ hp₃ ⟨?_, fun u v hadj ↦ ?_⟩
    · ext x
      simp only [Set.mem_union, Set.mem_univ, iff_true]
      have hx : e x ∈ (sepMap e p₁).1 ∪ (sepMap e p₂).1 ∪ (sepMap e p₃).1 :=
        hcov.symm ▸ Set.mem_univ (e x)
      simpa only [sepMap_fst, Set.mem_union, e.injective.mem_set_image] using hx
    · have he := hedg (e.map_adj_iff.mpr hadj)
      simpa only [sepMap_fst, e.injective.mem_set_image] using he

/-- Graph isomorphisms preserve and reflect canonical `SimpleGraph.IsTangle` predicates under
`SimpleGraph.sepMap`. -/
theorem Iso.isTangle_sepMap_image_iff (e : G ≃g H) {k : ℕ} {𝒯 : Set (Set V × Set V)} :
    H.IsTangle k (sepMap e '' 𝒯) ↔ G.IsTangle k 𝒯 := by
  refine ⟨fun h ↦ ?_, isTangle_sepMap_image e⟩
  have hpre : sepMap e.symm '' (sepMap e '' 𝒯) = 𝒯 := by
    ext p
    refine ⟨?_, fun hp ↦ ⟨sepMap e p, ⟨p, hp, rfl⟩, sepMap_symm_apply e p⟩⟩
    rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    rwa [sepMap_symm_apply]
  exact hpre ▸ isTangle_sepMap_image e.symm h

/-- Transporting a canonical `𝒯 : Set (Set V × Set V)` via `sepMap e` commutes with pulling back
to `G.OrientedSep` via `e.orientedSepIso`. -/
@[simp] theorem Iso.preimage_toProd_sepMap_image (e : G ≃g H) (𝒯 : Set (Set V × Set V)) :
    OrientedSep.toProd ⁻¹' (sepMap e '' 𝒯) = e.orientedSepIso '' (OrientedSep.toProd ⁻¹' 𝒯) := by
  ext t
  refine ⟨?_, ?_⟩
  · rintro ⟨p, hp, hp_eq⟩
    refine ⟨e.symm.orientedSepIso t, ?_, ?_⟩
    · have hp' : (e.symm.orientedSepIso t).toProd = p := by
        calc
          (e.symm.orientedSepIso t).toProd = sepMap e.symm t.toProd := rfl
          _ = sepMap e.symm (sepMap e p) := by rw [hp_eq]
          _ = p := sepMap_symm_apply e p
      change (e.symm.orientedSepIso t).toProd ∈ 𝒯
      rwa [hp']
    · rw [← Iso.orientedSepIso_symm, SepIso.apply_symm_apply]
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s.toProd, hs, rfl⟩

/-- Every clique `C` of `G` is contained either in `A` or in `B` for any graph separation
`G.IsSeparation A B`. -/
theorem IsClique.subset_left_or_subset_right {C : Set V} (hcl : G.IsClique C)
    {A B : Set V} (hsep : G.IsSeparation A B) : C ⊆ A ∨ C ⊆ B := by
  by_contra! hnot
  simp only [Set.not_subset] at hnot
  obtain ⟨⟨u, huC, hu_not_A⟩, ⟨v, hvC, hv_not_B⟩⟩ := hnot
  have huB : u ∈ B := (hsep.mem_left_or_right u).resolve_left hu_not_A
  have hvA : v ∈ A := (hsep.mem_left_or_right v).resolve_right hv_not_B
  have hne : v ≠ u := fun hEq ↦ hu_not_A (hEq ▸ hvA)
  exact hsep.2 ⟨hvA, hv_not_B⟩ ⟨huB, hu_not_A⟩ (hcl hvC huC hne)

/-- Every clique `C` of `G` is contained either in `s.fst` or in `s.snd` of any
`s : G.OrientedSep`. -/
theorem IsClique.subset_fst_or_subset_snd {C : Set V} (hcl : G.IsClique C) (s : G.OrientedSep) :
    C ⊆ s.fst ∨ C ⊆ s.snd :=
  hcl.subset_left_or_subset_right s.isSeparation

/-- The canonical pair-set tangle `{p : Set V × Set V | G.IsSeparation p.1 p.2 ∧ (p.1 ∩ p.2).encard
< k ∧ C ⊆ p.2}` of separations of order `< k` orienting toward a vertex subset `C`. -/
def cliqueTangle (G : SimpleGraph V) (k : ℕ) (C : Set V) : Set (Set V × Set V) :=
  {p : Set V × Set V | G.IsSeparation p.1 p.2 ∧ (p.1 ∩ p.2).encard < k ∧ C ⊆ p.2}

theorem cliqueTangle_def (G : SimpleGraph V) (k : ℕ) (C : Set V) :
    G.cliqueTangle k C =
      {p : Set V × Set V | G.IsSeparation p.1 p.2 ∧ (p.1 ∩ p.2).encard < k ∧ C ⊆ p.2} :=
  rfl

@[simp, grind =] theorem mem_cliqueTangle_iff {k : ℕ} {C : Set V} {p : Set V × Set V} :
    p ∈ G.cliqueTangle k C ↔ G.IsSeparation p.1 p.2 ∧ (p.1 ∩ p.2).encard < k ∧ C ⊆ p.2 :=
  Iff.rfl

/-- Membership characterization for pulling back `G.cliqueTangle k C` along
`OrientedSep.toProd`. -/
theorem OrientedSep.mem_preimage_cliqueTangle_iff {k : ℕ} {C : Set V} {s : G.OrientedSep} :
    s ∈ OrientedSep.toProd ⁻¹' (G.cliqueTangle k C) ↔ s ∈ G.boundedOrderSep k ∧ C ⊆ s.snd :=
  ⟨fun h ↦ ⟨h.2.1, h.2.2⟩, fun ⟨hs, hC⟩ ↦ ⟨s.isSeparation, hs, hC⟩⟩

@[simp] theorem Iso.image_sepMap_cliqueTangle (e : G ≃g H) (k : ℕ) (C : Set V) :
    sepMap e '' G.cliqueTangle k C = H.cliqueTangle k (e '' C) := by
  ext q
  refine ⟨?_, fun hq ↦ ⟨sepMap e.symm q, ?_, sepMap_apply_symm e q⟩⟩
  · rintro ⟨p, ⟨hp, hord, hC⟩, rfl⟩
    refine ⟨hp.sepMap e, ?_, Set.image_mono hC⟩
    rwa [sepMap_encard_inter]
  · refine ⟨hq.1.sepMap e.symm, ?_, fun c hc ↦ ?_⟩
    · rw [sepMap_encard_inter]
      exact hq.2.1
    · exact ⟨e c, hq.2.2 ⟨c, hc, rfl⟩, e.symm_apply_apply c⟩

@[simp] theorem Iso.image_orientedSepIso_cliqueTangle (e : G ≃g H) (k : ℕ) (C : Set V) :
    e.orientedSepIso '' (OrientedSep.toProd ⁻¹' (G.cliqueTangle k C)) =
      OrientedSep.toProd ⁻¹' (H.cliqueTangle k (e '' C)) := by
  rw [← Iso.preimage_toProd_sepMap_image, Iso.image_sepMap_cliqueTangle]

/-- For `1 ≤ k`, every finite clique `C` of `G` with `3 * (k - 1) < C.ncard` induces a canonical
Robertson–Seymour `k`-tangle `G.IsTangle k (G.cliqueTangle k C)`. -/
theorem isTangle_cliqueTangle {k : ℕ} (hk : 1 ≤ k) {C : Set V} (hfin : C.Finite)
    (hcl : G.IsClique C) (hcard : 3 * (k - 1) < C.ncard) :
    G.IsTangle k (G.cliqueTangle k C) := by
  have order_le : ∀ {A B : Set V}, (A ∩ B).encard < (k : ℕ∞) →
      (A ∩ B).encard ≤ (k - 1 : ℕ) := fun {A B} h ↦ by
    rw [← Nat.sub_add_cancel hk, Nat.cast_add, Nat.cast_one] at h
    exact (ENat.lt_add_one_iff (ENat.natCast_ne_top _)).mp h
  have bound_inter : ∀ {p : Set V × Set V}, p ∈ G.cliqueTangle k C →
      (C ∩ p.1).encard ≤ (k - 1 : ℕ) := fun {p} hp ↦ by
    have hsub : C ∩ p.1 ⊆ p.1 ∩ p.2 := fun x hx ↦ ⟨hx.2, hp.2.2 hx.1⟩
    exact (Set.encard_mono hsub).trans (order_le hp.2.1)
  rw [isTangle_iff]
  refine ⟨fun _ hp ↦ ⟨hp.1, hp.2.1⟩, fun A B hAB hord ↦ ?_,
    fun p₁ hp₁ p₂ hp₂ p₃ hp₃ ⟨hcov, _⟩ ↦ ?_⟩
  · exact (hcl.subset_left_or_subset_right hAB).elim
      (fun hCA ↦ Or.inr ⟨hAB.symm, by simpa [Set.inter_comm] using hord, hCA⟩)
      fun hCB ↦ Or.inl ⟨hAB, hord, hCB⟩
  · have hCcov : C ⊆ (C ∩ p₁.1) ∪ (C ∩ p₂.1) ∪ (C ∩ p₃.1) := fun x hxC ↦ by
      have hx : x ∈ p₁.1 ∪ p₂.1 ∪ p₃.1 := hcov.symm ▸ Set.mem_univ x
      rcases hx with (hx | hx) | hx
      · exact Or.inl (Or.inl ⟨hxC, hx⟩)
      · exact Or.inl (Or.inr ⟨hxC, hx⟩)
      · exact Or.inr ⟨hxC, hx⟩
    have hle : (C.ncard : ℕ∞) ≤ ((3 * (k - 1) : ℕ) : ℕ∞) := by
      calc
        (C.ncard : ℕ∞) = C.encard := hfin.cast_ncard_eq
        _ ≤ ((C ∩ p₁.1) ∪ (C ∩ p₂.1) ∪ (C ∩ p₃.1)).encard := Set.encard_mono hCcov
        _ ≤ ((C ∩ p₁.1) ∪ (C ∩ p₂.1)).encard + (C ∩ p₃.1).encard := Set.encard_union_le _ _
        _ ≤ (C ∩ p₁.1).encard + (C ∩ p₂.1).encard + (C ∩ p₃.1).encard :=
          add_le_add_left (Set.encard_union_le _ _) _
        _ ≤ (k - 1 : ℕ) + (k - 1 : ℕ) + (k - 1 : ℕ) :=
          add_le_add (add_le_add (bound_inter hp₁) (bound_inter hp₂)) (bound_inter hp₃)
        _ = ((3 * (k - 1) : ℕ) : ℕ∞) := by
          norm_cast
          omega
    exact hcard.not_ge (Nat.cast_le.mp hle)

/-- Two large finite cliques `C₁, C₂` separated by `s ∈ G.boundedOrderSep k` (`C₁ ⊆ s.fst` and
`C₂ ⊆ s.snd`) induce distinct canonical `k`-tangles distinguished both in
`SimpleGraph.DistinguishesTangles` and via `Separation.Distinguishes` on
`OrientedSep.toProd ⁻¹'`. -/
theorem distinguishes_orientedSep_cliqueTangle_of_subset {k : ℕ} (hk : 1 ≤ k) {C₁ C₂ : Set V}
    (hfin₁ : C₁.Finite) (hcl₁ : G.IsClique C₁) (hcard₁ : 3 * (k - 1) < C₁.ncard)
    (hfin₂ : C₂.Finite) (hcl₂ : G.IsClique C₂) (hcard₂ : 3 * (k - 1) < C₂.ncard)
    {s : G.OrientedSep} (hs : s ∈ G.boundedOrderSep k) (hC₁ : C₁ ⊆ s.fst) (hC₂ : C₂ ⊆ s.snd) :
    G.cliqueTangle k C₁ ≠ G.cliqueTangle k C₂ ∧
      DistinguishesTangles s.fst s.snd (G.cliqueTangle k C₂) (G.cliqueTangle k C₁) ∧
      Distinguishes (UnorientedSep.mk s) (OrientedSep.toProd ⁻¹' (G.cliqueTangle k C₂))
        (OrientedSep.toProd ⁻¹' (G.cliqueTangle k C₁)) := by
  have hT₁ := isTangle_cliqueTangle hk hfin₁ hcl₁ hcard₁
  have hT₂ := isTangle_cliqueTangle hk hfin₂ hcl₂ hcard₂
  have hs₂ : s ∈ OrientedSep.toProd ⁻¹' (G.cliqueTangle k C₂) := ⟨s.isSeparation, hs, hC₂⟩
  have hord_inv : ((s.snd, s.fst).1 ∩ (s.snd, s.fst).2).encard < k :=
    isSepClosed_boundedOrderSep G k hs
  have hinv₁_prod : (s.snd, s.fst) ∈ G.cliqueTangle k C₁ :=
    ⟨s.isSeparation.symm, hord_inv, hC₁⟩
  have hinv₁ : sepInv s ∈ OrientedSep.toProd ⁻¹' (G.cliqueTangle k C₁) := hinv₁_prod
  have hne : s ≠ sepInv s := hT₂.isProfileOn_orientedSep.ne_sepInv hs₂
  have hs_not₁ : s.toProd ∉ G.cliqueTangle k C₁ := fun hm ↦ hT₁.not_swap_mem hm hinv₁_prod
  refine ⟨fun hEq ↦ hs_not₁ (hEq ▸ hs₂), Or.inl ⟨hs₂, hinv₁_prod⟩,
    distinguishes_iff.mpr ⟨s, UnorientedSep.mem_mk_self s, hs₂, hinv₁, hne⟩⟩

/-- Canonical `SimpleGraph.DistinguishesTangles` form for two large finite cliques separated by
`G.IsSeparation A B` of order `< k`. -/
theorem distinguishesTangles_cliqueTangle_of_subset {k : ℕ} (hk : 1 ≤ k) {C₁ C₂ : Set V}
    (hfin₁ : C₁.Finite) (hcl₁ : G.IsClique C₁) (hcard₁ : 3 * (k - 1) < C₁.ncard)
    (hfin₂ : C₂.Finite) (hcl₂ : G.IsClique C₂) (hcard₂ : 3 * (k - 1) < C₂.ncard)
    {A B : Set V} (hAB : G.IsSeparation A B) (hord : (A ∩ B).encard < k)
    (hC₁ : C₁ ⊆ A) (hC₂ : C₂ ⊆ B) :
    G.cliqueTangle k C₁ ≠ G.cliqueTangle k C₂ ∧
      DistinguishesTangles A B (G.cliqueTangle k C₂) (G.cliqueTangle k C₁) :=
  let res := distinguishes_orientedSep_cliqueTangle_of_subset hk hfin₁ hcl₁ hcard₁ hfin₂ hcl₂
    hcard₂ (s := hAB.toOrientedSep) hord hC₁ hC₂
  ⟨res.1, res.2.1⟩

end Tangles

end SimpleGraph
