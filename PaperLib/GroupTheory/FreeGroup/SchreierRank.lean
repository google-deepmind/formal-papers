module

public import Mathlib.GroupTheory.FreeGroup.GeneratorEquiv
public import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
public import Mathlib.GroupTheory.Schreier

import TauCeti.GroupTheory.FreeGroup.Rank

/-!
# Free Group Rank, Free Groupoid Spanning Trees, and Schreier's Rank Formula

 Building on `TauCeti`'s `FreeGroupBasis.fg_iff_finite` and `FreeGroupBasis.rank_eq_nat_card`, this
module identifies `Group.rank G` with `Nat.card (IsFreeGroup.Generators G)` for any finitely
generated free group $G$, defines the natural-number and integer reduced ranks `Group.reducedRank`
and `Group.reducedRankInt`, develops spanning-arborescence edge bijections and explicit non-tree
loop `FreeGroupBasis` constructions for connected free groupoids
(`IsFreeGroupoid.SpanningTree.endBasis`, `IsFreeGroupoid.endBasisOfConnected`, and the Euler
characteristic identity `IsFreeGroupoid.rank_end_add_card_eq`), and proves **Schreier's Exact
Rank Formula** for finite-index
subgroups $H \le G$ of finitely generated free groups:
\[
  \mathrm{rank}(H) + [G : H] = [G : H]\,\mathrm{rank}(G) + 1, \qquad
  \mathrm{reducedRankInt}(H) = [G : H]\,\mathrm{reducedRankInt}(G),
\]
together with $\mathrm{rank}(H) = [G : H]\,\mathrm{reducedRank}(G) + 1$ when
$1 \le \mathrm{rank}(G)$
and a concrete index-$2$, rank-$3$ subgroup witness in `FreeGroup (Fin 2)`.

## Main declarations

* `FreeGroupBasis.equivGenerators`, `IsFreeGroup.finite_generators`,
  `IsFreeGroup.rank_eq_card_generators`, `Group.reducedRank`, `Group.reducedRankInt`,
  `FreeGroup.rank_eq_card`: generator cardinality and reduced rank invariants on `Group.rank`.
* `Quiver.Arborescence.totalEquivNeRoot`,
  `Quiver.Arborescence.wideSubquiverSymmetrifyTotalEquiv`,
  `Quiver.Arborescence.wideSubquiverSymmetrifyEquivNeRoot`,
  `Quiver.Arborescence.card_wideSubquiverSymmetrify_add_one`: bijections between arborescence edges
  and non-root vertices, and the spanning-arborescence edge count $|E(T)| + 1 = |W|$.
* `IsFreeGroupoid.SpanningTree.endBasis`, `IsFreeGroupoid.endBasisOfConnected`,
  `IsFreeGroupoid.instFGEndOfConnected`, `IsFreeGroupoid.rank_end_add_card_eq`: explicit
  `FreeGroupBasis` of vertex automorphism groups from non-tree generating arrows and the free
  groupoid Euler characteristic formula.
* `ActionCategory.totalGeneratorsEquivProd`, `IsFreeGroup.rank_subgroup_add_index_eq`,
  `IsFreeGroup.reducedRankInt_subgroup_eq`, `IsFreeGroup.rank_subgroup_eq_of_pos`,
  `FreeGroup.evenLengthSubgroup`, `FreeGroup.rank_evenLengthSubgroup_finTwo`: Schreier's rank
  formulas for finite-index subgroups of finitely generated free groups and a concrete index-$2$,
  rank-$3$ witness on `FreeGroup (Fin 2)`.

## References

* Valeriy G. Bardakov, Mikhail V. Neshchadim, Manoj K. Yadav, *Symmetric skew braces and brace
  systems*, arXiv:2204.12247 (2022) (source licensed under CC BY 4.0).
-/

public section

universe u

section ReducedRankAndBasis

namespace Group

/-- Truncated natural-number reduced rank $\overline{\mathrm{r}}(G) = \mathrm{rank}(G) - 1$ of a
finitely generated group $G$. -/
noncomputable def reducedRank (G : Type*) [Group G] [Group.FG G] : ℕ :=
  Group.rank G - 1

/-- Definitional unfolding of `Group.reducedRank`. -/
theorem reducedRank_def (G : Type*) [Group G] [Group.FG G] :
    Group.reducedRank G = Group.rank G - 1 := by
  rw [reducedRank]

/-- Integer reduced rank $\overline{\mathrm{r}}_{\mathbb{Z}}(G) = \mathrm{rank}(G) - 1 \in
\mathbb{Z}$ of a finitely generated group $G$. -/
noncomputable def reducedRankInt (G : Type*) [Group G] [Group.FG G] : ℤ :=
  (Group.rank G : ℤ) - 1

/-- Definitional unfolding of `Group.reducedRankInt`. -/
theorem reducedRankInt_def (G : Type*) [Group G] [Group.FG G] :
    Group.reducedRankInt G = (Group.rank G : ℤ) - 1 := by
  rw [reducedRankInt]

/-- When $1 \le \mathrm{rank}(G)$, `Group.rank G = Group.reducedRank G + 1`. -/
theorem rank_eq_reducedRank_add_one {G : Type*} [Group G] [Group.FG G] (h : 1 ≤ Group.rank G) :
    Group.rank G = Group.reducedRank G + 1 := by
  rw [reducedRank]
  omega

/-- When $1 \le \mathrm{rank}(G)$, `Group.reducedRankInt G` agrees with
`(Group.reducedRank G : ℤ)`. -/
theorem reducedRankInt_eq_natCast_reducedRank {G : Type*} [Group G] [Group.FG G]
    (h : 1 ≤ Group.rank G) :
    Group.reducedRankInt G = (Group.reducedRank G : ℤ) := by
  rw [reducedRankInt, reducedRank, Nat.cast_sub h, Nat.cast_one]

/-- Isomorphic finitely generated groups have equal `Group.reducedRank`. -/
theorem reducedRank_congr {G H : Type*} [Group G] [Group H] [Group.FG G] [Group.FG H]
    (e : G ≃* H) : Group.reducedRank G = Group.reducedRank H := by
  rw [reducedRank, reducedRank, Group.rank_congr e]

/-- Isomorphic finitely generated groups have equal `Group.reducedRankInt`. -/
theorem reducedRankInt_congr {G H : Type*} [Group G] [Group H] [Group.FG G] [Group.FG H]
    (e : G ≃* H) : Group.reducedRankInt G = Group.reducedRankInt H := by
  rw [reducedRankInt, reducedRankInt, Group.rank_congr e]

end Group

namespace FreeGroupBasis

/-- Any `FreeGroupBasis` of a free group $G$ indexed by $\iota$ induces a canonical bijection
$\iota \simeq \mathrm{IsFreeGroup.Generators}\,G$. -/
noncomputable def equivGenerators {G ι : Type*} [Group G] [IsFreeGroup G]
    (b : FreeGroupBasis ι G) : ι ≃ IsFreeGroup.Generators G :=
  Equiv.ofFreeGroupEquiv (b.repr.symm.trans (IsFreeGroup.toFreeGroup G))

/-- Definitional unfolding of `FreeGroupBasis.equivGenerators`. -/
theorem equivGenerators_def {G ι : Type*} [Group G] [IsFreeGroup G] (b : FreeGroupBasis ι G) :
    b.equivGenerators = Equiv.ofFreeGroupEquiv (b.repr.symm.trans (IsFreeGroup.toFreeGroup G)) := by
  rw [equivGenerators]

/-- Evaluation of `FreeGroupBasis.equivGenerators` on a basis index `i`. -/
@[simp, grind =]
theorem equivGenerators_apply {G ι : Type*} [Group G] [IsFreeGroup G]
    (b : FreeGroupBasis ι G) (i : ι) :
    b.equivGenerators i =
      Equiv.ofFreeGroupEquiv (b.repr.symm.trans (IsFreeGroup.toFreeGroup G)) i := by
  rw [equivGenerators]

/-- Evaluation of `(FreeGroupBasis.equivGenerators b).symm` on a canonical generator `x`. -/
@[simp, grind =]
theorem equivGenerators_symm_apply {G ι : Type*} [Group G] [IsFreeGroup G]
    (b : FreeGroupBasis ι G) (x : IsFreeGroup.Generators G) :
    b.equivGenerators.symm x =
      (Equiv.ofFreeGroupEquiv (b.repr.symm.trans (IsFreeGroup.toFreeGroup G))).symm x := by
  rw [equivGenerators]

/-- Natural-number reduced rank of a finitely generated group with basis `b : FreeGroupBasis ι H`
equals `Nat.card ι - 1`. -/
theorem reducedRank_eq_nat_card_sub_one {H ι : Type*} [Group H] [Group.FG H]
    (b : FreeGroupBasis ι H) :
    Group.reducedRank H = Nat.card ι - 1 := by
  rw [Group.reducedRank_def, b.rank_eq_nat_card]

/-- Integer reduced rank of a finitely generated group with basis `b : FreeGroupBasis ι H` equals
`(Nat.card ι : ℤ) - 1`. -/
theorem reducedRankInt_eq_nat_card_sub_one {H ι : Type*} [Group H] [Group.FG H]
    (b : FreeGroupBasis ι H) :
    Group.reducedRankInt H = (Nat.card ι : ℤ) - 1 := by
  rw [Group.reducedRankInt_def, b.rank_eq_nat_card]

end FreeGroupBasis

namespace IsFreeGroup

/-- For a finitely generated free group $G$, `IsFreeGroup.Generators G` is finite. -/
theorem finite_generators {G : Type*} [Group G] [IsFreeGroup G] [Group.FG G] :
    Finite (Generators G) :=
  (basis G).finite_of_fg

/-- The minimum number of generators `Group.rank G` of a finitely generated free group $G$ equals
the cardinality of `IsFreeGroup.Generators G`. -/
theorem rank_eq_card_generators (G : Type*) [Group G] [IsFreeGroup G] [Group.FG G] :
    Group.rank G = Nat.card (Generators G) :=
  (basis G).rank_eq_nat_card

end IsFreeGroup

namespace FreeGroup

/-- The rank `Group.rank (FreeGroup α)` over a finite alphabet $\alpha$ equals `Nat.card α`. -/
@[simp]
theorem rank_eq_card (α : Type*) [Finite α] :
    Group.rank (FreeGroup α) = Nat.card α :=
  (FreeGroupBasis.ofFreeGroup α).rank_eq_nat_card

/-- The natural-number reduced rank of `FreeGroup α` over a finite alphabet $\alpha$ equals
`Nat.card α - 1`. -/
@[simp]
theorem reducedRank_eq_card_sub_one (α : Type*) [Finite α] :
    Group.reducedRank (FreeGroup α) = Nat.card α - 1 :=
  (FreeGroupBasis.ofFreeGroup α).reducedRank_eq_nat_card_sub_one

/-- The integer reduced rank of `FreeGroup α` over a finite alphabet $\alpha$ equals
`(Nat.card α : ℤ) - 1`. -/
@[simp]
theorem reducedRankInt_eq_card_sub_one (α : Type*) [Finite α] :
    Group.reducedRankInt (FreeGroup α) = (Nat.card α : ℤ) - 1 :=
  (FreeGroupBasis.ofFreeGroup α).reducedRankInt_eq_nat_card_sub_one

end FreeGroup

end ReducedRankAndBasis

section ArborescenceBijections

open Quiver

namespace Quiver.Arborescence

variable {V : Type*} [Quiver V]

/-- Extract the final arrow of a non-empty path from $r$ to $b$ as an element of
`Quiver.Total V`. -/
def lastTotalOfPath {r : V} : ∀ {b : V}, Path r b → b ≠ r → Total V
  | _, Path.nil, h => (h rfl).elim
  | _, Path.cons _ f, _ => ⟨_, _, f⟩

/-- The target vertex of `lastTotalOfPath p hb` is `b`. -/
@[simp, grind =]
theorem lastTotalOfPath_right {r b : V} (p : Path r b) (hb : b ≠ r) :
    (lastTotalOfPath p hb).right = b := by
  cases p with
  | nil => exact (hb rfl).elim
  | cons _ _ => rfl

variable [Arborescence V]

/-- In an arborescence, no arrow has `Quiver.root V` as its target. -/
theorem not_hom_root {a : V} (f : a ⟶ Quiver.root V) : False := by
  let p : Path (Quiver.root V) a := default
  have hlen := congrArg Path.length (Subsingleton.elim (p.cons f) Path.nil)
  simp at hlen

/-- An arborescence contains no pair of opposing arrows between two vertices. -/
theorem not_hom_symm {a b : V} (f : a ⟶ b) (g : b ⟶ a) : False := by
  let p : Path (Quiver.root V) a := default
  have hlen := congrArg Path.length (Subsingleton.elim ((p.cons f).cons g) p)
  simp only [Path.length_cons] at hlen
  omega

variable (V) in
/-- Bijection between directed arrows `Quiver.Total V` of an arborescence $V$ and non-root
vertices `{ v : V // v ≠ Quiver.root V }`. -/
noncomputable def totalEquivNeRoot : Total V ≃ { v : V // v ≠ Quiver.root V } where
  toFun e := ⟨e.right, fun h ↦ not_hom_root (h ▸ e.hom)⟩
  invFun v := lastTotalOfPath (default : Path (Quiver.root V) v.val) v.property
  left_inv := fun ⟨a, b, f⟩ ↦ by
    have hpath : (default : Path (Quiver.root V) b) = (default : Path (Quiver.root V) a).cons f :=
      Subsingleton.elim _ _
    dsimp only
    generalize_proofs hb
    rw [hpath]
    rfl
  right_inv v := Subtype.ext (lastTotalOfPath_right _ v.property)

/-- Underlying vertex value of `Quiver.Arborescence.totalEquivNeRoot V e`. -/
@[simp, grind =]
theorem totalEquivNeRoot_apply_coe (e : Total V) :
    ((totalEquivNeRoot V e : { v : V // v ≠ Quiver.root V }) : V) = e.right := by
  rw [totalEquivNeRoot]; rfl

/-- Evaluation of `(Quiver.Arborescence.totalEquivNeRoot V).symm` on a non-root vertex `v`. -/
@[simp, grind =]
theorem totalEquivNeRoot_symm_apply (v : { v : V // v ≠ Quiver.root V }) :
    (totalEquivNeRoot V).symm v =
      lastTotalOfPath (default : Path (Quiver.root V) v.val) v.property := by
  rw [totalEquivNeRoot]; rfl

end Quiver.Arborescence

namespace Quiver.Arborescence

variable {W : Type*} [Quiver W] (T : WideSubquiver (Symmetrify W)) [Arborescence T]

/-- Map a directed arrow of an arborescence $T$ in `Symmetrify W` to its underlying undirected
edge. -/
def wideSubquiverSymmetrifyOfTotal :
    Total T → wideSubquiverEquivSetTotal (wideSubquiverSymmetrify T)
  | ⟨a, b, ⟨Sum.inl e, h⟩⟩ => ⟨⟨a, b, e⟩, Or.inl h⟩
  | ⟨a, b, ⟨Sum.inr e, h⟩⟩ => ⟨⟨b, a, e⟩, Or.inr h⟩

/-- Map an undirected tree edge of $T$ to its unique directed arrow in `Quiver.Total T`. -/
noncomputable def totalOfWideSubquiverSymmetrify
    (y : wideSubquiverEquivSetTotal (wideSubquiverSymmetrify T)) : Total T := by
  classical
  exact if h₁ : Sum.inl y.val.hom ∈ T y.val.left y.val.right then
    ⟨y.val.left, y.val.right, ⟨Sum.inl y.val.hom, h₁⟩⟩
  else
    ⟨y.val.right, y.val.left, ⟨Sum.inr y.val.hom, y.property.resolve_left h₁⟩⟩

/-- Canonical bijection between undirected edges of $T$ and directed arrows `Quiver.Total T`. -/
noncomputable def wideSubquiverSymmetrifyTotalEquiv :
    wideSubquiverEquivSetTotal (wideSubquiverSymmetrify T) ≃ Total T where
  toFun := totalOfWideSubquiverSymmetrify T
  invFun := wideSubquiverSymmetrifyOfTotal T
  left_inv y := by
    rcases y with ⟨⟨_, _, _⟩, _⟩
    dsimp [totalOfWideSubquiverSymmetrify]
    split_ifs <;> rfl
  right_inv x := by
    rcases x with ⟨a, b, ⟨e | e, h⟩⟩
    · dsimp [wideSubquiverSymmetrifyOfTotal, totalOfWideSubquiverSymmetrify]
      split_ifs with h₁
      · rfl
      · exact False.elim (h₁ h)
    · dsimp [wideSubquiverSymmetrifyOfTotal, totalOfWideSubquiverSymmetrify]
      split_ifs with h₁
      · exact False.elim
          (not_hom_symm (V := T) (a := b) (b := a) (Subtype.mk (Sum.inl e) h₁)
            (Subtype.mk (Sum.inr e) h))
      · rfl

/-- Left-inverse cancellation for `totalOfWideSubquiverSymmetrify` and
`wideSubquiverSymmetrifyOfTotal`. -/
@[simp, grind =]
theorem totalOfWideSubquiverSymmetrify_wideSubquiverSymmetrifyOfTotal (x : Total T) :
    totalOfWideSubquiverSymmetrify T (wideSubquiverSymmetrifyOfTotal T x) = x :=
  (wideSubquiverSymmetrifyTotalEquiv T).right_inv x

/-- Right-inverse cancellation for `wideSubquiverSymmetrifyOfTotal` and
`totalOfWideSubquiverSymmetrify`. -/
@[simp, grind =]
theorem wideSubquiverSymmetrifyOfTotal_totalOfWideSubquiverSymmetrify
    (y : wideSubquiverEquivSetTotal (wideSubquiverSymmetrify T)) :
    wideSubquiverSymmetrifyOfTotal T (totalOfWideSubquiverSymmetrify T y) = y :=
  (wideSubquiverSymmetrifyTotalEquiv T).left_inv y

/-- Forward application of `Quiver.Arborescence.wideSubquiverSymmetrifyTotalEquiv`. -/
@[simp, grind =]
theorem wideSubquiverSymmetrifyTotalEquiv_apply
    (y : wideSubquiverEquivSetTotal (wideSubquiverSymmetrify T)) :
    wideSubquiverSymmetrifyTotalEquiv T y = totalOfWideSubquiverSymmetrify T y := by
  rw [wideSubquiverSymmetrifyTotalEquiv]; rfl

/-- Inverse application of `Quiver.Arborescence.wideSubquiverSymmetrifyTotalEquiv`. -/
@[simp, grind =]
theorem wideSubquiverSymmetrifyTotalEquiv_symm_apply (x : Total T) :
    (wideSubquiverSymmetrifyTotalEquiv T).symm x = wideSubquiverSymmetrifyOfTotal T x := by
  rw [wideSubquiverSymmetrifyTotalEquiv]; rfl

/-- Bijection between the undirected edges of a spanning arborescence $T$ and non-root vertices of
$W$ relative to `Quiver.root T`. -/
noncomputable def wideSubquiverSymmetrifyEquivNeRoot :
    wideSubquiverEquivSetTotal (wideSubquiverSymmetrify T) ≃
      { v : W // v ≠ (Quiver.root T : W) } :=
  (wideSubquiverSymmetrifyTotalEquiv T).trans (totalEquivNeRoot T)

/-- Underlying vertex value of `Quiver.Arborescence.wideSubquiverSymmetrifyEquivNeRoot T y`. -/
@[simp, grind =]
theorem wideSubquiverSymmetrifyEquivNeRoot_apply_coe
    (y : wideSubquiverEquivSetTotal (wideSubquiverSymmetrify T)) :
    ((wideSubquiverSymmetrifyEquivNeRoot T y : { v : W // v ≠ (Quiver.root T : W) }) : W) =
      (totalOfWideSubquiverSymmetrify T y).right := by
  rw [wideSubquiverSymmetrifyEquivNeRoot]; rfl

/-- Inverse application of `Quiver.Arborescence.wideSubquiverSymmetrifyEquivNeRoot`. -/
@[simp, grind =]
theorem wideSubquiverSymmetrifyEquivNeRoot_symm_apply
    (v : { v : W // v ≠ (Quiver.root T : W) }) :
    (wideSubquiverSymmetrifyEquivNeRoot T).symm v =
      wideSubquiverSymmetrifyOfTotal T
        (lastTotalOfPath
          (instUniquePathRoot (V := T)
            (v.val : WideSubquiver.toType (Symmetrify W) T)).toInhabited.default
          v.property) := by
  rw [wideSubquiverSymmetrifyEquivNeRoot]; rfl

/-- In a finite quiver $W$, the number of undirected edges of a spanning arborescence $T$ plus $1$
equals `Nat.card W`. -/
theorem card_wideSubquiverSymmetrify_add_one [Finite W] :
    Nat.card (wideSubquiverEquivSetTotal (wideSubquiverSymmetrify T)) + 1 = Nat.card W := by
  classical
  let r₀ : W := Quiver.root T
  have : Nonempty W := ⟨r₀⟩
  have hpos : 0 < Nat.card W := Finite.card_pos
  have := Fintype.ofFinite W
  have heqSub : { v : W // v ≠ (Quiver.root T : W) } ≃ { v : W // v ≠ r₀ } :=
    Equiv.subtypeEquivRight fun _ ↦ Iff.rfl
  have heq :
      Nat.card (wideSubquiverEquivSetTotal (wideSubquiverSymmetrify T)) = Nat.card W - 1 := by
    rw [Nat.card_congr ((wideSubquiverSymmetrifyEquivNeRoot T).trans heqSub),
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq r₀]
  omega

end Quiver.Arborescence

end ArborescenceBijections

section FreeGroupoidSpanningTree

open CategoryTheory Quiver

namespace IsFreeGroupoid

variable {G : Type u} [Groupoid.{u} G]

private lemma singleObj_map_groupoidInv {X : Type u} [Group X]
    (F : G ⥤ CategoryTheory.SingleObj X) {u v : G} (q : u ⟶ v) :
    F.map (Groupoid.inv q) = (F.map q)⁻¹ := by
  have h := F.map_comp q (Groupoid.inv q)
  rw [Groupoid.comp_inv, F.map_id, CategoryTheory.SingleObj.id_as_one,
    CategoryTheory.SingleObj.comp_as_mul] at h
  exact eq_inv_of_mul_eq_one_left h.symm

variable [IsFreeGroupoid G]

/-- Canonical bijection between `Quiver.Total (Generators G)` and
`Σ a b : Generators G, a ⟶ b`. -/
def totalGeneratorsEquivSigma : Total (Generators G) ≃ Σ a b : Generators G, a ⟶ b where
  toFun e := ⟨e.left, e.right, e.hom⟩
  invFun s := ⟨s.1, s.2.1, s.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Forward application of `IsFreeGroupoid.totalGeneratorsEquivSigma`. -/
@[simp, grind =]
theorem totalGeneratorsEquivSigma_apply (e : Total (Generators G)) :
    totalGeneratorsEquivSigma e = ⟨e.left, e.right, e.hom⟩ := by
  rw [totalGeneratorsEquivSigma]; rfl

/-- Inverse application of `IsFreeGroupoid.totalGeneratorsEquivSigma`. -/
@[simp, grind =]
theorem totalGeneratorsEquivSigma_symm_apply (s : Σ a b : Generators G, a ⟶ b) :
    totalGeneratorsEquivSigma.symm s = ⟨s.1, s.2.1, s.2.2⟩ := by
  rw [totalGeneratorsEquivSigma]; rfl

namespace SpanningTree

private abbrev ofGen (a : Generators G) : G := a

variable (T : WideSubquiver (Symmetrify <| Generators G))

/-- View a vertex of $T$ as an object of $G$. -/
abbrev ofTree (a : T) : G := a

private abbrev toTree (a : G) : T := a

private abbrev ofTreeGen (a : T) : Generators G := a

private abbrev toTreeGen (a : Generators G) : T := a

private def treeEdgeHom {a b : T} (f : a ⟶ b) : ofTree T a ⟶ ofTree T b :=
  match f.val with
  | Sum.inl (e : ofTreeGen T a ⟶ ofTreeGen T b) => of e
  | Sum.inr (e : ofTreeGen T b ⟶ ofTreeGen T a) => Groupoid.inv (of e)

variable [Arborescence T]

/-- Root vertex of the spanning arborescence $T$ viewed as an object of $G$. -/
abbrev treeRoot : G := ofTree T (Quiver.root T)

private def treeHomOfPath : ∀ {a : T}, Path (Quiver.root T) a → (treeRoot T ⟶ ofTree T a)
  | _, Path.nil => 𝟙 (ofTree T (Quiver.root T))
  | _, Path.cons p f => treeHomOfPath p ≫ treeEdgeHom T f

private noncomputable def homToVert (a : G) : treeRoot T ⟶ a :=
  treeHomOfPath T (default : Path (Quiver.root T) (toTree T a))

private lemma homToVert_eq {a : T} (p : Path (Quiver.root T) a) :
    homToVert T (ofTree T a) = treeHomOfPath T p :=
  congrArg (treeHomOfPath T) (Unique.default_eq p)

private lemma homToVert_root : homToVert T (treeRoot T) = 𝟙 (treeRoot T) :=
  homToVert_eq T Path.nil

private noncomputable def loopAtTreeRoot {a b : G} (p : a ⟶ b) : End (treeRoot T) :=
  .of (homToVert T a ≫ p ≫ Groupoid.inv (homToVert T b))

private def genHom {a b : Generators G} (e : a ⟶ b) : ofGen a ⟶ ofGen b := of e

private lemma loopAtTreeRoot_eq_one {a b : Generators G} (e : a ⟶ b)
    (H : e ∈ wideSubquiverSymmetrify T a b) : loopAtTreeRoot T (genHom e) = 1 := by
  ext : 1
  dsimp only [loopAtTreeRoot]
  rw [End.one_asHom]
  suffices h : homToVert T (ofGen a) ≫ genHom e = homToVert T (ofGen b) by
    rw [← Category.assoc, h, Groupoid.comp_inv]
  rcases H with H | H
  · exact (homToVert_eq T
      (Path.cons (default : Path (Quiver.root T) (toTreeGen T a)) ⟨Sum.inl e, H⟩)).symm
  · have hstep := homToVert_eq T
      (Path.cons (default : Path (Quiver.root T) (toTreeGen T b)) ⟨Sum.inr e, H⟩)
    have hstep' : homToVert T (ofGen a) = homToVert T (ofGen b) ≫ Groupoid.inv (genHom e) := hstep
    rw [hstep', Category.assoc, Groupoid.inv_comp, Category.comp_id]

private noncomputable def functorOfTreeRootHom {X : Type*} [Monoid X]
    (f : End (treeRoot T) →* X) : G ⥤ CategoryTheory.SingleObj X where
  obj _ := ()
  map p := f (loopAtTreeRoot T p)
  map_id z := by
    have h1 : loopAtTreeRoot T (𝟙 z) = (1 : End (treeRoot T)) := by
      ext : 1
      dsimp only [loopAtTreeRoot]
      rw [Category.id_comp, Groupoid.comp_inv, End.one_asHom]
    rw [h1, f.map_one, CategoryTheory.SingleObj.id_as_one]
  map_comp _ _ := by
    rw [CategoryTheory.SingleObj.comp_as_mul, ← f.map_mul]
    congr 1
    ext : 1
    dsimp only [loopAtTreeRoot]
    rw [End.mul_asHom]
    simp only [Category.assoc]
    congr 2
    rw [← Category.assoc (Groupoid.inv (homToVert T _)) (homToVert T _), Groupoid.inv_comp,
      Category.id_comp]

private lemma loopAtTreeRoot_asHom (x : End (treeRoot T)) : loopAtTreeRoot T x.asHom = x := by
  ext : 1
  dsimp only [loopAtTreeRoot]
  have hinv : Groupoid.inv (𝟙 (treeRoot T)) = 𝟙 (treeRoot T) := by
    simpa only [Category.id_comp] using Groupoid.comp_inv (𝟙 (treeRoot T))
  rw [homToVert_root, hinv, Category.id_comp, Category.comp_id]

private lemma map_treeHomOfPath_eq_one {X : Type u} [Group X]
    (F' : G ⥤ CategoryTheory.SingleObj X)
    (hF' : ∀ {a b : Generators G} (e : a ⟶ b),
      e ∈ wideSubquiverSymmetrify T a b → F'.map (of e) = 1)
    {a : T} (p : Path (Quiver.root T) a) : F'.map (treeHomOfPath T p) = 1 := by
  induction p with
  | nil => rw [treeHomOfPath, F'.map_id, CategoryTheory.SingleObj.id_as_one]
  | cons p e ih =>
    rw [treeHomOfPath, F'.map_comp, CategoryTheory.SingleObj.comp_as_mul, ih, mul_one]
    rcases e with ⟨e | e, eT⟩
    · exact hF' e (Or.inl eT)
    · have he : F'.map (treeEdgeHom T ⟨Sum.inr e, eT⟩) = (1 : X)⁻¹ :=
        (singleObj_map_groupoidInv F' (genHom e)).trans (congrArg Inv.inv (hF' e (Or.inr eT)))
      rw [he, inv_one]

/-- Explicit `FreeGroupBasis` of the root vertex group $\mathrm{End}(\mathrm{treeRoot}\,T)$
indexed by non-tree generating arrows. -/
noncomputable def endBasis : FreeGroupBasis
    ((wideSubquiverEquivSetTotal <| wideSubquiverSymmetrify T)ᶜ : Set (Total (Generators G)))
    (End (treeRoot T)) := by
  classical
  exact FreeGroupBasis.ofUniqueLift
    ((wideSubquiverEquivSetTotal <| wideSubquiverSymmetrify T)ᶜ : Set (Total (Generators G)))
    (fun e ↦ loopAtTreeRoot T (genHom e.val.hom)) (by
      intro X _ f
      let f' : Labelling (Generators G) X := fun a b e ↦
        if h : e ∈ wideSubquiverSymmetrify T a b then 1 else f ⟨⟨a, b, e⟩, h⟩
      rcases unique_lift f' with ⟨F', hF', uF'⟩
      let φ : End (treeRoot T) →* X :=
        { toFun := fun y ↦ F'.map y.asHom
          map_one' := by rw [End.one_asHom, F'.map_id, CategoryTheory.SingleObj.id_as_one]
          map_mul' := fun y₁ y₂ ↦ by
            rw [End.mul_asHom, F'.map_comp, CategoryTheory.SingleObj.comp_as_mul] }
      refine ⟨φ, ?_, fun E hE ↦ ?_⟩
      · have hTree : ∀ {a b : Generators G} (e : a ⟶ b),
            e ∈ wideSubquiverSymmetrify T a b → F'.map (of e) = 1 := fun e he ↦ by
          rw [hF' _ _ e]; simp only [f', he, ↓reduceDIte]
        have hHom : ∀ z : G, F'.map (homToVert T z) = 1 :=
          fun z ↦ map_treeHomOfPath_eq_one T F' hTree
            (default : Path (Quiver.root T) (toTree T z))
        rintro ⟨⟨a, b, e⟩, h⟩
        have h1 : φ (loopAtTreeRoot T (genHom e)) = F'.map (genHom e) := by
          dsimp only [φ, MonoidHom.coe_mk, OneHom.coe_mk, loopAtTreeRoot]
          rw [F'.map_comp, F'.map_comp, CategoryTheory.SingleObj.comp_as_mul,
            CategoryTheory.SingleObj.comp_as_mul, singleObj_map_groupoidInv, hHom, hHom,
            inv_one, one_mul, mul_one]
        refine (h1.trans (hF' a b e)).trans ?_
        dsimp only [f']
        split_ifs with h'
        · exact (h h').elim
        · rfl
      · ext x
        have hFun : functorOfTreeRootHom T E = F' := by
          apply uF'
          intro a b e
          have hMap : (functorOfTreeRootHom T E).map (of e) =
              E (loopAtTreeRoot T (genHom e)) := rfl
          rw [hMap]
          dsimp only [f']
          split_ifs with h
          · rw [loopAtTreeRoot_eq_one T e h, E.map_one]
          · exact hE ⟨⟨a, b, e⟩, h⟩
        have hx : E (loopAtTreeRoot T x.asHom) = φ x :=
          congrArg (fun H ↦ H.map x.asHom) hFun
        rwa [loopAtTreeRoot_asHom] at hx)

end SpanningTree

/-- View an object of $G$ in `Quiver.Symmetrify (Generators G)`. -/
abbrev toSymGen (a : G) : Symmetrify (Generators G) := a

private abbrev toGen (a : G) : Generators G := a

private lemma nonempty_path_of_hom {a b : G} :
    Nonempty (a ⟶ b) → Nonempty (Path (toSymGen a) (toSymGen b)) := by
  rintro ⟨p⟩
  let X := FreeGroup (WeaklyConnectedComponent (Generators G))
  let f : G → X := fun g ↦ FreeGroup.of (WeaklyConnectedComponent.mk (toGen g))
  let F : G ⥤ CategoryTheory.SingleObj.{u} (X : Type u) :=
    CategoryTheory.SingleObj.differenceFunctor f
  let C : G ⥤ CategoryTheory.SingleObj.{u} (X : Type u) :=
    (@CategoryTheory.Functor.const G _ _ (CategoryTheory.SingleObj.category X)).obj ()
  have hFC : F = C := by
    apply ext_functor
    intro x y e
    have hC : C.map (of e) = (1 : X) := rfl
    have hF : F.map (of e) = f (SpanningTree.ofGen y) * (f (SpanningTree.ofGen x))⁻¹ := rfl
    rw [hF, hC]
    exact (@mul_inv_eq_one X _ (f (SpanningTree.ofGen y)) (f (SpanningTree.ofGen x))).mpr
      (congrArg FreeGroup.of
        ((WeaklyConnectedComponent.eq (V := Generators G) y x).mpr ⟨Hom.toPath (Sum.inr e)⟩))
  have hmap : F.map p = C.map p := congrArg (fun H ↦ H.map p) hFC
  have hFp : F.map p = f b * (f a)⁻¹ := rfl
  have hCp : C.map p = (1 : X) := rfl
  rw [hFp, hCp] at hmap
  exact (WeaklyConnectedComponent.eq (V := Generators G) (toGen a) (toGen b)).mp
    (FreeGroup.of_injective ((@mul_inv_eq_one X _ (f b) (f a)).mp hmap).symm)

/-- In a connected free groupoid $G$, `Symmetrify (Generators G)` is `RootedConnected` at every
object $r \in G$. -/
instance instRootedConnectedToSymGen [IsConnected G] (r : G) : RootedConnected (toSymGen r) :=
  ⟨fun b ↦ nonempty_path_of_hom (CategoryTheory.nonempty_hom_of_preconnected_groupoid r b)⟩

/-- Geodesic spanning-tree `FreeGroupBasis` of $\mathrm{End}(r)$ in a connected free groupoid
$G$. -/
noncomputable def endBasisOfConnected [IsConnected G] (r : G) : FreeGroupBasis
    ((wideSubquiverEquivSetTotal <|
      wideSubquiverSymmetrify (geodesicSubtree (toSymGen r)))ᶜ :
      Set (Total (Generators G)))
    (End r) :=
  SpanningTree.endBasis (geodesicSubtree (toSymGen r))

/-- Definitional unfolding of `IsFreeGroupoid.endBasisOfConnected`. -/
theorem endBasisOfConnected_def [IsConnected G] (r : G) :
    endBasisOfConnected r = SpanningTree.endBasis (geodesicSubtree (toSymGen r)) := by
  rw [endBasisOfConnected]

/-- In a connected free groupoid with finitely many generating arrows, every vertex automorphism
group $\mathrm{End}(r)$ is finitely generated. -/
instance instFGEndOfConnected [IsConnected G] [Finite (Total (Generators G))] (r : G) :
    Group.FG (End r) :=
  (endBasisOfConnected r).fg_iff_finite.mpr inferInstance

/-- **Free Groupoid Euler Characteristic Formula**: in a finite connected free groupoid $G$ with
finitely many generating arrows, for any object $r \in G$,
`Group.rank (End r) + Nat.card G = Nat.card (Σ a b : Generators G, a ⟶ b) + 1`. -/
theorem rank_end_add_card_eq [IsConnected G] [Finite G] [Finite (Total (Generators G))] (r : G) :
    Group.rank (End r) + Nat.card G =
      Nat.card (Σ a b : Generators G, a ⟶ b) + 1 := by
  classical
  have : Finite (Generators G) := ‹Finite G›
  let T := geodesicSubtree (toSymGen r)
  let S : Set (Total (Generators G)) := wideSubquiverEquivSetTotal (wideSubquiverSymmetrify T)
  have hrank : Group.rank (End r) = Nat.card ↥(Sᶜ) := (endBasisOfConnected r).rank_eq_nat_card
  have htree : Nat.card S + 1 = Nat.card G :=
    Quiver.Arborescence.card_wideSubquiverSymmetrify_add_one T
  have := Fintype.ofFinite (Total (Generators G))
  have hcompl : Nat.card ↥(Sᶜ) + Nat.card S = Nat.card (Total (Generators G)) := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_compl_set]
    exact Nat.sub_add_cancel (Fintype.card_subtype_le _)
  have htot : Nat.card (Total (Generators G)) = Nat.card (Σ a b : Generators G, a ⟶ b) :=
    Nat.card_congr totalGeneratorsEquivSigma
  omega

end IsFreeGroupoid

end FreeGroupoidSpanningTree

section ActionCategoryAndSchreierFormula

open CategoryTheory CategoryTheory.ActionCategory Quiver

namespace ActionCategory

variable (G A : Type u) [Group G] [IsFreeGroup G] [MulAction G A]

/-- Canonical bijection between generating arrows of `ActionCategory G A` and
`A × IsFreeGroup.Generators G`. -/
noncomputable def totalGeneratorsEquivProd :
    Total (IsFreeGroupoid.Generators (ActionCategory G A)) ≃ A × IsFreeGroup.Generators G where
  toFun e := (e.left.back, e.hom.val)
  invFun p :=
    { left := objEquiv G A p.1
      right := objEquiv G A (IsFreeGroup.of p.2 • p.1)
      hom := ⟨p.2, rfl⟩ }
  left_inv := fun ⟨a, b, ⟨g, hg⟩⟩ ↦ by
    obtain ⟨x, rfl⟩ := (objEquiv G A).surjective a
    obtain ⟨y, rfl⟩ := (objEquiv G A).surjective b
    obtain rfl : IsFreeGroup.of g • x = y := hg
    rfl
  right_inv _ := rfl

/-- Definitional unfolding of `ActionCategory.totalGeneratorsEquivProd`. -/
theorem totalGeneratorsEquivProd_def :
    totalGeneratorsEquivProd G A =
      { toFun := fun e ↦ (e.left.back, e.hom.val)
        invFun := fun p ↦
          { left := objEquiv G A p.1
            right := objEquiv G A (IsFreeGroup.of p.2 • p.1)
            hom := ⟨p.2, rfl⟩ }
        left_inv := fun ⟨a, b, ⟨g, hg⟩⟩ ↦ by
          obtain ⟨x, rfl⟩ := (objEquiv G A).surjective a
          obtain ⟨y, rfl⟩ := (objEquiv G A).surjective b
          obtain rfl : IsFreeGroup.of g • x = y := hg
          rfl
        right_inv := fun _ ↦ rfl } := by
  rw [totalGeneratorsEquivProd]

/-- Forward application of `ActionCategory.totalGeneratorsEquivProd`. -/
@[simp, grind =]
theorem totalGeneratorsEquivProd_apply
    (e : Total (IsFreeGroupoid.Generators (ActionCategory G A))) :
    totalGeneratorsEquivProd G A e = (e.left.back, e.hom.val) := by
  rw [totalGeneratorsEquivProd]; rfl

/-- Inverse application of `ActionCategory.totalGeneratorsEquivProd`. -/
@[simp, grind =]
theorem totalGeneratorsEquivProd_symm_apply (p : A × IsFreeGroup.Generators G) :
    (totalGeneratorsEquivProd G A).symm p =
      { left := objEquiv G A p.1
        right := objEquiv G A (IsFreeGroup.of p.2 • p.1)
        hom := ⟨p.2, rfl⟩ } := by
  rw [totalGeneratorsEquivProd]; rfl

end ActionCategory

namespace IsFreeGroup

variable {G : Type u} [Group G] [IsFreeGroup G] [Group.FG G]

attribute [local instance] IsFreeGroup.finite_generators

/-- **Schreier's Rank Formula (Additive Form)**: for any finite-index subgroup $H$ of a finitely
generated free group $G$,
$\mathrm{rank}(H) + [G : H] = [G : H]\,\mathrm{rank}(G) + 1$. -/
theorem rank_subgroup_add_index_eq (H : Subgroup G) [H.FiniteIndex] :
    Group.rank H + H.index = H.index * Group.rank G + 1 := by
  have : Finite (G ⧸ H) := Subgroup.index_ne_zero_iff_finite.mp Subgroup.FiniteIndex.index_ne_zero
  have : Finite (ActionCategory G (G ⧸ H)) := Finite.of_equiv (G ⧸ H) (objEquiv G (G ⧸ H))
  have : Finite (Total (IsFreeGroupoid.Generators (ActionCategory G (G ⧸ H)))) :=
    Finite.of_equiv _ (ActionCategory.totalGeneratorsEquivProd G (G ⧸ H)).symm
  let r : ActionCategory G (G ⧸ H) := objEquiv G (G ⧸ H) ↑(1 : G)
  have hConn : @IsConnected (ActionCategory G (G ⧸ H)) ActionCategory.instGroupoid.toCategory :=
    @IsConnected.of_induct (ActionCategory G (G ⧸ H)) ActionCategory.instGroupoid.toCategory r
      fun {p} hj₀ h j ↦ by
        obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G r.back j.back
        exact (h (⟨g, hg⟩ :
          @Quiver.Hom _ ActionCategory.instGroupoid.toCategory.toCategoryStruct.toQuiver r j)).mp
          hj₀
  let E := @End (ActionCategory G (G ⧸ H)) ActionCategory.instGroupoid.toCategory.toCategoryStruct r
  let _ : Group E := @CategoryTheory.End.group _ ActionCategory.instGroupoid r
  have hFG_E : Group.FG E := @IsFreeGroupoid.instFGEndOfConnected (ActionCategory G (G ⧸ H))
    ActionCategory.instGroupoid _ hConn _ r
  have hEuler := @IsFreeGroupoid.rank_end_add_card_eq (ActionCategory G (G ⧸ H))
    ActionCategory.instGroupoid _ hConn _ _ r
  let e0 := endMulEquivSubgroup H
  let e : E ≃* H :=
    { toFun := e0.toFun
      invFun := e0.invFun
      left_inv := e0.left_inv
      right_inv := e0.right_inv
      map_mul' := fun x y ↦ e0.map_mul' x y }
  have hrank : @Group.rank E _ hFG_E = Group.rank H := @Group.rank_congr E H _ _ hFG_E _ e
  have hV : Nat.card (ActionCategory G (G ⧸ H)) = H.index :=
    (Nat.card_congr (objEquiv G (G ⧸ H))).symm
  have hE : Nat.card (Σ a b : IsFreeGroupoid.Generators (ActionCategory G (G ⧸ H)), a ⟶ b) =
      H.index * Group.rank G := by
    rw [← Nat.card_congr IsFreeGroupoid.totalGeneratorsEquivSigma,
      Nat.card_congr (ActionCategory.totalGeneratorsEquivProd G (G ⧸ H)), Nat.card_prod,
      IsFreeGroup.rank_eq_card_generators G]
    rfl
  rw [← hrank, ← hE, ← hV]
  exact hEuler

/-- **Schreier's Rank Formula (Integer Reduced-Rank Form)**: for any finite-index subgroup $H$ of
a finitely generated free group $G$ (including $\mathrm{rank}(G) = 0$),
$\mathrm{reducedRankInt}(H) = [G : H]\,\mathrm{reducedRankInt}(G)$. -/
theorem reducedRankInt_subgroup_eq (H : Subgroup G) [H.FiniteIndex] :
    Group.reducedRankInt H = (H.index : ℤ) * Group.reducedRankInt G := by
  rw [Group.reducedRankInt_def, Group.reducedRankInt_def]
  have h : (Group.rank H : ℤ) + H.index = H.index * Group.rank G + 1 := by
    exact_mod_cast rank_subgroup_add_index_eq H
  linarith

/-- **Schreier's Rank Formula (Positive-Rank Natural Form)**: for any finite-index subgroup $H$ of
a finitely generated free group $G$ with $1 \le \mathrm{rank}(G)$,
$\mathrm{rank}(H) = [G : H]\,\mathrm{reducedRank}(G) + 1$. -/
theorem rank_subgroup_eq_of_pos (H : Subgroup G) [H.FiniteIndex] (hG : 1 ≤ Group.rank G) :
    Group.rank H = H.index * Group.reducedRank G + 1 := by
  have h := rank_subgroup_add_index_eq H
  have hmul : H.index * Group.rank G = H.index * Group.reducedRank G + H.index := by
    rw [Group.rank_eq_reducedRank_add_one hG, Nat.mul_add, Nat.mul_one]
  omega

end IsFreeGroup

namespace FreeGroup

/-- Parity-kernel subgroup of `FreeGroup α`, consisting of words of even signed generator length. -/
noncomputable def evenLengthSubgroup (α : Type*) : Subgroup (FreeGroup α) :=
  (FreeGroup.lift fun _ : α ↦ Multiplicative.ofAdd (1 : ZMod 2)).ker

/-- Definitional unfolding of `FreeGroup.evenLengthSubgroup`. -/
theorem evenLengthSubgroup_def (α : Type*) :
    evenLengthSubgroup α = (FreeGroup.lift fun _ : α ↦ Multiplicative.ofAdd (1 : ZMod 2)).ker := by
  rw [evenLengthSubgroup]

private lemma lift_modTwo_surjective {α : Type*} [Nonempty α] :
    Function.Surjective (FreeGroup.lift fun _ : α ↦ Multiplicative.ofAdd (1 : ZMod 2)) := by
  obtain ⟨a₀⟩ := ‹Nonempty α›
  intro y
  have hy : Multiplicative.toAdd y = 0 ∨ Multiplicative.toAdd y = 1 := by
    rcases ZMod.intCast_surjective (Multiplicative.toAdd y) with ⟨k, hk⟩
    have hmod : (k : ZMod 2) = 0 ∨ (k : ZMod 2) = 1 := by
      rcases Int.emod_two_eq_zero_or_one k with h0 | h1
      · left; exact (ZMod.intCast_zmod_eq_zero_iff_dvd k 2).mpr (Int.dvd_iff_emod_eq_zero.mpr h0)
      · right
        have hk1 : ((k - 1 : ℤ) : ZMod 2) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd (k - 1) 2).mpr
            (Int.dvd_iff_emod_eq_zero.mpr (by omega))
        rw [Int.cast_sub, Int.cast_one, sub_eq_zero] at hk1
        exact hk1
    rwa [← hk]
  rcases hy with h0 | h1
  · refine ⟨1, ?_⟩
    rw [_root_.map_one]
    exact Multiplicative.toAdd.injective h0.symm
  · refine ⟨of a₀, ?_⟩
    rw [lift_apply_of]
    exact Multiplicative.toAdd.injective h1.symm

/-- On any nonempty alphabet $\alpha$, `FreeGroup.evenLengthSubgroup α` has index $2$. -/
theorem index_evenLengthSubgroup {α : Type*} [Nonempty α] :
    (evenLengthSubgroup α).index = 2 := by
  rw [evenLengthSubgroup, Subgroup.index_ker,
    MonoidHom.range_eq_top_of_surjective _ lift_modTwo_surjective]
  have e : (⊤ : Subgroup (Multiplicative (ZMod 2))) ≃ Multiplicative (ZMod 2) := Equiv.Set.univ _
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]

/-- Over a nonempty alphabet $\alpha$, `FreeGroup.evenLengthSubgroup α` has finite index. -/
instance instFiniteIndexEvenLengthSubgroup {α : Type*} [Nonempty α] :
    (evenLengthSubgroup α).FiniteIndex :=
  ⟨by rw [index_evenLengthSubgroup]; decide⟩

/-- On `FreeGroup (Fin 2)`, `FreeGroup.evenLengthSubgroup (Fin 2)` has index $2$. -/
theorem index_evenLengthSubgroup_finTwo :
    (evenLengthSubgroup (Fin 2)).index = 2 :=
  index_evenLengthSubgroup

/-- Concrete `[Nontrivial]` witness of Schreier's rank formula: the index-$2$ subgroup
`FreeGroup.evenLengthSubgroup (Fin 2)` of the rank-$2$ free group `FreeGroup (Fin 2)` is a free
group of rank $3$. -/
theorem rank_evenLengthSubgroup_finTwo :
    Group.rank (evenLengthSubgroup (Fin 2)) = 3 := by
  have hpos : 1 ≤ Group.rank (FreeGroup (Fin 2)) := by
    rw [rank_eq_card, Nat.card_fin]
    decide
  rw [IsFreeGroup.rank_subgroup_eq_of_pos (evenLengthSubgroup (Fin 2)) hpos,
    index_evenLengthSubgroup_finTwo, reducedRank_eq_card_sub_one, Nat.card_fin]

end FreeGroup

end ActionCategoryAndSchreierFormula

