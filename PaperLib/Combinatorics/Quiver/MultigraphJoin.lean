module

public import PaperLib.Combinatorics.Quiver.Noetherian.Decomposition
public import Mathlib.Basic.Finite.Sum
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum

/-!
# Complete Directed Multigraphs, Directed Multigraph Joins, and Disjoint Copies

This module extends quiver isomorphisms (`Quiver.Equiv`) with composition and finite-cardinality
invariants, and constructs three foundational quiver-combinatorial operations modeling weighted
directed multigraph decompositions:

1. **Transitivity and cardinality invariants of quiver isomorphisms (`Quiver.Equiv`)**: composition
   `Quiver.Equiv.trans` with associativity and unit laws, inverse vertex-map simplification
   `Quiver.Equiv.objEquiv_symm`, and invariance of vertex, arrow, outgoing-star, and incoming-costar
   cardinalities (`Quiver.Equiv.card_obj_eq`, `Quiver.Equiv.card_hom_eq`,
   `Quiver.Equiv.exists_card_hom_eq_iff`, `Quiver.Equiv.card_star_eq`,
   `Quiver.Equiv.card_costar_eq`).
2. **Complete directed multigraphs (`Quiver.CompleteMultigraph m ω`)**: the `m`-vertex quiver in
   which every ordered pair of vertices (including self-loops `u = v`) carries `ω` parallel directed
   arrows (`Fin ω`), equipped with vertex/arrow `Fin` equivalences, finiteness and nontriviality
   instances, star/costar cardinalities `m * ω`, and parameter congruence
   `Quiver.CompleteMultigraph.congr`.
3. **Directed multigraph joins (`Quiver.DirectedJoin V₁ V₂ d`)**: the asymmetric join
   `V₁ ⊕ V₂` preserving internal arrows of `V₁` and `V₂`, adjoining `d` parallel directed arrows
   from every vertex of `V₂` to every vertex of `V₁`, and placing zero arrows from `V₁` to `V₂`,
   together with canonical hom-set and star/costar equivalences, congruence
   `Quiver.DirectedJoin.congr`, and empty-factor collapses `Quiver.DirectedJoin.emptyRightEquiv`
   and `Quiver.DirectedJoin.emptyLeftEquiv`.
4. **Disjoint copies (`Quiver.DisjointCopies m V`)**: the `m`-fold disjoint union `Fin m × V` with
   arrows confined within each copy, equipped with same-copy hom equivalences, cross-copy emptiness,
   congruence `Quiver.DisjointCopies.congr`, single-copy isomorphism
   `Quiver.DisjointCopies.oneEquiv`, and zero-copy emptiness `Quiver.DisjointCopies.zeroIsEmpty`.
5. **Nontriviality and non-commutativity witnesses**: concrete `[Nontrivial]` separating examples
   showing that `Quiver.DirectedJoin` is non-commutative up to quiver isomorphism
   (`Quiver.not_nonempty_equiv_directedJoin_swap`) and separating `CompleteMultigraph 2 3` from
   `DisjointCopies 2 (CompleteMultigraph 1 3)`
   (`Quiver.not_nonempty_equiv_completeMultigraph_disjointCopies`).

## Main declarations

* `Quiver.Equiv.trans`, `Quiver.Equiv.objEquiv_trans`, `Quiver.Equiv.homEquiv_trans_apply`,
  `Quiver.Equiv.refl_trans`, `Quiver.Equiv.trans_refl`, `Quiver.Equiv.trans_assoc`,
  `Quiver.Equiv.objEquiv_symm`, `Quiver.Equiv.card_obj_eq`, `Quiver.Equiv.card_hom_eq`,
  `Quiver.Equiv.exists_card_hom_eq_iff`, `Quiver.Equiv.card_star_eq`,
  `Quiver.Equiv.card_costar_eq`.
* `Quiver.CompleteMultigraph`, `Quiver.CompleteMultigraph.equivFin`,
  `Quiver.CompleteMultigraph.homEquivFin`, `Quiver.CompleteMultigraph.card_vertex`,
  `Quiver.CompleteMultigraph.card_hom`, `Quiver.CompleteMultigraph.card_star`,
  `Quiver.CompleteMultigraph.card_costar`, `Quiver.CompleteMultigraph.isEmpty_hom_zero`,
  `Quiver.CompleteMultigraph.subsingleton_of_le_one`, `Quiver.CompleteMultigraph.congr`.
* `Quiver.DirectedJoin`, `Quiver.DirectedJoin.inl`, `Quiver.DirectedJoin.inr`,
  `Quiver.DirectedJoin.equivSum`, `Quiver.DirectedJoin.inlHomEquiv`,
  `Quiver.DirectedJoin.inrHomEquiv`, `Quiver.DirectedJoin.inrToInlEquiv`,
  `Quiver.DirectedJoin.instIsEmptyInlToInr`, `Quiver.DirectedJoin.card_vertex`,
  `Quiver.DirectedJoin.card_hom_inl_inl`, `Quiver.DirectedJoin.card_hom_inr_inr`,
  `Quiver.DirectedJoin.card_hom_inr_inl`, `Quiver.DirectedJoin.card_hom_inl_inr`,
  `Quiver.DirectedJoin.starInlEquiv`, `Quiver.DirectedJoin.starInrEquiv`,
  `Quiver.DirectedJoin.congr`, `Quiver.DirectedJoin.emptyRightEquiv`,
  `Quiver.DirectedJoin.emptyLeftEquiv`.
* `Quiver.DisjointCopies`, `Quiver.DisjointCopies.equivProd`,
  `Quiver.DisjointCopies.sameHomEquiv`, `Quiver.DisjointCopies.isEmpty_hom_of_idx_ne`,
  `Quiver.DisjointCopies.card_vertex`, `Quiver.DisjointCopies.card_hom_same`,
  `Quiver.DisjointCopies.card_hom_of_idx_ne`, `Quiver.DisjointCopies.congr`,
  `Quiver.DisjointCopies.oneEquiv`, `Quiver.DisjointCopies.zeroIsEmpty`.
* `Quiver.not_nonempty_equiv_directedJoin_swap`,
  `Quiver.not_nonempty_equiv_completeMultigraph_disjointCopies`.

## References

* Mohamed Elhamdadi, Brooke Jones, Minghui Liu, *Quandle Coloring Quivers of general Torus links
  by dihedral quandles*, arXiv:2403.04534 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u v u₁ v₁ u₂ v₂ u₃ v₃ u₄ v₄

namespace Quiver

/-! ### Composition and Cardinality Invariants of Quiver Isomorphisms -/

namespace Equiv

section Trans

variable {U : Type u₁} [Quiver.{v₁} U] {V : Type u₂} [Quiver.{v₂} V]
  {W : Type u₃} [Quiver.{v₃} W] {X : Type u₄} [Quiver.{v₄} X]

/-- Composition of quiver isomorphisms `e₁ : Quiver.Equiv U V` and `e₂ : Quiver.Equiv V W`. -/
@[trans]
def trans (e₁ : Quiver.Equiv U V) (e₂ : Quiver.Equiv V W) : Quiver.Equiv U W where
  objEquiv := e₁.objEquiv.trans e₂.objEquiv
  homEquiv := e₁.homEquiv.trans e₂.homEquiv

/-- Underlying vertex equivalence of a composite quiver isomorphism `e₁.trans e₂`. -/
@[simp, grind =] theorem objEquiv_trans (e₁ : Quiver.Equiv U V) (e₂ : Quiver.Equiv V W) :
    (e₁.trans e₂).objEquiv = e₁.objEquiv.trans e₂.objEquiv := rfl

/-- Action of a composite quiver isomorphism `e₁.trans e₂` on an arrow `f : a ⟶ b`. -/
@[grind =] theorem homEquiv_trans_apply (e₁ : Quiver.Equiv U V) (e₂ : Quiver.Equiv V W)
    {a b : U} (f : a ⟶ b) : (e₁.trans e₂).homEquiv f = e₂.homEquiv (e₁.homEquiv f) := rfl

/-- Left unit law `(refl V).trans e = e` for quiver isomorphisms. -/
@[simp, grind =] theorem refl_trans (e : Quiver.Equiv V W) : (refl V).trans e = e := by ext <;> rfl

/-- Right unit law `e.trans (refl W) = e` for quiver isomorphisms. -/
@[simp, grind =] theorem trans_refl (e : Quiver.Equiv V W) : e.trans (refl W) = e := by ext <;> rfl

/-- Associativity of composition of quiver isomorphisms. -/
@[simp, grind =] theorem trans_assoc (e₁ : Quiver.Equiv U V) (e₂ : Quiver.Equiv V W)
    (e₃ : Quiver.Equiv W X) : (e₁.trans e₂).trans e₃ = e₁.trans (e₂.trans e₃) := rfl

/-- The underlying vertex equivalence of `e.symm` is `e.objEquiv.symm`. -/
@[simp, grind =]
theorem objEquiv_symm (e : Quiver.Equiv V W) : e.symm.objEquiv = e.objEquiv.symm := rfl

end Trans

section Card

variable {V : Type u₁} [Quiver.{v₁} V] {W : Type u₂} [Quiver.{v₂} W]

/-- Vertex-count invariance under a quiver isomorphism between finite-vertex quivers. -/
theorem card_obj_eq [Fintype V] [Fintype W] (e : Quiver.Equiv V W) :
    Fintype.card V = Fintype.card W :=
  Fintype.card_congr e.objEquiv

/-- Arrow-count invariance on each pair of vertices under a quiver isomorphism. -/
theorem card_hom_eq (e : Quiver.Equiv V W) (a b : V)
    [Fintype (a ⟶ b)] [Fintype (e.objEquiv a ⟶ e.objEquiv b)] :
    Fintype.card (a ⟶ b) = Fintype.card (e.objEquiv a ⟶ e.objEquiv b) :=
  Fintype.card_congr e.homEquiv

/-- Existence of a vertex pair with hom-set cardinality `k` is invariant under quiver
isomorphism. -/
theorem exists_card_hom_eq_iff (e : Quiver.Equiv V W)
    [∀ a b : V, Fintype (a ⟶ b)] [∀ c d : W, Fintype (c ⟶ d)] (k : ℕ) :
    (∃ a b : V, Fintype.card (a ⟶ b) = k) ↔ (∃ c d : W, Fintype.card (c ⟶ d) = k) := by
  constructor
  · rintro ⟨a, b, hk⟩
    exact ⟨e.objEquiv a, e.objEquiv b, (e.card_hom_eq a b).symm.trans hk⟩
  · rintro ⟨c, d, hk⟩
    obtain ⟨a, rfl⟩ := e.objEquiv.surjective c
    obtain ⟨b, rfl⟩ := e.objEquiv.surjective d
    exact ⟨a, b, (e.card_hom_eq a b).trans hk⟩

/-- Outgoing-star cardinality invariance under a quiver isomorphism. -/
theorem card_star_eq (e : Quiver.Equiv V W) (v : V)
    [Fintype (Star v)] [Fintype (Star (e.objEquiv v))] :
    Fintype.card (Star v) = Fintype.card (Star (e.objEquiv v)) :=
  Fintype.card_congr (e.starEquiv v)

/-- Incoming-costar cardinality invariance under a quiver isomorphism. -/
theorem card_costar_eq (e : Quiver.Equiv V W) (v : V)
    [Fintype (Costar v)] [Fintype (Costar (e.objEquiv v))] :
    Fintype.card (Costar v) = Fintype.card (Costar (e.objEquiv v)) :=
  Fintype.card_congr (e.costarEquiv v)

end Card

end Equiv

/-! ### Complete Directed Multigraphs -/

/-- The complete directed multigraph on `m` vertices (`Fin m`) in which every ordered pair of
vertices (including self-loops `u = v`) carries `ω` parallel directed arrows (`Fin ω`). -/
@[ext]
structure CompleteMultigraph (m ω : ℕ) : Type where
  /-- Construct a vertex of `CompleteMultigraph m ω` from its coordinate in `Fin m`. -/
  ofFin ::
  /-- Underlying vertex index in `Fin m`. -/
  val : Fin m

namespace CompleteMultigraph

/-- Reconstructing a vertex of `CompleteMultigraph m ω` from its `Fin m` coordinate is the
identity. -/
@[simp, grind =]
theorem ofFin_val {m ω : ℕ} (u : CompleteMultigraph m ω) : ofFin u.val = u := rfl

/-- Canonical equivalence between the vertex set of `CompleteMultigraph m ω` and `Fin m`. -/
@[simps]
def equivFin (m ω : ℕ) : CompleteMultigraph m ω ≃ Fin m where
  toFun := val
  invFun := ofFin
  left_inv _ := rfl
  right_inv _ := rfl

/-- Decidable equality on vertices of `CompleteMultigraph m ω`. -/
instance instDecidableEq (m ω : ℕ) : DecidableEq (CompleteMultigraph m ω) :=
  (equivFin m ω).injective.decidableEq

/-- `Fintype` instance on vertices of `CompleteMultigraph m ω`. -/
instance instFintype (m ω : ℕ) : Fintype (CompleteMultigraph m ω) :=
  Fintype.ofEquiv (Fin m) (equivFin m ω).symm

/-- `Finite` instance on vertices of `CompleteMultigraph m ω`. -/
instance instFinite (m ω : ℕ) : Finite (CompleteMultigraph m ω) := inferInstance

/-- `CompleteMultigraph 0 ω` has no vertices. -/
instance instIsEmptyZero (ω : ℕ) : IsEmpty (CompleteMultigraph 0 ω) :=
  ⟨fun u ↦ Fin.elim0 u.val⟩

/-- `CompleteMultigraph m ω` is empty when `m = 0`. -/
theorem isEmpty_of_eq_zero {m ω : ℕ} (hm : m = 0) : IsEmpty (CompleteMultigraph m ω) := by
  subst hm; infer_instance

/-- `CompleteMultigraph m ω` is empty if and only if `m = 0`. -/
@[simp, grind =] theorem isEmpty_iff {m ω : ℕ} : IsEmpty (CompleteMultigraph m ω) ↔ m = 0 :=
  ⟨fun h ↦ Nat.eq_zero_of_not_pos fun hm ↦ h.false ⟨⟨0, hm⟩⟩, isEmpty_of_eq_zero⟩

/-- `CompleteMultigraph m ω` is nonempty whenever `m ≠ 0`. -/
instance instNonempty (m ω : ℕ) [NeZero m] : Nonempty (CompleteMultigraph m ω) :=
  ⟨ofFin 0⟩

/-- `CompleteMultigraph m ω` is nonempty if and only if `0 < m`. -/
@[simp, grind =] theorem nonempty_iff {m ω : ℕ} : Nonempty (CompleteMultigraph m ω) ↔ 0 < m := by
  rw [(equivFin m ω).nonempty_congr, Fin.pos_iff_nonempty]

/-- `CompleteMultigraph m ω` has at most one vertex whenever `m ≤ 1`. -/
theorem subsingleton_of_le_one {m ω : ℕ} (hm : m ≤ 1) :
    Subsingleton (CompleteMultigraph m ω) :=
  ⟨fun u v ↦ CompleteMultigraph.ext (Fin.ext (by omega))⟩

/-- `CompleteMultigraph m ω` has at least two distinct vertices whenever `1 < m`. -/
instance instNontrivial (m ω : ℕ) [Fact (1 < m)] : Nontrivial (CompleteMultigraph m ω) :=
  have hm : 1 < m := Fact.out
  ⟨⟨ofFin ⟨0, by omega⟩, ofFin ⟨1, hm⟩, fun h ↦ by
    have hval : (0 : ℕ) = 1 := congrArg (fun x ↦ x.val.val) h
    omega⟩⟩

/-- Direct `[Nontrivial]` instance for `CompleteMultigraph (k + 2) ω` without `Fact` wrappers. -/
instance instNontrivialAddTwo (k ω : ℕ) : Nontrivial (CompleteMultigraph (k + 2) ω) :=
  have : Fact (1 < k + 2) := ⟨by omega⟩
  inferInstance

/-- `CompleteMultigraph m ω` is nontrivial if and only if `1 < m`. -/
@[simp, grind =] theorem nontrivial_iff {m ω : ℕ} :
    Nontrivial (CompleteMultigraph m ω) ↔ 1 < m := by
  rw [(equivFin m ω).nontrivial_congr, Fin.nontrivial_iff_two_le]; omega

/-- `CompleteMultigraph m ω` has `m` vertices. -/
@[simp, grind =]
theorem card_vertex (m ω : ℕ) : Fintype.card (CompleteMultigraph m ω) = m := by
  rw [Fintype.card_congr (equivFin m ω), Fintype.card_fin]

/-- Quiver instance on `CompleteMultigraph m ω` with `ω` directed arrows (`Fin ω`) between every
ordered pair of vertices (including self-loops). -/
instance instQuiver (m ω : ℕ) : Quiver.{0} (CompleteMultigraph m ω) where
  Hom _ _ := Fin ω

/-- Canonical equivalence `(u ⟶ v) ≃ Fin ω` for every ordered pair of vertices in
`CompleteMultigraph m ω`. -/
def homEquivFin {m ω : ℕ} (u v : CompleteMultigraph m ω) : (u ⟶ v) ≃ Fin ω :=
  _root_.Equiv.refl (Fin ω)

/-- `Fintype` instance on each hom-type `u ⟶ v` in `CompleteMultigraph m ω`. -/
instance instFintypeHom {m ω : ℕ} (u v : CompleteMultigraph m ω) : Fintype (u ⟶ v) :=
  Fintype.ofEquiv (Fin ω) (homEquivFin u v).symm

/-- `DecidableEq` instance on each hom-type `u ⟶ v` in `CompleteMultigraph m ω`. -/
instance instDecidableEqHom {m ω : ℕ} (u v : CompleteMultigraph m ω) : DecidableEq (u ⟶ v) :=
  (homEquivFin u v).injective.decidableEq

/-- Every ordered pair of vertices in `CompleteMultigraph m ω` has `ω` directed arrows. -/
@[simp]
theorem card_hom {m ω : ℕ} (u v : CompleteMultigraph m ω) : Fintype.card (u ⟶ v) = ω := by
  rw [Fintype.card_congr (homEquivFin u v), Fintype.card_fin]

/-- When `ω = 0`, every hom-type `u ⟶ v` in `CompleteMultigraph m 0` is empty. -/
instance isEmpty_hom_zero {m : ℕ} (u v : CompleteMultigraph m 0) : IsEmpty (u ⟶ v) :=
  (homEquivFin u v).isEmpty_congr.mpr inferInstance

/-- Canonical equivalence between the outgoing star `Star u` in `CompleteMultigraph m ω` and
`Fin m × Fin ω`. -/
def starEquiv {m ω : ℕ} (u : CompleteMultigraph m ω) : Star u ≃ Fin m × Fin ω :=
  (_root_.Equiv.sigmaCongr (equivFin m ω) fun v ↦ homEquivFin u v).trans
    (_root_.Equiv.sigmaEquivProd (Fin m) (Fin ω))

/-- Every vertex in `CompleteMultigraph m ω` has outgoing star of cardinality `m * ω`. -/
theorem card_star {m ω : ℕ} (u : CompleteMultigraph m ω) : Fintype.card (Star u) = m * ω := by
  rw [Fintype.card_congr (starEquiv u), Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- Canonical equivalence between the incoming costar `Costar v` in `CompleteMultigraph m ω` and
`Fin m × Fin ω`. -/
def costarEquiv {m ω : ℕ} (v : CompleteMultigraph m ω) : Costar v ≃ Fin m × Fin ω :=
  (_root_.Equiv.sigmaCongr (equivFin m ω) fun u ↦ homEquivFin u v).trans
    (_root_.Equiv.sigmaEquivProd (Fin m) (Fin ω))

/-- Every vertex in `CompleteMultigraph m ω` has incoming costar of cardinality `m * ω`. -/
theorem card_costar {m ω : ℕ} (v : CompleteMultigraph m ω) : Fintype.card (Costar v) = m * ω := by
  rw [Fintype.card_congr (costarEquiv v), Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- Congruence of complete directed multigraphs along equalities of vertex and arrow
multiplicities. -/
def congr {m₁ m₂ ω₁ ω₂ : ℕ} (hm : m₁ = m₂) (hω : ω₁ = ω₂) :
    Quiver.Equiv (CompleteMultigraph m₁ ω₁) (CompleteMultigraph m₂ ω₂) where
  objEquiv := (equivFin m₁ ω₁).trans ((finCongr hm).trans (equivFin m₂ ω₂).symm)
  homEquiv {u v} :=
    (homEquivFin u v).trans
      ((finCongr hω).trans
        (homEquivFin (ofFin (finCongr hm u.val)) (ofFin (finCongr hm v.val))).symm)

/-- Vertex action of `CompleteMultigraph.congr` on `ofFin i`. -/
@[simp, grind =] theorem congr_objEquiv_apply {m₁ m₂ ω₁ ω₂ : ℕ} (hm : m₁ = m₂) (hω : ω₁ = ω₂)
    (i : Fin m₁) : (congr hm hω).objEquiv (ofFin i) = ofFin (finCongr hm i) := rfl

end CompleteMultigraph

/-! ### Asymmetric Directed Multigraph Joins -/

/-- The asymmetric directed multigraph join of `V₁` and `V₂` with multiplicity `d : ℕ`, having
vertex set `V₁ ⊕ V₂`, internal arrows inherited from `V₁` and `V₂`, `d` parallel directed arrows
from every vertex of `V₂` to every vertex of `V₁`, and zero arrows from `V₁` to `V₂`. -/
@[ext]
structure DirectedJoin (V₁ : Type u₁) (V₂ : Type u₂) (d : ℕ) : Type (max u₁ u₂) where
  /-- Underlying vertex in the disjoint union `V₁ ⊕ V₂`. -/
  val : V₁ ⊕ V₂

namespace DirectedJoin

section Vertices

variable {V₁ : Type u₁} {V₂ : Type u₂}

/-- Left vertex inclusion `V₁ → DirectedJoin V₁ V₂ d`. -/
def inl (d : ℕ) (u : V₁) : DirectedJoin V₁ V₂ d := ⟨Sum.inl u⟩

/-- Right vertex inclusion `V₂ → DirectedJoin V₁ V₂ d`. -/
def inr (d : ℕ) (w : V₂) : DirectedJoin V₁ V₂ d := ⟨Sum.inr w⟩

/-- Underlying sum value of `inl d u`. -/
@[simp, grind =] theorem val_inl (d : ℕ) (u : V₁) : (inl (V₂ := V₂) d u).val = Sum.inl u := rfl

/-- Underlying sum value of `inr d w`. -/
@[simp, grind =] theorem val_inr (d : ℕ) (w : V₂) : (inr (V₁ := V₁) d w).val = Sum.inr w := rfl

/-- `DirectedJoin.inl d` is injective. -/
theorem inl_injective (d : ℕ) : Function.Injective (inl (V₁ := V₁) (V₂ := V₂) d) :=
  fun _ _ h ↦ Sum.inl.inj (congrArg DirectedJoin.val h)

/-- `DirectedJoin.inr d` is injective. -/
theorem inr_injective (d : ℕ) : Function.Injective (inr (V₁ := V₁) (V₂ := V₂) d) :=
  fun _ _ h ↦ Sum.inr.inj (congrArg DirectedJoin.val h)

/-- Equality characterization for `inl d`. -/
@[simp, grind =] theorem inl_inj {d : ℕ} {u₁ u₂ : V₁} :
    inl (V₂ := V₂) d u₁ = inl d u₂ ↔ u₁ = u₂ := (inl_injective d).eq_iff

/-- Equality characterization for `inr d`. -/
@[simp, grind =] theorem inr_inj {d : ℕ} {w₁ w₂ : V₂} :
    inr (V₁ := V₁) d w₁ = inr d w₂ ↔ w₁ = w₂ := (inr_injective d).eq_iff

/-- Left and right summand vertices in `DirectedJoin V₁ V₂ d` are distinct. -/
@[simp] theorem inl_ne_inr (d : ℕ) (u : V₁) (w : V₂) : inl d u ≠ inr d w :=
  fun h ↦ Sum.inl_ne_inr (congrArg DirectedJoin.val h)

/-- Right and left summand vertices in `DirectedJoin V₁ V₂ d` are distinct. -/
@[simp] theorem inr_ne_inl (d : ℕ) (w : V₂) (u : V₁) : inr d w ≠ inl d u :=
  fun h ↦ Sum.inr_ne_inl (congrArg DirectedJoin.val h)

/-- Every vertex of `DirectedJoin V₁ V₂ d` is either `inl d u` or `inr d w`. -/
theorem eq_inl_or_eq_inr {d : ℕ} (x : DirectedJoin V₁ V₂ d) :
    (∃ u : V₁, x = inl d u) ∨ (∃ w : V₂, x = inr d w) := by
  rcases x with ⟨u | w⟩
  · exact Or.inl ⟨u, rfl⟩
  · exact Or.inr ⟨w, rfl⟩

/-- Canonical equivalence between `DirectedJoin V₁ V₂ d` and `V₁ ⊕ V₂`. -/
@[simps]
def equivSum (V₁ : Type u₁) (V₂ : Type u₂) (d : ℕ) : DirectedJoin V₁ V₂ d ≃ V₁ ⊕ V₂ where
  toFun := val
  invFun := DirectedJoin.mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- Decidable equality on vertices of `DirectedJoin V₁ V₂ d`. -/
instance instDecidableEq [DecidableEq V₁] [DecidableEq V₂] (d : ℕ) :
    DecidableEq (DirectedJoin V₁ V₂ d) :=
  (equivSum V₁ V₂ d).injective.decidableEq

/-- `Fintype` instance on vertices of `DirectedJoin V₁ V₂ d`. -/
instance instFintype [Fintype V₁] [Fintype V₂] (d : ℕ) : Fintype (DirectedJoin V₁ V₂ d) :=
  Fintype.ofEquiv (V₁ ⊕ V₂) (equivSum V₁ V₂ d).symm

/-- `Finite` instance on vertices of `DirectedJoin V₁ V₂ d`. -/
instance instFinite [Finite V₁] [Finite V₂] (d : ℕ) : Finite (DirectedJoin V₁ V₂ d) :=
  Finite.of_equiv (V₁ ⊕ V₂) (equivSum V₁ V₂ d).symm

/-- `DirectedJoin V₁ V₂ d` is empty when both `V₁` and `V₂` are empty. -/
instance instIsEmpty [IsEmpty V₁] [IsEmpty V₂] (d : ℕ) : IsEmpty (DirectedJoin V₁ V₂ d) :=
  (equivSum V₁ V₂ d).isEmpty_congr.mpr inferInstance

/-- `DirectedJoin V₁ V₂ d` is nonempty when `V₁` is nonempty. -/
instance instNonemptyLeft [Nonempty V₁] (d : ℕ) : Nonempty (DirectedJoin V₁ V₂ d) :=
  ⟨inl d (Classical.arbitrary V₁)⟩

/-- `DirectedJoin V₁ V₂ d` is nonempty when `V₂` is nonempty. -/
instance instNonemptyRight [Nonempty V₂] (d : ℕ) : Nonempty (DirectedJoin V₁ V₂ d) :=
  ⟨inr d (Classical.arbitrary V₂)⟩

/-- `DirectedJoin V₁ V₂ d` is nontrivial when `V₁` is nontrivial. -/
instance instNontrivialLeft [Nontrivial V₁] (d : ℕ) : Nontrivial (DirectedJoin V₁ V₂ d) :=
  (inl_injective (V₂ := V₂) d).nontrivial

/-- `DirectedJoin V₁ V₂ d` is nontrivial when `V₂` is nontrivial. -/
instance instNontrivialRight [Nontrivial V₂] (d : ℕ) : Nontrivial (DirectedJoin V₁ V₂ d) :=
  (inr_injective (V₁ := V₁) d).nontrivial

/-- `DirectedJoin V₁ V₂ d` is nontrivial whenever both `V₁` and `V₂` are nonempty. -/
instance instNontrivialOfNonempty [Nonempty V₁] [Nonempty V₂] (d : ℕ) :
    Nontrivial (DirectedJoin V₁ V₂ d) :=
  ⟨⟨inl d (Classical.arbitrary V₁), inr d (Classical.arbitrary V₂), inl_ne_inr d _ _⟩⟩

/-- Vertex count of `DirectedJoin V₁ V₂ d`. -/
@[simp, grind =]
theorem card_vertex [Fintype V₁] [Fintype V₂] (d : ℕ) :
    Fintype.card (DirectedJoin V₁ V₂ d) = Fintype.card V₁ + Fintype.card V₂ := by
  rw [Fintype.card_congr (equivSum V₁ V₂ d), Fintype.card_sum]

end Vertices

section Quiver

variable {V₁ : Type u₁} [Quiver.{v₁} V₁] {V₂ : Type u₂} [Quiver.{v₂} V₂]

/-- Quiver instance on `DirectedJoin V₁ V₂ d`: internal arrows of `V₁` and `V₂` are preserved,
every vertex of `V₂` has `d` directed arrows to every vertex of `V₁`, and there are zero arrows
from `V₁` to `V₂`. -/
instance instQuiver (V₁ : Type u₁) [Quiver.{v₁} V₁] (V₂ : Type u₂) [Quiver.{v₂} V₂]
    (d : ℕ) : Quiver.{max v₁ v₂} (DirectedJoin V₁ V₂ d) where
  Hom x y :=
    match x.val, y.val with
    | .inl u₁, .inl u₂ => ULift.{v₂} (u₁ ⟶ u₂)
    | .inr w₁, .inr w₂ => ULift.{v₁} (w₁ ⟶ w₂)
    | .inr _, .inl _ => ULift.{max v₁ v₂} (Fin d)
    | .inl _, .inr _ => PEmpty.{max v₁ v₂ + 1}

/-- Canonical equivalence `(inl d u₁ ⟶ inl d u₂) ≃ (u₁ ⟶ u₂)` on left-summand arrows. -/
def inlHomEquiv (d : ℕ) (u₁ u₂ : V₁) : (inl (V₂ := V₂) d u₁ ⟶ inl d u₂) ≃ (u₁ ⟶ u₂) :=
  _root_.Equiv.ulift

/-- Canonical equivalence `(inr d w₁ ⟶ inr d w₂) ≃ (w₁ ⟶ w₂)` on right-summand arrows. -/
def inrHomEquiv (d : ℕ) (w₁ w₂ : V₂) : (inr (V₁ := V₁) d w₁ ⟶ inr d w₂) ≃ (w₁ ⟶ w₂) :=
  _root_.Equiv.ulift

/-- Canonical equivalence `(inr d w ⟶ inl d u) ≃ Fin d` on cross arrows from `V₂` to `V₁`. -/
def inrToInlEquiv (d : ℕ) (w : V₂) (u : V₁) : (inr (V₁ := V₁) d w ⟶ inl d u) ≃ Fin d :=
  _root_.Equiv.ulift

/-- There are zero directed arrows from any left vertex `inl d u` to any right vertex `inr d w`. -/
instance instIsEmptyInlToInr (d : ℕ) (u : V₁) (w : V₂) :
    IsEmpty (inl (V₂ := V₂) d u ⟶ inr d w) :=
  inferInstanceAs (IsEmpty PEmpty.{max v₁ v₂ + 1})

/-- `Fintype` instance on left-to-left hom-types in `DirectedJoin V₁ V₂ d`. -/
instance instFintypeHomInlInl (d : ℕ) (u₁ u₂ : V₁) [Fintype (u₁ ⟶ u₂)] :
    Fintype (inl (V₂ := V₂) d u₁ ⟶ inl d u₂) :=
  Fintype.ofEquiv (u₁ ⟶ u₂) (inlHomEquiv d u₁ u₂).symm

/-- `Fintype` instance on right-to-right hom-types in `DirectedJoin V₁ V₂ d`. -/
instance instFintypeHomInrInr (d : ℕ) (w₁ w₂ : V₂) [Fintype (w₁ ⟶ w₂)] :
    Fintype (inr (V₁ := V₁) d w₁ ⟶ inr d w₂) :=
  Fintype.ofEquiv (w₁ ⟶ w₂) (inrHomEquiv d w₁ w₂).symm

/-- `Fintype` instance on right-to-left cross hom-types in `DirectedJoin V₁ V₂ d`. -/
instance instFintypeHomInrInl (d : ℕ) (w : V₂) (u : V₁) :
    Fintype (inr (V₁ := V₁) d w ⟶ inl d u) :=
  Fintype.ofEquiv (Fin d) (inrToInlEquiv d w u).symm

/-- `Fintype` instance on empty left-to-right hom-types in `DirectedJoin V₁ V₂ d`. -/
instance instFintypeHomInlInr (d : ℕ) (u : V₁) (w : V₂) :
    Fintype (inl (V₂ := V₂) d u ⟶ inr d w) :=
  Fintype.ofIsEmpty

/-- `Fintype` instance on all hom-types of `DirectedJoin V₁ V₂ d` when `V₁` and `V₂` are locally
finite. -/
instance instFintypeHom [∀ a b : V₁, Fintype (a ⟶ b)] [∀ c e : V₂, Fintype (c ⟶ e)]
    (d : ℕ) (x y : DirectedJoin V₁ V₂ d) : Fintype (x ⟶ y) :=
  match x, y with
  | ⟨.inl u₁⟩, ⟨.inl u₂⟩ => instFintypeHomInlInl d u₁ u₂
  | ⟨.inr w₁⟩, ⟨.inr w₂⟩ => instFintypeHomInrInr d w₁ w₂
  | ⟨.inr w⟩, ⟨.inl u⟩ => instFintypeHomInrInl d w u
  | ⟨.inl u⟩, ⟨.inr w⟩ => instFintypeHomInlInr d u w

/-- `DecidableEq` instance on left-to-left hom-types in `DirectedJoin V₁ V₂ d`. -/
instance instDecidableEqHomInlInl (d : ℕ) (u₁ u₂ : V₁) [DecidableEq (u₁ ⟶ u₂)] :
    DecidableEq (inl (V₂ := V₂) d u₁ ⟶ inl d u₂) :=
  (inlHomEquiv d u₁ u₂).injective.decidableEq

/-- `DecidableEq` instance on right-to-right hom-types in `DirectedJoin V₁ V₂ d`. -/
instance instDecidableEqHomInrInr (d : ℕ) (w₁ w₂ : V₂) [DecidableEq (w₁ ⟶ w₂)] :
    DecidableEq (inr (V₁ := V₁) d w₁ ⟶ inr d w₂) :=
  (inrHomEquiv d w₁ w₂).injective.decidableEq

/-- `DecidableEq` instance on right-to-left cross hom-types in `DirectedJoin V₁ V₂ d`. -/
instance instDecidableEqHomInrInl (d : ℕ) (w : V₂) (u : V₁) :
    DecidableEq (inr (V₁ := V₁) d w ⟶ inl d u) :=
  (inrToInlEquiv d w u).injective.decidableEq

/-- `DecidableEq` instance on empty left-to-right hom-types in `DirectedJoin V₁ V₂ d`. -/
instance instDecidableEqHomInlInr (d : ℕ) (u : V₁) (w : V₂) :
    DecidableEq (inl (V₂ := V₂) d u ⟶ inr d w) :=
  fun f ↦ isEmptyElim f

/-- `DecidableEq` instance on all hom-types of `DirectedJoin V₁ V₂ d`. -/
instance instDecidableEqHom [∀ a b : V₁, DecidableEq (a ⟶ b)] [∀ c e : V₂, DecidableEq (c ⟶ e)]
    (d : ℕ) (x y : DirectedJoin V₁ V₂ d) : DecidableEq (x ⟶ y) :=
  match x, y with
  | ⟨.inl u₁⟩, ⟨.inl u₂⟩ => instDecidableEqHomInlInl d u₁ u₂
  | ⟨.inr w₁⟩, ⟨.inr w₂⟩ => instDecidableEqHomInrInr d w₁ w₂
  | ⟨.inr w⟩, ⟨.inl u⟩ => instDecidableEqHomInrInl d w u
  | ⟨.inl u⟩, ⟨.inr w⟩ => instDecidableEqHomInlInr d u w

/-- Cardinality of left-to-left hom-types in `DirectedJoin V₁ V₂ d`. -/
@[simp]
theorem card_hom_inl_inl (d : ℕ) (u₁ u₂ : V₁) [Fintype (u₁ ⟶ u₂)] :
    Fintype.card (inl (V₂ := V₂) d u₁ ⟶ inl d u₂) = Fintype.card (u₁ ⟶ u₂) :=
  Fintype.card_congr (inlHomEquiv d u₁ u₂)

/-- Cardinality of right-to-right hom-types in `DirectedJoin V₁ V₂ d`. -/
@[simp]
theorem card_hom_inr_inr (d : ℕ) (w₁ w₂ : V₂) [Fintype (w₁ ⟶ w₂)] :
    Fintype.card (inr (V₁ := V₁) d w₁ ⟶ inr d w₂) = Fintype.card (w₁ ⟶ w₂) :=
  Fintype.card_congr (inrHomEquiv d w₁ w₂)

/-- Cardinality of right-to-left cross hom-types in `DirectedJoin V₁ V₂ d` is `d`. -/
@[simp]
theorem card_hom_inr_inl (d : ℕ) (w : V₂) (u : V₁) :
    Fintype.card (inr (V₁ := V₁) d w ⟶ inl d u) = d := by
  rw [Fintype.card_congr (inrToInlEquiv d w u), Fintype.card_fin]

/-- Cardinality of left-to-right hom-types in `DirectedJoin V₁ V₂ d` is `0`. -/
theorem card_hom_inl_inr (d : ℕ) (u : V₁) (w : V₂) :
    Fintype.card (inl (V₂ := V₂) d u ⟶ inr d w) = 0 :=
  Fintype.card_eq_zero

/-- Outgoing star equivalence for a left vertex `inl d u` in `DirectedJoin V₁ V₂ d`, since no
arrows leave `V₁` toward `V₂`. -/
def starInlEquiv (d : ℕ) (u : V₁) : Star (inl (V₂ := V₂) d u) ≃ Star u where
  toFun
    | ⟨⟨.inl u'⟩, f⟩ => ⟨u', inlHomEquiv d u u' f⟩
    | ⟨⟨.inr w⟩, f⟩ => (instIsEmptyInlToInr d u w).elim f
  invFun s := ⟨inl d s.1, (inlHomEquiv d u s.1).symm s.2⟩
  left_inv
    | ⟨⟨.inl _⟩, _⟩ => rfl
    | ⟨⟨.inr w⟩, f⟩ => (instIsEmptyInlToInr d u w).elim f
  right_inv := fun ⟨_, _⟩ ↦ rfl

/-- Outgoing star equivalence for a right vertex `inr d w` in `DirectedJoin V₁ V₂ d`, decomposing
into `d` cross arrows to each vertex of `V₁` plus the internal outgoing star `Star w` in `V₂`. -/
def starInrEquiv (d : ℕ) (w : V₂) : Star (inr (V₁ := V₁) d w) ≃ (V₁ × Fin d) ⊕ Star w where
  toFun
    | ⟨⟨.inl u⟩, f⟩ => Sum.inl (u, inrToInlEquiv d w u f)
    | ⟨⟨.inr w'⟩, f⟩ => Sum.inr ⟨w', inrHomEquiv d w w' f⟩
  invFun
    | Sum.inl (u, k) => ⟨inl d u, (inrToInlEquiv d w u).symm k⟩
    | Sum.inr ⟨w', f⟩ => ⟨inr d w', (inrHomEquiv d w w').symm f⟩
  left_inv
    | ⟨⟨.inl _⟩, _⟩ => rfl
    | ⟨⟨.inr _⟩, _⟩ => rfl
  right_inv
    | Sum.inl (_, _) => rfl
    | Sum.inr ⟨_, _⟩ => rfl

/-- Outgoing-star cardinality at a left vertex `inl d u` in `DirectedJoin V₁ V₂ d`. -/
theorem card_star_inl [Fintype V₁] [Fintype V₂]
    [∀ a b : V₁, Fintype (a ⟶ b)] [∀ c e : V₂, Fintype (c ⟶ e)] (d : ℕ) (u : V₁) :
    Fintype.card (Star (inl (V₂ := V₂) d u)) = Fintype.card (Star u) :=
  Fintype.card_congr (starInlEquiv d u)

/-- Outgoing-star cardinality at a right vertex `inr d w` in `DirectedJoin V₁ V₂ d`. -/
theorem card_star_inr [Fintype V₁] [Fintype V₂]
    [∀ a b : V₁, Fintype (a ⟶ b)] [∀ c e : V₂, Fintype (c ⟶ e)] (d : ℕ) (w : V₂) :
    Fintype.card (Star (inr (V₁ := V₁) d w)) =
      Fintype.card V₁ * d + Fintype.card (Star w) := by
  rw [Fintype.card_congr (starInrEquiv d w), Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]

/-- Incoming costar equivalence for a right vertex `inr d w` in `DirectedJoin V₁ V₂ d`, since no
arrows enter `V₂` from `V₁`. -/
def costarInrEquiv (d : ℕ) (w : V₂) : Costar (inr (V₁ := V₁) d w) ≃ Costar w where
  toFun
    | ⟨⟨.inl u⟩, f⟩ => (instIsEmptyInlToInr d u w).elim f
    | ⟨⟨.inr w'⟩, f⟩ => ⟨w', inrHomEquiv d w' w f⟩
  invFun s := ⟨inr d s.1, (inrHomEquiv d s.1 w).symm s.2⟩
  left_inv
    | ⟨⟨.inl u⟩, f⟩ => (instIsEmptyInlToInr d u w).elim f
    | ⟨⟨.inr _⟩, _⟩ => rfl
  right_inv := fun ⟨_, _⟩ ↦ rfl

/-- Incoming costar equivalence for a left vertex `inl d u` in `DirectedJoin V₁ V₂ d`, decomposing
into the internal costar `Costar u` in `V₁` plus `d` cross arrows from each vertex of `V₂`. -/
def costarInlEquiv (d : ℕ) (u : V₁) : Costar (inl (V₂ := V₂) d u) ≃ Costar u ⊕ (V₂ × Fin d) where
  toFun
    | ⟨⟨.inl u'⟩, f⟩ => Sum.inl ⟨u', inlHomEquiv d u' u f⟩
    | ⟨⟨.inr w⟩, f⟩ => Sum.inr (w, inrToInlEquiv d w u f)
  invFun
    | Sum.inl ⟨u', f⟩ => ⟨inl d u', (inlHomEquiv d u' u).symm f⟩
    | Sum.inr (w, k) => ⟨inr d w, (inrToInlEquiv d w u).symm k⟩
  left_inv
    | ⟨⟨.inl _⟩, _⟩ => rfl
    | ⟨⟨.inr _⟩, _⟩ => rfl
  right_inv
    | Sum.inl ⟨_, _⟩ => rfl
    | Sum.inr (_, _) => rfl

/-- A left vertex `inl d u` is a sink in `DirectedJoin V₁ V₂ d` iff `u` is a sink in `V₁`. -/
@[simp, grind =]
theorem isSink_inl_iff (d : ℕ) (u : V₁) :
    TauCeti.Quiver.IsSink (inl (V₂ := V₂) d u) ↔ TauCeti.Quiver.IsSink u := by
  rw [isSink_iff_isEmpty_star, isSink_iff_isEmpty_star]
  exact (starInlEquiv d u).isEmpty_congr

/-- A right vertex `inr d w` is a source in `DirectedJoin V₁ V₂ d` iff `w` is a source in `V₂`. -/
@[simp, grind =]
theorem isSource_inr_iff (d : ℕ) (w : V₂) :
    TauCeti.Quiver.IsSource (inr (V₁ := V₁) d w) ↔ TauCeti.Quiver.IsSource w := by
  rw [isSource_iff_isEmpty_costar, isSource_iff_isEmpty_costar]
  exact (costarInrEquiv d w).isEmpty_congr

end Quiver

section Morphisms

/-- Congruence of `DirectedJoin` along quiver isomorphisms of both summands and equality of cross
multiplicities. -/
def congr {V₁ : Type u₁} [Quiver.{v₁} V₁] {W₁ : Type u₃} [Quiver.{v₃} W₁]
    {V₂ : Type u₂} [Quiver.{v₂} V₂] {W₂ : Type u₄} [Quiver.{v₄} W₂]
    (e₁ : Quiver.Equiv V₁ W₁) (e₂ : Quiver.Equiv V₂ W₂) {d₁ d₂ : ℕ} (hd : d₁ = d₂) :
    Quiver.Equiv (DirectedJoin V₁ V₂ d₁) (DirectedJoin W₁ W₂ d₂) where
  objEquiv :=
    (equivSum V₁ V₂ d₁).trans
      ((_root_.Equiv.sumCongr e₁.objEquiv e₂.objEquiv).trans (equivSum W₁ W₂ d₂).symm)
  homEquiv {x y} :=
    match x, y with
    | ⟨.inl u₁⟩, ⟨.inl u₂⟩ =>
      (inlHomEquiv d₁ u₁ u₂).trans
        (e₁.homEquiv.trans (inlHomEquiv d₂ (e₁.objEquiv u₁) (e₁.objEquiv u₂)).symm)
    | ⟨.inr w₁⟩, ⟨.inr w₂⟩ =>
      (inrHomEquiv d₁ w₁ w₂).trans
        (e₂.homEquiv.trans (inrHomEquiv d₂ (e₂.objEquiv w₁) (e₂.objEquiv w₂)).symm)
    | ⟨.inr w⟩, ⟨.inl u⟩ =>
      (inrToInlEquiv d₁ w u).trans
        ((finCongr hd).trans (inrToInlEquiv d₂ (e₂.objEquiv w) (e₁.objEquiv u)).symm)
    | ⟨.inl u⟩, ⟨.inr w⟩ =>
      _root_.Equiv.equivOfIsEmpty
        (inl d₁ u ⟶ inr d₁ w) (inl d₂ (e₁.objEquiv u) ⟶ inr d₂ (e₂.objEquiv w))

/-- Vertex action of `DirectedJoin.congr` on `inl d₁ u`. -/
@[simp, grind =] theorem congr_objEquiv_inl {V₁ : Type u₁} [Quiver.{v₁} V₁]
    {W₁ : Type u₃} [Quiver.{v₃} W₁] {V₂ : Type u₂} [Quiver.{v₂} V₂]
    {W₂ : Type u₄} [Quiver.{v₄} W₂]
    (e₁ : Quiver.Equiv V₁ W₁) (e₂ : Quiver.Equiv V₂ W₂) {d₁ d₂ : ℕ} (hd : d₁ = d₂) (u : V₁) :
    (congr e₁ e₂ hd).objEquiv (inl d₁ u) = inl d₂ (e₁.objEquiv u) := rfl

/-- Vertex action of `DirectedJoin.congr` on `inr d₁ w`. -/
@[simp, grind =] theorem congr_objEquiv_inr {V₁ : Type u₁} [Quiver.{v₁} V₁]
    {W₁ : Type u₃} [Quiver.{v₃} W₁] {V₂ : Type u₂} [Quiver.{v₂} V₂]
    {W₂ : Type u₄} [Quiver.{v₄} W₂]
    (e₁ : Quiver.Equiv V₁ W₁) (e₂ : Quiver.Equiv V₂ W₂) {d₁ d₂ : ℕ} (hd : d₁ = d₂) (w : V₂) :
    (congr e₁ e₂ hd).objEquiv (inr d₁ w) = inr d₂ (e₂.objEquiv w) := rfl

/-- Canonical quiver isomorphism `DirectedJoin V₁ V₂ d ≃ V₁` when the right factor `V₂` is empty. -/
def emptyRightEquiv (V₁ : Type u₁) [Quiver.{v₁} V₁] (V₂ : Type u₂) [Quiver.{v₂} V₂]
    [IsEmpty V₂] (d : ℕ) : Quiver.Equiv (DirectedJoin V₁ V₂ d) V₁ where
  objEquiv :=
    { toFun := fun x ↦ match x.val with | .inl u => u | .inr w => isEmptyElim w
      invFun := inl d
      left_inv := fun ⟨x⟩ ↦ by cases x with | inl _ => rfl | inr w => exact isEmptyElim w
      right_inv := fun _ ↦ rfl }
  homEquiv {x y} :=
    match x, y with
    | ⟨.inl u₁⟩, ⟨.inl u₂⟩ => inlHomEquiv d u₁ u₂
    | ⟨.inl _⟩, ⟨.inr w⟩ => isEmptyElim w
    | ⟨.inr w⟩, _ => isEmptyElim w

/-- Vertex action of `emptyRightEquiv` on `inl d u`. -/
@[simp, grind =] theorem emptyRightEquiv_objEquiv_inl (V₁ : Type u₁) [Quiver.{v₁} V₁]
    (V₂ : Type u₂) [Quiver.{v₂} V₂] [IsEmpty V₂] (d : ℕ) (u : V₁) :
    (emptyRightEquiv V₁ V₂ d).objEquiv (inl d u) = u := rfl

/-- Canonical quiver isomorphism `DirectedJoin V₁ V₂ d ≃ V₂` when the left factor `V₁` is empty. -/
def emptyLeftEquiv (V₁ : Type u₁) [Quiver.{v₁} V₁] [IsEmpty V₁]
    (V₂ : Type u₂) [Quiver.{v₂} V₂] (d : ℕ) : Quiver.Equiv (DirectedJoin V₁ V₂ d) V₂ where
  objEquiv :=
    { toFun := fun x ↦ match x.val with | .inl u => isEmptyElim u | .inr w => w
      invFun := inr d
      left_inv := fun ⟨x⟩ ↦ by cases x with | inl u => exact isEmptyElim u | inr _ => rfl
      right_inv := fun _ ↦ rfl }
  homEquiv {x y} :=
    match x, y with
    | ⟨.inr w₁⟩, ⟨.inr w₂⟩ => inrHomEquiv d w₁ w₂
    | ⟨.inr _⟩, ⟨.inl u⟩ => isEmptyElim u
    | ⟨.inl u⟩, _ => isEmptyElim u

/-- Vertex action of `emptyLeftEquiv` on `inr d w`. -/
@[simp, grind =] theorem emptyLeftEquiv_objEquiv_inr (V₁ : Type u₁) [Quiver.{v₁} V₁] [IsEmpty V₁]
    (V₂ : Type u₂) [Quiver.{v₂} V₂] (d : ℕ) (w : V₂) :
    (emptyLeftEquiv V₁ V₂ d).objEquiv (inr d w) = w := rfl

end Morphisms

end DirectedJoin

/-! ### Disjoint Copies of a Quiver -/

/-- The disjoint union of `m` copies of a quiver `V`, with vertex set `Fin m × V` and arrows
confined within each individual copy `i : Fin m`. -/
@[ext]
structure DisjointCopies (m : ℕ) (V : Type u) : Type u where
  /-- Index of the copy in `Fin m`. -/
  idx : Fin m
  /-- Underlying vertex in `V`. -/
  val : V

namespace DisjointCopies

section Vertices

/-- Canonical equivalence between vertices of `DisjointCopies m V` and `Fin m × V`. -/
@[simps]
def equivProd (m : ℕ) (V : Type u) : DisjointCopies m V ≃ Fin m × V where
  toFun x := (x.idx, x.val)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Decidable equality on vertices of `DisjointCopies m V`. -/
instance instDecidableEq (m : ℕ) (V : Type u) [DecidableEq V] :
    DecidableEq (DisjointCopies m V) :=
  (equivProd m V).injective.decidableEq

/-- `Fintype` instance on vertices of `DisjointCopies m V`. -/
instance instFintype (m : ℕ) (V : Type u) [Fintype V] : Fintype (DisjointCopies m V) :=
  Fintype.ofEquiv (Fin m × V) (equivProd m V).symm

/-- `Finite` instance on vertices of `DisjointCopies m V`. -/
instance instFinite (m : ℕ) (V : Type u) [Finite V] : Finite (DisjointCopies m V) :=
  Finite.of_equiv (Fin m × V) (equivProd m V).symm

/-- `DisjointCopies 0 V` has no vertices. -/
instance zeroIsEmpty (V : Type u) : IsEmpty (DisjointCopies 0 V) :=
  ⟨fun x ↦ Fin.elim0 x.idx⟩

/-- `DisjointCopies m V` is empty whenever `V` is empty. -/
instance instIsEmptyOfRight (m : ℕ) (V : Type u) [IsEmpty V] : IsEmpty (DisjointCopies m V) :=
  ⟨fun x ↦ isEmptyElim x.val⟩

/-- `DisjointCopies m V` is nonempty when `m ≠ 0` and `V` is nonempty. -/
instance instNonempty (m : ℕ) (V : Type u) [NeZero m] [Nonempty V] :
    Nonempty (DisjointCopies m V) :=
  ⟨⟨0, Classical.arbitrary V⟩⟩

/-- `DisjointCopies m V` is nontrivial when `m ≠ 0` and `V` is nontrivial. -/
instance instNontrivialOfRight (m : ℕ) (V : Type u) [NeZero m] [Nontrivial V] :
    Nontrivial (DisjointCopies m V) :=
  let ⟨u, v, huv⟩ := exists_pair_ne V
  ⟨⟨⟨0, u⟩, ⟨0, v⟩, fun h ↦ huv (congrArg DisjointCopies.val h)⟩⟩

/-- `DisjointCopies m V` is nontrivial when `1 < m` and `V` is nonempty. -/
instance instNontrivialOfLeft (m : ℕ) (V : Type u) [Fact (1 < m)] [Nonempty V] :
    Nontrivial (DisjointCopies m V) :=
  have hm : 1 < m := Fact.out
  let v := Classical.arbitrary V
  ⟨⟨⟨⟨0, by omega⟩, v⟩, ⟨⟨1, hm⟩, v⟩, fun h ↦ by
    have hidx : (0 : ℕ) = 1 := congrArg (fun x ↦ x.idx.val) h
    omega⟩⟩

/-- Direct `[Nontrivial]` instance for `DisjointCopies (k + 2) V` when `V` is nonempty. -/
instance instNontrivialAddTwo (k : ℕ) (V : Type u) [Nonempty V] :
    Nontrivial (DisjointCopies (k + 2) V) :=
  have : Fact (1 < k + 2) := ⟨by omega⟩
  inferInstance

/-- Vertex count of `DisjointCopies m V` is `m * Fintype.card V`. -/
@[simp, grind =]
theorem card_vertex (m : ℕ) (V : Type u) [Fintype V] :
    Fintype.card (DisjointCopies m V) = m * Fintype.card V := by
  rw [Fintype.card_congr (equivProd m V), Fintype.card_prod, Fintype.card_fin]

end Vertices

section Quiver

variable {V : Type u} [Quiver.{v} V]

/-- Quiver instance on `DisjointCopies m V` with arrows `x.val ⟶ y.val` when `x.idx = y.idx` and
no arrows between distinct copies. -/
instance instQuiver (m : ℕ) (V : Type u) [Quiver.{v} V] :
    Quiver.{v} (DisjointCopies m V) where
  Hom x y := PSigma fun _ : x.idx = y.idx ↦ (x.val ⟶ y.val)

/-- Canonical equivalence `(x ⟶ y) ≃ (x.val ⟶ y.val)` whenever `x` and `y` lie in the same copy
(`x.idx = y.idx`). -/
def sameHomEquivOfIdxEq {m : ℕ} {x y : DisjointCopies m V} (h : x.idx = y.idx) :
    (x ⟶ y) ≃ (x.val ⟶ y.val) where
  toFun f := f.2
  invFun g := ⟨h, g⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Canonical equivalence `(⟨i, u⟩ ⟶ ⟨i, v⟩) ≃ (u ⟶ v)` within copy `i : Fin m`. -/
def sameHomEquiv {m : ℕ} (i : Fin m) (u v : V) :
    ((⟨i, u⟩ : DisjointCopies m V) ⟶ ⟨i, v⟩) ≃ (u ⟶ v) :=
  sameHomEquivOfIdxEq rfl

/-- There are no directed arrows between vertices in distinct copies (`x.idx ≠ y.idx`). -/
theorem isEmpty_hom_of_idx_ne {m : ℕ} {x y : DisjointCopies m V} (h : x.idx ≠ y.idx) :
    IsEmpty (x ⟶ y) :=
  ⟨fun f ↦ h f.1⟩

/-- `DecidableEq` instance on hom-types of `DisjointCopies m V`. -/
instance instDecidableEqHom {m : ℕ} (x y : DisjointCopies m V) [DecidableEq (x.val ⟶ y.val)] :
    DecidableEq (x ⟶ y) :=
  if h : x.idx = y.idx then
    (sameHomEquivOfIdxEq h).injective.decidableEq
  else
    fun f ↦ (isEmpty_hom_of_idx_ne h).elim f

/-- `Fintype` instance on hom-types of `DisjointCopies m V`. -/
instance instFintypeHom {m : ℕ} (x y : DisjointCopies m V) [Fintype (x.val ⟶ y.val)] :
    Fintype (x ⟶ y) :=
  if h : x.idx = y.idx then
    Fintype.ofEquiv (x.val ⟶ y.val) (sameHomEquivOfIdxEq h).symm
  else
    @Fintype.ofIsEmpty _ (isEmpty_hom_of_idx_ne h)

/-- Hom-type cardinality within the same copy `i : Fin m` of `DisjointCopies m V`. -/
@[simp]
theorem card_hom_same {m : ℕ} (i : Fin m) (u v : V) [Fintype (u ⟶ v)] :
    Fintype.card ((⟨i, u⟩ : DisjointCopies m V) ⟶ ⟨i, v⟩) = Fintype.card (u ⟶ v) :=
  Fintype.card_congr (sameHomEquiv i u v)

/-- Hom-type cardinality when `x.idx = y.idx` in `DisjointCopies m V`. -/
theorem card_hom_of_idx_eq {m : ℕ} {x y : DisjointCopies m V} [Fintype (x.val ⟶ y.val)]
    (h : x.idx = y.idx) : Fintype.card (x ⟶ y) = Fintype.card (x.val ⟶ y.val) :=
  Fintype.card_congr (sameHomEquivOfIdxEq h)

/-- Hom-type cardinality between distinct copies (`x.idx ≠ y.idx`) is `0`. -/
@[simp]
theorem card_hom_of_idx_ne {m : ℕ} {x y : DisjointCopies m V} [Fintype (x ⟶ y)]
    (h : x.idx ≠ y.idx) : Fintype.card (x ⟶ y) = 0 := by
  have := isEmpty_hom_of_idx_ne h
  exact Fintype.card_eq_zero

/-- Canonical equivalence between the outgoing star `Star x` in `DisjointCopies m V` and
`Star x.val` in `V`. -/
def starEquiv {m : ℕ} (x : DisjointCopies m V) : Star x ≃ Star x.val where
  toFun s := ⟨s.1.val, s.2.2⟩
  invFun s := ⟨⟨x.idx, s.1⟩, ⟨rfl, s.2⟩⟩
  left_inv := fun ⟨⟨_, _⟩, ⟨hj, _⟩⟩ ↦ by
    dsimp at hj
    subst hj
    rfl
  right_inv := fun ⟨_, _⟩ ↦ rfl

/-- Outgoing-star cardinality at `x : DisjointCopies m V` equals `Fintype.card (Star x.val)`. -/
theorem card_star {m : ℕ} [Fintype V] [∀ a b : V, Fintype (a ⟶ b)] (x : DisjointCopies m V) :
    Fintype.card (Star x) = Fintype.card (Star x.val) :=
  Fintype.card_congr (starEquiv x)

/-- Canonical equivalence between the incoming costar `Costar x` in `DisjointCopies m V` and
`Costar x.val` in `V`. -/
def costarEquiv {m : ℕ} (x : DisjointCopies m V) : Costar x ≃ Costar x.val where
  toFun s := ⟨s.1.val, s.2.2⟩
  invFun s := ⟨⟨x.idx, s.1⟩, ⟨rfl, s.2⟩⟩
  left_inv := fun ⟨⟨_, _⟩, ⟨hj, _⟩⟩ ↦ by
    dsimp at hj
    subst hj
    rfl
  right_inv := fun ⟨_, _⟩ ↦ rfl

/-- Incoming-costar cardinality at `x : DisjointCopies m V` equals `Fintype.card (Costar x.val)`. -/
theorem card_costar {m : ℕ} [Fintype V] [∀ a b : V, Fintype (a ⟶ b)] (x : DisjointCopies m V) :
    Fintype.card (Costar x) = Fintype.card (Costar x.val) :=
  Fintype.card_congr (costarEquiv x)

end Quiver

section Morphisms

/-- Congruence of `DisjointCopies` along equality of copy counts and quiver isomorphism of the
fiber quiver. -/
def congr {m₁ m₂ : ℕ} {V : Type u₁} [Quiver.{v₁} V] {W : Type u₂} [Quiver.{v₂} W]
    (hm : m₁ = m₂) (e : Quiver.Equiv V W) :
    Quiver.Equiv (DisjointCopies m₁ V) (DisjointCopies m₂ W) where
  objEquiv :=
    (equivProd m₁ V).trans
      (((finCongr hm).prodCongr e.objEquiv).trans (equivProd m₂ W).symm)
  homEquiv :=
    { toFun := fun f ↦ ⟨congrArg (finCongr hm) f.1, e.homEquiv f.2⟩
      invFun := fun g ↦ ⟨(finCongr hm).injective g.1, e.homEquiv.symm g.2⟩
      left_inv := fun f ↦ PSigma.ext rfl (heq_of_eq (e.homEquiv.symm_apply_apply f.2))
      right_inv := fun g ↦ PSigma.ext rfl (heq_of_eq (e.homEquiv.apply_symm_apply g.2)) }

/-- Vertex action of `DisjointCopies.congr` on `⟨i, v⟩`. -/
@[simp, grind =] theorem congr_objEquiv_apply {m₁ m₂ : ℕ} {V : Type u₁} [Quiver.{v₁} V]
    {W : Type u₂} [Quiver.{v₂} W] (hm : m₁ = m₂) (e : Quiver.Equiv V W)
    (i : Fin m₁) (v : V) : (congr hm e).objEquiv ⟨i, v⟩ = ⟨finCongr hm i, e.objEquiv v⟩ := rfl

/-- Canonical quiver isomorphism `DisjointCopies 1 V ≃ V`. -/
def oneEquiv (V : Type u) [Quiver.{v} V] : Quiver.Equiv (DisjointCopies 1 V) V where
  objEquiv :=
    { toFun := DisjointCopies.val
      invFun := fun v ↦ ⟨0, v⟩
      left_inv := fun ⟨i, _⟩ ↦ by
        have hi : (0 : Fin 1) = i := Subsingleton.elim _ _
        cases hi
        rfl
      right_inv := fun _ ↦ rfl }
  homEquiv {x y} := sameHomEquivOfIdxEq (Subsingleton.elim x.idx y.idx)

/-- Vertex action of `DisjointCopies.oneEquiv` on `x`. -/
@[simp, grind =] theorem oneEquiv_objEquiv_apply (V : Type u) [Quiver.{v} V]
    (x : DisjointCopies 1 V) : (oneEquiv V).objEquiv x = x.val := rfl

end Morphisms

end DisjointCopies

/-! ### Nontrivial Separating Witnesses and Non-Commutativity of `DirectedJoin` -/

/-- `DirectedJoin` is not commutative up to quiver isomorphism: on the `3`-vertex nontrivial
quivers `DirectedJoin (CompleteMultigraph 2 1) (CompleteMultigraph 1 1) 2` and
`DirectedJoin (CompleteMultigraph 1 1) (CompleteMultigraph 2 1) 2`, the right vertex of the former
has outgoing star of size `5`, whereas every vertex of the latter has outgoing star of size `1` or
`4`. -/
theorem not_nonempty_equiv_directedJoin_swap :
    ¬ Nonempty
      (Quiver.Equiv
        (DirectedJoin (CompleteMultigraph 2 1) (CompleteMultigraph 1 1) 2)
        (DirectedJoin (CompleteMultigraph 1 1) (CompleteMultigraph 2 1) 2)) := by
  rintro ⟨e⟩
  let x₀ : DirectedJoin (CompleteMultigraph 2 1) (CompleteMultigraph 1 1) 2 :=
    DirectedJoin.inr 2 (CompleteMultigraph.ofFin 0)
  have hx₀ : Fintype.card (Star x₀) = 5 := by
    rw [DirectedJoin.card_star_inr, CompleteMultigraph.card_vertex, CompleteMultigraph.card_star]
  have hy : Fintype.card (Star (e.objEquiv x₀)) = 5 :=
    (e.card_star_eq x₀).symm.trans hx₀
  rcases DirectedJoin.eq_inl_or_eq_inr (e.objEquiv x₀) with ⟨u, hu⟩ | ⟨w, hw⟩
  · rw [hu, DirectedJoin.card_star_inl, CompleteMultigraph.card_star] at hy
    omega
  · rw [hw, DirectedJoin.card_star_inr, CompleteMultigraph.card_vertex,
      CompleteMultigraph.card_star] at hy
    omega

/-- `CompleteMultigraph 2 3` and `DisjointCopies 2 (CompleteMultigraph 1 3)` are both nontrivial
`2`-vertex quivers with `3` self-loops at each vertex, yet are not quiver-isomorphic because every
vertex of the former has outgoing star of size `6` while every vertex of the latter has outgoing
star of size `3`. -/
theorem not_nonempty_equiv_completeMultigraph_disjointCopies :
    ¬ Nonempty
      (Quiver.Equiv (CompleteMultigraph 2 3) (DisjointCopies 2 (CompleteMultigraph 1 3))) := by
  rintro ⟨e⟩
  let u₀ : CompleteMultigraph 2 3 := CompleteMultigraph.ofFin 0
  have hu₀ : Fintype.card (Star u₀) = 6 :=
    CompleteMultigraph.card_star u₀
  have hy : Fintype.card (Star (e.objEquiv u₀)) = 6 :=
    (e.card_star_eq u₀).symm.trans hu₀
  rw [DisjointCopies.card_star, CompleteMultigraph.card_star] at hy
  omega

end Quiver
