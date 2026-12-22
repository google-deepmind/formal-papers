/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Group.Action.Opposite
public import Mathlib.Algebra.Torsor.Basic
public import Mathlib.Combinatorics.SimpleGraph.Dart

/-!
# Network Sheaves and Network $G$-Torsors on Graphs

Foundational definitions and API for right $G$-torsors via opposite-group actions
(`Torsor Gᵐᵒᵖ P`), network sheaves on simple graphs (`PaperLib.SimpleGraph.NetworkSheaf`), their
global sections, morphisms, and isomorphisms, and network $G$-torsors
(`PaperLib.SimpleGraph.NetworkTorsor`) with right $G$-equivariant restriction maps, morphisms,
isomorphisms, and trivializations.

All public declarations live in `namespace PaperLib` and are proved under standard Lean axioms.

## Main definitions

* **Right $G$-torsor API (`PaperLib.MulOpposite`, `PaperLib.rightTorsorDiff`, `PaperLib.Torsor`)**:
  `PaperLib.MulOpposite.instTorsorGroup`, `PaperLib.rightTorsorDiff`,
  `PaperLib.Torsor.ofRightAction`.
* **Network sheaves on simple graphs (`PaperLib.SimpleGraph.NetworkSheaf`)**:
  `PaperLib.SimpleGraph.NetworkSheaf`, `PaperLib.SimpleGraph.NetworkSheaf.Section`,
  `PaperLib.SimpleGraph.NetworkSheaf.Section.ofDart`,
  `PaperLib.SimpleGraph.NetworkSheaf.Hom`, `PaperLib.SimpleGraph.NetworkSheaf.Hom.id`,
  `PaperLib.SimpleGraph.NetworkSheaf.Hom.comp`,
  `PaperLib.SimpleGraph.NetworkSheaf.Hom.mapSection`,
  `PaperLib.SimpleGraph.NetworkSheaf.Iso`, `PaperLib.SimpleGraph.NetworkSheaf.Iso.toHom`,
  `PaperLib.SimpleGraph.NetworkSheaf.Iso.refl`, `PaperLib.SimpleGraph.NetworkSheaf.Iso.symm`,
  `PaperLib.SimpleGraph.NetworkSheaf.Iso.trans`,
  `PaperLib.SimpleGraph.NetworkSheaf.Iso.mapSectionEquiv`.
* **Network $G$-torsors on simple graphs (`PaperLib.SimpleGraph.NetworkTorsor`)**:
  `PaperLib.SimpleGraph.NetworkTorsor`, `PaperLib.SimpleGraph.NetworkTorsor.Hom`,
  `PaperLib.SimpleGraph.NetworkTorsor.Iso`, `PaperLib.SimpleGraph.NetworkTorsor.trivial`.

## Main results

* **Right $G$-torsor calculus**: `PaperLib.MulOpposite.group_op_smul`,
  `PaperLib.MulOpposite.group_op_sdiv`, `PaperLib.rightTorsorDiff_def`,
  `PaperLib.rightAction_rightTorsorDiff`, `PaperLib.rightTorsorDiff_rightAction`,
  `PaperLib.rightTorsorDiff_self`, `PaperLib.rightTorsorDiff_symm`,
  `PaperLib.rightTorsorDiff_rightAction_left`, `PaperLib.rightTorsorDiff_rightAction_right`,
  `PaperLib.rightTorsorDiff_trans`, `PaperLib.existsUnique_rightAction_eq`.
* **Network sheaf and torsor properties**:
  `PaperLib.SimpleGraph.NetworkSheaf.Section.isCompatible`,
  `PaperLib.SimpleGraph.NetworkSheaf.Section.isCompatible_dart`,
  `PaperLib.SimpleGraph.NetworkSheaf.Hom.comm`,
  `PaperLib.SimpleGraph.NetworkSheaf.Iso.comm`,
  `PaperLib.SimpleGraph.NetworkTorsor.res_rightAction`,
  `PaperLib.SimpleGraph.NetworkTorsor.Hom.mapV_rightAction`,
  `PaperLib.SimpleGraph.NetworkTorsor.Hom.mapE_rightAction`,
  `PaperLib.SimpleGraph.NetworkTorsor.Iso.equivV_rightAction`,
  `PaperLib.SimpleGraph.NetworkTorsor.Iso.equivE_rightAction`,
  `PaperLib.SimpleGraph.NetworkTorsor.nonempty_section_trivial`,
  `PaperLib.SimpleGraph.NetworkTorsor.nonempty_section_trivial_completeGraph`.

## References

* J. L. Gross, *Voltage graphs*, Discrete Mathematics **9** (1974), no. 3, 239–246,
  doi:10.1016/0012-365x(74)90006-5.
* J. Hansen and R. Ghrist, *Toward a spectral theory of cellular sheaves*, Journal of Applied and
  Computational Topology **3** (2019), no. 4, 315–358, doi:10.1007/s41468-019-00038-7.
* T. Sunada, *Topological Crystallography*, Springer, Tokyo, 2012,
  doi:10.1007/978-4-431-54177-6.
* G. E. Bredon, *Sheaf Theory*, 2nd ed., Springer, New York, 1997,
  doi:10.1007/978-1-4612-0647-7.
* Daiyuan Li, Shreya Arya, Robert Ghrist, *Learning from Frustration: Torsor CNNs on Graphs*,
  arXiv:2510.23288 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

universe u v w x v₁ v₂ v₃ w₁ w₂ w₃

open scoped RightActions Sym2

/-! ### Right $G$-Torsor API -/

namespace MulOpposite

/-- A group `G` is a right `G`-torsor (`Torsor Gᵐᵒᵖ G`) under right multiplication, with
right-torsor division `p₁ /ₛ p₂ = MulOpposite.op (p₂⁻¹ * p₁)`. -/
scoped instance instTorsorGroup (G : Type*) [Group G] : _root_.Torsor Gᵐᵒᵖ G where
  sdiv p₁ p₂ := _root_.MulOpposite.op (p₂⁻¹ * p₁)
  sdiv_smul' p₁ p₂ := by
    change p₂ * (_root_.MulOpposite.op (p₂⁻¹ * p₁)).unop = p₁
    simp
  smul_sdiv' g p := by
    change _root_.MulOpposite.op (p⁻¹ * (p * g.unop)) = g
    simp

/-- Right action of `G` on itself coincides with right multiplication. -/
@[simp, grind =]
theorem group_op_smul {G : Type*} [Group G] (p g : G) : p <• g = p * g :=
  rfl

/-- Right-torsor division of two elements `p₁, p₂ : G` is `MulOpposite.op (p₂⁻¹ * p₁)`. -/
@[simp, grind =]
theorem group_op_sdiv {G : Type*} [Group G] (p₁ p₂ : G) :
    (p₁ /ₛ p₂ : Gᵐᵒᵖ) = _root_.MulOpposite.op (p₂⁻¹ * p₁) :=
  rfl

end MulOpposite

section RightTorsor

variable {G P : Type*} [Group G] [_root_.Torsor Gᵐᵒᵖ P]

/-- For two points `p₁, p₂` in a right `G`-torsor `P`, `rightTorsorDiff p₁ p₂` is the unique
group element `g : G` transporting `p₁` to `p₂` via `p₁ <• g = p₂`. -/
@[expose] def rightTorsorDiff (p₁ p₂ : P) : G :=
  _root_.MulOpposite.unop (p₂ /ₛ p₁)

/-- Definitional unfolding of `rightTorsorDiff`. -/
theorem rightTorsorDiff_def (p₁ p₂ : P) :
    rightTorsorDiff p₁ p₂ = _root_.MulOpposite.unop (p₂ /ₛ p₁) :=
  rfl

/-- Acting on `p₁` on the right by `rightTorsorDiff p₁ p₂` yields `p₂`. -/
@[simp, grind =]
theorem rightAction_rightTorsorDiff (p₁ p₂ : P) : p₁ <• rightTorsorDiff p₁ p₂ = p₂ := by
  change _root_.MulOpposite.op (_root_.MulOpposite.unop (p₂ /ₛ p₁)) • p₁ = p₂
  rw [_root_.MulOpposite.op_unop, sdiv_smul]

/-- The right-torsor difference from `p` to `p <• g` is `g`. -/
@[simp, grind =]
theorem rightTorsorDiff_rightAction (p : P) (g : G) : rightTorsorDiff p (p <• g) = g := by
  change _root_.MulOpposite.unop ((_root_.MulOpposite.op g • p) /ₛ p) = g
  rw [smul_sdiv, _root_.MulOpposite.unop_op]

/-- The right-torsor difference from a point to itself is `1`. -/
@[simp, grind =]
theorem rightTorsorDiff_self (p : P) : rightTorsorDiff p p = 1 := by
  rw [rightTorsorDiff_def, sdiv_self, _root_.MulOpposite.unop_one]

/-- Inverting `rightTorsorDiff p₁ p₂` reverses the endpoints. -/
@[simp, grind =]
theorem rightTorsorDiff_symm (p₁ p₂ : P) :
    (rightTorsorDiff p₁ p₂)⁻¹ = rightTorsorDiff p₂ p₁ := by
  rw [rightTorsorDiff_def, rightTorsorDiff_def, ← _root_.MulOpposite.unop_inv,
    inv_sdiv_eq_sdiv_rev]

/-- Right action on the first argument shifts `rightTorsorDiff` on the left by `g⁻¹`. -/
@[simp, grind =]
theorem rightTorsorDiff_rightAction_left (p₁ p₂ : P) (g : G) :
    rightTorsorDiff (p₁ <• g) p₂ = g⁻¹ * rightTorsorDiff p₁ p₂ := by
  rw [rightTorsorDiff_def, rightTorsorDiff_def, sdiv_smul_eq_sdiv_div, div_eq_mul_inv,
    _root_.MulOpposite.unop_mul, _root_.MulOpposite.unop_inv, _root_.MulOpposite.unop_op]

/-- Right action on the second argument shifts `rightTorsorDiff` on the right by `g`. -/
@[simp, grind =]
theorem rightTorsorDiff_rightAction_right (p₁ p₂ : P) (g : G) :
    rightTorsorDiff p₁ (p₂ <• g) = rightTorsorDiff p₁ p₂ * g := by
  rw [rightTorsorDiff_def, rightTorsorDiff_def, smul_sdiv_assoc,
    _root_.MulOpposite.unop_mul, _root_.MulOpposite.unop_op]

/-- Multiplicative cocycle identity for `rightTorsorDiff` across three points. -/
theorem rightTorsorDiff_trans (p₁ p₂ p₃ : P) :
    rightTorsorDiff p₁ p₂ * rightTorsorDiff p₂ p₃ = rightTorsorDiff p₁ p₃ := by
  rw [rightTorsorDiff_def, rightTorsorDiff_def, rightTorsorDiff_def,
    ← _root_.MulOpposite.unop_mul, sdiv_mul_sdiv_cancel]

/-- Simple transitivity of the right `G`-action on a right `G`-torsor. -/
theorem existsUnique_rightAction_eq (p₁ p₂ : P) : ∃! g : G, p₁ <• g = p₂ :=
  ⟨rightTorsorDiff p₁ p₂, rightAction_rightTorsorDiff p₁ p₂, fun g hg ↦ by
    rw [← rightTorsorDiff_rightAction p₁ g, hg]⟩

end RightTorsor

/-- Construct a right `G`-torsor structure (`Torsor Gᵐᵒᵖ P`) on a nonempty type `P` equipped
with a simply transitive right `G`-action (`MulAction Gᵐᵒᵖ P`). -/
@[instance_reducible]
noncomputable def Torsor.ofRightAction {G P : Type*} [Group G] [Nonempty P] [MulAction Gᵐᵒᵖ P]
    (h : ∀ p₁ p₂ : P, ∃! g : G, p₁ <• g = p₂) : _root_.Torsor Gᵐᵒᵖ P where
  sdiv p₁ p₂ := _root_.MulOpposite.op (Classical.choose (h p₂ p₁))
  sdiv_smul' p₁ p₂ := by
    change p₂ <• Classical.choose (h p₂ p₁) = p₁
    exact (Classical.choose_spec (h p₂ p₁)).1
  smul_sdiv' g p := by
    induction g using _root_.MulOpposite.rec' with
    | h g =>
      apply _root_.MulOpposite.unop_injective
      simp only [_root_.MulOpposite.unop_op]
      exact ((Classical.choose_spec (h p (p <• g))).2 g rfl).symm

/-! ### Network Sheaves on Simple Graphs -/

namespace SimpleGraph

open _root_.SimpleGraph

/-- A network sheaf `F` on a simple graph `X` assigns a vertex stalk `F.vertexStalk v` to each
vertex `v`, an edge stalk `F.edgeStalk e` to each undirected edge `e ∈ X.edgeSet`, and a
restriction map `F.res v e h : F.vertexStalk v → F.edgeStalk e` whenever `v` is incident to `e`. -/
structure NetworkSheaf {V : Type u} (X : _root_.SimpleGraph V) where
  /-- The stalk assigned to each vertex `v : V`. -/
  vertexStalk : V → Type v
  /-- The stalk assigned to each edge `e : X.edgeSet`. -/
  edgeStalk : X.edgeSet → Type w
  /-- The restriction map from a vertex stalk to an incident edge stalk. -/
  res : ∀ (v : V) (e : X.edgeSet), v ∈ (e : Sym2 V) → vertexStalk v → edgeStalk e

namespace NetworkSheaf

private lemma res_congr {V : Type u} {X : _root_.SimpleGraph V} (F : NetworkSheaf X)
    {u v : V} {e₁ e₂ : X.edgeSet} (he : e₁ = e₂)
    (hu₁ : u ∈ (e₁ : Sym2 V)) (hv₁ : v ∈ (e₁ : Sym2 V))
    (hu₂ : u ∈ (e₂ : Sym2 V)) (hv₂ : v ∈ (e₂ : Sym2 V))
    (xu : F.vertexStalk u) (xv : F.vertexStalk v)
    (h : F.res u e₁ hu₁ xu = F.res v e₁ hv₁ xv) :
    F.res u e₂ hu₂ xu = F.res v e₂ hv₂ xv := by
  subst he
  exact h

/-- A global section of a network sheaf `F` on `X` chooses an element `val v : F.vertexStalk v`
for each vertex `v` such that the restrictions of `val u` and `val v` agree on every incident
edge `e`. -/
structure Section {V : Type u} {X : _root_.SimpleGraph V} (F : NetworkSheaf X) where
  /-- The value of the section at each vertex `v : V`. -/
  val : ∀ v : V, F.vertexStalk v
  /-- Compatibility of vertex values under restriction to any incident edge. -/
  isCompatible' : ∀ (e : X.edgeSet) (u v : V) (hu : u ∈ (e : Sym2 V)) (hv : v ∈ (e : Sym2 V)),
    F.res u e hu (val u) = F.res v e hv (val v)

namespace Section

section

variable {V : Type u} {X : _root_.SimpleGraph V} {F : NetworkSheaf X}

@[ext]
theorem ext {s₁ s₂ : F.Section} (h : ∀ v : V, s₁.val v = s₂.val v) : s₁ = s₂ := by
  cases s₁
  cases s₂
  simp only [Section.mk.injEq]
  exact funext h

@[simp]
theorem mk_val (val : ∀ v : V, F.vertexStalk v)
    (h : ∀ e u v hu hv, F.res u e hu (val u) = F.res v e hv (val v)) (v : V) :
    (Section.mk val h).val v = val v :=
  rfl

/-- Compatibility of a global section along any edge `e : X.edgeSet` incident to `u` and `v`. -/
theorem isCompatible (s : F.Section) (e : X.edgeSet) {u v : V} (hu : u ∈ (e : Sym2 V))
    (hv : v ∈ (e : Sym2 V)) :
    F.res u e hu (s.val u) = F.res v e hv (s.val v) :=
  s.isCompatible' e u v hu hv

/-- Compatibility of a global section across the endpoints of any dart `d : X.Dart`. -/
theorem isCompatible_dart (s : F.Section) (d : X.Dart) :
    F.res d.fst ⟨d.edge, d.edge_mem⟩ (Sym2.mem_mk_left d.fst d.snd) (s.val d.fst) =
      F.res d.snd ⟨d.edge, d.edge_mem⟩ (Sym2.mem_mk_right d.fst d.snd) (s.val d.snd) :=
  s.isCompatible ⟨d.edge, d.edge_mem⟩ (Sym2.mem_mk_left d.fst d.snd)
    (Sym2.mem_mk_right d.fst d.snd)

/-- Construct a global section of `F` from vertex values that are compatible across every
dart `d : X.Dart`. -/
@[expose] def ofDart (val : ∀ v : V, F.vertexStalk v)
    (h : ∀ d : X.Dart,
      F.res d.fst ⟨d.edge, d.edge_mem⟩ (Sym2.mem_mk_left d.fst d.snd) (val d.fst) =
        F.res d.snd ⟨d.edge, d.edge_mem⟩ (Sym2.mem_mk_right d.fst d.snd) (val d.snd)) :
    F.Section where
  val := val
  isCompatible' e u v hu hv := by
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ a b =>
      have hab : X.Adj a b := he
      simp only [Sym2.mem_iff] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · rfl
      · exact h (Dart.mk (u, v) hab)
      · have hd : (⟨(Dart.mk (u, v) hab.symm).edge,
            (Dart.mk (u, v) hab.symm).edge_mem⟩ : X.edgeSet) = ⟨s(v, u), hab⟩ :=
          Subtype.ext Sym2.eq_swap
        exact res_congr F hd (Sym2.mem_mk_left u v) (Sym2.mem_mk_right u v)
          hu hv (val u) (val v) (h (Dart.mk (u, v) hab.symm))
      · rfl

@[simp]
theorem ofDart_val (val : ∀ v : V, F.vertexStalk v)
    (h : ∀ d : X.Dart,
      F.res d.fst ⟨d.edge, d.edge_mem⟩ (Sym2.mem_mk_left d.fst d.snd) (val d.fst) =
        F.res d.snd ⟨d.edge, d.edge_mem⟩ (Sym2.mem_mk_right d.fst d.snd) (val d.snd))
    (v : V) :
    (Section.ofDart val h).val v = val v :=
  rfl

end

end Section

/-- A morphism of network sheaves `F₁ → F₂` over `X` consists of maps on vertex stalks
and edge stalks commuting with the restriction maps. -/
structure Hom {V : Type u} {X : _root_.SimpleGraph V}
    (F₁ : NetworkSheaf.{u, v₁, w₁} X) (F₂ : NetworkSheaf.{u, v₂, w₂} X) where
  /-- The map on each vertex stalk `v : V`. -/
  mapV : ∀ v : V, F₁.vertexStalk v → F₂.vertexStalk v
  /-- The map on each edge stalk `e : X.edgeSet`. -/
  mapE : ∀ e : X.edgeSet, F₁.edgeStalk e → F₂.edgeStalk e
  /-- Naturality of restriction with respect to `mapV` and `mapE`. -/
  comm' : ∀ (v : V) (e : X.edgeSet) (h : v ∈ (e : Sym2 V)) (x : F₁.vertexStalk v),
    mapE e (F₁.res v e h x) = F₂.res v e h (mapV v x)

namespace Hom

section

variable {V : Type u} {X : _root_.SimpleGraph V}
  {F₁ : NetworkSheaf.{u, v₁, w₁} X} {F₂ : NetworkSheaf.{u, v₂, w₂} X}
  {F₃ : NetworkSheaf.{u, v₃, w₃} X}

@[ext]
theorem ext {f₁ f₂ : F₁.Hom F₂} (hv : ∀ v : V, f₁.mapV v = f₂.mapV v)
    (he : ∀ e : X.edgeSet, f₁.mapE e = f₂.mapE e) : f₁ = f₂ := by
  cases f₁
  cases f₂
  simp only [Hom.mk.injEq]
  exact ⟨funext hv, funext he⟩

/-- Naturality of restriction with respect to a network sheaf morphism. -/
@[simp, grind =]
theorem comm (f : F₁.Hom F₂) (v : V) (e : X.edgeSet) (h : v ∈ (e : Sym2 V))
    (x : F₁.vertexStalk v) :
    f.mapE e (F₁.res v e h x) = F₂.res v e h (f.mapV v x) :=
  f.comm' v e h x

/-- The identity morphism on a network sheaf `F`. -/
@[expose] def id (F : NetworkSheaf.{u, v, w} X) : F.Hom F where
  mapV _ x := x
  mapE _ x := x
  comm' _ _ _ _ := rfl

@[simp]
theorem id_mapV (F : NetworkSheaf.{u, v, w} X) (v : V) (x : F.vertexStalk v) :
    (Hom.id F).mapV v x = x :=
  rfl

@[simp]
theorem id_mapE (F : NetworkSheaf.{u, v, w} X) (e : X.edgeSet) (x : F.edgeStalk e) :
    (Hom.id F).mapE e x = x :=
  rfl

/-- Composition of morphisms of network sheaves. -/
@[expose] def comp (g : F₂.Hom F₃) (f : F₁.Hom F₂) : F₁.Hom F₃ where
  mapV v x := g.mapV v (f.mapV v x)
  mapE e x := g.mapE e (f.mapE e x)
  comm' v e h x := by simp

@[simp]
theorem comp_mapV (g : F₂.Hom F₃) (f : F₁.Hom F₂) (v : V) (x : F₁.vertexStalk v) :
    (g.comp f).mapV v x = g.mapV v (f.mapV v x) :=
  rfl

@[simp]
theorem comp_mapE (g : F₂.Hom F₃) (f : F₁.Hom F₂) (e : X.edgeSet) (x : F₁.edgeStalk e) :
    (g.comp f).mapE e x = g.mapE e (f.mapE e x) :=
  rfl

@[simp]
theorem comp_id (f : F₁.Hom F₂) : f.comp (Hom.id F₁) = f := by
  ext <;> rfl

@[simp]
theorem id_comp (f : F₁.Hom F₂) : (Hom.id F₂).comp f = f := by
  ext <;> rfl

/-- Pushforward of a global section along a morphism of network sheaves. -/
@[expose] def mapSection (f : F₁.Hom F₂) (s : F₁.Section) : F₂.Section where
  val v := f.mapV v (s.val v)
  isCompatible' e u v hu hv := by
    rw [← f.comm, ← f.comm, s.isCompatible e hu hv]

@[simp]
theorem mapSection_val (f : F₁.Hom F₂) (s : F₁.Section) (v : V) :
    (f.mapSection s).val v = f.mapV v (s.val v) :=
  rfl

@[simp]
theorem id_mapSection (F : NetworkSheaf.{u, v, w} X) (s : F.Section) :
    (Hom.id F).mapSection s = s := by
  ext v
  rfl

@[simp]
theorem comp_mapSection (g : F₂.Hom F₃) (f : F₁.Hom F₂) (s : F₁.Section) :
    (g.comp f).mapSection s = g.mapSection (f.mapSection s) := by
  ext v
  rfl

end

end Hom

/-- An isomorphism of network sheaves `F₁ ≃ F₂` over `X` consists of equivalences on vertex
stalks and edge stalks commuting with the restriction maps. -/
structure Iso {V : Type u} {X : _root_.SimpleGraph V}
    (F₁ : NetworkSheaf.{u, v₁, w₁} X) (F₂ : NetworkSheaf.{u, v₂, w₂} X) where
  /-- The equivalence on each vertex stalk `v : V`. -/
  equivV : ∀ v : V, F₁.vertexStalk v ≃ F₂.vertexStalk v
  /-- The equivalence on each edge stalk `e : X.edgeSet`. -/
  equivE : ∀ e : X.edgeSet, F₁.edgeStalk e ≃ F₂.edgeStalk e
  /-- Naturality of restriction with respect to `equivV` and `equivE`. -/
  comm' : ∀ (v : V) (e : X.edgeSet) (h : v ∈ (e : Sym2 V)) (x : F₁.vertexStalk v),
    equivE e (F₁.res v e h x) = F₂.res v e h (equivV v x)

namespace Iso

section

variable {V : Type u} {X : _root_.SimpleGraph V}
  {F₁ : NetworkSheaf.{u, v₁, w₁} X} {F₂ : NetworkSheaf.{u, v₂, w₂} X}
  {F₃ : NetworkSheaf.{u, v₃, w₃} X}

@[ext]
theorem ext {e₁ e₂ : F₁.Iso F₂} (hv : ∀ v : V, e₁.equivV v = e₂.equivV v)
    (he : ∀ e : X.edgeSet, e₁.equivE e = e₂.equivE e) : e₁ = e₂ := by
  cases e₁
  cases e₂
  simp only [Iso.mk.injEq]
  exact ⟨funext hv, funext he⟩

/-- Naturality of restriction with respect to a network sheaf isomorphism. -/
@[simp, grind =]
theorem comm (φ : F₁.Iso F₂) (v : V) (e : X.edgeSet) (h : v ∈ (e : Sym2 V))
    (x : F₁.vertexStalk v) :
    φ.equivE e (F₁.res v e h x) = F₂.res v e h (φ.equivV v x) :=
  φ.comm' v e h x

/-- The underlying morphism of a network sheaf isomorphism. -/
@[expose] def toHom (φ : F₁.Iso F₂) : F₁.Hom F₂ where
  mapV v := φ.equivV v
  mapE e := φ.equivE e
  comm' := φ.comm'

@[simp]
theorem toHom_mapV (φ : F₁.Iso F₂) (v : V) (x : F₁.vertexStalk v) :
    φ.toHom.mapV v x = φ.equivV v x :=
  rfl

@[simp]
theorem toHom_mapE (φ : F₁.Iso F₂) (e : X.edgeSet) (x : F₁.edgeStalk e) :
    φ.toHom.mapE e x = φ.equivE e x :=
  rfl

/-- The identity isomorphism on a network sheaf `F`. -/
@[expose] def refl (F : NetworkSheaf.{u, v, w} X) : F.Iso F where
  equivV _ := Equiv.refl _
  equivE _ := Equiv.refl _
  comm' _ _ _ _ := rfl

@[simp]
theorem refl_equivV (F : NetworkSheaf.{u, v, w} X) (v : V) :
    (Iso.refl F).equivV v = Equiv.refl _ :=
  rfl

@[simp]
theorem refl_equivE (F : NetworkSheaf.{u, v, w} X) (e : X.edgeSet) :
    (Iso.refl F).equivE e = Equiv.refl _ :=
  rfl

/-- The inverse of a network sheaf isomorphism. -/
@[expose] def symm (φ : F₁.Iso F₂) : F₂.Iso F₁ where
  equivV v := (φ.equivV v).symm
  equivE e := (φ.equivE e).symm
  comm' v e h x := by
    apply (φ.equivE e).injective
    simp

@[simp]
theorem symm_equivV (φ : F₁.Iso F₂) (v : V) :
    φ.symm.equivV v = (φ.equivV v).symm :=
  rfl

@[simp]
theorem symm_equivE (φ : F₁.Iso F₂) (e : X.edgeSet) :
    φ.symm.equivE e = (φ.equivE e).symm :=
  rfl

/-- Composition of network sheaf isomorphisms. -/
@[expose] def trans (φ : F₁.Iso F₂) (ψ : F₂.Iso F₃) : F₁.Iso F₃ where
  equivV v := (φ.equivV v).trans (ψ.equivV v)
  equivE e := (φ.equivE e).trans (ψ.equivE e)
  comm' v e h x := by simp

@[simp]
theorem trans_equivV (φ : F₁.Iso F₂) (ψ : F₂.Iso F₃) (v : V) :
    (φ.trans ψ).equivV v = (φ.equivV v).trans (ψ.equivV v) :=
  rfl

@[simp]
theorem trans_equivE (φ : F₁.Iso F₂) (ψ : F₂.Iso F₃) (e : X.edgeSet) :
    (φ.trans ψ).equivE e = (φ.equivE e).trans (ψ.equivE e) :=
  rfl

/-- Equivalence of global sections induced by an isomorphism of network sheaves. -/
@[expose] def mapSectionEquiv (φ : F₁.Iso F₂) : F₁.Section ≃ F₂.Section where
  toFun := φ.toHom.mapSection
  invFun := φ.symm.toHom.mapSection
  left_inv s := by ext v; simp
  right_inv s := by ext v; simp

@[simp]
theorem mapSectionEquiv_apply (φ : F₁.Iso F₂) (s : F₁.Section) :
    φ.mapSectionEquiv s = φ.toHom.mapSection s :=
  rfl

@[simp]
theorem mapSectionEquiv_symm_apply (φ : F₁.Iso F₂) (s : F₂.Section) :
    φ.mapSectionEquiv.symm s = φ.symm.toHom.mapSection s :=
  rfl

end

end Iso

end NetworkSheaf

/-! ### Network $G$-Torsors on Simple Graphs -/

/-- A network `G`-torsor on a simple graph `X` is a network sheaf `P` on `X` whose vertex
and edge stalks are right `G`-torsors and whose restriction maps are right `G`-equivariant. -/
structure NetworkTorsor {V : Type u} (X : _root_.SimpleGraph V) (G : Type x) [Group G] extends
    NetworkSheaf X where
  /-- The right `G`-torsor structure on each vertex stalk. -/
  [vertexTorsor : ∀ v : V, _root_.Torsor Gᵐᵒᵖ (vertexStalk v)]
  /-- The right `G`-torsor structure on each edge stalk. -/
  [edgeTorsor : ∀ e : X.edgeSet, _root_.Torsor Gᵐᵒᵖ (edgeStalk e)]
  /-- Right `G`-equivariance of the restriction maps. -/
  res_rightAction' : ∀ (v : V) (e : X.edgeSet) (h : v ∈ (e : Sym2 V))
    (p : vertexStalk v) (g : G), res v e h (p <• g) = res v e h p <• g

attribute [instance] NetworkTorsor.vertexTorsor NetworkTorsor.edgeTorsor

namespace NetworkTorsor

/-- Right `G`-equivariance of the restriction maps of a network `G`-torsor. -/
@[simp, grind =]
theorem res_rightAction {V : Type u} {X : _root_.SimpleGraph V} {G : Type x} [Group G]
    (P : NetworkTorsor X G) (v : V) (e : X.edgeSet) (h : v ∈ (e : Sym2 V))
    (p : P.vertexStalk v) (g : G) :
    P.res v e h (p <• g) = P.res v e h p <• g :=
  P.res_rightAction' v e h p g

/-- A morphism of network `G`-torsors `P₁ → P₂` over `X` is a morphism of the underlying
network sheaves whose vertex and edge maps are right `G`-equivariant. -/
structure Hom {V : Type u} {X : _root_.SimpleGraph V} {G : Type x} [Group G]
    (P₁ : NetworkTorsor.{u, x, v₁, w₁} X G) (P₂ : NetworkTorsor.{u, x, v₂, w₂} X G) extends
    P₁.toNetworkSheaf.Hom P₂.toNetworkSheaf where
  /-- Right `G`-equivariance on vertex stalks. -/
  mapV_rightAction' : ∀ (v : V) (p : P₁.vertexStalk v) (g : G),
    mapV v (p <• g) = mapV v p <• g
  /-- Right `G`-equivariance on edge stalks. -/
  mapE_rightAction' : ∀ (e : X.edgeSet) (p : P₁.edgeStalk e) (g : G),
    mapE e (p <• g) = mapE e p <• g

namespace Hom

section

variable {V : Type u} {X : _root_.SimpleGraph V} {G : Type x} [Group G]
  {P₁ : NetworkTorsor.{u, x, v₁, w₁} X G} {P₂ : NetworkTorsor.{u, x, v₂, w₂} X G}
  {P₃ : NetworkTorsor.{u, x, v₃, w₃} X G}

@[ext]
theorem ext {f₁ f₂ : P₁.Hom P₂} (hv : ∀ v : V, f₁.mapV v = f₂.mapV v)
    (he : ∀ e : X.edgeSet, f₁.mapE e = f₂.mapE e) : f₁ = f₂ := by
  cases f₁
  cases f₂
  simp only [Hom.mk.injEq]
  exact NetworkSheaf.Hom.ext hv he

/-- Right `G`-equivariance of a network torsor morphism on vertex stalks. -/
@[simp, grind =]
theorem mapV_rightAction (f : P₁.Hom P₂) (v : V) (p : P₁.vertexStalk v) (g : G) :
    f.mapV v (p <• g) = f.mapV v p <• g :=
  f.mapV_rightAction' v p g

/-- Right `G`-equivariance of a network torsor morphism on edge stalks. -/
@[simp, grind =]
theorem mapE_rightAction (f : P₁.Hom P₂) (e : X.edgeSet) (p : P₁.edgeStalk e) (g : G) :
    f.mapE e (p <• g) = f.mapE e p <• g :=
  f.mapE_rightAction' e p g

/-- The identity morphism on a network `G`-torsor `P`. -/
@[expose] def id (P : NetworkTorsor.{u, x, v, w} X G) : P.Hom P where
  toHom := NetworkSheaf.Hom.id P.toNetworkSheaf
  mapV_rightAction' _ _ _ := rfl
  mapE_rightAction' _ _ _ := rfl

@[simp]
theorem id_toHom (P : NetworkTorsor.{u, x, v, w} X G) :
    (Hom.id P).toHom = NetworkSheaf.Hom.id P.toNetworkSheaf :=
  rfl

/-- Composition of morphisms of network `G`-torsors. -/
@[expose] def comp (g : P₂.Hom P₃) (f : P₁.Hom P₂) : P₁.Hom P₃ where
  toHom := g.toHom.comp f.toHom
  mapV_rightAction' v p h := by simp
  mapE_rightAction' e p h := by simp

@[simp]
theorem comp_toHom (g : P₂.Hom P₃) (f : P₁.Hom P₂) :
    (g.comp f).toHom = g.toHom.comp f.toHom :=
  rfl

/-- Pushforward of a global section along a morphism of network `G`-torsors. -/
@[expose] def mapSection (f : P₁.Hom P₂) (s : P₁.Section) : P₂.Section :=
  f.toHom.mapSection s

@[simp]
theorem mapSection_val (f : P₁.Hom P₂) (s : P₁.Section) (v : V) :
    (f.mapSection s).val v = f.mapV v (s.val v) :=
  rfl

end

end Hom

/-- An isomorphism of network `G`-torsors `P₁ ≃ P₂` over `X` is an isomorphism of the
underlying network sheaves whose vertex and edge equivalences are right `G`-equivariant. -/
structure Iso {V : Type u} {X : _root_.SimpleGraph V} {G : Type x} [Group G]
    (P₁ : NetworkTorsor.{u, x, v₁, w₁} X G) (P₂ : NetworkTorsor.{u, x, v₂, w₂} X G) extends
    P₁.toNetworkSheaf.Iso P₂.toNetworkSheaf where
  /-- Right `G`-equivariance on vertex stalks. -/
  equivV_rightAction' : ∀ (v : V) (p : P₁.vertexStalk v) (g : G),
    equivV v (p <• g) = equivV v p <• g
  /-- Right `G`-equivariance on edge stalks. -/
  equivE_rightAction' : ∀ (e : X.edgeSet) (p : P₁.edgeStalk e) (g : G),
    equivE e (p <• g) = equivE e p <• g

namespace Iso

section

variable {V : Type u} {X : _root_.SimpleGraph V} {G : Type x} [Group G]
  {P₁ : NetworkTorsor.{u, x, v₁, w₁} X G} {P₂ : NetworkTorsor.{u, x, v₂, w₂} X G}
  {P₃ : NetworkTorsor.{u, x, v₃, w₃} X G}

@[ext]
theorem ext {e₁ e₂ : P₁.Iso P₂} (hv : ∀ v : V, e₁.equivV v = e₂.equivV v)
    (he : ∀ e : X.edgeSet, e₁.equivE e = e₂.equivE e) : e₁ = e₂ := by
  cases e₁
  cases e₂
  simp only [Iso.mk.injEq]
  exact NetworkSheaf.Iso.ext hv he

/-- Right `G`-equivariance of a network torsor isomorphism on vertex stalks. -/
@[simp, grind =]
theorem equivV_rightAction (φ : P₁.Iso P₂) (v : V) (p : P₁.vertexStalk v) (g : G) :
    φ.equivV v (p <• g) = φ.equivV v p <• g :=
  φ.equivV_rightAction' v p g

/-- Right `G`-equivariance of a network torsor isomorphism on edge stalks. -/
@[simp, grind =]
theorem equivE_rightAction (φ : P₁.Iso P₂) (e : X.edgeSet) (p : P₁.edgeStalk e) (g : G) :
    φ.equivE e (p <• g) = φ.equivE e p <• g :=
  φ.equivE_rightAction' e p g

/-- The underlying morphism of a network `G`-torsor isomorphism. -/
@[expose] def toHom (φ : P₁.Iso P₂) : P₁.Hom P₂ where
  toHom := φ.toIso.toHom
  mapV_rightAction' := φ.equivV_rightAction'
  mapE_rightAction' := φ.equivE_rightAction'

@[simp]
theorem toHom_toHom (φ : P₁.Iso P₂) : φ.toHom.toHom = φ.toIso.toHom :=
  rfl

/-- The identity isomorphism on a network `G`-torsor `P`. -/
@[expose] def refl (P : NetworkTorsor.{u, x, v, w} X G) : P.Iso P where
  toIso := NetworkSheaf.Iso.refl P.toNetworkSheaf
  equivV_rightAction' _ _ _ := rfl
  equivE_rightAction' _ _ _ := rfl

@[simp]
theorem refl_toIso (P : NetworkTorsor.{u, x, v, w} X G) :
    (Iso.refl P).toIso = NetworkSheaf.Iso.refl P.toNetworkSheaf :=
  rfl

/-- The inverse of a network `G`-torsor isomorphism. -/
@[expose] def symm (φ : P₁.Iso P₂) : P₂.Iso P₁ where
  toIso := φ.toIso.symm
  equivV_rightAction' v p g := by
    apply (φ.equivV v).injective
    simp
  equivE_rightAction' e p g := by
    apply (φ.equivE e).injective
    simp

@[simp]
theorem symm_toIso (φ : P₁.Iso P₂) : φ.symm.toIso = φ.toIso.symm :=
  rfl

/-- Composition of network `G`-torsor isomorphisms. -/
@[expose] def trans (φ : P₁.Iso P₂) (ψ : P₂.Iso P₃) : P₁.Iso P₃ where
  toIso := φ.toIso.trans ψ.toIso
  equivV_rightAction' v p g := by simp
  equivE_rightAction' e p g := by simp

@[simp]
theorem trans_toIso (φ : P₁.Iso P₂) (ψ : P₂.Iso P₃) :
    (φ.trans ψ).toIso = φ.toIso.trans ψ.toIso :=
  rfl

/-- Equivalence of global sections induced by an isomorphism of network `G`-torsors. -/
@[expose] def mapSectionEquiv (φ : P₁.Iso P₂) : P₁.Section ≃ P₂.Section :=
  φ.toIso.mapSectionEquiv

@[simp]
theorem mapSectionEquiv_apply (φ : P₁.Iso P₂) (s : P₁.Section) :
    φ.mapSectionEquiv s = φ.toHom.mapSection s :=
  rfl

@[simp]
theorem mapSectionEquiv_symm_apply (φ : P₁.Iso P₂) (s : P₂.Section) :
    φ.mapSectionEquiv.symm s = φ.symm.toHom.mapSection s :=
  rfl

end

end Iso

/-- The trivial network `G`-torsor on `X`, with all vertex and edge stalks equal to `G`
(equipped with the right multiplication torsor structure) and identity restriction maps. -/
@[expose] def trivial {V : Type u} (X : _root_.SimpleGraph V) (G : Type x) [Group G] :
    NetworkTorsor X G where
  vertexStalk _ := G
  edgeStalk _ := G
  res _ _ _ g := g
  vertexTorsor _ := PaperLib.MulOpposite.instTorsorGroup G
  edgeTorsor _ := PaperLib.MulOpposite.instTorsorGroup G
  res_rightAction' _ _ _ _ _ := rfl

@[simp]
theorem trivial_vertexStalk {V : Type u} (X : _root_.SimpleGraph V) (G : Type x) [Group G]
    (v : V) :
    (trivial X G).vertexStalk v = G :=
  rfl

@[simp]
theorem trivial_edgeStalk {V : Type u} (X : _root_.SimpleGraph V) (G : Type x) [Group G]
    (e : X.edgeSet) :
    (trivial X G).edgeStalk e = G :=
  rfl

@[simp]
theorem trivial_res {V : Type u} (X : _root_.SimpleGraph V) (G : Type x) [Group G]
    (v : V) (e : X.edgeSet) (h : v ∈ (e : Sym2 V)) (g : G) :
    (trivial X G).res v e h g = g :=
  rfl

/-- For every simple graph `X` and group `G`, the trivial network `G`-torsor `trivial X G`
admits a global section (given by the constant assignment `v ↦ 1`). -/
theorem nonempty_section_trivial {V : Type u} (X : _root_.SimpleGraph V) (G : Type x) [Group G] :
    Nonempty (trivial X G).Section :=
  ⟨⟨fun _ ↦ (1 : G), fun _ _ _ _ _ ↦ rfl⟩⟩

/-- Non-vacuity witness: the trivial `Equiv.Perm (Fin 3)`-torsor on the complete graph
`completeGraph (Fin 3)` admits a global section. -/
theorem nonempty_section_trivial_completeGraph :
    Nonempty (trivial (completeGraph (Fin 3)) (Equiv.Perm (Fin 3))).Section :=
  nonempty_section_trivial (completeGraph (Fin 3)) (Equiv.Perm (Fin 3))

end NetworkTorsor

end SimpleGraph

end PaperLib
