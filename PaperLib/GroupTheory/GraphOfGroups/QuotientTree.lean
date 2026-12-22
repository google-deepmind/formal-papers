module

public import TauCeti.Combinatorics.Graph.Serre.Line
public import TauCeti.Combinatorics.Graph.Serre.SpanningTree
public import TauCeti.GroupTheory.GTree.Basic
public import TauCeti.GroupTheory.GraphOfGroups.Presentation

import PaperLib.GroupTheory.GraphOfGroups.Morphism
import Mathlib.Tactic.Group

/-!
# Inversion-Free Actions on Serre Graphs and Serre's Quotient-Tree Structure Theorem

For a group `G` acting without inversions on a Serre graph `Γ` (bundling to `TauCeti.GTree G` via
`IsGraphAction.toGTree` when `Γ` is a tree), vertex and dart orbit quotients form a Serre graph
`Γ.quotientGraph G` (`quotientHom`), and every spanning tree `T` of `Γ.quotientGraph G` lifts to a
`SubtreeLift` (`exists_subtreeLift`) and a `QuotientLift` (`exists_quotientLift`). From
`L : QuotientLift Γ G T`, vertex and geometric-edge stabilizers (`L.edgeStabilizer`) define
`L.quotientGraphOfGroups` with canonical homomorphism `L.toGroup`. When `Γ` is a tree,
`L.fromGroup hΓ` provides the explicit inverse, establishing Serre's structure isomorphism
`L.π₁TreeEquiv hΓ : π₁(L.quotientGraphOfGroups, T.darts) ≃* G` and the free-action
Nielsen–Schreier isomorphism `L.freeGroupEquiv` (`exists_freeGroupEquiv_of_free`).

## Main declarations

* `TauCeti.SerreGraph.IsGraphAction`, `TauCeti.SerreGraph.IsGraphAction.toAutHom`,
  `TauCeti.SerreGraph.IsGraphAction.toGTree`, `TauCeti.SerreGraph.HasNoInversions`
* `TauCeti.SerreGraph.quotientGraph`, `TauCeti.SerreGraph.quotientHom`,
  `TauCeti.SerreGraph.quotientGraph_connected`
* `TauCeti.SerreGraph.SubtreeLift`, `TauCeti.SerreGraph.exists_subtreeLift`,
  `TauCeti.SerreGraph.QuotientLift`, `TauCeti.SerreGraph.exists_quotientLift`
* `TauCeti.SerreGraph.QuotientLift.edgeStabilizer`,
  `TauCeti.SerreGraph.QuotientLift.quotientGraphOfGroups`,
  `TauCeti.SerreGraph.QuotientLift.toGroup`, `TauCeti.SerreGraph.QuotientLift.fromGroup`,
  `TauCeti.SerreGraph.QuotientLift.π₁TreeEquiv`,
  `TauCeti.SerreGraph.exists_quotientGraphOfGroups_equiv`,
  `TauCeti.SerreGraph.QuotientLift.freeGroupEquiv`,
  `TauCeti.SerreGraph.exists_freeGroupEquiv_of_free`
-/

public section

universe u v w

namespace TauCeti.SerreGraph

/-! ### Group actions on Serre graphs and inversion-free actions -/

section Action
/-- A multiplicative action of `G` on the vertices and darts of `Γ` is a *graph action* if scalar
multiplication commutes with `src` and `rev`. -/
class IsGraphAction (Γ : SerreGraph.{u, v}) (G : Type w) [Group G]
    [MulAction G Γ.V] [MulAction G Γ.E] : Prop where
  /-- Scalar multiplication commutes with `SerreGraph.src`. -/
  src_smul : ∀ (g : G) (e : Γ.E), Γ.src (g • e) = g • Γ.src e
  /-- Scalar multiplication commutes with `SerreGraph.rev`. -/
  rev_smul : ∀ (g : G) (e : Γ.E), Γ.rev (g • e) = g • Γ.rev e

attribute [simp, grind =] IsGraphAction.src_smul IsGraphAction.rev_smul

/-- Unfolding characterization of `SerreGraph.IsGraphAction`. -/
theorem isGraphAction_iff (Γ : SerreGraph.{u, v}) (G : Type w) [Group G]
    [MulAction G Γ.V] [MulAction G Γ.E] :
    Γ.IsGraphAction G ↔
      (∀ (g : G) (e : Γ.E), Γ.src (g • e) = g • Γ.src e) ∧
        ∀ (g : G) (e : Γ.E), Γ.rev (g • e) = g • Γ.rev e :=
  ⟨fun h ↦ ⟨h.src_smul, h.rev_smul⟩, fun ⟨hs, hr⟩ ↦ ⟨hs, hr⟩⟩

section GraphActionAPI
variable {Γ : SerreGraph.{u, v}} {G : Type w} [Group G]
  [MulAction G Γ.V] [MulAction G Γ.E] [Γ.IsGraphAction G]

/-- A Serre-graph group action commutes with the target map on darts. -/
@[simp, grind =] theorem IsGraphAction.tgt_smul (g : G) (e : Γ.E) :
    Γ.tgt (g • e) = g • Γ.tgt e := by
  rw [Γ.tgt_def, IsGraphAction.rev_smul, IsGraphAction.src_smul, Γ.src_rev]

variable (Γ G) in
/-- Canonical group homomorphism `G →* Γ.Aut` induced by a graph action of `G` on `Γ`. -/
def IsGraphAction.toAutHom : G →* Γ.Aut where
  toFun g := ⟨MulAction.toPerm g, MulAction.toPerm g, IsGraphAction.src_smul g,
    fun e ↦ (IsGraphAction.rev_smul g e).symm⟩
  map_one' := Iso.ext (fun v ↦ one_smul G v) (fun e ↦ one_smul G e)
  map_mul' g₁ g₂ := Iso.ext (fun v ↦ mul_smul g₁ g₂ v) (fun e ↦ mul_smul g₁ g₂ e)

/-- `IsGraphAction.toAutHom` sends `g` to the automorphism permuting vertices and darts by `g`. -/
theorem IsGraphAction.toAutHom_apply_def (g : G) : IsGraphAction.toAutHom Γ G g =
    ⟨MulAction.toPerm g, MulAction.toPerm g, IsGraphAction.src_smul g,
      fun e ↦ (IsGraphAction.rev_smul g e).symm⟩ := (rfl)

/-- The vertex permutation of `toAutHom Γ G g` is `MulAction.toPerm g`. -/
@[simp, grind =] theorem IsGraphAction.toAutHom_equivV (g : G) :
    (IsGraphAction.toAutHom Γ G g).equivV = MulAction.toPerm g := (rfl)

/-- The dart permutation of `toAutHom Γ G g` is `MulAction.toPerm g`. -/
@[simp, grind =] theorem IsGraphAction.toAutHom_equivE (g : G) :
    (IsGraphAction.toAutHom Γ G g).equivE = MulAction.toPerm g := (rfl)

/-- The automorphism `toAutHom Γ G g` acts on vertices by `g • v`. -/
@[simp, grind =] theorem IsGraphAction.toAutHom_smul_vertex (g : G) (v : Γ.V) :
    IsGraphAction.toAutHom Γ G g • v = g • v := (rfl)

/-- The automorphism `toAutHom Γ G g` acts on darts by `g • e`. -/
@[simp, grind =] theorem IsGraphAction.toAutHom_smul_dart (g : G) (e : Γ.E) :
    IsGraphAction.toAutHom Γ G g • e = g • e := (rfl)

/-- Reversing a dart does not change its stabilizer in `G`. -/
@[simp, grind =] theorem IsGraphAction.stabilizer_rev (e : Γ.E) :
    MulAction.stabilizer G (Γ.rev e) = MulAction.stabilizer G e := by
  ext g; simp only [MulAction.mem_stabilizer_iff]
  exact ⟨fun h ↦ Γ.rev_injective (by rw [IsGraphAction.rev_smul, h]),
    fun h ↦ by rw [← IsGraphAction.rev_smul, h]⟩

end GraphActionAPI

/-- The automorphism group `Γ.Aut` acts on `Γ` as a Serre-graph action. -/
instance instIsGraphActionAut (Γ : SerreGraph.{u, v}) : Γ.IsGraphAction Γ.Aut where
  src_smul := Aut.src_smul
  rev_smul := Aut.rev_smul

/-- Vertex `MulAction` on `Γ.V` pulled back along `ρ : G →* Γ.Aut`. -/
@[reducible] def Aut.compMulActionV {Γ : SerreGraph.{u, v}} {G : Type w} [Group G]
    (ρ : G →* Γ.Aut) : MulAction G Γ.V := MulAction.compHom Γ.V ρ

/-- Dart `MulAction` on `Γ.E` pulled back along `ρ : G →* Γ.Aut`. -/
@[reducible] def Aut.compMulActionE {Γ : SerreGraph.{u, v}} {G : Type w} [Group G]
    (ρ : G →* Γ.Aut) : MulAction G Γ.E := MulAction.compHom Γ.E ρ

/-- Any homomorphism `ρ : G →* Γ.Aut` induces a graph action of `G` on `Γ`. -/
theorem Aut.isGraphAction_of_hom {Γ : SerreGraph.{u, v}} {G : Type w} [Group G] (ρ : G →* Γ.Aut) :
    @IsGraphAction Γ G _ (Aut.compMulActionV ρ) (Aut.compMulActionE ρ) := by
  let _ : MulAction G Γ.V := Aut.compMulActionV ρ
  let _ : MulAction G Γ.E := Aut.compMulActionE ρ
  exact ⟨fun g e ↦ Aut.src_smul (ρ g) e, fun g e ↦ Aut.rev_smul (ρ g) e⟩

/-- A group action on `Γ.E` *acts without inversions* if no element maps any dart to its reverse. -/
class HasNoInversions (Γ : SerreGraph.{u, v}) (G : Type w) [Group G]
    [MulAction G Γ.E] : Prop where
  /-- No group element sends a dart to its reverse. -/
  no_inversion : ∀ (g : G) (e : Γ.E), g • e ≠ Γ.rev e

/-- `Γ.HasNoInversions G` holds iff no group element reverses any dart of `Γ`. -/
@[simp, grind =] theorem hasNoInversions_iff (Γ : SerreGraph.{u, v}) (G : Type w) [Group G]
    [MulAction G Γ.E] :
    Γ.HasNoInversions G ↔ ∀ (g : G) (e : Γ.E), g • e ≠ Γ.rev e :=
  ⟨fun h ↦ h.no_inversion, fun h ↦ ⟨h⟩⟩

section GTreeBridge
variable {Γ : SerreGraph.{u, v}} (G : Type w) [Group G]
  [MulAction G Γ.V] [MulAction G Γ.E] [Γ.IsGraphAction G] [Γ.HasNoInversions G] (hΓ : Γ.IsTree)

/-- Bundle an inversion-free graph action of `G` on a Serre tree `Γ` as a `TauCeti.GTree G`. -/
@[expose] def IsGraphAction.toGTree : GTree.{u, v, w} G where
  toSerreGraph := Γ
  isTree := hΓ
  action := IsGraphAction.toAutHom Γ G
  action_smul_ne_rev g e := by
    rw [IsGraphAction.toAutHom_equivE]; exact HasNoInversions.no_inversion g e

/-- The underlying Serre graph of `toGTree G hΓ` is `Γ`. -/
@[simp, grind =] theorem IsGraphAction.toGTree_toSerreGraph :
    (IsGraphAction.toGTree G hΓ).toSerreGraph = Γ := (rfl)

/-- The action homomorphism of `toGTree G hΓ` is `toAutHom Γ G`. -/
@[simp, grind =] theorem IsGraphAction.toGTree_action :
    (IsGraphAction.toGTree G hΓ).action = IsGraphAction.toAutHom Γ G := (rfl)
end GTreeBridge

end Action

/-! ### Action witnesses on the segment and on the integer line -/

section ActionWitnesses
/-- Negative witness: `Equiv.Perm Bool` permuting `segment.V` (`Bool`) faithfully while acting
trivially on `segment.E` gives nontrivial group, vertex, and dart carriers failing
`SerreGraph.IsGraphAction`. -/
theorem not_isGraphAction_segment_perm :
    Nontrivial (Equiv.Perm Bool) ∧ Nontrivial segment.V ∧ Nontrivial segment.E ∧
      ¬ @IsGraphAction segment (Equiv.Perm Bool) _
        (inferInstanceAs (MulAction (Equiv.Perm Bool) Bool))
        (MulAction.compHom segment.E (1 : Equiv.Perm Bool →* Equiv.Perm segment.E)) := by
  let actV : MulAction (Equiv.Perm Bool) segment.V :=
    inferInstanceAs (MulAction (Equiv.Perm Bool) Bool)
  let actE : MulAction (Equiv.Perm Bool) segment.E :=
    MulAction.compHom segment.E (1 : Equiv.Perm Bool →* Equiv.Perm segment.E)
  let σ : Equiv.Perm Bool := Equiv.swap false true
  have hσ : σ ≠ 1 := fun h ↦
    Bool.false_ne_true ((Equiv.congr_fun h false).symm.trans (Equiv.swap_apply_left false true))
  refine ⟨⟨⟨σ, 1, hσ⟩⟩, inferInstanceAs (Nontrivial Bool), inferInstanceAs (Nontrivial Bool),
    fun h ↦ ?_⟩
  have hsrc := @IsGraphAction.src_smul segment (Equiv.Perm Bool) _ actV actE h σ false
  exact Bool.false_ne_true (hsrc.trans (Equiv.swap_apply_left false true))

/-- `SerreGraph.segment.Aut` is nontrivial since `segmentSwap` exchanges its two vertices. -/
instance instNontrivialSegmentAut : Nontrivial segment.Aut := by
  refine ⟨⟨segmentSwap, 1, fun h ↦ ?_⟩⟩
  let e₀ : segment.E := false
  have hfalse : segmentSwap • e₀ = (1 : segment.Aut) • e₀ := congrArg (· • e₀) h
  rw [segmentSwap_smul, one_smul] at hfalse
  exact segment.rev_ne e₀ hfalse

/-- Negative witness: `segment.Aut` acts on `segment` with an inversion (`segmentSwap`). -/
theorem not_hasNoInversions_segment_aut : ¬ segment.HasNoInversions segment.Aut := by
  rw [hasNoInversions_iff]; push Not
  let e₀ : segment.E := false
  exact ⟨segmentSwap, e₀, segmentSwap_smul e₀⟩

/-- Vertex action of `Multiplicative ℤ` on `SerreGraph.line` induced by `lineShift`. -/
@[reducible] def lineShiftActionV : MulAction (Multiplicative ℤ) line.V :=
  Aut.compMulActionV lineShift

/-- Dart action of `Multiplicative ℤ` on `SerreGraph.line` induced by `lineShift`. -/
@[reducible] def lineShiftActionE : MulAction (Multiplicative ℤ) line.E :=
  Aut.compMulActionE lineShift

section LineShiftLocal
attribute [local instance] lineShiftActionV lineShiftActionE

/-- Positive witness: `Multiplicative ℤ` acts on `SerreGraph.line` as a graph action via
`lineShift`. -/
theorem isGraphAction_lineShift : line.IsGraphAction (Multiplicative ℤ) :=
  Aut.isGraphAction_of_hom lineShift

/-- Positive witness: integer translation on `SerreGraph.line` via `lineShift` acts without
inversions. -/
theorem hasNoInversions_lineShift : line.HasNoInversions (Multiplicative ℤ) where
  no_inversion k e h := by
    change lineShift k • e = line.rev e at h
    have hsnd : Prod.snd (lineShift k • e) = Prod.snd (line.rev e) := congrArg Prod.snd h
    have hrev : Prod.snd (line.rev e) = !Prod.snd e := rfl
    rw [lineShift_smul_dart, hrev] at hsnd
    exact Bool.not_ne_self (Prod.snd e) hsnd.symm

end LineShiftLocal
end ActionWitnesses

/-! ### Orbit quotient Serre graph and quotient projection -/

section QuotientGraph
variable (Γ : SerreGraph.{u, v}) (G : Type w) [Group G]
  [MulAction G Γ.V] [MulAction G Γ.E] [Γ.IsGraphAction G] [Γ.HasNoInversions G]

/-- Orbit quotient Serre graph `G \ Γ` of an inversion-free graph action of `G` on `Γ`. -/
@[expose] def quotientGraph : SerreGraph.{u, v} where
  V := MulAction.orbitRel.Quotient G Γ.V
  E := MulAction.orbitRel.Quotient G Γ.E
  src := Quotient.map' Γ.src fun _ _ ⟨g, hg⟩ ↦ ⟨g, by rw [← hg, IsGraphAction.src_smul]⟩
  rev := Quotient.map' Γ.rev fun _ _ ⟨g, hg⟩ ↦ ⟨g, by rw [← hg, IsGraphAction.rev_smul]⟩
  rev_rev d := Quotient.inductionOn d fun e ↦ congrArg Quotient.mk'' (Γ.rev_rev e)
  rev_ne d hd := Quotient.inductionOn d (fun e hd ↦ by
    obtain ⟨g, hg⟩ := Quotient.exact' hd
    exact HasNoInversions.no_inversion (Γ := Γ) g e hg) hd

/-- Canonical quotient morphism `Γ → G \ Γ` sending vertices and darts to their `G`-orbits. -/
def quotientHom : Γ.Hom (Γ.quotientGraph G) where
  mapV := Quotient.mk''
  mapE := Quotient.mk''
  map_src _ := rfl
  map_rev _ := rfl

/-- Definitional unfolding of `(Γ.quotientHom G).mapV` as the vertex orbit projection. -/
theorem quotientHom_mapV_def (x : Γ.V) :
    (Γ.quotientHom G).mapV x = (Quotient.mk'' x : MulAction.orbitRel.Quotient G Γ.V) := (rfl)

/-- Definitional unfolding of `(Γ.quotientHom G).mapE` as the dart orbit projection. -/
theorem quotientHom_mapE_def (e : Γ.E) :
    (Γ.quotientHom G).mapE e = (Quotient.mk'' e : MulAction.orbitRel.Quotient G Γ.E) := (rfl)

/-- The quotient morphism is `G`-invariant on vertices. -/
@[simp, grind =] theorem quotientHom_mapV_smul (g : G) (x : Γ.V) :
    (Γ.quotientHom G).mapV (g • x) = (Γ.quotientHom G).mapV x := Quotient.sound' ⟨g, rfl⟩

/-- The quotient morphism is `G`-invariant on darts. -/
@[simp, grind =] theorem quotientHom_mapE_smul (g : G) (e : Γ.E) :
    (Γ.quotientHom G).mapE (g • e) = (Γ.quotientHom G).mapE e := Quotient.sound' ⟨g, rfl⟩

/-- The quotient projection is surjective on vertices. -/
theorem quotientHom_mapV_surjective : Function.Surjective (Γ.quotientHom G).mapV :=
  fun v ↦ Quotient.inductionOn v fun x ↦ ⟨x, rfl⟩

/-- The quotient projection is surjective on darts. -/
theorem quotientHom_mapE_surjective : Function.Surjective (Γ.quotientHom G).mapE :=
  fun d ↦ Quotient.inductionOn d fun e ↦ ⟨e, rfl⟩

/-- Two vertices have the same quotient image iff they lie in the same `G`-orbit. -/
@[simp, grind =] theorem quotientHom_mapV_eq_iff {x y : Γ.V} :
    (Γ.quotientHom G).mapV x = (Γ.quotientHom G).mapV y ↔ ∃ g : G, g • x = y := by
  refine ⟨fun h ↦ ?_, fun ⟨g, hg⟩ ↦ by rw [← hg, quotientHom_mapV_smul]⟩
  obtain ⟨g, hg⟩ := Quotient.exact' h; exact ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩

/-- Two darts have the same quotient image iff they lie in the same `G`-orbit. -/
@[simp, grind =] theorem quotientHom_mapE_eq_iff {e f : Γ.E} :
    (Γ.quotientHom G).mapE e = (Γ.quotientHom G).mapE f ↔ ∃ g : G, g • e = f := by
  refine ⟨fun h ↦ ?_, fun ⟨g, hg⟩ ↦ by rw [← hg, quotientHom_mapE_smul]⟩
  obtain ⟨g, hg⟩ := Quotient.exact' h; exact ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩

/-- Preconnectedness descends to `Γ.quotientGraph G`. -/
theorem quotientGraph_preconnected (hΓ : Γ.Preconnected) : (Γ.quotientGraph G).Preconnected :=
  (Γ.quotientHom G).preconnected_of_surjective (Γ.quotientHom_mapV_surjective G) hΓ

/-- Connectedness descends to `Γ.quotientGraph G`. -/
theorem quotientGraph_connected (hΓ : Γ.Connected) : (Γ.quotientGraph G).Connected :=
  (Γ.quotientHom G).connected_of_surjective (Γ.quotientHom_mapV_surjective G) hΓ

end QuotientGraph

/-! ### Subtree lifts and quotient lifts -/

section Lifts
/-- Coherent lift of the vertices of `Δ = Γ.quotientGraph G` and the darts of a spanning tree `T`
of `Δ` to `Γ`, commuting with the quotient projection, source, and dart reversal. -/
@[ext] structure SubtreeLift (Γ : SerreGraph.{u, v}) (G : Type w) [Group G]
    [MulAction G Γ.V] [MulAction G Γ.E] [Γ.IsGraphAction G] [Γ.HasNoInversions G]
    (T : (Γ.quotientGraph G).SpanningTree) where
  /-- Chosen vertex representative in `Γ` for each vertex of `Δ`. -/
  liftV : (Γ.quotientGraph G).V → Γ.V
  /-- Chosen dart representative in `Γ` for each dart in `T.darts`. -/
  liftTreeDart : ↥T.darts → Γ.E
  /-- `liftV` is a section of `(Γ.quotientHom G).mapV`. -/
  mapV_liftV : ∀ v, (Γ.quotientHom G).mapV (liftV v) = v
  /-- `liftTreeDart` lifts `T.darts` along `(Γ.quotientHom G).mapE`. -/
  mapE_liftTreeDart : ∀ d : ↥T.darts, (Γ.quotientHom G).mapE (liftTreeDart d) = d.val
  /-- The source of a lifted tree dart is the lifted source vertex. -/
  src_liftTreeDart : ∀ d : ↥T.darts,
    Γ.src (liftTreeDart d) = liftV ((Γ.quotientGraph G).src d.val)
  /-- `liftTreeDart` commutes with dart reversal on `T.darts`. -/
  liftTreeDart_rev : ∀ d : ↥T.darts,
    liftTreeDart ⟨(Γ.quotientGraph G).rev d.val, T.rev_mem d.val d.property⟩ =
      Γ.rev (liftTreeDart d)

attribute [simp, grind =] SubtreeLift.mapV_liftV SubtreeLift.mapE_liftTreeDart
  SubtreeLift.src_liftTreeDart SubtreeLift.liftTreeDart_rev

/-- A subtree lift preserves targets of lifted spanning-tree darts. -/
@[simp, grind =] theorem SubtreeLift.tgt_liftTreeDart {Γ : SerreGraph.{u, v}} {G : Type w}
    [Group G] [MulAction G Γ.V] [MulAction G Γ.E] [Γ.IsGraphAction G] [Γ.HasNoInversions G]
    {T : (Γ.quotientGraph G).SpanningTree} (S : SubtreeLift Γ G T) (d : ↥T.darts) :
    Γ.tgt (S.liftTreeDart d) = S.liftV ((Γ.quotientGraph G).tgt d.val) := by
  rw [Γ.tgt_def, ← S.liftTreeDart_rev, S.src_liftTreeDart, (Γ.quotientGraph G).src_rev]

/-- Quotient lift over a spanning tree `T` of `Δ = Γ.quotientGraph G`: sections `liftV : Δ.V → Γ.V`
and reversal-equivariant `liftDart : Δ.E → Γ.E` with connecting elements `γ : Δ.E → G` trivial on
`T.darts` satisfying `Γ.tgt (liftDart d) = γ d • liftV (Δ.tgt d)`. -/
@[ext] structure QuotientLift (Γ : SerreGraph.{u, v}) (G : Type w) [Group G]
    [MulAction G Γ.V] [MulAction G Γ.E] [Γ.IsGraphAction G] [Γ.HasNoInversions G]
    (T : (Γ.quotientGraph G).SpanningTree) where
  /-- Chosen vertex representative in `Γ` for each vertex of `Δ`. -/
  liftV : (Γ.quotientGraph G).V → Γ.V
  /-- Chosen dart representative in `Γ` for each dart of `Δ`. -/
  liftDart : (Γ.quotientGraph G).E → Γ.E
  /-- Connecting group elements comparing lifted dart targets with lifted target vertices. -/
  γ : (Γ.quotientGraph G).E → G
  /-- `liftV` is a section of `(Γ.quotientHom G).mapV`. -/
  mapV_liftV : ∀ v, (Γ.quotientHom G).mapV (liftV v) = v
  /-- `liftDart` is a section of `(Γ.quotientHom G).mapE`. -/
  mapE_liftDart : ∀ d, (Γ.quotientHom G).mapE (liftDart d) = d
  /-- `liftDart` commutes with dart reversal on `Δ`. -/
  liftDart_rev : ∀ d, liftDart ((Γ.quotientGraph G).rev d) = Γ.rev (liftDart d)
  /-- The target of `liftDart d` is `γ d • liftV (Δ.tgt d)`. -/
  tgt_liftDart : ∀ d, Γ.tgt (liftDart d) = γ d • liftV ((Γ.quotientGraph G).tgt d)
  /-- Connecting group elements are trivial on darts of `T`. -/
  γ_eq_one_of_mem : ∀ d ∈ T.darts, γ d = 1

attribute [simp, grind =] QuotientLift.mapV_liftV QuotientLift.mapE_liftDart
  QuotientLift.liftDart_rev QuotientLift.tgt_liftDart

section QuotientLiftBasicAPI
variable {Γ : SerreGraph.{u, v}} {G : Type w} [Group G]
  [MulAction G Γ.V] [MulAction G Γ.E] [Γ.IsGraphAction G] [Γ.HasNoInversions G]
  {T : (Γ.quotientGraph G).SpanningTree} (L : QuotientLift Γ G T)

/-- `L.liftV` is injective since it is a right inverse to `(Γ.quotientHom G).mapV`. -/
theorem QuotientLift.liftV_injective : Function.Injective L.liftV :=
  Function.RightInverse.injective L.mapV_liftV

/-- `L.liftDart` is injective since it is a right inverse to `(Γ.quotientHom G).mapE`. -/
theorem QuotientLift.liftDart_injective : Function.Injective L.liftDart :=
  Function.RightInverse.injective L.mapE_liftDart

/-- The source of a lifted dart `L.liftDart d` equals `L.γ (rev d) • L.liftV (src d)`. -/
@[simp, grind =] theorem QuotientLift.src_liftDart (d : (Γ.quotientGraph G).E) :
    Γ.src (L.liftDart d) =
      L.γ ((Γ.quotientGraph G).rev d) • L.liftV ((Γ.quotientGraph G).src d) := by
  rw [← Γ.tgt_rev, ← L.liftDart_rev, L.tgt_liftDart, (Γ.quotientGraph G).tgt_rev]

/-- On darts of `T`, `L.liftDart` preserves sources on the nose. -/
theorem QuotientLift.src_liftDart_of_mem {d : (Γ.quotientGraph G).E} (hd : d ∈ T.darts) :
    Γ.src (L.liftDart d) = L.liftV ((Γ.quotientGraph G).src d) := by
  rw [L.src_liftDart, L.γ_eq_one_of_mem _ (T.rev_mem d hd), one_smul]

/-- On darts of `T`, `L.liftDart` preserves targets on the nose. -/
theorem QuotientLift.tgt_liftDart_of_mem {d : (Γ.quotientGraph G).E} (hd : d ∈ T.darts) :
    Γ.tgt (L.liftDart d) = L.liftV ((Γ.quotientGraph G).tgt d) := by
  rw [L.tgt_liftDart, L.γ_eq_one_of_mem d hd, one_smul]

/-- Restricting a `QuotientLift` to `T.darts` produces a `SubtreeLift`. -/
def QuotientLift.toSubtreeLift : SubtreeLift Γ G T :=
  ⟨L.liftV, fun d ↦ L.liftDart d.val, L.mapV_liftV, fun d ↦ L.mapE_liftDart d.val,
    fun d ↦ L.src_liftDart_of_mem d.property, fun d ↦ L.liftDart_rev d.val⟩

/-- The vertex lift of `L.toSubtreeLift` coincides with `L.liftV`. -/
@[simp, grind =] theorem QuotientLift.toSubtreeLift_liftV : L.toSubtreeLift.liftV = L.liftV := (rfl)

/-- The tree-dart lift of `L.toSubtreeLift` restricts `L.liftDart` to `T.darts`. -/
@[simp, grind =] theorem QuotientLift.toSubtreeLift_liftTreeDart (d : ↥T.darts) :
    L.toSubtreeLift.liftTreeDart d = L.liftDart d.val := (rfl)

end QuotientLiftBasicAPI

section ExistenceOfLifts
variable (Γ : SerreGraph.{u, v}) (G : Type w) [Group G]
  [MulAction G Γ.V] [MulAction G Γ.E] [Γ.IsGraphAction G] [Γ.HasNoInversions G]

local notation "ΔV" => SerreGraph.V (Γ.quotientGraph G)
local notation "ΔE" => SerreGraph.E (Γ.quotientGraph G)
local notation "Δsrc" => SerreGraph.src (Γ.quotientGraph G)
local notation "Δtgt" => SerreGraph.tgt (Γ.quotientGraph G)
local notation "Δrev" => SerreGraph.rev (Γ.quotientGraph G)

private theorem exists_reversal_dart_section :
    ∃ eRaw : ΔE → Γ.E, (∀ d, (Γ.quotientHom G).mapE (eRaw d) = d) ∧
      ∀ d, eRaw (Δrev d) = Γ.rev (eRaw d) := by
  classical
  obtain ⟨O, hO⟩ := exists_isOrientation (Γ.quotientGraph G)
  let secE : ΔE → Γ.E := Function.surjInv (Γ.quotientHom_mapE_surjective G)
  have hsecE : ∀ d, (Γ.quotientHom G).mapE (secE d) = d :=
    Function.surjInv_eq (Γ.quotientHom_mapE_surjective G)
  refine ⟨fun d ↦ if d ∈ O then secE d else Γ.rev (secE (Δrev d)), fun d ↦ ?_, fun d ↦ ?_⟩
  · by_cases hd : d ∈ O <;> simp only [hd, ↓reduceIte, Hom.map_rev, hsecE, SerreGraph.rev_rev]
  · by_cases hd : d ∈ O
    · simp only [hd, hO.rev_notMem_of_mem (Γ.quotientGraph G) d hd, ↓reduceIte, SerreGraph.rev_rev]
    · simp only [hd, (hO.mem_rev_iff (Γ.quotientGraph G) d).mpr hd, ↓reduceIte, SerreGraph.rev_rev]

/-- Every spanning tree `T` of `Γ.quotientGraph G` admits a `QuotientLift` in `Γ`. -/
theorem exists_quotientLift (T : (Γ.quotientGraph G).SpanningTree) :
    Nonempty (QuotientLift Γ G T) := by
  classical
  let vRaw : ΔV → Γ.V := Function.surjInv (Γ.quotientHom_mapV_surjective G)
  have hvRaw : ∀ v, (Γ.quotientHom G).mapV (vRaw v) = v :=
    Function.surjInv_eq (Γ.quotientHom_mapV_surjective G)
  obtain ⟨eRaw, heRaw_map, heRaw_rev⟩ := exists_reversal_dart_section Γ G
  have hgRaw_ex : ∀ d : ΔE, ∃ g : G, g • vRaw (Δtgt d) = Γ.tgt (eRaw d) := fun d ↦
    (Γ.quotientHom_mapV_eq_iff G).mp (by rw [hvRaw, ← Hom.map_tgt, heRaw_map])
  let gRaw : ΔE → G := fun d ↦ (hgRaw_ex d).choose
  have hgRaw : ∀ d, Γ.tgt (eRaw d) = gRaw d • vRaw (Δtgt d) := fun d ↦
    ((hgRaw_ex d).choose_spec).symm
  let step : ΔE → G := fun d ↦ (gRaw (Δrev d))⁻¹ * gRaw d
  have hstep_rev : ∀ d, step (Δrev d) = (step d)⁻¹ := fun d ↦ by
    dsimp only [step]; rw [SerreGraph.rev_rev]; group
  obtain ⟨v₀⟩ :=
    ((Γ.quotientGraph G).connected_iff.mp
      (((Γ.quotientGraph G).nonempty_spanningTree_iff).mp ⟨T⟩)).1
  let c : ΔV → G := fun v ↦
    (T.path v₀ v).weight fun {i j} (f : @Quiver.Hom ΔV (Γ.quotientGraph G).toQuiver i j) ↦
      step f.val
  have hc_step : ∀ {d}, d ∈ T.darts → c (Δtgt d) = c (Δsrc d) * step d := fun {d} hd ↦ by
    let p := (T.path v₀ (Δsrc d)).cons ((Γ.quotientGraph G).dart d)
    have hpT : ∀ f ∈ Path.darts (Γ.quotientGraph G) (Path.reduce (Γ.quotientGraph G) p),
        f ∈ T.darts := fun f hf ↦ by
      have hf' := (Path.darts_reduce_sublist (Γ.quotientGraph G) p).subset hf
      simp only [p, Path.darts_cons, List.mem_append, List.mem_singleton, dart_val] at hf'
      exact hf'.elim T.mem_of_mem_darts_path (· ▸ hd)
    have hhom : Path.Homotopic (Γ.quotientGraph G) p (T.path v₀ (Δtgt d)) :=
      T.eq_path (Path.isReduced_reduce (Γ.quotientGraph G) p) hpT ▸
        Path.homotopic_reduce (Γ.quotientGraph G) p
    simpa only [c, p, Quiver.Path.weight_cons, dart_val] using
      (Path.Homotopic.weight_eq (Γ.quotientGraph G) step hstep_rev hhom).symm
  let kTree : ΔE → G := fun d ↦ c (Δsrc d) * (gRaw (Δrev d))⁻¹
  have hkTree_rev : ∀ {d}, d ∈ T.darts → kTree (Δrev d) = kTree d := fun {d} hd ↦ by
    dsimp only [kTree]; rw [src_rev, SerreGraph.rev_rev, hc_step hd]; dsimp only [step]; group
  let k : ΔE → G := fun d ↦ if d ∈ T.darts then kTree d else 1
  have hk_rev : ∀ d, k (Δrev d) = k d := fun d ↦ by
    by_cases hd : d ∈ T.darts
    · simp only [k, hd, T.rev_mem d hd, ↓reduceIte, hkTree_rev hd]
    · have hrd : Δrev d ∉ T.darts := fun h ↦ hd ((Γ.quotientGraph G).rev_rev d ▸ T.rev_mem _ h)
      simp only [k, hd, hrd, ↓reduceIte]
  refine ⟨⟨fun v ↦ c v • vRaw v, fun d ↦ k d • eRaw d, fun d ↦ k d * gRaw d * (c (Δtgt d))⁻¹,
    fun v ↦ by rw [quotientHom_mapV_smul, hvRaw],
    fun d ↦ by rw [quotientHom_mapE_smul, heRaw_map],
    fun d ↦ by rw [hk_rev, heRaw_rev, IsGraphAction.rev_smul],
    fun d ↦ by rw [IsGraphAction.tgt_smul, hgRaw, ← mul_smul, ← mul_smul]; congr 1; group,
    fun d hd ↦ ?_⟩⟩
  have hk_eq : k d = c (Δtgt d) * (gRaw d)⁻¹ := by
    simpa only [k, hd, ↓reduceIte, kTree, src_rev, SerreGraph.rev_rev] using (hkTree_rev hd).symm
  rw [hk_eq]; group

/-- Every spanning tree `T` of `Γ.quotientGraph G` lifts coherently to a `SubtreeLift` in `Γ`. -/
theorem exists_subtreeLift (T : (Γ.quotientGraph G).SpanningTree) :
    Nonempty (SubtreeLift Γ G T) :=
  (exists_quotientLift Γ G T).map QuotientLift.toSubtreeLift

end ExistenceOfLifts
end Lifts

/-! ### Quotient graph of groups and Serre's structure theorem -/

section QuotientGraphOfGroups
variable {Γ : SerreGraph.{u, v}} {G : Type w} [Group G]
  [MulAction G Γ.V] [MulAction G Γ.E] [Γ.IsGraphAction G] [Γ.HasNoInversions G]
  {T : (Γ.quotientGraph G).SpanningTree} (L : QuotientLift Γ G T)

/-- Reversing a dart of `Γ.quotientGraph G` preserves the stabilizer of its lift under `L`. -/
@[grind =] theorem QuotientLift.stabilizer_liftDart_rev (d : (Γ.quotientGraph G).E) :
    MulAction.stabilizer G (L.liftDart ((Γ.quotientGraph G).rev d)) =
      MulAction.stabilizer G (L.liftDart d) := by
  rw [L.liftDart_rev, IsGraphAction.stabilizer_rev]

/-- Stabilizer subgroup in `G` attached to a geometric edge of `Γ.quotientGraph G` via `L`. -/
def QuotientLift.edgeStabilizer : (Γ.quotientGraph G).GeomEdge → Subgroup G :=
  GeomEdge.lift (Γ.quotientGraph G) (fun d ↦ MulAction.stabilizer G (L.liftDart d))
    L.stabilizer_liftDart_rev

/-- Definitional unfolding of `L.edgeStabilizer` via `GeomEdge.lift`. -/
theorem QuotientLift.edgeStabilizer_def : L.edgeStabilizer =
    GeomEdge.lift (Γ.quotientGraph G) (fun d ↦ MulAction.stabilizer G (L.liftDart d))
      L.stabilizer_liftDart_rev := (rfl)

/-- Evaluating `L.edgeStabilizer` on `toGeomEdge d` recovers the stabilizer of `L.liftDart d`. -/
@[simp, grind =] theorem QuotientLift.edgeStabilizer_toGeomEdge (d : (Γ.quotientGraph G).E) :
    L.edgeStabilizer ((Γ.quotientGraph G).toGeomEdge d) =
      MulAction.stabilizer G (L.liftDart d) := GeomEdge.lift_toGeomEdge _ _ _ d

/-- Quotient graph of groups over `Γ.quotientGraph G` associated to `L : QuotientLift Γ G T`:
vertex groups are `MulAction.stabilizer G (L.liftV v)`, edge groups are `L.edgeStabilizer y`, and
`ω d` conjugates by `(L.γ d)⁻¹`. -/
@[expose] def QuotientLift.quotientGraphOfGroups :
    GraphOfGroups.{u, v, w, w} (Γ.quotientGraph G) where
  vertexGroup v := ↥(MulAction.stabilizer G (L.liftV v))
  edgeGroup y := ↥(L.edgeStabilizer y)
  ω d :=
    { toFun := fun c ↦ ⟨(L.γ d)⁻¹ * c.val * L.γ d, by
        have hc : c.val • L.liftDart d = L.liftDart d := by
          simpa only [L.edgeStabilizer_toGeomEdge, MulAction.mem_stabilizer_iff] using c.property
        rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, ← L.tgt_liftDart,
          ← IsGraphAction.tgt_smul, hc, L.tgt_liftDart, inv_smul_smul]⟩
      map_one' := Subtype.ext (by simp only [Subgroup.coe_one]; group)
      map_mul' := fun a b ↦ Subtype.ext (by simp only [Subgroup.coe_mul]; group) }
  ω_injective d a b h := Subtype.ext <| by
    have hval : (L.γ d)⁻¹ * a.val * L.γ d = (L.γ d)⁻¹ * b.val * L.γ d := congrArg Subtype.val h
    calc a.val = L.γ d * ((L.γ d)⁻¹ * a.val * L.γ d) * (L.γ d)⁻¹ := by group
      _ = b.val := by rw [hval]; group

/-- The vertex group at `v` of `L.quotientGraphOfGroups` is `stabilizer G (L.liftV v)`. -/
@[simp, grind =] theorem QuotientLift.quotientGraphOfGroups_vertexGroup
    (v : (Γ.quotientGraph G).V) :
    L.quotientGraphOfGroups.vertexGroup v = ↥(MulAction.stabilizer G (L.liftV v)) := (rfl)

/-- The edge group at `y` of `L.quotientGraphOfGroups` is `L.edgeStabilizer y`. -/
@[simp, grind =] theorem QuotientLift.quotientGraphOfGroups_edgeGroup
    (y : (Γ.quotientGraph G).GeomEdge) :
    L.quotientGraphOfGroups.edgeGroup y = ↥(L.edgeStabilizer y) := (rfl)

/-- Coercion of the terminal boundary map `ω d` conjugates by `L.γ d`. -/
@[simp, grind =] theorem QuotientLift.quotientGraphOfGroups_ω_coe (d : (Γ.quotientGraph G).E)
    (c : L.quotientGraphOfGroups.edgeGroup ((Γ.quotientGraph G).toGeomEdge d)) :
    (L.quotientGraphOfGroups.ω d c).val = (L.γ d)⁻¹ * c.val * L.γ d := (rfl)

private theorem QuotientLift.coe_cast_vertexGroup {u v : (Γ.quotientGraph G).V} (h : u = v)
    (x : L.quotientGraphOfGroups.vertexGroup u) :
    (MulEquiv.cast (M := L.quotientGraphOfGroups.vertexGroup) h x).val = x.val := by subst h; rfl

private theorem QuotientLift.coe_cast_edgeGroup {y z : (Γ.quotientGraph G).GeomEdge} (h : y = z)
    (c : L.quotientGraphOfGroups.edgeGroup y) :
    (MulEquiv.cast (M := L.quotientGraphOfGroups.edgeGroup) h c).val = c.val := by subst h; rfl

/-- Coercion of the initial boundary map `α d` conjugates by `L.γ (rev d)`. -/
@[simp, grind =] theorem QuotientLift.quotientGraphOfGroups_α_coe (d : (Γ.quotientGraph G).E)
    (c : L.quotientGraphOfGroups.edgeGroup ((Γ.quotientGraph G).toGeomEdge d)) :
    (L.quotientGraphOfGroups.α d c).val =
      (L.γ ((Γ.quotientGraph G).rev d))⁻¹ * c.val * L.γ ((Γ.quotientGraph G).rev d) := by
  rw [GraphOfGroups.α_apply, L.coe_cast_vertexGroup, L.quotientGraphOfGroups_ω_coe,
    L.coe_cast_edgeGroup]

/-- Canonical homomorphism `π₁(L.quotientGraphOfGroups, T.darts) →* G` including vertex stabilizers
into `G` and sending each dart `d` to `(L.γ (Δ.rev d))⁻¹ * L.γ d`. -/
def QuotientLift.toGroup : GraphOfGroups.π₁Tree L.quotientGraphOfGroups T.darts →* G :=
  GraphOfGroups.π₁Tree.lift (fun v ↦ (MulAction.stabilizer G (L.liftV v)).subtype)
    (fun d ↦ (L.γ ((Γ.quotientGraph G).rev d))⁻¹ * L.γ d)
    (fun d hd ↦ by
      rw [L.γ_eq_one_of_mem d hd, L.γ_eq_one_of_mem _ (T.rev_mem d hd), inv_one, mul_one])
    (fun d ↦ by rw [(Γ.quotientGraph G).rev_rev]; group)
    (fun d c ↦ by
      change ((L.γ ((Γ.quotientGraph G).rev d))⁻¹ * L.γ d) * (L.quotientGraphOfGroups.ω d c).val *
        ((L.γ ((Γ.quotientGraph G).rev d))⁻¹ * L.γ d)⁻¹ = (L.quotientGraphOfGroups.α d c).val
      rw [L.quotientGraphOfGroups_ω_coe, L.quotientGraphOfGroups_α_coe]; group)

/-- `L.toGroup` sends vertex generator `of T.darts v a` to the element `a.val ∈ G`. -/
@[simp, grind =] theorem QuotientLift.toGroup_of (v : (Γ.quotientGraph G).V)
    (a : L.quotientGraphOfGroups.vertexGroup v) :
    L.toGroup (GraphOfGroups.π₁Tree.of T.darts v a) = a.val :=
  GraphOfGroups.π₁Tree.lift_of _ _ _ _ _ v a

/-- `L.toGroup` sends dart generator `edge T.darts d` to `(L.γ (rev d))⁻¹ * L.γ d`. -/
@[simp, grind =] theorem QuotientLift.toGroup_edge (d : (Γ.quotientGraph G).E) :
    L.toGroup (GraphOfGroups.π₁Tree.edge T.darts d) =
      (L.γ ((Γ.quotientGraph G).rev d))⁻¹ * L.γ d := GraphOfGroups.π₁Tree.lift_edge _ _ _ _ _ d

/-! ### Explicit inverse homomorphism and Serre's structure theorem for trees -/

namespace QuotientLift
section InverseConstruction

local notation "ΔV" => SerreGraph.V (Γ.quotientGraph G)
local notation "ΔE" => SerreGraph.E (Γ.quotientGraph G)
local notation "Δsrc" => SerreGraph.src (Γ.quotientGraph G)
local notation "Δtgt" => SerreGraph.tgt (Γ.quotientGraph G)
local notation "Δrev" => SerreGraph.rev (Γ.quotientGraph G)
local notation "πV" => Hom.mapV (Γ.quotientHom G)
local notation "πE" => Hom.mapE (Γ.quotientHom G)
local notation "π₁T" => GraphOfGroups.π₁Tree L.quotientGraphOfGroups T.darts

private def ofVertex (v : ΔV) (u : G) (hu : u ∈ MulAction.stabilizer G (L.liftV v)) : π₁T :=
  GraphOfGroups.π₁Tree.of (𝔸 := L.quotientGraphOfGroups) T.darts v ⟨u, hu⟩

private theorem ofVertex_congr {v₁ v₂ : ΔV} {u₁ u₂ : G}
    {h₁ : u₁ ∈ MulAction.stabilizer G (L.liftV v₁)} {h₂ : u₂ ∈ MulAction.stabilizer G (L.liftV v₂)}
    (hv : v₁ = v₂) (hu : u₁ = u₂) : L.ofVertex v₁ u₁ h₁ = L.ofVertex v₂ u₂ h₂ := by
  subst hv hu; rfl

private theorem ofVertex_eq_one {v : ΔV} {u : G} {hu : u ∈ MulAction.stabilizer G (L.liftV v)}
    (h : u = 1) : L.ofVertex v u hu = 1 := by
  subst h; exact map_one (GraphOfGroups.π₁Tree.of (𝔸 := L.quotientGraphOfGroups) T.darts v)

private theorem ofVertex_mul (v : ΔV) {u₁ u₂ : G}
    (h₁ : u₁ ∈ MulAction.stabilizer G (L.liftV v)) (h₂ : u₂ ∈ MulAction.stabilizer G (L.liftV v)) :
    L.ofVertex v u₁ h₁ * L.ofVertex v u₂ h₂ = L.ofVertex v (u₁ * u₂) (Subgroup.mul_mem _ h₁ h₂) :=
  (map_mul (GraphOfGroups.π₁Tree.of (𝔸 := L.quotientGraphOfGroups) T.darts v)
    ⟨u₁, h₁⟩ ⟨u₂, h₂⟩).symm

private theorem ofVertex_inv (v : ΔV) {u : G} (hu : u ∈ MulAction.stabilizer G (L.liftV v)) :
    (L.ofVertex v u hu)⁻¹ = L.ofVertex v u⁻¹ (Subgroup.inv_mem _ hu) :=
  (map_inv (GraphOfGroups.π₁Tree.of (𝔸 := L.quotientGraphOfGroups) T.darts v) ⟨u, hu⟩).symm

private theorem toGroup_ofVertex (v : ΔV) {u : G} (hu : u ∈ MulAction.stabilizer G (L.liftV v)) :
    L.toGroup (L.ofVertex v u hu) = u := L.toGroup_of v ⟨u, hu⟩

private noncomputable def vertexRep (x : Γ.V) : G := by
  classical
  exact if _ : ∃ v : ΔV, L.liftV v = x then 1
  else ((Γ.quotientHom_mapV_eq_iff G).mp (L.mapV_liftV (πV x))).choose

private theorem vertexRep_liftV (v : ΔV) : L.vertexRep (L.liftV v) = 1 := by
  classical
  have hex : ∃ w : ΔV, L.liftV w = L.liftV v := ⟨v, rfl⟩
  simp only [vertexRep, hex, ↓reduceDIte]

private theorem vertexRep_smul_liftV (x : Γ.V) : L.vertexRep x • L.liftV (πV x) = x := by
  classical
  by_cases hx : ∃ v : ΔV, L.liftV v = x
  · obtain ⟨v, rfl⟩ := hx; rw [L.vertexRep_liftV, L.mapV_liftV, one_smul]
  · simp only [vertexRep, hx, ↓reduceDIte]
    exact ((Γ.quotientHom_mapV_eq_iff G).mp (L.mapV_liftV (πV x))).choose_spec

private theorem inv_vertexRep_smul (x : Γ.V) : (L.vertexRep x)⁻¹ • x = L.liftV (πV x) :=
  (congrArg ((L.vertexRep x)⁻¹ • ·) (L.vertexRep_smul_liftV x).symm).trans (inv_smul_smul _ _)

private theorem cocycleElem_mem (g : G) (x : Γ.V) :
    (L.vertexRep (g • x))⁻¹ * g * L.vertexRep x ∈ MulAction.stabilizer G (L.liftV (πV x)) := by
  rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, L.vertexRep_smul_liftV,
    L.inv_vertexRep_smul, quotientHom_mapV_smul]

private noncomputable def cocycle (g : G) (x : Γ.V) : π₁T :=
  L.ofVertex (πV x) ((L.vertexRep (g • x))⁻¹ * g * L.vertexRep x) (L.cocycleElem_mem g x)

private theorem cocycle_one (x : Γ.V) : L.cocycle 1 x = 1 :=
  L.ofVertex_eq_one (by rw [one_smul]; group)

private theorem cocycle_mul (g₁ g₂ : G) (x : Γ.V) :
    L.cocycle (g₁ * g₂) x = L.cocycle g₁ (g₂ • x) * L.cocycle g₂ x := by
  have hv : πV (g₂ • x) = πV x := quotientHom_mapV_smul Γ G g₂ x
  have h₁ : L.cocycle g₁ (g₂ • x) =
      L.ofVertex (πV x) ((L.vertexRep (g₁ • g₂ • x))⁻¹ * g₁ * L.vertexRep (g₂ • x))
        (hv ▸ L.cocycleElem_mem g₁ (g₂ • x)) := L.ofVertex_congr hv rfl
  dsimp only [cocycle] at h₁ ⊢; rw [h₁, L.ofVertex_mul]
  exact L.ofVertex_congr rfl (by rw [mul_smul]; group)

private theorem dartLeftElem_mem (e : Γ.E) {d : ΔE} (hd : πE e = d) {k : G}
    (hk : k • L.liftDart d = e) :
    (L.vertexRep (Γ.src e))⁻¹ * k * L.γ (Δrev d) ∈ MulAction.stabilizer G (L.liftV (Δsrc d)) := by
  rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, ← L.src_liftDart, ← IsGraphAction.src_smul,
    hk, L.inv_vertexRep_smul, ← hd, Hom.map_src]

private theorem dartRightElem_mem (e : Γ.E) {d : ΔE} (hd : πE e = d) {k : G}
    (hk : k • L.liftDart d = e) :
    (L.γ d)⁻¹ * k⁻¹ * L.vertexRep (Γ.tgt e) ∈ MulAction.stabilizer G (L.liftV (Δtgt d)) := by
  have hinv : (L.vertexRep (Γ.tgt e))⁻¹ * k * L.γ d ∈
      MulAction.stabilizer G (L.liftV (Δtgt d)) := by
    rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, ← L.tgt_liftDart,
      ← IsGraphAction.tgt_smul, hk, L.inv_vertexRep_smul, ← hd, Hom.map_tgt]
  have heq : ((L.vertexRep (Γ.tgt e))⁻¹ * k * L.γ d)⁻¹ =
      (L.γ d)⁻¹ * k⁻¹ * L.vertexRep (Γ.tgt e) := by group
  exact heq ▸ Subgroup.inv_mem _ hinv

private noncomputable def dartWtAux (e : Γ.E) (d : ΔE) (hd : πE e = d) (k : G)
    (hk : k • L.liftDart d = e) : π₁T :=
  L.ofVertex (Δsrc d) ((L.vertexRep (Γ.src e))⁻¹ * k * L.γ (Δrev d)) (L.dartLeftElem_mem e hd hk) *
    GraphOfGroups.π₁Tree.edge T.darts d *
    L.ofVertex (Δtgt d) ((L.γ d)⁻¹ * k⁻¹ * L.vertexRep (Γ.tgt e)) (L.dartRightElem_mem e hd hk)

private theorem dartWtAux_eq (e : Γ.E) {d₁ d₂ : ΔE} (hd₁ : πE e = d₁) (hd₂ : πE e = d₂)
    {k₁ k₂ : G} (hk₁ : k₁ • L.liftDart d₁ = e) (hk₂ : k₂ • L.liftDart d₂ = e) :
    L.dartWtAux e d₁ hd₁ k₁ hk₁ = L.dartWtAux e d₂ hd₂ k₂ hk₂ := by
  obtain rfl : d₁ = d₂ := hd₁.symm.trans hd₂
  have hc_mem : k₁⁻¹ * k₂ ∈ L.edgeStabilizer ((Γ.quotientGraph G).toGeomEdge d₁) := by
    rw [L.edgeStabilizer_toGeomEdge, MulAction.mem_stabilizer_iff, mul_smul, hk₂, ← hk₁,
      inv_smul_smul]
  let c : L.quotientGraphOfGroups.edgeGroup ((Γ.quotientGraph G).toGeomEdge d₁) :=
    ⟨k₁⁻¹ * k₂, hc_mem⟩
  have hα_mem : (L.γ (Δrev d₁))⁻¹ * (k₁⁻¹ * k₂) * L.γ (Δrev d₁) ∈
      MulAction.stabilizer G (L.liftV (Δsrc d₁)) := by
    have h := (L.quotientGraphOfGroups.α d₁ c).property; rwa [L.quotientGraphOfGroups_α_coe] at h
  have hα_eq : GraphOfGroups.π₁Tree.of T.darts (Δsrc d₁) (L.quotientGraphOfGroups.α d₁ c) =
      L.ofVertex _ _ hα_mem := L.ofVertex_congr rfl (L.quotientGraphOfGroups_α_coe d₁ c)
  have hL₂ : L.ofVertex _ _ (L.dartLeftElem_mem e hd₂ hk₂) =
      L.ofVertex _ _ (L.dartLeftElem_mem e hd₁ hk₁) *
        GraphOfGroups.π₁Tree.of T.darts _ (L.quotientGraphOfGroups.α d₁ c) := by
    rw [hα_eq, L.ofVertex_mul]; exact L.ofVertex_congr rfl (by group)
  have hR₁ : L.ofVertex _ _ (L.dartRightElem_mem e hd₁ hk₁) =
      GraphOfGroups.π₁Tree.of T.darts _ (L.quotientGraphOfGroups.ω d₁ c) *
        L.ofVertex _ _ (L.dartRightElem_mem e hd₂ hk₂) := by
    change _ = L.ofVertex _ _ (L.quotientGraphOfGroups.ω d₁ c).property * _; rw [L.ofVertex_mul]
    exact L.ofVertex_congr rfl (by rw [L.quotientGraphOfGroups_ω_coe]; dsimp only [c]; group)
  calc
    L.dartWtAux e d₁ hd₁ k₁ hk₁ = L.ofVertex _ _ (L.dartLeftElem_mem e hd₁ hk₁) *
        (GraphOfGroups.π₁Tree.edge T.darts d₁ *
          GraphOfGroups.π₁Tree.of T.darts _ (L.quotientGraphOfGroups.ω d₁ c)) *
        L.ofVertex _ _ (L.dartRightElem_mem e hd₂ hk₂) := by
      dsimp only [dartWtAux]; rw [hR₁]; group
    _ = L.dartWtAux e d₁ hd₂ k₂ hk₂ := by
      rw [GraphOfGroups.π₁Tree.edge_mul_of_ω d₁ c]; dsimp only [dartWtAux]; rw [hL₂]; group

private noncomputable def dartWt (e : Γ.E) : π₁T := by
  classical
  let hk_ex : ∃ k : G, k • L.liftDart (πE e) = e :=
    (Γ.quotientHom_mapE_eq_iff G).mp (L.mapE_liftDart _)
  exact L.dartWtAux e (πE e) rfl hk_ex.choose hk_ex.choose_spec

private theorem dartWt_eq (e : Γ.E) {d : ΔE} (hd : πE e = d) {k : G} (hk : k • L.liftDart d = e) :
    L.dartWt e = L.dartWtAux e d hd k hk := by
  dsimp only [dartWt]; exact L.dartWtAux_eq e rfl hd _ hk

private theorem dartWt_rev (e : Γ.E) : L.dartWt (Γ.rev e) = (L.dartWt e)⁻¹ := by
  obtain ⟨k, hk⟩ := (Γ.quotientHom_mapE_eq_iff G).mp (L.mapE_liftDart (πE e))
  have hd_rev : πE (Γ.rev e) = Δrev (πE e) := (Γ.quotientHom G).map_rev e
  have hk_rev : k • L.liftDart (Δrev (πE e)) = Γ.rev e := by
    rw [L.liftDart_rev, ← IsGraphAction.rev_smul, hk]
  rw [L.dartWt_eq (Γ.rev e) hd_rev hk_rev, L.dartWt_eq e rfl hk]; dsimp only [dartWtAux]
  rw [mul_inv_rev, mul_inv_rev, L.ofVertex_inv, L.ofVertex_inv, GraphOfGroups.π₁Tree.edge_rev,
    ← mul_assoc]
  refine congrArg₂ (· * ·) (congrArg (· * (GraphOfGroups.π₁Tree.edge T.darts (πE e))⁻¹) ?_) ?_
  · exact L.ofVertex_congr ((Γ.quotientGraph G).src_rev _)
      (by rw [Γ.src_rev, (Γ.quotientGraph G).rev_rev]; group)
  · exact L.ofVertex_congr ((Γ.quotientGraph G).tgt_rev _) (by rw [Γ.tgt_rev]; group)

private theorem dartWt_liftDart_of_mem {d : ΔE} (hd : d ∈ T.darts) :
    L.dartWt (L.liftDart d) = 1 := by
  rw [L.dartWt_eq (L.liftDart d) (L.mapE_liftDart d) (one_smul G _)]; dsimp only [dartWtAux]
  rw [L.ofVertex_eq_one (by
        rw [L.src_liftDart_of_mem hd, L.vertexRep_liftV, L.γ_eq_one_of_mem _ (T.rev_mem d hd)]
        group),
      L.ofVertex_eq_one (by
        rw [L.tgt_liftDart_of_mem hd, L.vertexRep_liftV, L.γ_eq_one_of_mem d hd]; group),
      GraphOfGroups.π₁Tree.edge_eq_one hd, mul_one, mul_one]

private theorem dartWt_smul (g : G) (e : Γ.E) :
    L.dartWt (g • e) = L.cocycle g (Γ.src e) * L.dartWt e * (L.cocycle g (Γ.tgt e))⁻¹ := by
  obtain ⟨k, hk⟩ := (Γ.quotientHom_mapE_eq_iff G).mp (L.mapE_liftDart (πE e))
  have hd_smul : πE (g • e) = πE e := quotientHom_mapE_smul Γ G g e
  have hk_smul : (g * k) • L.liftDart (πE e) = g • e := by rw [mul_smul, hk]
  have hsrc : πV (Γ.src e) = Δsrc (πE e) := ((Γ.quotientHom G).map_src e).symm
  have htgt : πV (Γ.tgt e) = Δtgt (πE e) := (Hom.map_tgt Γ (Γ.quotientHom G) e).symm
  have hL : L.cocycle g (Γ.src e) * L.ofVertex _ _ (L.dartLeftElem_mem e rfl hk) =
      L.ofVertex _ _ (L.dartLeftElem_mem (g • e) hd_smul hk_smul) := by
    have hc : L.cocycle g (Γ.src e) = L.ofVertex _ _ (hsrc ▸ L.cocycleElem_mem g (Γ.src e)) :=
      L.ofVertex_congr hsrc rfl
    rw [hc, L.ofVertex_mul]; exact L.ofVertex_congr rfl (by rw [IsGraphAction.src_smul]; group)
  have hR : L.ofVertex _ _ (L.dartRightElem_mem e rfl hk) * (L.cocycle g (Γ.tgt e))⁻¹ =
      L.ofVertex _ _ (L.dartRightElem_mem (g • e) hd_smul hk_smul) := by
    have hc : (L.cocycle g (Γ.tgt e))⁻¹ =
        L.ofVertex _ _ (htgt ▸ Subgroup.inv_mem _ (L.cocycleElem_mem g (Γ.tgt e))) :=
      (L.ofVertex_inv _ _).trans (L.ofVertex_congr htgt rfl)
    rw [hc, L.ofVertex_mul]; exact L.ofVertex_congr rfl (by rw [IsGraphAction.tgt_smul]; group)
  rw [L.dartWt_eq (g • e) hd_smul hk_smul, L.dartWt_eq e rfl hk]
  dsimp only [dartWtAux]; rw [← hL, ← hR]; group

private theorem toGroup_dartWt (e : Γ.E) :
    L.toGroup (L.dartWt e) = (L.vertexRep (Γ.src e))⁻¹ * L.vertexRep (Γ.tgt e) := by
  obtain ⟨k, hk⟩ := (Γ.quotientHom_mapE_eq_iff G).mp (L.mapE_liftDart (πE e))
  rw [L.dartWt_eq e rfl hk]; dsimp only [dartWtAux]
  rw [map_mul, map_mul, L.toGroup_ofVertex, L.toGroup_edge, L.toGroup_ofVertex]; group

private noncomputable def pathWt {x y : Γ.V} (p : Γ.Path x y) : π₁T :=
  p.weight fun {i j} (f : @Quiver.Hom Γ.V Γ.toQuiver i j) ↦ L.dartWt f.val

private theorem pathWt_nil (x : Γ.V) : L.pathWt (.nil : Γ.Path x x) = 1 :=
  Quiver.Path.weight_nil _ x

private theorem pathWt_cons {x y z : Γ.V} (p : Γ.Path x y) (f : y ⟶ z) :
    L.pathWt (p.cons f) = L.pathWt p * L.dartWt f.val := Quiver.Path.weight_cons _ p f

private theorem pathWt_toPath {x y : Γ.V} (f : x ⟶ y) : L.pathWt f.toPath = L.dartWt f.val := by
  dsimp only [Quiver.Hom.toPath]; rw [L.pathWt_cons, L.pathWt_nil, one_mul]

private theorem pathWt_comp {x y z : Γ.V} (p : Γ.Path x y) (q : Γ.Path y z) :
    L.pathWt (p.comp q) = L.pathWt p * L.pathWt q := Quiver.Path.weight_comp _ p q

private theorem pathWt_smul (g : G) {x y : Γ.V} (p : Γ.Path x y) :
    L.pathWt (((IsGraphAction.toAutHom Γ G g).toHom).toPrefunctor.mapPath p) =
      L.cocycle g x * L.pathWt p * (L.cocycle g y)⁻¹ := by
  induction p with
  | nil => rw [Prefunctor.mapPath_nil, L.pathWt_nil, L.pathWt_nil]; group
  | @cons b c p f ih =>
    have hf : L.dartWt ((((IsGraphAction.toAutHom Γ G g).toHom).toPrefunctor.map f).val) =
        L.cocycle g b * L.dartWt f.val * (L.cocycle g c)⁻¹ := by
      rw [Hom.toPrefunctor_map_val, Iso.toHom_mapE, IsGraphAction.toAutHom_equivE,
        MulAction.toPerm_apply, L.dartWt_smul, f.property.1, f.property.2]
    rw [Prefunctor.mapPath_cons, L.pathWt_cons, L.pathWt_cons, ih, hf]; group

private theorem toGroup_pathWt {x y : Γ.V} (p : Γ.Path x y) :
    L.toGroup (L.pathWt p) = (L.vertexRep x)⁻¹ * L.vertexRep y := by
  induction p with
  | nil => rw [L.pathWt_nil, map_one]; group
  | @cons b c p f ih =>
    rw [L.pathWt_cons, map_mul, ih, L.toGroup_dartWt, f.property.1, f.property.2]; group

private theorem exists_liftTreePath_pathWt_eq_one (u w : ΔV) :
    ∃ p : Γ.Path (L.liftV u) (L.liftV w), L.pathWt p = 1 := by
  suffices h : ∀ {u w : ΔV} (q : (Γ.quotientGraph G).Path u w),
      (∀ d ∈ Path.darts (Γ.quotientGraph G) q, d ∈ T.darts) →
        ∃ p : Γ.Path (L.liftV u) (L.liftV w), L.pathWt p = 1 from
    h (T.path u w) fun _ ↦ T.mem_of_mem_darts_path
  intro u w q hq; induction q with
  | nil => exact ⟨.nil, L.pathWt_nil _⟩
  | @cons b c q f ih =>
    have hf : f.val ∈ T.darts := hq f.val (by simp)
    obtain ⟨p, hp⟩ := ih fun d hd ↦ hq d (by simp [hd])
    let e : L.liftV b ⟶ L.liftV c :=
      ⟨L.liftDart f.val, (L.src_liftDart_of_mem hf).trans (congrArg L.liftV f.property.1),
        (L.tgt_liftDart_of_mem hf).trans (congrArg L.liftV f.property.2)⟩
    exact ⟨p.cons e, by rw [L.pathWt_cons, hp, L.dartWt_liftDart_of_mem hf, mul_one]⟩

private noncomputable def treeWt (hΓ : Γ.IsTree) (x y : Γ.V) : π₁T :=
  L.pathWt (hΓ.nonempty_path x y).some

private theorem treeWt_eq_pathWt (hΓ : Γ.IsTree) {x y : Γ.V} (p : Γ.Path x y) :
    L.treeWt hΓ x y = L.pathWt p :=
  Path.Homotopic.weight_eq Γ L.dartWt L.dartWt_rev <| (Path.homotopic_iff_reduce_eq Γ).mpr <|
    hΓ.isAcyclic.eq_of_isReduced (Path.isReduced_reduce Γ _) (Path.isReduced_reduce Γ p)

private theorem treeWt_self (hΓ : Γ.IsTree) (x : Γ.V) : L.treeWt hΓ x x = 1 :=
  (L.treeWt_eq_pathWt hΓ .nil).trans (L.pathWt_nil x)

private theorem treeWt_mul (hΓ : Γ.IsTree) (x y z : Γ.V) :
    L.treeWt hΓ x y * L.treeWt hΓ y z = L.treeWt hΓ x z := by
  obtain ⟨p⟩ := hΓ.nonempty_path x y; obtain ⟨q⟩ := hΓ.nonempty_path y z
  rw [L.treeWt_eq_pathWt hΓ p, L.treeWt_eq_pathWt hΓ q, L.treeWt_eq_pathWt hΓ (p.comp q),
    L.pathWt_comp]

private theorem treeWt_smul (hΓ : Γ.IsTree) (g : G) (x y : Γ.V) :
    L.treeWt hΓ (g • x) (g • y) = L.cocycle g x * L.treeWt hΓ x y * (L.cocycle g y)⁻¹ := by
  obtain ⟨p⟩ := hΓ.nonempty_path x y
  have hobj (z : Γ.V) : (IsGraphAction.toAutHom Γ G g).toHom.toPrefunctor.obj z = g • z := by
    rw [Hom.toPrefunctor_obj, Iso.toHom_mapV, IsGraphAction.toAutHom_equivV,
      MulAction.toPerm_apply]
  rw [← hobj x, ← hobj y, L.treeWt_eq_pathWt hΓ p,
    L.treeWt_eq_pathWt hΓ ((IsGraphAction.toAutHom Γ G g).toHom.toPrefunctor.mapPath p),
    L.pathWt_smul]

private theorem treeWt_liftV (hΓ : Γ.IsTree) (u w : ΔV) :
    L.treeWt hΓ (L.liftV u) (L.liftV w) = 1 := by
  obtain ⟨p, hp⟩ := L.exists_liftTreePath_pathWt_eq_one u w
  exact (L.treeWt_eq_pathWt hΓ p).trans hp

private noncomputable def baseX : Γ.V :=
  L.liftV (((Γ.quotientGraph G).connected_iff.mp
    (((Γ.quotientGraph G).nonempty_spanningTree_iff).mp ⟨T⟩)).1).some

/-- Explicit inverse homomorphism `G →* π₁(L.quotientGraphOfGroups, T.darts)` when `Γ` is a tree. -/
noncomputable def fromGroup (hΓ : Γ.IsTree) :
    G →* GraphOfGroups.π₁Tree L.quotientGraphOfGroups T.darts where
  toFun g := L.treeWt hΓ L.baseX (g • L.baseX) * L.cocycle g L.baseX
  map_one' := by rw [one_smul, L.treeWt_self, L.cocycle_one, mul_one]
  map_mul' g₁ g₂ := by
    rw [← L.treeWt_mul hΓ L.baseX (g₁ • L.baseX), mul_smul, L.treeWt_smul, L.cocycle_mul]; group

/-- `L.fromGroup hΓ` maps each `a` in `G_{L.liftV v}` to `π₁Tree.of T.darts v a`. -/
@[simp, grind =] theorem fromGroup_stabilizer_liftV (hΓ : Γ.IsTree) (v : (Γ.quotientGraph G).V)
    (a : L.quotientGraphOfGroups.vertexGroup v) :
    L.fromGroup hΓ a.val = GraphOfGroups.π₁Tree.of T.darts v a := by
  have ha : a.val • L.liftV v = L.liftV v := a.property
  have hseg : L.treeWt hΓ L.baseX (a.val • L.baseX) =
      L.cocycle a.val (L.liftV v) * (L.cocycle a.val L.baseX)⁻¹ := by
    rw [← L.treeWt_mul hΓ L.baseX (L.liftV v)]; nth_rw 2 [← ha]; rw [L.treeWt_smul]
    dsimp only [baseX]; rw [L.treeWt_liftV hΓ _ v, L.treeWt_liftV hΓ v _, mul_one, one_mul]
  have hcoc : L.cocycle a.val (L.liftV v) = GraphOfGroups.π₁Tree.of T.darts v a := by
    change L.cocycle a.val (L.liftV v) = L.ofVertex v a.val a.property
    exact L.ofVertex_congr (L.mapV_liftV v) (by rw [ha, L.vertexRep_liftV]; group)
  change L.treeWt hΓ L.baseX (a.val • L.baseX) * L.cocycle a.val L.baseX = _
  rw [hseg, mul_assoc, inv_mul_cancel, mul_one, hcoc]

/-- `L.fromGroup hΓ` maps `(L.γ (Δ.rev d))⁻¹ * L.γ d` to `π₁Tree.edge T.darts d`. -/
@[simp, grind =] theorem fromGroup_connecting (hΓ : Γ.IsTree) (d : (Γ.quotientGraph G).E) :
    L.fromGroup hΓ ((L.γ ((Γ.quotientGraph G).rev d))⁻¹ * L.γ d) =
      GraphOfGroups.π₁Tree.edge T.darts d := by
  let hdG : G := (L.γ (Δrev d))⁻¹ * L.γ d
  let k : G := (L.γ (Δrev d))⁻¹
  let e : Γ.E := k • L.liftDart d
  have hsrc_e : Γ.src e = L.liftV (Δsrc d) := by
    rw [IsGraphAction.src_smul, L.src_liftDart, inv_smul_smul]
  have htgt_e : Γ.tgt e = hdG • L.liftV (Δtgt d) := by
    rw [IsGraphAction.tgt_smul, L.tgt_liftDart, mul_smul]
  let arr : L.liftV (Δsrc d) ⟶ hdG • L.liftV (Δtgt d) := ⟨e, hsrc_e, htgt_e⟩
  have hmap_e : πE e = d := by rw [quotientHom_mapE_smul, L.mapE_liftDart]
  have hwt_e : L.dartWt e =
      GraphOfGroups.π₁Tree.edge T.darts d * (L.cocycle hdG (L.liftV (Δtgt d)))⁻¹ := by
    rw [L.dartWt_eq e hmap_e rfl]; dsimp only [dartWtAux, cocycle]
    rw [L.ofVertex_eq_one (by rw [hsrc_e, L.vertexRep_liftV]; dsimp only [k]; group),
      one_mul, L.ofVertex_inv]
    exact congrArg (GraphOfGroups.π₁Tree.edge T.darts d * ·) <|
      L.ofVertex_congr (L.mapV_liftV _).symm
        (by rw [htgt_e, L.vertexRep_liftV]; dsimp only [hdG, k]; group)
  have hmid : L.treeWt hΓ (L.liftV (Δsrc d)) (hdG • L.liftV (Δtgt d)) = L.dartWt e :=
    (L.treeWt_eq_pathWt hΓ arr.toPath).trans (L.pathWt_toPath arr)
  change L.treeWt hΓ L.baseX (hdG • L.baseX) * L.cocycle hdG L.baseX = _
  rw [← L.treeWt_mul hΓ L.baseX (L.liftV (Δsrc d)),
    ← L.treeWt_mul hΓ (L.liftV (Δsrc d)) (hdG • L.liftV (Δtgt d)), hmid, hwt_e, L.treeWt_smul]
  dsimp only [baseX]; rw [L.treeWt_liftV hΓ _ _, L.treeWt_liftV hΓ _ _, mul_one, one_mul]; group

/-- `L.toGroup` is a left inverse to `L.fromGroup hΓ`. -/
@[simp, grind =] theorem toGroup_fromGroup (hΓ : Γ.IsTree) (g : G) :
    L.toGroup (L.fromGroup hΓ g) = g := by
  change L.toGroup (L.treeWt hΓ L.baseX (g • L.baseX) * L.cocycle g L.baseX) = g
  dsimp only [treeWt, cocycle, baseX]
  rw [map_mul, L.toGroup_pathWt, L.toGroup_ofVertex, L.vertexRep_liftV]; group

/-- Composition `L.toGroup.comp (L.fromGroup hΓ)` is the identity homomorphism on `G`. -/
@[simp, grind =] theorem toGroup_comp_fromGroup (hΓ : Γ.IsTree) :
    L.toGroup.comp (L.fromGroup hΓ) = MonoidHom.id G :=
  MonoidHom.ext (L.toGroup_fromGroup hΓ)

/-- Composition `(L.fromGroup hΓ).comp L.toGroup` is the identity on `π₁Tree`. -/
@[simp, grind =] theorem fromGroup_comp_toGroup (hΓ : Γ.IsTree) :
    (L.fromGroup hΓ).comp L.toGroup =
      MonoidHom.id (GraphOfGroups.π₁Tree L.quotientGraphOfGroups T.darts) := by
  refine GraphOfGroups.π₁Tree.hom_ext (fun v ↦ MonoidHom.ext fun a ↦ ?_) (fun d ↦ ?_)
  · simp only [MonoidHom.comp_apply, L.toGroup_of, L.fromGroup_stabilizer_liftV, MonoidHom.id_apply]
  · simp only [MonoidHom.comp_apply, L.toGroup_edge, L.fromGroup_connecting, MonoidHom.id_apply]

/-- `L.fromGroup hΓ` is a left inverse to `L.toGroup`. -/
@[simp, grind =] theorem fromGroup_toGroup (hΓ : Γ.IsTree)
    (z : GraphOfGroups.π₁Tree L.quotientGraphOfGroups T.darts) :
    L.fromGroup hΓ (L.toGroup z) = z :=
  DFunLike.congr_fun (L.fromGroup_comp_toGroup hΓ) z

/-- Serre's structure isomorphism `π₁(L.quotientGraphOfGroups, T.darts) ≃* G` when `Γ` is a tree. -/
noncomputable def π₁TreeEquiv (hΓ : Γ.IsTree) :
    GraphOfGroups.π₁Tree L.quotientGraphOfGroups T.darts ≃* G :=
  MonoidHom.toMulEquiv L.toGroup (L.fromGroup hΓ)
    (L.fromGroup_comp_toGroup hΓ) (L.toGroup_comp_fromGroup hΓ)

/-- Forward evaluation of `L.π₁TreeEquiv hΓ` is `L.toGroup`. -/
@[simp, grind =] theorem π₁TreeEquiv_apply (hΓ : Γ.IsTree)
    (z : GraphOfGroups.π₁Tree L.quotientGraphOfGroups T.darts) :
    L.π₁TreeEquiv hΓ z = L.toGroup z := (rfl)

/-- Inverse evaluation of `L.π₁TreeEquiv hΓ` is `L.fromGroup hΓ`. -/
@[simp, grind =] theorem π₁TreeEquiv_symm_apply (hΓ : Γ.IsTree) (g : G) :
    (L.π₁TreeEquiv hΓ).symm g = L.fromGroup hΓ g := (rfl)

/-- `L.π₁TreeEquiv hΓ` sends vertex generator `of T.darts v a` to `a.val`. -/
@[grind =] theorem π₁TreeEquiv_of (hΓ : Γ.IsTree) (v : (Γ.quotientGraph G).V)
    (a : L.quotientGraphOfGroups.vertexGroup v) :
    L.π₁TreeEquiv hΓ (GraphOfGroups.π₁Tree.of T.darts v a) = a.val := L.toGroup_of v a

/-- `L.π₁TreeEquiv hΓ` sends dart generator `edge T.darts d` to `(L.γ (rev d))⁻¹ * L.γ d`. -/
@[grind =] theorem π₁TreeEquiv_edge (hΓ : Γ.IsTree) (d : (Γ.quotientGraph G).E) :
    L.π₁TreeEquiv hΓ (GraphOfGroups.π₁Tree.edge T.darts d) =
      (L.γ ((Γ.quotientGraph G).rev d))⁻¹ * L.γ d := L.toGroup_edge d

/-- Under a free action of `G` on `Γ.V`, every vertex group of `L.quotientGraphOfGroups` is a
subsingleton. -/
theorem subsingleton_vertexGroup_of_free (hfree : ∀ (g : G) (x : Γ.V), g • x = x → g = 1)
    (v : (Γ.quotientGraph G).V) :
    Subsingleton (L.quotientGraphOfGroups.vertexGroup v) :=
  ⟨fun a b ↦ Subtype.ext
    ((hfree a.val (L.liftV v) a.property).trans (hfree b.val (L.liftV v) b.property).symm)⟩

section FreeAction
variable (hΓ : Γ.IsTree) {O : Set (Γ.quotientGraph G).E}
  (hO : (Γ.quotientGraph G).IsOrientation O) (hfree : ∀ (g : G) (x : Γ.V), g • x = x → g = 1)

/-- Free-action Nielsen–Schreier isomorphism `G ≃* FreeGroup ↥(O \ T.darts)` for `L` over a spanning
tree `T` and orientation `O` of `Γ.quotientGraph G` when `Γ` is a tree and `G` acts freely on
`Γ.V`. -/
noncomputable def freeGroupEquiv : G ≃* FreeGroup ↥(O \ T.darts) :=
  have : ∀ v, Subsingleton (L.quotientGraphOfGroups.vertexGroup v) :=
    L.subsingleton_vertexGroup_of_free hfree
  (L.π₁TreeEquiv hΓ).symm.trans
    (GraphOfGroups.π₁Tree.equivFreeGroup L.quotientGraphOfGroups hO T.rev_mem)

/-- Definitional unfolding of `L.freeGroupEquiv` via `L.π₁TreeEquiv` and `toFreeGroup`. -/
theorem freeGroupEquiv_def : L.freeGroupEquiv hΓ hO hfree =
    have : ∀ v, Subsingleton (L.quotientGraphOfGroups.vertexGroup v) :=
      L.subsingleton_vertexGroup_of_free hfree
    (L.π₁TreeEquiv hΓ).symm.trans
      (GraphOfGroups.π₁Tree.equivFreeGroup L.quotientGraphOfGroups hO T.rev_mem) := (rfl)

/-- `L.freeGroupEquiv` sends the transition element of a non-tree oriented dart `d` to
`FreeGroup.of ⟨d, hd⟩`. -/
@[simp, grind =] theorem freeGroupEquiv_connecting {d : (Γ.quotientGraph G).E}
    (hd : d ∈ O \ T.darts) :
    L.freeGroupEquiv hΓ hO hfree ((L.γ ((Γ.quotientGraph G).rev d))⁻¹ * L.γ d) =
      FreeGroup.of ⟨d, hd⟩ := by
  have : ∀ v, Subsingleton (L.quotientGraphOfGroups.vertexGroup v) :=
    L.subsingleton_vertexGroup_of_free hfree
  rw [freeGroupEquiv_def, MulEquiv.trans_apply, L.π₁TreeEquiv_symm_apply, L.fromGroup_connecting,
    GraphOfGroups.π₁Tree.equivFreeGroup_edge hO T.rev_mem hd]

/-- Inverse evaluation of `L.freeGroupEquiv` sends `FreeGroup.of d` to
`(L.γ (rev d.val))⁻¹ * L.γ d.val`. -/
@[simp, grind =] theorem freeGroupEquiv_symm_of (d : ↥(O \ T.darts)) :
    (L.freeGroupEquiv hΓ hO hfree).symm (FreeGroup.of d) =
      (L.γ ((Γ.quotientGraph G).rev d.val))⁻¹ * L.γ d.val := by
  have : ∀ v, Subsingleton (L.quotientGraphOfGroups.vertexGroup v) :=
    L.subsingleton_vertexGroup_of_free hfree
  rw [freeGroupEquiv_def, MulEquiv.symm_trans_apply, MulEquiv.symm_symm,
    GraphOfGroups.π₁Tree.equivFreeGroup_symm_of hO T.rev_mem d,
    L.π₁TreeEquiv_apply, L.toGroup_edge]
end FreeAction

end InverseConstruction
end QuotientLift

end QuotientGraphOfGroups

/-- Serre's structure theorem for a group `G` acting without inversions on a Serre tree `Γ`:
there exist a spanning tree `T` of `Γ.quotientGraph G` and a quotient lift `L : QuotientLift Γ G T`
such that `π₁(L.quotientGraphOfGroups, T.darts)` is isomorphic to `G`. -/
theorem exists_quotientGraphOfGroups_equiv (Γ : SerreGraph.{u, v}) (G : Type w) [Group G]
    [MulAction G Γ.V] [MulAction G Γ.E] [Γ.IsGraphAction G] [Γ.HasNoInversions G]
    (hΓ : Γ.IsTree) :
    ∃ (T : (Γ.quotientGraph G).SpanningTree) (L : QuotientLift Γ G T),
      Nonempty (GraphOfGroups.π₁Tree L.quotientGraphOfGroups T.darts ≃* G) := by
  obtain ⟨T⟩ := (Γ.quotientGraph G).exists_spanningTree (Γ.quotientGraph_connected G hΓ.connected)
  obtain ⟨L⟩ := exists_quotientLift Γ G T
  exact ⟨T, L, ⟨L.π₁TreeEquiv hΓ⟩⟩

/-- Free-action Nielsen–Schreier theorem on Serre trees: if `G` acts freely on `Γ.V` and without
inversions on a Serre tree `Γ`, then there exist a spanning tree `T` and an orientation `O` of
`Γ.quotientGraph G` such that `G` is isomorphic to `FreeGroup ↥(O \ T.darts)`. -/
theorem exists_freeGroupEquiv_of_free (Γ : SerreGraph.{u, v}) (G : Type w) [Group G]
    [MulAction G Γ.V] [MulAction G Γ.E] [Γ.IsGraphAction G] [Γ.HasNoInversions G]
    (hΓ : Γ.IsTree) (hfree : ∀ (g : G) (x : Γ.V), g • x = x → g = 1) :
    ∃ (T : (Γ.quotientGraph G).SpanningTree) (O : Set (Γ.quotientGraph G).E),
      (Γ.quotientGraph G).IsOrientation O ∧ Nonempty (G ≃* FreeGroup ↥(O \ T.darts)) := by
  obtain ⟨T⟩ := (Γ.quotientGraph G).exists_spanningTree (Γ.quotientGraph_connected G hΓ.connected)
  obtain ⟨L⟩ := exists_quotientLift Γ G T
  obtain ⟨O, hO⟩ := exists_isOrientation (Γ.quotientGraph G)
  exact ⟨T, O, hO, ⟨L.freeGroupEquiv hΓ hO hfree⟩⟩

/-! ### Active non-vacuity witness for Serre's structure theorem on the integer line -/

section StructureTheoremWitness
attribute [local instance] lineShiftActionV lineShiftActionE isGraphAction_lineShift
  hasNoInversions_lineShift

/-- Active non-vacuity witness: `Multiplicative ℤ` acting by integer shifts on the Serre tree
`SerreGraph.line` produces a quotient graph of groups whose fundamental group is isomorphic to
`Multiplicative ℤ` and contains a non-identity element. -/
theorem exists_lineShift_quotientGraphOfGroups_nontrivial :
    ∃ (T : (line.quotientGraph (Multiplicative ℤ)).SpanningTree)
      (L : QuotientLift line (Multiplicative ℤ) T)
      (φ : GraphOfGroups.π₁Tree L.quotientGraphOfGroups T.darts ≃* Multiplicative ℤ)
      (z : GraphOfGroups.π₁Tree L.quotientGraphOfGroups T.darts),
      z ≠ 1 ∧ φ z = Multiplicative.ofAdd (1 : ℤ) := by
  obtain ⟨T, L, ⟨φ⟩⟩ := exists_quotientGraphOfGroups_equiv line (Multiplicative ℤ) line_isTree
  refine ⟨T, L, φ, φ.symm (Multiplicative.ofAdd (1 : ℤ)), ?_, φ.apply_symm_apply _⟩
  intro hz
  have h1 : φ (φ.symm (Multiplicative.ofAdd (1 : ℤ))) = 1 := by rw [hz, map_one]
  rw [φ.apply_symm_apply] at h1
  exact one_ne_zero (Multiplicative.toAdd.congr_arg h1 : (1 : ℤ) = 0)

end StructureTheoremWitness
end TauCeti.SerreGraph
