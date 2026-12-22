/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.CycleSpace
public import PaperLib.Combinatorics.SurfaceEmbedding.Basic
public import PaperLib.Combinatorics.SurfaceEmbedding.CutComponents
public import PaperLib.Combinatorics.SurfaceEmbedding.LinkSplitting
public import PaperLib.Combinatorics.SurfaceEmbedding.PlanarFacialDistance
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import Mathlib.Combinatorics.SimpleGraph.Girth
import TauCeti.GroupTheory.Perm.OrbitCount.Basic
import TauCeti.GroupTheory.Perm.SwapFactors

/-!
# Combinatorial Plane Graphs and Oriented Cycle Boundary Theory

This module develops the reusable theory of combinatorial **plane graphs**
(`SimpleGraph.PlaneGraph`) on top of closed genus-0 `SimpleGraph.SurfaceEmbedding` models:

1. **Plane graphs (`SimpleGraph.PlaneGraph`)**:
   a closed 2-cell surface embedding of genus `0` equipped with a distinguished outer face
   `outerFace` and a consistent plane orientation in which `toSurfaceModel.outgoing` is bijective
   (`cornerOfDart`, `faceOfDart`).
2. **2-Connectedness implies strongness (`isStrong_of_isVertexConnected_two`)**:
   via the combinatorial Euler orbit-count bound
   (`Equiv.Perm.orbitCount_add_orbitCount_add_orbitCount_mul_le`), every plane graph of a
   2-vertex-connected simple graph is strong (every face walk is a simple cycle) and opposite
   darts of every edge lie on distinct faces (`faceOfDart_symm_ne`).
3. **Inner faces, edge/dart partitions, and cyclomatic number**:
   `InnerFace`, `natCard_innerFace_eq_cyclomaticNumber` (`|InnerFace| = ν(G)`), and the shared
   inner-face edge and dart sets `sharedInnerEdges` and `sharedInnerDarts` partitioning both
   `G.edgeSet` (over unordered pairs `s(p, q)`) and `(P.innerFaceWalk p).darts`.
4. **Inner-face cycle decomposition and oriented boundary theorem**:
   `existsUnique_innerFaceSet_of_isCycle` (every simple cycle uniquely bounds a subset of inner
   faces mod 2) and `regionBoundaryDarts_eq_darts_or_reverse` (the oriented dart boundary of that
   face region equals either `Q.darts` or `Q.reverse.darts`).
5. **Concrete witness**: `SimpleGraph.completeGraphFin4PlaneGraph` on `K₄` with `3` inner faces.

## Main declarations

* `SimpleGraph.PlaneGraph`, `SimpleGraph.PlaneGraph.isOrientable`,
  `SimpleGraph.PlaneGraph.eulerChar_eq_two`.
* `SimpleGraph.PlaneGraph.cornerOfDart`, `SimpleGraph.PlaneGraph.outgoing_cornerOfDart`,
  `SimpleGraph.PlaneGraph.cornerOfDart_mk`, `SimpleGraph.PlaneGraph.faceOfDart`,
  `SimpleGraph.PlaneGraph.faceOfDart_def`, `SimpleGraph.PlaneGraph.faceOfDart_side`,
  `SimpleGraph.PlaneGraph.mem_darts_faceWalk_iff`,
  `SimpleGraph.PlaneGraph.mem_faceEdges_iff_faceOfDart`.
* `SimpleGraph.PlaneGraph.isStrong_of_isVertexConnected_two`,
  `SimpleGraph.PlaneGraph.isCycle_faceWalk`, `SimpleGraph.PlaneGraph.nodup_darts_faceWalk`,
  `SimpleGraph.PlaneGraph.faceOfDart_symm_ne`.
* `SimpleGraph.PlaneGraph.InnerFace`, `SimpleGraph.PlaneGraph.innerFaceWalk`,
  `SimpleGraph.PlaneGraph.isCycle_innerFaceWalk`,
  `SimpleGraph.PlaneGraph.nonempty_innerFace_of_isVertexConnected_two`,
  `SimpleGraph.PlaneGraph.natCard_innerFace_eq_cyclomaticNumber`.
* `SimpleGraph.PlaneGraph.sharedInnerEdges`, `SimpleGraph.PlaneGraph.sharedInnerDarts`,
  `SimpleGraph.PlaneGraph.mem_sharedInnerDarts_iff_faceOfDart`,
  `SimpleGraph.PlaneGraph.symm_mem_sharedInnerDarts_iff`,
  `SimpleGraph.PlaneGraph.sharedInnerEdges_comm`,
  `SimpleGraph.PlaneGraph.image_edge_sharedInnerDarts`,
  `SimpleGraph.PlaneGraph.injOn_edge_sharedInnerDarts`,
  `SimpleGraph.PlaneGraph.iUnion_sharedInnerDarts_eq_darts`,
  `SimpleGraph.PlaneGraph.pairwise_disjoint_sharedInnerDarts_right`,
  `SimpleGraph.PlaneGraph.exists_sharedInnerEdges_of_mem_edgeSet`,
  `SimpleGraph.PlaneGraph.sym2_eq_of_mem_sharedInnerEdges`.
* `SimpleGraph.PlaneGraph.existsUnique_innerFaceSet_of_isCycle`,
  `SimpleGraph.PlaneGraph.regionBoundaryDarts`,
  `SimpleGraph.PlaneGraph.regionBoundaryDarts_def`,
  `SimpleGraph.PlaneGraph.mem_regionBoundaryDarts_iff`,
  `SimpleGraph.PlaneGraph.regionBoundaryDarts_eq_darts_or_reverse`.
* `SimpleGraph.completeGraphFin4PlaneGraph`,
  `SimpleGraph.natCard_innerFace_completeGraphFin4PlaneGraph`,
  `SimpleGraph.isStrong_completeGraphFin4PlaneGraph`.

## References

* Monu Kadyan, Bikash Bhattacharjya, *Switching equivalence of Hermitian adjacency matrices of
  mixed graphs*, arXiv:2103.13632 (2021) (source licensed under CC0 1.0).
-/

public section

universe u w

namespace SimpleGraph

open TauCeti TauCeti.PolygonalComplex TauCeti.SurfaceModel Equiv Equiv.Perm

/-! ### Plane Graphs and Dart-to-Corner Correspondence -/

/-- A combinatorial plane graph: a closed 2-cell surface embedding of genus `0` with a
distinguished outer face and a consistent plane orientation in which `toSurfaceModel.outgoing` is
bijective. -/
structure PlaneGraph {V : Type u} (G : SimpleGraph V) extends G.SurfaceEmbedding.{u, w} where
  /-- The surface embedding has combinatorial genus `0` (planar / spherical). -/
  genus_eq_zero : toSurfaceEmbedding.genus = 0
  /-- Distinguished unbounded (outer) face of the plane embedding. -/
  outerFace : Face
  /-- Consistent plane orientation: every dart of `G` is the outgoing dart of a unique corner
  (clockwise around inner faces, counterclockwise around the outer face). -/
  outgoing_bijective : Function.Bijective toSurfaceEmbedding.toSurfaceModel.outgoing

namespace PlaneGraph

section BasicAPI

variable {V : Type u} {G : SimpleGraph V} (P : G.PlaneGraph.{u, w})

/-- Every plane graph embedding is orientable. -/
theorem isOrientable : P.IsOrientable :=
  P.toSurfaceEmbedding.isOrientable_of_genus_eq_zero P.genus_eq_zero

/-- Every plane graph embedding satisfies Euler's formula `χ = 2`. -/
theorem eulerChar_eq_two : P.eulerChar = 2 := by
  have h := P.eulerChar_eq_two_sub_two_mul_genus P.isOrientable
  rw [P.genus_eq_zero] at h
  simpa using h

/-- The canonical equivalence sending each dart of `G` to the unique corner of `P.toSurfaceModel`
having that dart as its outgoing dart. -/
noncomputable def cornerOfDart : G.Dart ≃ P.toSurfaceModel.Corner :=
  (Equiv.ofBijective _ P.outgoing_bijective).symm

@[simp, grind =]
theorem outgoing_cornerOfDart (d : G.Dart) :
    P.toSurfaceModel.outgoing (P.cornerOfDart d) = d :=
  (Equiv.ofBijective _ P.outgoing_bijective).apply_symm_apply d

@[simp, grind =]
theorem cornerOfDart_mk (f : P.Face) (i : Fin (P.sides f)) :
    P.cornerOfDart (P.side f i) = ⟨f, i⟩ := by
  apply P.cornerOfDart.symm.injective
  rw [Equiv.symm_apply_apply]
  exact ((Equiv.ofBijective_apply _ P.outgoing_bijective _).trans
    (P.toSurfaceModel.outgoing_def ⟨f, i⟩)).symm

/-- The unique face of `P` lying to the oriented side of a dart `d`. -/
noncomputable def faceOfDart (d : G.Dart) : P.Face :=
  (P.cornerOfDart d).1

theorem faceOfDart_def (d : G.Dart) : P.faceOfDart d = (P.cornerOfDart d).1 := (rfl)

@[simp, grind =]
theorem faceOfDart_side (f : P.Face) (i : Fin (P.sides f)) :
    P.faceOfDart (P.side f i) = f := by
  rw [faceOfDart_def, P.cornerOfDart_mk]

/-- A dart lies on the facial boundary walk of `f` if and only if `P.faceOfDart d = f`. -/
theorem mem_darts_faceWalk_iff (f : P.Face) (d : G.Dart) :
    d ∈ (P.faceWalk f).darts ↔ P.faceOfDart d = f := by
  rw [P.darts_faceWalk f, List.mem_ofFn]
  constructor
  · rintro ⟨i, rfl⟩
    exact P.faceOfDart_side f i
  · intro hf
    let c := P.cornerOfDart d
    have hcf : c.1 = f := hf
    have hce : P.side c.1 c.2 = d :=
      (P.toSurfaceModel.outgoing_def c).symm.trans (P.outgoing_cornerOfDart d)
    rcases c with ⟨f', i⟩
    dsimp only at hcf hce
    subst hcf
    exact ⟨i, hce⟩

/-- An undirected edge `d.edge` belongs to `P.faceEdges f` if and only if `f` is the face of
`d` or the face of `d.symm`. -/
theorem mem_faceEdges_iff_faceOfDart (f : P.Face) (d : G.Dart) :
    d.edge ∈ P.faceEdges f ↔ P.faceOfDart d = f ∨ P.faceOfDart d.symm = f := by
  rw [← P.mem_edges_faceWalk_iff, Walk.edges_eq_map_darts, List.mem_map]
  constructor
  · rintro ⟨d', hd', hed⟩
    have hface : P.faceOfDart d' = f := (P.mem_darts_faceWalk_iff f d').mp hd'
    rcases (dart_edge_eq_iff d' d).mp hed with rfl | rfl
    · exact .inl hface
    · exact .inr hface
  · rintro (h | h)
    · exact ⟨d, (P.mem_darts_faceWalk_iff f d).mpr h, rfl⟩
    · exact ⟨d.symm, (P.mem_darts_faceWalk_iff f d.symm).mpr h, Dart.edge_symm d⟩

end BasicAPI

/-! ### 2-Connectedness Implies Strong Embedding -/

section TwoConnectedStrong

variable {V : Type u} {G : SimpleGraph V}

private lemma connected_induce_compl_singleton_of_twoConnected [Finite V]
    (h2 : G.IsVertexConnected 2) (v : V) :
    (G.induce ({v}ᶜ : Set V)).Connected := by
  have hiff := (isVertexConnected_iff (G := G) (k := 2)).mp h2
  have hlt : ({v} : Set V).encard < (2 : ℕ∞) := by
    rw [Set.encard_singleton]; decide
  have hpre := hiff.2 hlt
  have h3 : 3 ≤ Nat.card V := h2.add_one_le_natCard (n := 2)
  have hne : Nonempty ({v}ᶜ : Set V) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have hsub : Subsingleton V := ⟨fun a b ↦ by
      have ha : a = v := by by_contra hne'; exact h.false ⟨a, hne'⟩
      have hb : b = v := by by_contra hne'; exact h.false ⟨b, hne'⟩
      exact ha.trans hb.symm⟩
    have : Nat.card V ≤ 1 := Finite.card_le_one_iff_subsingleton.mpr hsub
    omega
  exact (connected_iff _).mpr ⟨hpre, hne⟩

private lemma exists_two_neighbors_of_twoConnected [Finite V]
    (h2 : G.IsVertexConnected 2) (v : V) :
    ∃ w₁ w₂ : V, w₁ ≠ w₂ ∧ G.Adj v w₁ ∧ G.Adj v w₂ := by
  have hcard : 3 ≤ Nat.card V := h2.add_one_le_natCard (n := 2)
  have hconn : G.Connected := h2.connected (by decide)
  have hne_v : ∃ u, u ≠ v := by
    by_contra h
    push Not at h
    let _ : Subsingleton V := ⟨fun a b ↦ (h a).trans (h b).symm⟩
    have : Nat.card V ≤ 1 := Finite.card_le_one_iff_subsingleton.mpr inferInstance
    omega
  obtain ⟨u, huv⟩ := hne_v
  obtain ⟨p⟩ := hconn v u
  have hne1 : ∃ w₁, G.Adj v w₁ := by
    cases p with
    | nil => exact (huv rfl).elim
    | cons hadj _ => exact ⟨_, hadj⟩
  obtain ⟨w₁, hw₁⟩ := hne1
  have hSconn : (G.induce ({w₁}ᶜ : Set V)).Connected :=
    connected_induce_compl_singleton_of_twoConnected h2 w₁
  have hne_vw : ∃ x, x ≠ v ∧ x ≠ w₁ := by
    by_contra h
    push Not at h
    have hle : Nat.card V ≤ 2 := by
      let f : Bool → V := fun b ↦ if b then v else w₁
      have hsurj : Function.Surjective f := fun x ↦ by
        by_cases hx : x = v
        · exact ⟨true, by simp [f, hx]⟩
        · exact ⟨false, by simp [f, h x hx]⟩
      simpa using Nat.card_le_card_of_surjective f hsurj
    omega
  obtain ⟨x, hxv, hxw₁⟩ := hne_vw
  obtain ⟨q⟩ := hSconn ⟨v, hw₁.ne⟩ ⟨x, hxw₁⟩
  cases q with
  | nil => exact (hxv rfl).elim
  | @cons _ y _ hadj _ =>
    exact ⟨w₁, y.val, Ne.symm y.property, hw₁, hadj⟩

private lemma exists_nat_pow_lt_minimalPeriod_of_sameCycle {α : Type*} [Finite α]
    {σ : Equiv.Perm α} {a b : α} (h : σ.SameCycle a b) :
    ∃ r < Function.minimalPeriod (σ : α → α) a, (σ ^ r) a = b := by
  obtain ⟨z, rfl⟩ := h
  have hper : a ∈ Function.periodicPts (σ : α → α) := σ.injective.mem_periodicPts a
  let m := Function.minimalPeriod (σ : α → α) a
  have hmpos : 0 < m := Function.minimalPeriod_pos_of_mem_periodicPts hper
  have hm : (σ ^ m) a = a := by
    have hp : (σ^[m]) a = a := Function.isPeriodicPt_minimalPeriod (σ : α → α) a
    simpa [Equiv.Perm.coe_pow] using hp
  have hzm : ∀ q : ℤ, (σ ^ (q * (m : ℤ))) a = a := by
    intro q
    induction q using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [add_mul, one_mul, zpow_add, Equiv.Perm.mul_apply, zpow_natCast, hm, ih]
    | pred n ih =>
      rw [sub_mul, one_mul, sub_eq_add_neg, zpow_add, zpow_neg, zpow_natCast,
        Equiv.Perm.mul_apply]
      have hinv : (σ ^ m)⁻¹ a = a := by
        have := congrArg (fun x ↦ (σ ^ m)⁻¹ x) hm
        simpa using this.symm
      rw [hinv, ih]
  let r : ℕ := (z % (m : ℤ)).toNat
  have hrm : (r : ℤ) = z % (m : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg z (Int.natCast_ne_zero.mpr hmpos.ne'))
  have hrlt : r < m := by
    have := Int.emod_lt_of_pos z (Int.natCast_pos.mpr hmpos)
    omega
  refine ⟨r, hrlt, ?_⟩
  have hdiv : z = (z % (m : ℤ)) + (z / (m : ℤ)) * (m : ℤ) := by
    have h1 := Int.emod_add_mul_ediv z (m : ℤ)
    rw [mul_comm] at h1
    omega
  rw [← zpow_natCast, hrm]
  calc (σ ^ (z % (m : ℤ))) a
      = (σ ^ (z % (m : ℤ))) ((σ ^ ((z / (m : ℤ)) * (m : ℤ))) a) := by rw [hzm]
    _ = (σ ^ ((z % (m : ℤ)) + (z / (m : ℤ)) * (m : ℤ))) a := by
        rw [zpow_add, Equiv.Perm.mul_apply]
    _ = (σ ^ z) a := by rw [← hdiv]

private lemma orbitCount_dartSymm_eq_ncard_edgeSet {V : Type u} (G : SimpleGraph V) :
    orbitCount (Function.Involutive.toPerm Dart.symm Dart.symm_involutive : Equiv.Perm G.Dart) =
      G.edgeSet.ncard := by
  let α : Equiv.Perm G.Dart := Function.Involutive.toPerm Dart.symm Dart.symm_involutive
  have hsq : α * α = 1 := by ext d : 1; exact Dart.symm_symm d
  have hsame : ∀ {d₁ d₂ : G.Dart}, α.SameCycle d₁ d₂ ↔ d₁.edge = d₂.edge := fun {d₁ d₂} ↦ by
    rw [dart_edge_eq_iff]
    constructor
    · rintro ⟨n, rfl⟩
      rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · left; rw [← two_mul, zpow_mul]
        have h2 : α ^ (2 : ℤ) = 1 := by
          rw [show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast, sq, hsq]
        rw [h2, one_zpow]; rfl
      · right; rw [zpow_add, zpow_one, zpow_mul]
        have h2 : α ^ (2 : ℤ) = 1 := by
          rw [show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast, sq, hsq]
        rw [h2, one_zpow, one_mul]; exact (Dart.symm_symm d₁).symm
    · rintro (rfl | rfl)
      · exact Equiv.Perm.SameCycle.refl _ _
      · exact ⟨1, by simp [α]⟩
  rw [orbitCount_def, ← Nat.card_coe_set_eq G.edgeSet]
  let f : Quotient (Equiv.Perm.SameCycle.setoid α) → G.edgeSet :=
    Quotient.lift (fun d : G.Dart ↦ ⟨d.edge, d.edge_mem⟩)
      (fun _ _ h ↦ Subtype.ext (hsame.mp h))
  have hbij : Function.Bijective f := by
    constructor
    · intro q₁ q₂
      induction q₁ using Quotient.inductionOn with | _ d₁ =>
      induction q₂ using Quotient.inductionOn with | _ d₂ =>
      intro h
      exact Quotient.sound (hsame.mpr (congrArg Subtype.val h))
    · rintro ⟨e, he⟩
      induction e using Sym2.ind with | _ u v =>
      exact ⟨Quotient.mk _ ⟨(u, v), he⟩, rfl⟩
  exact Nat.card_congr (Equiv.ofBijective f hbij)

private lemma two_mul_ncard_edgeSet_eq_natCard_dart {V : Type u} (G : SimpleGraph V) :
    2 * G.edgeSet.ncard = Nat.card G.Dart := by
  classical
  have hex : ∀ e : G.edgeSet, ∃ d : G.Dart, d.edge = e.val := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with | _ u v =>
    exact ⟨⟨(u, v), he⟩, rfl⟩
  let pick : G.edgeSet → G.Dart := fun e ↦ (hex e).choose
  have hpick : ∀ e : G.edgeSet, (pick e).edge = e.val := fun e ↦ (hex e).choose_spec
  let φ : Bool × G.edgeSet → G.Dart := fun p ↦ if p.1 then pick p.2 else (pick p.2).symm
  have hbij : Function.Bijective φ := by
    constructor
    · rintro ⟨b₁, e₁⟩ ⟨b₂, e₂⟩ h
      have he : e₁ = e₂ := Subtype.ext <| by
        have h1 : (φ (b₁, e₁)).edge = e₁.val := by cases b₁ <;> simp [φ, hpick]
        have h2 : (φ (b₂, e₂)).edge = e₂.val := by cases b₂ <;> simp [φ, hpick]
        rw [← h1, h, h2]
      subst he
      cases b₁ <;> cases b₂
      · rfl
      · exfalso; exact Dart.symm_ne (pick e₁) h
      · exfalso; exact Dart.symm_ne (pick e₁) h.symm
      · rfl
    · intro d
      let e : G.edgeSet := ⟨d.edge, d.edge_mem⟩
      have hde : d.edge = (pick e).edge := (hpick e).symm
      rcases (dart_edge_eq_iff d (pick e)).mp hde with h1 | h1
      · exact ⟨(true, e), by simp [φ, h1]⟩
      · exact ⟨(false, e), by simp [φ, h1]⟩
  rw [← Nat.card_coe_set_eq G.edgeSet, ← Nat.card_congr (Equiv.ofBijective φ hbij),
    Nat.card_prod, show Nat.card Bool = 2 by rw [Nat.card_eq_fintype_card, Fintype.card_bool]]

/-- Every plane embedding of a 2-vertex-connected graph is strong (every face has length at
least `3` and pairwise distinct boundary vertices). -/
theorem isStrong_of_isVertexConnected_two {V : Type u} {G : SimpleGraph V} (P : G.PlaneGraph.{u, w})
    (h2 : G.IsVertexConnected 2) : P.IsStrong := by
  classical
  let _ : Finite V := P.finite_vertex
  let _ : Finite G.Dart := P.finite_dart
  let _ : Fintype V := Fintype.ofFinite V
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  let S := P.toSurfaceModel
  have hdeg : ∀ v : V, 2 ≤ G.degree v := fun v ↦ by
    obtain ⟨w₁, w₂, hne, hw₁, hw₂⟩ := exists_two_neighbors_of_twoConnected h2 v
    have hsub : ({w₁, w₂} : Finset V) ⊆ G.neighborFinset v := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact (G.mem_neighborFinset _ _).mpr ‹_›
    calc 2 = ({w₁, w₂} : Finset V).card := (Finset.card_pair hne).symm
      _ ≤ (G.neighborFinset v).card := Finset.card_le_card hsub
      _ = G.degree v := G.card_neighborFinset_eq_degree v
  have hsides3 : ∀ f : P.Face, 3 ≤ P.sides f := fun f ↦ by
    have h1 : (3 : ℕ∞) ≤ G.egirth := SimpleGraph.three_le_egirth
    have h2' : G.egirth ≤ (P.sides f : ℕ∞) := P.egirth_le_sides_of_two_le_degree hdeg f
    exact_mod_cast h1.trans h2'
  let eCD : S.Corner ≃ G.Dart := P.cornerOfDart.symm
  have heCD : ∀ c : S.Corner, eCD c = S.outgoing c := fun c ↦
    Equiv.ofBijective_apply _ P.outgoing_bijective c
  have hsrc_c : ∀ c : S.Corner, (S.outgoing c).fst = S.cornerVertex c := S.src_outgoing
  have htgt_c : ∀ c : S.Corner, (S.outgoing c).snd = S.cornerVertex (S.nextCorner c) :=
    S.tgt_outgoing
  let nextPerm : Equiv.Perm S.Corner :=
    { toFun := S.nextCorner
      invFun := S.prevCorner
      left_inv := S.prevCorner_nextCorner
      right_inv := S.nextCorner_prevCorner }
  let facePerm : Equiv.Perm G.Dart := eCD.permCongr nextPerm
  let α : Equiv.Perm G.Dart := Function.Involutive.toPerm Dart.symm Dart.symm_involutive
  let ρ : Equiv.Perm G.Dart := facePerm * α
  have hα_sq : α * α = 1 := by ext d : 1; exact Dart.symm_symm d
  have hρ_apply : ∀ d : G.Dart, ρ d = eCD (S.nextCorner (eCD.symm d.symm)) := fun _ ↦ rfl
  have hρ_fst : ∀ d : G.Dart, (ρ d).fst = d.fst := fun d ↦ by
    rw [hρ_apply, heCD, hsrc_c, ← htgt_c, ← heCD, eCD.apply_symm_apply]
    rfl
  have hρ_inv_fst : ∀ d : G.Dart, (ρ⁻¹ d).fst = d.fst := fun d ↦ by
    have h := hρ_fst (ρ⁻¹ d)
    simpa using h.symm
  have hρ_zpow_fst : ∀ (n : ℤ) (d : G.Dart), ((ρ ^ n) d).fst = d.fst := fun n d ↦ by
    induction n using Int.induction_on generalizing d with
    | zero => simp
    | succ k ih => rw [zpow_add_one, Equiv.Perm.mul_apply, ih, hρ_fst]
    | pred k ih =>
      rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, ih, hρ_inv_fst]
  have hρ_sameCycle : ∀ {d₁ d₂ : G.Dart}, ρ.SameCycle d₁ d₂ ↔ d₁.fst = d₂.fst := by
    intro d₁ d₂
    constructor
    · rintro ⟨n, rfl⟩; exact (hρ_zpow_fst n d₁).symm
    · intro hsrc
      have hsame_corner : ∀ (k : S.Corner) (x y : G.Dart),
          x = S.outgoing k → y = (S.incoming k : G.Dart).symm → ρ.SameCycle x y := by
        intro k x y hx hy
        have hyx : ρ y = x := by
          change eCD (S.nextCorner (eCD.symm y.symm)) = x
          have hy' : eCD.symm y.symm = S.prevCorner k := by
            apply eCD.injective
            rw [eCD.apply_symm_apply, heCD, ← S.incoming_eq_outgoing_prevCorner, hy]
            exact Dart.symm_symm _
          rw [hy', S.nextCorner_prevCorner, heCD]
          exact hx.symm
        exact Equiv.Perm.SameCycle.symm ⟨1, by simpa using hyx⟩
      set v := d₁.fst
      obtain ⟨-, hconn_v, -⟩ := (S.hasSurfaceLink_iff v).mp (P.hasSurfaceLink v)
      obtain ⟨p⟩ := (S.vertexLink v).preconnected_iff.mp
        ((S.vertexLink v).connected_iff.mp hconn_v).2 ⟨d₁, rfl⟩ ⟨d₂, hsrc.symm⟩
      have hpath : ∀ {a b : (S.vertexLink v).V}, (S.vertexLink v).Path a b →
          ρ.SameCycle a.val b.val := by
        intro a b q
        induction q with
        | nil => exact Equiv.Perm.SameCycle.refl _ _
        | @cons x y _ e ih =>
          obtain ⟨⟨⟨k, hk⟩, b0⟩, hsrc', htgt'⟩ := e
          have hs := congrArg Subtype.val hsrc'; have ht := congrArg Subtype.val htgt'
          cases b0
          · exact ih.trans (hsame_corner k y.val x.val
              ((S.vertexLink_src_true ⟨k, hk⟩).symm.trans ht).symm
              ((S.vertexLink_src_false ⟨k, hk⟩).symm.trans hs).symm).symm
          · exact ih.trans (hsame_corner k x.val y.val
              ((S.vertexLink_src_true ⟨k, hk⟩).symm.trans hs).symm
              ((S.vertexLink_src_false ⟨k, hk⟩).symm.trans ht).symm)
      exact hpath p
  have hnextCorner_sc : ∀ c₁ c₂ : S.Corner, nextPerm.SameCycle c₁ c₂ ↔ c₁.1 = c₂.1 := by
    rintro ⟨(f₁ : P.Face), (i₁ : Fin (P.sides f₁))⟩ ⟨(f₂ : P.Face), (i₂ : Fin (P.sides f₂))⟩
    have hpow : ∀ (k : ℕ) (f : P.Face) (i : Fin (P.sides f)),
        (nextPerm ^ k) ⟨f, i⟩ = ⟨f, (finRotate (P.sides f) ^ k) i⟩ := by
      intro k f; induction k with
      | zero => intro i; simp
      | succ k ih =>
        intro i; rw [pow_succ', Equiv.Perm.mul_apply, ih]
        change S.nextCorner ⟨f, (finRotate (P.sides f) ^ k) i⟩ = _
        rw [S.nextCorner_def]; dsimp only
        change (⟨f, finRotate (P.sides f) ((finRotate (P.sides f) ^ k) i)⟩ : S.Corner) = _
        rw [← Equiv.Perm.mul_apply, ← pow_succ']
    have hrot_ne : ∀ {n : ℕ} (_ : 2 ≤ n) (i : Fin n), finRotate n i ≠ i := by
      intro n hn i heq
      have _ : NeZero n := ⟨by omega⟩
      have h1lt : 1 < n := by omega
      have hv := congrArg Fin.val heq
      rw [finRotate_apply, Fin.val_add] at hv
      have h1val : ((1 : Fin n) : ℕ) = 1 := Nat.mod_eq_of_lt h1lt
      rw [h1val] at hv
      by_cases hlast : i.val + 1 = n
      · rw [hlast, Nat.mod_self] at hv; omega
      · have hlt1 : i.val + 1 < n := lt_of_le_of_ne i.isLt hlast
        rw [Nat.mod_eq_of_lt hlt1] at hv; omega
    constructor
    · rintro ⟨z, hz⟩
      obtain ⟨k, _, hk⟩ := exists_nat_pow_lt_minimalPeriod_of_sameCycle ⟨z, hz⟩
      have hk' : (⟨f₁, (finRotate (P.sides f₁) ^ k) i₁⟩ : S.Corner) = ⟨f₂, i₂⟩ := by
        rw [← hpow k f₁ i₁]; exact hk
      exact (congrArg Sigma.fst hk' : f₁ = f₂)
    · intro hf; dsimp only at hf; subst hf
      have h2s : 2 ≤ P.sides f₁ := by have := hsides3 f₁; omega
      have hsc_rot : (finRotate (P.sides f₁)).SameCycle i₁ i₂ :=
        (isCycle_finRotate_of_le h2s).sameCycle (hrot_ne h2s i₁) (hrot_ne h2s i₂)
      obtain ⟨r, _, hr⟩ := exists_nat_pow_lt_minimalPeriod_of_sameCycle hsc_rot
      exact ⟨(r : ℤ), by rw [zpow_natCast, hpow r f₁ i₁, hr]⟩
  have hfacePerm_sc : ∀ {d₁ d₂ : G.Dart}, facePerm.SameCycle d₁ d₂ ↔
      P.faceOfDart d₁ = P.faceOfDart d₂ := by
    intro d₁ d₂
    change (eCD.permCongr nextPerm).SameCycle d₁ d₂ ↔ _
    rw [Equiv.Perm.sameCycle_permCongr_iff]
    exact hnextCorner_sc (P.cornerOfDart d₁) (P.cornerOfDart d₂)
  have horb_ρ : orbitCount ρ = Nat.card V := by
    rw [orbitCount_def]
    let f : Quotient (Equiv.Perm.SameCycle.setoid ρ) → V :=
      Quotient.lift (fun d : G.Dart ↦ d.fst) (fun _ _ h ↦ hρ_sameCycle.mp h)
    have hbij : Function.Bijective f := by
      constructor
      · intro q₁ q₂
        induction q₁ using Quotient.inductionOn with | _ d₁ =>
        induction q₂ using Quotient.inductionOn with | _ d₂ =>
        intro h; exact Quotient.sound (hρ_sameCycle.mpr h)
      · intro v
        obtain ⟨w, _, _, hw, _⟩ := exists_two_neighbors_of_twoConnected h2 v
        exact ⟨Quotient.mk _ ⟨(v, w), hw⟩, rfl⟩
    exact Nat.card_congr (Equiv.ofBijective f hbij)
  have horb_α : orbitCount α = G.edgeSet.ncard := orbitCount_dartSymm_eq_ncard_edgeSet G
  have horb_face : orbitCount facePerm = Nat.card P.Face := by
    rw [orbitCount_def]
    let f : Quotient (Equiv.Perm.SameCycle.setoid facePerm) → P.Face :=
      Quotient.lift (fun d : G.Dart ↦ P.faceOfDart d) (fun _ _ h ↦ hfacePerm_sc.mp h)
    have hbij : Function.Bijective f := by
      constructor
      · intro q₁ q₂
        induction q₁ using Quotient.inductionOn with | _ d₁ =>
        induction q₂ using Quotient.inductionOn with | _ d₂ =>
        intro h; exact Quotient.sound (hfacePerm_sc.mpr h)
      · intro fa
        exact ⟨Quotient.mk _ (P.side fa ⟨0, P.sides_pos fa⟩), P.faceOfDart_side fa _⟩
    exact Nat.card_congr (Equiv.ofBijective f hbij)
  have heuler_orbs : orbitCount ρ + orbitCount α + orbitCount facePerm = Nat.card G.Dart + 2 := by
    have hχ := P.eulerChar_eq_two
    rw [SurfaceEmbedding.eulerChar_def, PolygonalComplex.eulerChar_def] at hχ
    have hG_edge : Nat.card P.toSurfaceModel.graph.GeomEdge = G.edgeSet.ncard :=
      SurfaceEmbedding.natCard_geomEdge_eq_ncard_edgeSet G
    have h2E : 2 * G.edgeSet.ncard = Nat.card G.Dart := two_mul_ncard_edgeSet_eq_natCard_dart G
    change (Nat.card V : ℤ) - (Nat.card P.toSurfaceModel.graph.GeomEdge : ℤ) +
      (Nat.card P.Face : ℤ) = 2 at hχ
    rw [hG_edge] at hχ
    rw [horb_ρ, horb_α, horb_face]
    omega
  rw [P.isStrong_iff]
  intro f
  refine ⟨hsides3 f, fun i j hij ↦ ?_⟩
  by_contra hij_ne
  let d₁ : G.Dart := P.side f i
  let d₂ : G.Dart := P.side f j
  have hd_ne : d₁ ≠ d₂ := fun heq ↦ by
    have hc : P.cornerOfDart d₁ = P.cornerOfDart d₂ := congrArg P.cornerOfDart heq
    rw [P.cornerOfDart_mk, P.cornerOfDart_mk] at hc
    exact hij_ne (eq_of_heq (Sigma.mk.inj_iff.mp hc).2)
  have hfst : d₁.fst = d₂.fst := hij
  have hface : facePerm.SameCycle d₁ d₂ := by
    rw [hfacePerm_sc, P.faceOfDart_side, P.faceOfDart_side]
  let ρ' : Equiv.Perm G.Dart := Equiv.swap d₁ d₂ * ρ
  have hρ' : orbitCount ρ' = orbitCount ρ + 1 :=
    orbitCount_swap_mul_of_sameCycle hd_ne (hρ_sameCycle.mpr hfst)
  have hface' : orbitCount (α * ρ') = orbitCount facePerm + 1 := by
    rw [orbitCount_mul_comm]
    have hmul : ρ' * α = Equiv.swap d₁ d₂ * facePerm := by
      simp [ρ', ρ, mul_assoc, hα_sq]
    rw [hmul]
    exact orbitCount_swap_mul_of_sameCycle hd_ne hface
  have hbound := ρ'.orbitCount_add_orbitCount_add_orbitCount_mul_le α
  rw [hρ', hface'] at hbound
  let v := d₁.fst
  let Sv : Set V := ({v} : Set V)ᶜ
  have hSvConn : (G.induce Sv).Connected :=
    connected_induce_compl_singleton_of_twoConnected h2 v
  let K' := Subgroup.closure ({ρ', α} : Set (Equiv.Perm G.Dart))
  have hagree : ∀ d : G.Dart, d.fst ∈ Sv → ρ' d = ρ d := by
    intro d hd
    have hne1 : ρ d ≠ d₁ := fun h ↦ hd (by simp [v, ← hρ_fst d, h])
    have hne2 : ρ d ≠ d₂ := fun h ↦ hd (by simp [v, ← hρ_fst d, h, ← hfst])
    exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
  have hpow_agree : ∀ (k : ℕ) (a : G.Dart), a.fst ∈ Sv → (ρ' ^ k) a = (ρ ^ k) a := by
    intro k
    induction k with
    | zero => intro a _; rfl
    | succ k ih =>
      intro a ha
      rw [pow_succ', Equiv.Perm.mul_apply, ih a ha, pow_succ', Equiv.Perm.mul_apply]
      have hfst_k : ((ρ ^ k) a).fst = a.fst := by
        simpa using hρ_zpow_fst (k : ℤ) a
      exact hagree _ (hfst_k.symm ▸ ha)
  have hsame_fst : ∀ {a b : G.Dart}, a.fst ∈ Sv → a.fst = b.fst → b ∈ MulAction.orbit K' a := by
    intro a b ha hab
    obtain ⟨k, _, hk⟩ := exists_nat_pow_lt_minimalPeriod_of_sameCycle (hρ_sameCycle.mpr hab)
    refine ⟨⟨ρ' ^ k, pow_mem (Subgroup.subset_closure (by simp)) k⟩, ?_⟩
    change (ρ' ^ k) a = b
    rw [hpow_agree k a ha, hk]
  have hwalk_orbit : ∀ {a b : G.Dart}, a.fst ∈ Sv → b.fst ∈ Sv → b ∈ MulAction.orbit K' a := by
    intro a b ha hb
    obtain ⟨p⟩ := hSvConn ⟨a.fst, ha⟩ ⟨b.fst, hb⟩
    suffices ∀ {x y : Sv} (q : (G.induce Sv).Walk x y) (da db : G.Dart),
        da.fst = x.val → db.fst = y.val → db ∈ MulAction.orbit K' da from this p a b rfl rfl
    intro x y q
    induction q with
    | @nil x => exact fun da db hda hdb ↦ hsame_fst (hda.symm ▸ x.property) (hda.trans hdb.symm)
    | @cons x y z hadj q ih =>
      intro da db hda hdb
      let dxy : G.Dart := ⟨(x.val, y.val), hadj⟩
      have h1 : dxy ∈ MulAction.orbit K' da := hsame_fst (hda.symm ▸ x.property) hda
      have h2 : dxy.symm ∈ MulAction.orbit K' dxy :=
        ⟨⟨α, Subgroup.subset_closure (by simp)⟩, rfl⟩
      have h3 : db ∈ MulAction.orbit K' dxy.symm := ih dxy.symm db rfl hdb
      exact MulAction.mem_orbit_trans h3 (MulAction.mem_orbit_trans h2 h1)
  have hall_orbit : ∀ a b : G.Dart, b ∈ MulAction.orbit K' a := by
    have htoSv : ∀ a : G.Dart, ∃ a' : G.Dart, a'.fst ∈ Sv ∧ a' ∈ MulAction.orbit K' a := by
      intro a
      by_cases ha : a.fst ∈ Sv
      · exact ⟨a, ha, MulAction.mem_orbit_self a⟩
      · have hveq : a.fst = v := by simpa [Sv] using ha
        refine ⟨a.symm, ?_, ⟨⟨α, Subgroup.subset_closure (by simp)⟩, rfl⟩⟩
        change a.snd ≠ v
        rw [← hveq]; exact a.snd_ne_fst
    intro a b
    obtain ⟨a', ha'S, ha'⟩ := htoSv a
    obtain ⟨b', hb'S, hb'⟩ := htoSv b
    exact MulAction.mem_orbit_trans (MulAction.mem_orbit_symm.mp hb')
      (MulAction.mem_orbit_trans (hwalk_orbit ha'S hb'S) ha')
  let _ : Subsingleton (MulAction.orbitRel.Quotient K' G.Dart) := ⟨fun q₁ q₂ ↦
    Quotient.inductionOn₂ q₁ q₂ fun a b ↦ Quotient.sound (hall_orbit b a)⟩
  let _ : Nonempty (MulAction.orbitRel.Quotient K' G.Dart) := ⟨Quotient.mk _ d₁⟩
  have hcard1 : Nat.card (MulAction.orbitRel.Quotient K' G.Dart) = 1 := Nat.card_unique
  dsimp only [K', ρ'] at hbound hcard1
  rw [hcard1] at hbound
  omega

/-- In a 2-connected plane graph, every face boundary walk is a simple cycle. -/
theorem isCycle_faceWalk {V : Type u} {G : SimpleGraph V} (P : G.PlaneGraph.{u, w})
    (h2 : G.IsVertexConnected 2) (f : P.Face) : (P.faceWalk f).IsCycle :=
  P.isStrong_iff_forall_isCycle.mp (P.isStrong_of_isVertexConnected_two h2) f

/-- In a 2-connected plane graph, the dart list of every face boundary walk is duplicate-free. -/
theorem nodup_darts_faceWalk {V : Type u} {G : SimpleGraph V} (P : G.PlaneGraph.{u, w})
    (h2 : G.IsVertexConnected 2) (f : P.Face) : (P.faceWalk f).darts.Nodup :=
  List.Nodup.of_map Dart.edge
    ((P.faceWalk f).edges_eq_map_darts ▸ (P.isCycle_faceWalk h2 f).edges_nodup)

private lemma not_mem_darts_and_symm_of_isCycle {V : Type u} {G : SimpleGraph V} {w : V}
    {C : G.Walk w w} (hC : C.IsCycle) {d : G.Dart} (hd : d ∈ C.darts) (hds : d.symm ∈ C.darts) :
    False := by
  obtain ⟨k₁, hk₁, hget₁⟩ := List.getElem_of_mem hd
  obtain ⟨k₂, hk₂, hget₂⟩ := List.getElem_of_mem hds
  have hne : k₁ ≠ k₂ := fun hk ↦ by
    subst hk
    exact d.adj.ne (congrArg (fun x : G.Dart ↦ x.fst) (hget₁.symm.trans hget₂))
  have hlen : C.edges.length = C.darts.length := by rw [Walk.length_edges, Walk.length_darts]
  have he1 : C.edges[k₁]'(by omega) = d.edge := by
    rw [Walk.getElem_edges_eq_edge_getElem_darts, hget₁]
  have he2 : C.edges[k₂]'(by omega) = d.edge := by
    rw [Walk.getElem_edges_eq_edge_getElem_darts, hget₂]; exact d.edge_symm
  have hfin := (List.nodup_iff_injective_getElem.mp hC.edges_nodup)
    (a₁ := ⟨k₁, by omega⟩) (a₂ := ⟨k₂, by omega⟩) (he1.trans he2.symm)
  exact hne (congrArg Fin.val hfin)

/-- In a 2-connected plane graph, the two opposite darts of any edge lie on distinct faces. -/
theorem faceOfDart_symm_ne {V : Type u} {G : SimpleGraph V} (P : G.PlaneGraph.{u, w})
    (h2 : G.IsVertexConnected 2) (d : G.Dart) :
    P.faceOfDart d.symm ≠ P.faceOfDart d := fun heq ↦
  not_mem_darts_and_symm_of_isCycle (P.isCycle_faceWalk h2 (P.faceOfDart d))
    ((P.mem_darts_faceWalk_iff _ d).mpr rfl) ((P.mem_darts_faceWalk_iff _ d.symm).mpr heq)

end TwoConnectedStrong

/-! ### Inner Faces, Cyclomatic Number, and Shared-Edge / Shared-Dart Partitions -/

section InnerFaces

variable {V : Type u} {G : SimpleGraph V} (P : G.PlaneGraph.{u, w})

/-- An inner (bounded) face of the plane graph `P`: any face other than `P.outerFace`. -/
abbrev InnerFace : Type w := {f : P.Face // f ≠ P.outerFace}

/-- The facial boundary walk of an inner face. -/
def innerFaceWalk (p : P.InnerFace) :
    G.Walk (P.faceVertex p.val ⟨0, P.sides_pos p.val⟩)
        (P.faceVertex p.val ⟨0, P.sides_pos p.val⟩) :=
  P.faceWalk p.val

/-- In a 2-connected plane graph, every inner face boundary walk is a simple cycle. -/
theorem isCycle_innerFaceWalk (h2 : G.IsVertexConnected 2) (p : P.InnerFace) :
    (P.innerFaceWalk p).IsCycle :=
  P.isCycle_faceWalk h2 p.val

/-- Every plane graph of a 2-connected simple graph has at least one inner face. -/
theorem nonempty_innerFace_of_isVertexConnected_two (h2 : G.IsVertexConnected 2) :
    Nonempty P.InnerFace := by
  let d : G.Dart := P.side P.outerFace ⟨0, P.sides_pos P.outerFace⟩
  have hne : P.faceOfDart d.symm ≠ P.outerFace := by
    have h := P.faceOfDart_symm_ne h2 d
    rwa [P.faceOfDart_side] at h
  exact ⟨⟨P.faceOfDart d.symm, hne⟩⟩

/-- Euler's formula in cyclomatic form: the number of inner faces of a plane graph equals the
cyclomatic number `G.cyclomaticNumber = |E(G)| + 1 - |V|`. -/
theorem natCard_innerFace_eq_cyclomaticNumber [Fintype V] [Fintype G.edgeSet] :
    Nat.card P.InnerFace = G.cyclomaticNumber := by
  classical
  have hconn : G.Connected := by
    obtain ⟨⟨v₀⟩, hpre⟩ := G.toSerreGraph.connected_iff.mp P.connected
    refine (connected_iff G).mpr ⟨fun u v ↦ ?_, ⟨v₀⟩⟩
    obtain ⟨p⟩ := G.toSerreGraph.preconnected_iff.mp hpre u v
    induction p with
    | nil => exact Reachable.refl u
    | @cons x y _ d ih =>
      obtain ⟨d₀, hsrc, htgt⟩ := d
      have h1 : (d₀ : G.Dart).fst = x := hsrc
      have h2 : (d₀ : G.Dart).snd = y := htgt
      exact ih.trans (Adj.reachable (by rw [← h1, ← h2]; exact (d₀ : G.Dart).adj))
  have hcyc := hconn.cyclomaticNumber_add_card_verts
  have hχ := P.eulerChar_eq_two
  rw [SurfaceEmbedding.eulerChar_def, PolygonalComplex.eulerChar_def] at hχ
  have hG_edge : Nat.card P.toSurfaceModel.graph.GeomEdge = G.edgeSet.ncard :=
    SurfaceEmbedding.natCard_geomEdge_eq_ncard_edgeSet G
  have hV : Nat.card V = Fintype.card V := Nat.card_eq_fintype_card
  have hE : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
  let _ : Fintype P.Face := Fintype.ofFinite P.Face
  let _ : Fintype P.InnerFace := Fintype.ofFinite P.InnerFace
  have hF : Nat.card P.Face = Nat.card P.InnerFace + 1 := by
    let eqv : P.Face ≃ P.InnerFace ⊕ Unit :=
      { toFun := fun f ↦ if hf : f = P.outerFace then .inr () else .inl ⟨f, hf⟩
        invFun := Sum.elim Subtype.val fun _ ↦ P.outerFace
        left_inv := fun f ↦ by by_cases hf : f = P.outerFace <;> simp [hf]
        right_inv := fun s ↦ by
          rcases s with ⟨f, hf⟩ | ⟨⟩
          · simp [hf]
          · simp }
    have hunit : Nat.card Unit = 1 := by rw [Nat.card_eq_fintype_card, Fintype.card_unit]
    rw [Nat.card_congr eqv, Nat.card_sum, hunit]
  change (Nat.card V : ℤ) - (Nat.card P.toSurfaceModel.graph.GeomEdge : ℤ) +
    (Nat.card P.Face : ℤ) = 2 at hχ
  rw [hG_edge, hV, hE, hF] at hχ
  omega

/-- The set of edges shared between two inner faces `p` and `q` (for `p = q`, the edges of `p`
not shared with any other inner face, i.e., shared with `P.outerFace`). -/
noncomputable def sharedInnerEdges (p q : P.InnerFace) : Set (Sym2 V) := by
  classical
  exact if p = q then
    {e ∈ P.faceEdges p.val | ∀ r : P.InnerFace, r ≠ p → e ∉ P.faceEdges r.val}
  else
    P.faceEdges p.val ∩ P.faceEdges q.val

/-- The set of darts of the inner face `p` whose underlying edges belong to
`P.sharedInnerEdges p q`. -/
noncomputable def sharedInnerDarts (p q : P.InnerFace) : Set G.Dart :=
  {d : G.Dart | P.faceOfDart d = p.val ∧ d.edge ∈ P.sharedInnerEdges p q}

/-- For a 2-connected plane graph, `d ∈ P.sharedInnerDarts p q` holds iff `d` lies on `p` and its
reversal `d.symm` lies on `P.outerFace` (if `p = q`) or on `q` (if `p ≠ q`). -/
theorem mem_sharedInnerDarts_iff_faceOfDart (h2 : G.IsVertexConnected 2)
    {p q : P.InnerFace} {d : G.Dart} :
    d ∈ P.sharedInnerDarts p q ↔
      P.faceOfDart d = p.val ∧
        P.faceOfDart d.symm = @ite _ (p = q) (Classical.propDecidable _) P.outerFace q.val := by
  classical
  have hne : P.faceOfDart d.symm ≠ P.faceOfDart d := P.faceOfDart_symm_ne h2 d
  have hmem_e : ∀ (f : P.Face), d.edge ∈ P.faceEdges f ↔
      P.faceOfDart d = f ∨ P.faceOfDart d.symm = f := fun f ↦ P.mem_faceEdges_iff_faceOfDart f d
  change (P.faceOfDart d = p.val ∧ d.edge ∈ P.sharedInnerEdges p q) ↔ _
  by_cases hpq : p = q
  · subst hpq
    simp only [sharedInnerEdges, ↓reduceIte, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hd_p, -, hnot⟩
      refine ⟨hd_p, ?_⟩
      by_contra hnout
      let r : P.InnerFace := ⟨P.faceOfDart d.symm, hnout⟩
      have hrp : r ≠ p := fun hr ↦ hne (hd_p ▸ congrArg Subtype.val hr)
      exact hnot r hrp ((hmem_e r.val).mpr (.inr rfl))
    · rintro ⟨hd_p, hds_out⟩
      refine ⟨hd_p, (hmem_e p.val).mpr (.inl hd_p), fun r hrp hr_mem ↦ ?_⟩
      rcases (hmem_e r.val).mp hr_mem with hp_r | hds_r
      · exact hrp (Subtype.ext (hd_p.symm.trans hp_r).symm)
      · exact r.property (hds_r.symm.trans hds_out)
  · simp only [sharedInnerEdges, hpq, ↓reduceIte, Set.mem_inter_iff]
    constructor
    · rintro ⟨hd_p, -, hd_q⟩
      rcases (hmem_e q.val).mp hd_q with hp_q | hds_q
      · exact (hpq (Subtype.ext (hd_p.symm.trans hp_q))).elim
      · exact ⟨hd_p, hds_q⟩
    · rintro ⟨hd_p, hds_q⟩
      exact ⟨hd_p, (hmem_e p.val).mpr (.inl hd_p), (hmem_e q.val).mpr (.inr hds_q)⟩

/-- For distinct inner faces `p ≠ q`, reversing darts swaps `P.sharedInnerDarts p q` and
`P.sharedInnerDarts q p`. -/
theorem symm_mem_sharedInnerDarts_iff (h2 : G.IsVertexConnected 2)
    {p q : P.InnerFace} (hpq : p ≠ q) {d : G.Dart} :
    d.symm ∈ P.sharedInnerDarts q p ↔ d ∈ P.sharedInnerDarts p q := by
  classical
  rw [P.mem_sharedInnerDarts_iff_faceOfDart h2, P.mem_sharedInnerDarts_iff_faceOfDart h2,
    Dart.symm_symm]
  simp only [hpq, hpq.symm, ↓reduceIte]
  exact and_comm

/-- Shared inner-face edge sets are symmetric in `p` and `q`. -/
theorem sharedInnerEdges_comm (p q : P.InnerFace) :
    P.sharedInnerEdges p q = P.sharedInnerEdges q p := by
  classical
  by_cases hpq : p = q
  · subst hpq; rfl
  · have hqp : q ≠ p := Ne.symm hpq
    simp only [sharedInnerEdges, hpq, hqp, ↓reduceIte, Set.inter_comm]

/-- `Dart.edge` maps `P.sharedInnerDarts p q` surjectively onto `P.sharedInnerEdges p q`. -/
theorem image_edge_sharedInnerDarts (p q : P.InnerFace) :
    Dart.edge '' P.sharedInnerDarts p q = P.sharedInnerEdges p q := by
  ext e
  constructor
  · rintro ⟨d, ⟨_, hd⟩, rfl⟩; exact hd
  · intro he
    have hp : e ∈ P.faceEdges p.val := by
      classical
      by_cases hpq : p = q
      · subst hpq; simp only [sharedInnerEdges, ↓reduceIte, Set.mem_ofPred_eq] at he; exact he.1
      · simp only [sharedInnerEdges, hpq, ↓reduceIte, Set.mem_inter_iff] at he; exact he.1
    obtain ⟨i, hi⟩ := P.mem_faceEdges_iff.mp hp
    refine ⟨P.side p.val i, ⟨P.faceOfDart_side p.val i, hi ▸ he⟩, hi⟩

/-- In a 2-connected plane graph, `Dart.edge` is injective on `P.sharedInnerDarts p q`. -/
theorem injOn_edge_sharedInnerDarts (h2 : G.IsVertexConnected 2) (p q : P.InnerFace) :
    Set.InjOn Dart.edge (P.sharedInnerDarts p q) := by
  intro d₁ hd₁ d₂ hd₂ hedge
  rcases (dart_edge_eq_iff d₁ d₂).mp hedge with rfl | hrev
  · rfl
  · exfalso
    exact not_mem_darts_and_symm_of_isCycle (P.isCycle_faceWalk h2 p.val)
      ((P.mem_darts_faceWalk_iff p.val d₂).mpr hd₂.1)
      (hrev.symm ▸ (P.mem_darts_faceWalk_iff p.val d₁).mpr hd₁.1)

/-- The sets `P.sharedInnerDarts p q` (`q : P.InnerFace`) cover the dart set of
`P.innerFaceWalk p`. -/
theorem iUnion_sharedInnerDarts_eq_darts (h2 : G.IsVertexConnected 2) (p : P.InnerFace) :
    (⋃ q : P.InnerFace, P.sharedInnerDarts p q) =
      {d : G.Dart | d ∈ (P.innerFaceWalk p).darts} := by
  ext d
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
  change (∃ q : P.InnerFace, d ∈ P.sharedInnerDarts p q) ↔ d ∈ (P.faceWalk p.val).darts
  rw [P.mem_darts_faceWalk_iff p.val d]
  constructor
  · rintro ⟨q, hq⟩
    exact ((P.mem_sharedInnerDarts_iff_faceOfDart h2).mp hq).1
  · intro hp
    by_cases hout : P.faceOfDart d.symm = P.outerFace
    · refine ⟨p, (P.mem_sharedInnerDarts_iff_faceOfDart h2).mpr ⟨hp, ?_⟩⟩
      simp only [↓reduceIte, hout]
    · let q : P.InnerFace := ⟨P.faceOfDart d.symm, hout⟩
      have hpq : p ≠ q := fun h ↦ by
        have hne := P.faceOfDart_symm_ne h2 d
        have hval : q.val = p.val := congrArg Subtype.val h.symm
        exact hne (hval.trans hp.symm)
      refine ⟨q, (P.mem_sharedInnerDarts_iff_faceOfDart h2).mpr ⟨hp, ?_⟩⟩
      simp only [hpq, ↓reduceIte]; rfl

/-- For each inner face `p`, the sets `P.sharedInnerDarts p q` (`q : P.InnerFace`) are pairwise
disjoint. -/
theorem pairwise_disjoint_sharedInnerDarts_right (h2 : G.IsVertexConnected 2) (p : P.InnerFace) :
    Pairwise fun q₁ q₂ ↦ Disjoint (P.sharedInnerDarts p q₁) (P.sharedInnerDarts p q₂) := by
  classical
  intro q₁ q₂ hne
  refine Set.disjoint_left.mpr fun d h1 h2' ↦ hne ?_
  have h1' := ((P.mem_sharedInnerDarts_iff_faceOfDart h2).mp h1).2
  have h2'' := ((P.mem_sharedInnerDarts_iff_faceOfDart h2).mp h2').2
  by_cases hp1 : p = q₁ <;> by_cases hp2 : p = q₂
  · exact hp1.symm.trans hp2
  · simp only [hp1, ↓reduceIte] at h1'
    simp only [hp2, ↓reduceIte] at h2''
    exact (q₂.property (h2''.symm.trans h1')).elim
  · simp only [hp1, ↓reduceIte] at h1'
    simp only [hp2, ↓reduceIte] at h2''
    exact (q₁.property (h1'.symm.trans h2'')).elim
  · simp only [hp1, ↓reduceIte] at h1'
    simp only [hp2, ↓reduceIte] at h2''
    exact Subtype.ext (h1'.symm.trans h2'')

/-- Every edge of a 2-connected plane graph belongs to `P.sharedInnerEdges p q` for some pair of
inner faces `p, q`. -/
theorem exists_sharedInnerEdges_of_mem_edgeSet (h2 : G.IsVertexConnected 2)
    {e : Sym2 V} (he : e ∈ G.edgeSet) :
    ∃ p q : P.InnerFace, e ∈ P.sharedInnerEdges p q := by
  induction e using Sym2.ind with | _ u v =>
  have huv : G.Adj u v := G.mem_edgeSet.mp he
  let d : G.Dart := ⟨(u, v), huv⟩
  have hne : P.faceOfDart d.symm ≠ P.faceOfDart d := P.faceOfDart_symm_ne h2 d
  by_cases h1 : P.faceOfDart d = P.outerFace
  · have h2' : P.faceOfDart d.symm ≠ P.outerFace := h1 ▸ hne
    let p : P.InnerFace := ⟨P.faceOfDart d.symm, h2'⟩
    have hd : d.symm ∈ P.sharedInnerDarts p p := by
      refine (P.mem_sharedInnerDarts_iff_faceOfDart h2).mpr ⟨rfl, ?_⟩
      simp only [↓reduceIte, Dart.symm_symm, h1]
    have hde : d.symm.edge ∈ P.sharedInnerEdges p p := hd.2
    rw [d.edge_symm] at hde
    exact ⟨p, p, hde⟩
  · let p : P.InnerFace := ⟨P.faceOfDart d, h1⟩
    by_cases h2' : P.faceOfDart d.symm = P.outerFace
    · have hd : d ∈ P.sharedInnerDarts p p := by
        refine (P.mem_sharedInnerDarts_iff_faceOfDart h2).mpr ⟨rfl, ?_⟩
        simp only [↓reduceIte, h2']
      exact ⟨p, p, hd.2⟩
    · let q : P.InnerFace := ⟨P.faceOfDart d.symm, h2'⟩
      have hpq : p ≠ q := fun h ↦ hne (congrArg Subtype.val h).symm
      have hd : d ∈ P.sharedInnerDarts p q := by
        refine (P.mem_sharedInnerDarts_iff_faceOfDart h2).mpr ⟨rfl, ?_⟩
        simp only [hpq, ↓reduceIte]; rfl
      exact ⟨p, q, hd.2⟩

/-- In a 2-connected plane graph, an edge determines the unordered pair `s(p, q)` of inner faces
sharing it uniquely. -/
theorem sym2_eq_of_mem_sharedInnerEdges (h2 : G.IsVertexConnected 2)
    {p₁ q₁ p₂ q₂ : P.InnerFace} {e : Sym2 V}
    (h1 : e ∈ P.sharedInnerEdges p₁ q₁) (h2e : e ∈ P.sharedInnerEdges p₂ q₂) :
    s(p₁, q₁) = s(p₂, q₂) := by
  classical
  have hpick : ∀ p q : P.InnerFace, e ∈ P.sharedInnerEdges p q →
      ∃ d : G.Dart, d.edge = e ∧ P.faceOfDart d = p.val ∧
        P.faceOfDart d.symm = @ite _ (p = q) (Classical.propDecidable _) P.outerFace q.val := by
    intro p q he
    have himg := P.image_edge_sharedInnerDarts p q
    rw [← himg] at he
    obtain ⟨d, hd, hde⟩ := he
    exact ⟨d, hde, (P.mem_sharedInnerDarts_iff_faceOfDart h2).mp hd⟩
  obtain ⟨d₁, hde1, hf1, hfs1⟩ := hpick p₁ q₁ h1
  obtain ⟨d₂, hde2, hf2, hfs2⟩ := hpick p₂ q₂ h2e
  rcases (dart_edge_eq_iff d₁ d₂).mp (hde1.trans hde2.symm) with rfl | rfl
  · have hp : p₁ = p₂ := Subtype.ext (hf1.symm.trans hf2)
    subst hp
    by_cases h11 : p₁ = q₁ <;> by_cases h12 : p₁ = q₂
    · rw [← h11, ← h12]
    · simp only [h11, ↓reduceIte] at hfs1
      simp only [h12, ↓reduceIte] at hfs2
      exact (q₂.property (hfs2.symm.trans hfs1)).elim
    · simp only [h11, ↓reduceIte] at hfs1
      simp only [h12, ↓reduceIte] at hfs2
      exact (q₁.property (hfs1.symm.trans hfs2)).elim
    · simp only [h11, ↓reduceIte] at hfs1
      simp only [h12, ↓reduceIte] at hfs2
      rw [Subtype.ext (hfs1.symm.trans hfs2)]
  · have hqp₁ : p₁ ≠ q₁ := by
      intro hpq; subst hpq; simp only [↓reduceIte] at hfs1
      exact p₂.property (hf2.symm.trans hfs1)
    have hqp₂ : p₂ ≠ q₂ := by
      intro hpq; subst hpq; simp only [↓reduceIte] at hfs2
      exact p₁.property (hf1.symm.trans hfs2)
    simp only [hqp₁, ↓reduceIte, Dart.symm_symm] at hfs1
    simp only [hqp₂, ↓reduceIte] at hfs2
    have hp1q2 : p₁ = q₂ := Subtype.ext (hf1.symm.trans hfs2)
    have hp2q1 : q₁ = p₂ := Subtype.ext (hfs1.symm.trans hf2)
    rw [hp1q2, hp2q1, Sym2.eq_swap]

end InnerFaces

/-! ### Inner-Face Cycle Decomposition and Oriented Boundary Theorem -/

section CycleBoundary

variable {V : Type u} {G : SimpleGraph V} (P : G.PlaneGraph.{u, w})

/-- Every simple cycle `Q` in a plane graph is uniquely the $\mathbb{F}_2$ boundary of a set of
inner faces `S : Set P.InnerFace`. -/
theorem existsUnique_innerFaceSet_of_isCycle {u : V} {Q : G.Walk u u} (hQ : Q.IsCycle) :
    ∃! S : Set P.InnerFace, P.faceSumEdges (Subtype.val '' S) = {e | e ∈ Q.edges} := by
  obtain ⟨Ψ₀, hΨ₀⟩ :=
    P.exists_faceSumEdges_eq_of_isCycle_of_genus_zero P.genus_eq_zero hQ
  classical
  let Ψ : Set P.Face := if P.outerFace ∈ Ψ₀ then Ψ₀ᶜ else Ψ₀
  have hout : P.outerFace ∉ Ψ := by
    dsimp only [Ψ]
    split_ifs with h
    · exact fun hc ↦ hc h
    · exact h
  have hΨ : P.faceSumEdges Ψ = {e | e ∈ Q.edges} := by
    dsimp only [Ψ]
    split_ifs
    · rw [P.faceSumEdges_compl, hΨ₀]
    · exact hΨ₀
  let S : Set P.InnerFace := Subtype.val ⁻¹' Ψ
  have hS_img : Subtype.val '' S = Ψ := by
    ext f
    constructor
    · rintro ⟨p, hp, rfl⟩; exact hp
    · intro hf; exact ⟨⟨f, fun h ↦ hout (h ▸ hf)⟩, hf, rfl⟩
  refine ⟨S, ?_, fun S' hS' ↦ ?_⟩
  · change P.faceSumEdges (Subtype.val '' S) = {e | e ∈ Q.edges}
    rw [hS_img]; exact hΨ
  have hout' : P.outerFace ∉ Subtype.val '' S' := by
    rintro ⟨p, _, hp⟩; exact p.property hp
  have himg_eq : Subtype.val '' S' = Ψ :=
    P.eq_of_faceSumEdges_eq_of_notMem hout' hout (hS'.trans hΨ.symm)
  ext p
  constructor
  · intro hp
    have hmem : p.val ∈ Subtype.val '' S' := ⟨p, hp, rfl⟩
    rw [himg_eq] at hmem
    exact hmem
  · intro hp
    have hmem : p.val ∈ Subtype.val '' S' := himg_eq ▸ hp
    obtain ⟨q, hq, hqp⟩ := hmem
    rwa [← Subtype.ext hqp]

/-- The set of oriented boundary darts leaving a face region `Ψ : Set P.Face` on one side and
lying outside `Ψ` on the opposite dart. -/
def regionBoundaryDarts (Ψ : Set P.Face) : Set G.Dart :=
  {d : G.Dart | P.faceOfDart d ∈ Ψ ∧ P.faceOfDart d.symm ∉ Ψ}

theorem regionBoundaryDarts_def (Ψ : Set P.Face) :
    P.regionBoundaryDarts Ψ = {d : G.Dart | P.faceOfDart d ∈ Ψ ∧ P.faceOfDart d.symm ∉ Ψ} := (rfl)

@[simp, grind =]
theorem mem_regionBoundaryDarts_iff {Ψ : Set P.Face} {d : G.Dart} :
    d ∈ P.regionBoundaryDarts Ψ ↔ P.faceOfDart d ∈ Ψ ∧ P.faceOfDart d.symm ∉ Ψ := Iff.rfl

private lemma mem_faceSumEdges_iff_mem_regionBoundaryDarts (Ψ : Set P.Face) (d : G.Dart) :
    d.edge ∈ P.faceSumEdges Ψ ↔
      d ∈ P.regionBoundaryDarts Ψ ∨ d.symm ∈ P.regionBoundaryDarts Ψ := by
  have heCD : ∀ c : P.toSurfaceModel.Corner,
      P.cornerOfDart.symm c = P.toSurfaceModel.outgoing c :=
    fun c ↦ Equiv.ofBijective_apply _ P.outgoing_bijective c
  have hc_eq : ∀ c : P.toSurfaceModel.Corner,
      (P.toSurfaceModel.outgoing c : G.Dart).edge = d.edge ↔
        c = P.cornerOfDart d ∨ c = P.cornerOfDart d.symm := fun c ↦ by
    constructor
    · intro h
      rcases (dart_edge_eq_iff (P.toSurfaceModel.outgoing c) d).mp h with h1 | h1
      · left; apply P.cornerOfDart.symm.injective
        rw [heCD, P.cornerOfDart.symm_apply_apply]
        exact h1
      · right; apply P.cornerOfDart.symm.injective
        rw [heCD, P.cornerOfDart.symm_apply_apply]
        exact h1
    · rintro (rfl | rfl)
      · rw [P.outgoing_cornerOfDart]
      · rw [P.outgoing_cornerOfDart, Dart.edge_symm]
  rw [P.mem_faceSumEdges_iff_exists_corners]
  simp only [d.edge_mem, true_and, mem_regionBoundaryDarts_iff, Dart.symm_symm, faceOfDart_def]
  constructor
  · rintro ⟨c₁, c₂, h1, h2, hc₁, hc₂⟩
    rcases (hc_eq c₁).mp h1 with rfl | rfl <;> rcases (hc_eq c₂).mp h2 with rfl | rfl
    · exact (hc₂ hc₁).elim
    · exact .inl ⟨hc₁, hc₂⟩
    · exact .inr ⟨hc₁, hc₂⟩
    · exact (hc₂ hc₁).elim
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨P.cornerOfDart d, P.cornerOfDart d.symm,
        by rw [P.outgoing_cornerOfDart], by rw [P.outgoing_cornerOfDart, Dart.edge_symm], h1, h2⟩
    · exact ⟨P.cornerOfDart d.symm, P.cornerOfDart d,
        by rw [P.outgoing_cornerOfDart, Dart.edge_symm], by rw [P.outgoing_cornerOfDart], h1, h2⟩

private lemma natCard_regionBoundaryDarts_fst_eq_snd (Ψ : Set P.Face) (v : V) :
    Nat.card {d : G.Dart // d ∈ P.regionBoundaryDarts Ψ ∧ d.fst = v} =
      Nat.card {d : G.Dart // d ∈ P.regionBoundaryDarts Ψ ∧ d.snd = v} := by
  classical
  let _ : Finite G.Dart := P.finite_dart
  let _ : Fintype G.Dart := Fintype.ofFinite G.Dart
  have hface_eq : ∀ f : P.Face,
      Nat.card {d : G.Dart // P.faceOfDart d = f ∧ d.fst = v} =
        Nat.card {d : G.Dart // P.faceOfDart d = f ∧ d.snd = v} := by
    intro f
    let rot := (finRotate (P.sides f)).symm
    have hside_bij : ∀ d : G.Dart, P.faceOfDart d = f →
        ∃! i : Fin (P.sides f), P.side f i = d := by
      intro d hd
      let c := P.cornerOfDart d
      have hcf : c.1 = f := hd
      have hce : P.side c.1 c.2 = d :=
        (P.toSurfaceModel.outgoing_def c).symm.trans (P.outgoing_cornerOfDart d)
      rcases c with ⟨(f' : P.Face), i⟩; dsimp only at hcf hce; subst hcf
      refine ⟨i, hce, fun j hj ↦ ?_⟩
      have hcj : P.cornerOfDart (P.side f' j) = P.cornerOfDart d := congrArg P.cornerOfDart hj
      rw [P.cornerOfDart_mk f' j, ← hce, P.cornerOfDart_mk f' i] at hcj
      exact (eq_of_heq (Sigma.mk.inj_iff.mp hcj).2)
    let φ : {d : G.Dart // P.faceOfDart d = f ∧ d.fst = v} →
        {d : G.Dart // P.faceOfDart d = f ∧ d.snd = v} := fun ⟨d, hdf, hdv⟩ ↦
      let i := (hside_bij d hdf).choose
      let j := rot i
      ⟨P.side f j, P.faceOfDart_side f j, by
        have htgt := P.tgt_side f j
        have hrot : finRotate (P.sides f) j = i := (finRotate (P.sides f)).apply_symm_apply i
        rw [hrot, (hside_bij d hdf).choose_spec.1] at htgt
        exact htgt.trans hdv⟩
    let ψ : {d : G.Dart // P.faceOfDart d = f ∧ d.snd = v} →
        {d : G.Dart // P.faceOfDart d = f ∧ d.fst = v} := fun ⟨d, hdf, hdv⟩ ↦
      let j := (hside_bij d hdf).choose
      let i := finRotate (P.sides f) j
      ⟨P.side f i, P.faceOfDart_side f i, by
        have htgt := P.tgt_side f j
        rw [(hside_bij d hdf).choose_spec.1] at htgt
        exact htgt.symm.trans hdv⟩
    refine Nat.card_congr ⟨φ, ψ, fun ⟨d, hdf, hdv⟩ ↦ Subtype.ext ?_,
        fun ⟨d, hdf, hdv⟩ ↦ Subtype.ext ?_⟩
    · dsimp only [φ, ψ]
      set i := (hside_bij d hdf).choose
      have hj : (hside_bij (P.side f (rot i)) (P.faceOfDart_side f (rot i))).choose = rot i := by
        have hspec := hside_bij (P.side f (rot i)) (P.faceOfDart_side f (rot i))
        exact (hspec.choose_spec.2 (rot i) rfl).symm
      rw [hj, (finRotate (P.sides f)).apply_symm_apply i]
      exact (hside_bij d hdf).choose_spec.1
    · dsimp only [φ, ψ]
      set j := (hside_bij d hdf).choose
      have hi : (hside_bij (P.side f (finRotate (P.sides f) j))
          (P.faceOfDart_side f (finRotate (P.sides f) j))).choose = finRotate (P.sides f) j := by
        have hspec := hside_bij (P.side f (finRotate (P.sides f) j))
          (P.faceOfDart_side f (finRotate (P.sides f) j))
        exact (hspec.choose_spec.2 (finRotate (P.sides f) j) rfl).symm
      rw [hi, (finRotate (P.sides f)).symm_apply_apply j]
      exact (hside_bij d hdf).choose_spec.1
  let _ : Fintype P.Face := Fintype.ofFinite P.Face
  have hΨ_eq : (Finset.univ.filter fun d : G.Dart ↦ P.faceOfDart d ∈ Ψ ∧ d.fst = v).card =
      (Finset.univ.filter fun d : G.Dart ↦ P.faceOfDart d ∈ Ψ ∧ d.snd = v).card := by
    let S₁ := Finset.univ.filter fun d : G.Dart ↦ P.faceOfDart d ∈ Ψ ∧ d.fst = v
    let S₂ := Finset.univ.filter fun d : G.Dart ↦ P.faceOfDart d ∈ Ψ ∧ d.snd = v
    have hs1 : S₁.card = ∑ f ∈ Finset.univ.filter (· ∈ Ψ),
        (Finset.univ.filter fun d : G.Dart ↦ P.faceOfDart d = f ∧ d.fst = v).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := P.faceOfDart) (s := S₁)
        (t := Finset.univ.filter (· ∈ Ψ))
        (fun d hd ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hd).2.1⟩)]
      refine Finset.sum_congr rfl fun f hf ↦ congrArg Finset.card ?_
      have hfΨ : f ∈ Ψ := (Finset.mem_filter.mp hf).2
      ext d
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨⟨_, hv⟩, hdf⟩ ↦ ⟨hdf, hv⟩, fun ⟨hdf, hv⟩ ↦ ⟨⟨hdf ▸ hfΨ, hv⟩, hdf⟩⟩
    have hs2 : S₂.card = ∑ f ∈ Finset.univ.filter (· ∈ Ψ),
        (Finset.univ.filter fun d : G.Dart ↦ P.faceOfDart d = f ∧ d.snd = v).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := P.faceOfDart) (s := S₂)
        (t := Finset.univ.filter (· ∈ Ψ))
        (fun d hd ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hd).2.1⟩)]
      refine Finset.sum_congr rfl fun f hf ↦ congrArg Finset.card ?_
      have hfΨ : f ∈ Ψ := (Finset.mem_filter.mp hf).2
      ext d
      simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨⟨_, hv⟩, hdf⟩ ↦ ⟨hdf, hv⟩, fun ⟨hdf, hv⟩ ↦ ⟨⟨hdf ▸ hfΨ, hv⟩, hdf⟩⟩
    rw [hs1, hs2]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    have hcard := hface_eq f
    rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
      Fintype.card_subtype] at hcard
  have hint_eq :
      (Finset.univ.filter fun d : G.Dart ↦
        (P.faceOfDart d ∈ Ψ ∧ P.faceOfDart d.symm ∈ Ψ) ∧ d.fst = v).card =
      (Finset.univ.filter fun d : G.Dart ↦
        (P.faceOfDart d ∈ Ψ ∧ P.faceOfDart d.symm ∈ Ψ) ∧ d.snd = v).card :=
    Finset.card_bij (fun d _ ↦ d.symm)
      (fun d hd ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, Dart.symm_symm, true_and] at hd ⊢
        exact ⟨⟨hd.1.2, hd.1.1⟩, hd.2⟩)
      (fun _ _ _ _ h ↦ Dart.symm_involutive.injective h)
      (fun d hd ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
        exact ⟨d.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hd.1.2, hd.1.1⟩, hd.2⟩,
          Dart.symm_symm d⟩)
  have hsplit1 : (Finset.univ.filter fun d : G.Dart ↦ P.faceOfDart d ∈ Ψ ∧ d.fst = v).card =
      (Finset.univ.filter fun d : G.Dart ↦
        (P.faceOfDart d ∈ Ψ ∧ P.faceOfDart d.symm ∈ Ψ) ∧ d.fst = v).card +
      (Finset.univ.filter fun d : G.Dart ↦ d ∈ P.regionBoundaryDarts Ψ ∧ d.fst = v).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext d; simp [mem_regionBoundaryDarts_iff]; tauto
    · rw [Finset.disjoint_filter]; intro d _ h1 h2; exact h2.1.2 h1.1.2
  have hsplit2 : (Finset.univ.filter fun d : G.Dart ↦ P.faceOfDart d ∈ Ψ ∧ d.snd = v).card =
      (Finset.univ.filter fun d : G.Dart ↦
        (P.faceOfDart d ∈ Ψ ∧ P.faceOfDart d.symm ∈ Ψ) ∧ d.snd = v).card +
      (Finset.univ.filter fun d : G.Dart ↦ d ∈ P.regionBoundaryDarts Ψ ∧ d.snd = v).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext d; simp [mem_regionBoundaryDarts_iff]; tauto
    · rw [Finset.disjoint_filter]; intro d _ h1 h2; exact h2.1.2 h1.1.2
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Fintype.card_subtype]
  omega

/-- **Oriented cycle boundary theorem**: in any plane graph `P`, if a simple cycle `Q` is the
$\mathbb{F}_2$ boundary `P.faceSumEdges Ψ` of a face set `Ψ`, then the oriented boundary dart set
`P.regionBoundaryDarts Ψ` equals either `Q.darts` or `Q.reverse.darts`. -/
theorem regionBoundaryDarts_eq_darts_or_reverse {Ψ : Set P.Face} {u : V} {Q : G.Walk u u}
    (hQ : Q.IsCycle) (hΨ : P.faceSumEdges Ψ = {e | e ∈ Q.edges}) :
    P.regionBoundaryDarts Ψ = {d | d ∈ Q.darts} ∨
      P.regionBoundaryDarts Ψ = {d | d ∈ Q.reverse.darts} := by
  classical
  let _ : Finite G.Dart := P.finite_dart
  let _ : Fintype G.Dart := Fintype.ofFinite G.Dart
  have hmem_edge : ∀ {w : V} (C : G.Walk w w) (d : G.Dart),
      d.edge ∈ C.edges ↔ d ∈ C.darts ∨ d.symm ∈ C.darts := by
    intro w C d
    rw [Walk.edges_eq_map_darts, List.mem_map]
    constructor
    · rintro ⟨d', hd', hed⟩
      rcases (dart_edge_eq_iff d' d).mp hed with rfl | rfl
      · exact .inl hd'
      · exact .inr hd'
    · rintro (h | h)
      · exact ⟨d, h, rfl⟩
      · exact ⟨d.symm, h, Dart.edge_symm d⟩
  have hbdry_edge : ∀ d : G.Dart, d ∈ P.regionBoundaryDarts Ψ → d.edge ∈ Q.edges := by
    intro d hd
    have hmem : d.edge ∈ P.faceSumEdges Ψ :=
      (P.mem_faceSumEdges_iff_mem_regionBoundaryDarts Ψ d).mpr (.inl hd)
    rw [hΨ] at hmem
    exact hmem
  have hbdry_symm_not : ∀ d : G.Dart, d ∈ P.regionBoundaryDarts Ψ →
      d.symm ∉ P.regionBoundaryDarts Ψ := fun d hd hds ↦ hds.2 hd.1
  have hforward : ∀ {w : V} {C : G.Walk w w}, C.IsCycle →
      (∀ d : G.Dart, d ∈ P.regionBoundaryDarts Ψ → d.edge ∈ C.edges) →
      (∃ d₀ ∈ C.darts, d₀ ∈ P.regionBoundaryDarts Ψ) →
      P.regionBoundaryDarts Ψ = {d | d ∈ C.darts} := by
    intro w C hC hC_edge ⟨d₀, hd₀_C, hd₀_B⟩
    have hsucc : ∀ {d₁ d₂ : G.Dart}, d₁ ∈ C.darts → d₂ ∈ C.darts → d₁.snd = d₂.fst →
        d₁ ∈ P.regionBoundaryDarts Ψ → d₂ ∈ P.regionBoundaryDarts Ψ := by
      intro d₁ d₂ hd₁C hd₂C hlink hd₁B
      have hv : d₁.snd ∈ C.support := by
        rw [Walk.mem_support_iff_exists_mem_edges]
        exact .inr ⟨d₁.edge, (hmem_edge C d₁).mpr (.inl hd₁C), Sym2.mem_mk_right _ _⟩
      obtain ⟨g₁, g₂, _, _, _, hg₁C, hg₂C, _, _, hg_all⟩ :=
        exists_unique_cycle_germs hC hv
      have hd₁_symm_fst : d₁.symm.fst = d₁.snd := rfl
      have hd₁_symm_edge : d₁.symm.edge ∈ C.edges := by
        rw [Dart.edge_symm, hmem_edge C d₁]; exact .inl hd₁C
      have hd₂_edge : d₂.edge ∈ C.edges := (hmem_edge C d₂).mpr (.inl hd₂C)
      have hd2_g : d₂ = g₁ := by
        rcases hg_all d₂ hlink.symm hd₂_edge with h | h
        · exact h
        · exact (not_mem_darts_and_symm_of_isCycle hC hd₂C (h ▸ hg₂C)).elim
      have hd1s_g : d₁.symm = g₂ := by
        rcases hg_all d₁.symm hd₁_symm_fst hd₁_symm_edge with h | h
        · exact (not_mem_darts_and_symm_of_isCycle hC hg₁C
            (by rw [← h, Dart.symm_symm]; exact hd₁C)).elim
        · exact h
      have hcard_eq := P.natCard_regionBoundaryDarts_fst_eq_snd Ψ d₁.snd
      have hpos_snd : 0 < Nat.card {d : G.Dart // d ∈ P.regionBoundaryDarts Ψ ∧ d.snd = d₁.snd} :=
        Nat.card_pos_iff.mpr ⟨⟨⟨d₁, hd₁B, rfl⟩⟩, inferInstance⟩
      have hpos_fst : 0 < Nat.card {d : G.Dart // d ∈ P.regionBoundaryDarts Ψ ∧ d.fst = d₁.snd} :=
        hcard_eq ▸ hpos_snd
      obtain ⟨⟨d', hd'B, hd'fst⟩⟩ := (Nat.card_pos_iff.mp hpos_fst).1
      rcases hg_all d' hd'fst (hC_edge d' hd'B) with rfl | rfl
      · rwa [hd2_g]
      · exfalso; exact hbdry_symm_not d₁ hd₁B (hd1s_g ▸ hd'B)
    have hall_C : ∀ d ∈ C.darts, d ∈ P.regionBoundaryDarts Ψ := by
      have hlen : 0 < C.darts.length := by
        rw [Walk.length_darts]; have := hC.three_le_length; omega
      obtain ⟨k₀, hk₀, hget₀⟩ := List.mem_iff_getElem.mp hd₀_C
      have hstep_mod : ∀ (m : ℕ),
          C.darts[(k₀ + m) % C.darts.length]'(Nat.mod_lt _ hlen) ∈ P.regionBoundaryDarts Ψ := by
        intro m; induction m with
        | zero =>
          have hmod : (k₀ + 0) % C.darts.length = k₀ := Nat.mod_eq_of_lt hk₀
          simp only [hmod, hget₀]; exact hd₀_B
        | succ m ih =>
          set i := (k₀ + m) % C.darts.length
          set j := (k₀ + (m + 1)) % C.darts.length
          have hi : i < C.darts.length := Nat.mod_lt _ hlen
          have hj : j < C.darts.length := Nat.mod_lt _ hlen
          have hlt1 : 1 < C.darts.length := by
            rw [Walk.length_darts]; have := hC.three_le_length; omega
          have hlen_w : C.darts.length = C.length := Walk.length_darts C
          have hsnd_i : (C.darts[i]'hi).snd = C.getVert (i + 1) :=
            congrArg (fun d : G.Dart ↦ d.snd) (Walk.darts_getElem_eq_getVert i hi)
          have hfst_j : (C.darts[j]'hj).fst = C.getVert j :=
            congrArg (fun d : G.Dart ↦ d.fst) (Walk.darts_getElem_eq_getVert j hj)
          have hlink : (C.darts[i]'hi).snd = (C.darts[j]'hj).fst := by
            rw [hsnd_i, hfst_j]
            by_cases hlast : i + 1 = C.darts.length
            · have hj0 : j = 0 := by
                change (k₀ + (m + 1)) % C.darts.length = 0
                rw [show k₀ + (m + 1) = k₀ + m + 1 by omega, Nat.add_mod,
                  show (k₀ + m) % C.darts.length = i from rfl, Nat.mod_eq_of_lt hlt1, hlast,
                  Nat.mod_self]
              rw [hj0, show i + 1 = C.length by omega, Walk.getVert_length, Walk.getVert_zero]
            · have hj_eq : j = i + 1 := by
                change (k₀ + (m + 1)) % C.darts.length = i + 1
                rw [show k₀ + (m + 1) = k₀ + m + 1 by omega, Nat.add_mod,
                  show (k₀ + m) % C.darts.length = i from rfl, Nat.mod_eq_of_lt hlt1,
                  Nat.mod_eq_of_lt (by omega)]
              rw [hj_eq]
          exact hsucc (List.getElem_mem _) (List.getElem_mem _) hlink ih
      intro d hdC
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hdC
      let m := (k + C.darts.length - k₀) % C.darts.length
      have hm_eq : (k₀ + m) % C.darts.length = k := by
        have h1 : k₀ + (k + C.darts.length - k₀) = k + C.darts.length := by omega
        dsimp only [m]
        rw [Nat.add_mod_mod, h1, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
      have h := hstep_mod m
      simpa only [hm_eq] using h
    ext d
    constructor
    · intro hdB
      have hed : d.edge ∈ C.edges := hC_edge d hdB
      rcases (hmem_edge C d).mp hed with h | h
      · exact h
      · exfalso; exact hbdry_symm_not d hdB (hall_C d.symm h)
    · exact fun hdC ↦ hall_C d hdC
  have hne_nil : Q.darts ≠ [] := by
    rw [ne_eq, ← List.length_eq_zero_iff, Walk.length_darts]
    have := hQ.three_le_length; omega
  obtain ⟨d₀, hd₀_Q⟩ := List.exists_mem_of_ne_nil Q.darts hne_nil
  have hmem_e : d₀.edge ∈ P.faceSumEdges Ψ := by
    rw [hΨ]; exact (hmem_edge Q d₀).mpr (.inl hd₀_Q)
  rcases (P.mem_faceSumEdges_iff_mem_regionBoundaryDarts Ψ d₀).mp hmem_e with h | h
  · exact .inl (hforward hQ hbdry_edge ⟨d₀, hd₀_Q, h⟩)
  · right
    have hrev_edge : ∀ d : G.Dart, d ∈ P.regionBoundaryDarts Ψ → d.edge ∈ Q.reverse.edges := by
      intro d hd
      rw [Walk.edges_reverse, List.mem_reverse]
      exact hbdry_edge d hd
    have hd0s : d₀.symm ∈ Q.reverse.darts := Walk.mem_darts_reverse.mpr (by simpa using hd₀_Q)
    exact hforward hQ.reverse hrev_edge ⟨d₀.symm, hd0s, h⟩

end CycleBoundary

end PlaneGraph

/-! ### Concrete Witness on `K₄` -/

section Witness

private def k4MkD (a b : Fin 4) (h : a ≠ b) : (⊤ : SimpleGraph (Fin 4)).Dart := ⟨(a, b), h⟩

private def k4SideFn : Fin 4 → Fin 3 → (⊤ : SimpleGraph (Fin 4)).Dart
  | 0, 0 => k4MkD 1 2 (by decide) | 0, 1 => k4MkD 2 3 (by decide) | 0, 2 => k4MkD 3 1 (by decide)
  | 1, 0 => k4MkD 0 3 (by decide) | 1, 1 => k4MkD 3 2 (by decide) | 1, 2 => k4MkD 2 0 (by decide)
  | 2, 0 => k4MkD 0 1 (by decide) | 2, 1 => k4MkD 1 3 (by decide) | 2, 2 => k4MkD 3 0 (by decide)
  | 3, 0 => k4MkD 0 2 (by decide) | 3, 1 => k4MkD 2 1 (by decide) | 3, 2 => k4MkD 1 0 (by decide)

private def k4Complex : PolygonalComplex.{0, 0, 0} where
  graph := (⊤ : SimpleGraph (Fin 4)).toSerreGraph
  Face := Fin 4
  sides := fun _ ↦ 3
  sides_pos := fun _ ↦ by decide
  side := k4SideFn
  tgt_side := fun f k ↦ by
    match f, k with
    | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2
    | 2, 0 | 2, 1 | 2, 2 | 3, 0 | 3, 1 | 3, 2 => rfl

private lemma k4Complex_bijective_outgoing : Function.Bijective k4Complex.outgoing := by
  let mk (a : Fin 4) (b : Fin 3) : k4Complex.Corner := ⟨a, b⟩
  let inv : (⊤ : SimpleGraph (Fin 4)).Dart → k4Complex.Corner
    | ⟨(1, 2), _⟩ => mk 0 0 | ⟨(2, 3), _⟩ => mk 0 1 | ⟨(3, 1), _⟩ => mk 0 2
    | ⟨(0, 3), _⟩ => mk 1 0 | ⟨(3, 2), _⟩ => mk 1 1 | ⟨(2, 0), _⟩ => mk 1 2
    | ⟨(0, 1), _⟩ => mk 2 0 | ⟨(1, 3), _⟩ => mk 2 1 | ⟨(3, 0), _⟩ => mk 2 2
    | ⟨(0, 2), _⟩ => mk 3 0 | ⟨(2, 1), _⟩ => mk 3 1 | ⟨(1, 0), _⟩ => mk 3 2
    | ⟨(0, 0), h⟩ => (h rfl).elim | ⟨(1, 1), h⟩ => (h rfl).elim
    | ⟨(2, 2), h⟩ => (h rfl).elim | ⟨(3, 3), h⟩ => (h rfl).elim
  refine Function.bijective_iff_has_inverse.mpr ⟨inv, ?_, ?_⟩
  · rintro ⟨(f : Fin 4), (k : Fin 3)⟩
    rw [k4Complex.outgoing_def]
    match f, k with
    | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2
    | 2, 0 | 2, 1 | 2, 2 | 3, 0 | 3, 1 | 3, 2 => rfl
  · rintro ⟨⟨(u : Fin 4), (w : Fin 4)⟩, hne⟩
    rw [k4Complex.outgoing_def]
    match u, w with
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 => exact (hne rfl).elim
    | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 2 | 1, 3
    | 2, 0 | 2, 1 | 2, 3 | 3, 0 | 3, 1 | 3, 2 => rfl

private def k4SurfaceEmbedding : (⊤ : SimpleGraph (Fin 4)).SurfaceEmbedding.{0, 0} :=
  have hfinFace : Finite k4Complex.Face := inferInstanceAs (Finite (Fin 4))
  have hsc : ∀ d : k4Complex.graph.E, k4Complex.sideCount d = 1 := fun d ↦ by
    rw [k4Complex.sideCount_def]
    obtain ⟨c, hc⟩ := k4Complex_bijective_outgoing.2 d
    have _ : Unique {x : k4Complex.Corner // k4Complex.outgoing x = d} :=
      ⟨⟨⟨c, hc⟩⟩, fun ⟨x, hx⟩ ↦ Subtype.ext (k4Complex_bijective_outgoing.1 (hx.trans hc.symm))⟩
    exact Nat.card_unique
  have hlink : ∀ v : k4Complex.graph.V, k4Complex.HasSurfaceLink v := fun v ↦ by
    have _ : Finite k4Complex.Corner := inferInstance
    rw [k4Complex.hasSurfaceLink_iff]
    refine ⟨inferInstance, ?_, .inl fun e _ ↦ by
      rw [k4Complex.linkDegree_eq_sideCount_rev_add_sideCount, hsc, hsc]⟩
    have step {x : Fin 4} {a b : (k4Complex.vertexLink x).V} (f : Fin 4) (k : Fin 3)
        (hc : (k4Complex.side f k).fst = x) (ha : a.val = k4Complex.side f k)
        (hb : b.val = (k4Complex.side f ((finRotate 3).symm k)).symm) :
        Nonempty ((k4Complex.vertexLink x).Path a b) :=
      k4Complex.nonempty_vertexLink_path
        ⟨⟨f, k⟩, (k4Complex.src_outgoing ⟨f, k⟩).symm.trans
          ((congrArg k4Complex.graph.src (k4Complex.outgoing_def ⟨f, k⟩)).trans hc)⟩
        (ha.trans (k4Complex.outgoing_def ⟨f, k⟩).symm)
        (hb.trans (congrArg k4Complex.graph.rev (k4Complex.incoming_def ⟨f, k⟩).symm))
    have mkConn (x : Fin 4) (a : (k4Complex.vertexLink x).V)
        (h : ∀ b : (k4Complex.vertexLink x).V, Nonempty ((k4Complex.vertexLink x).Path a b)) :
        (k4Complex.vertexLink x).Connected :=
      ((k4Complex.vertexLink x).connected_iff).2
        ⟨⟨a⟩, (k4Complex.vertexLink x).preconnected_of_forall_nonempty_path a h⟩
    let vf : Fin 4 := v
    change (k4Complex.vertexLink vf).Connected
    match vf with
    | 0 =>
      refine mkConn 0 ⟨k4MkD 0 1 (by decide), rfl⟩ ?_
      rintro ⟨⟨⟨u, w⟩, hne⟩, hu⟩; have hu0 : u = 0 := hu; subst hu0
      match w with
      | 0 => exact (hne rfl).elim | 1 => exact ⟨.nil⟩
      | 2 => exact ⟨(step (b := ⟨k4MkD 0 3 (by decide), rfl⟩) 2 0 rfl rfl rfl).some.comp
          (step 1 0 rfl rfl rfl).some⟩
      | 3 => exact step 2 0 rfl rfl rfl
    | 1 =>
      refine mkConn 1 ⟨k4MkD 1 2 (by decide), rfl⟩ ?_
      rintro ⟨⟨⟨u, w⟩, hne⟩, hu⟩; have hu1 : u = 1 := hu; subst hu1
      match w with
      | 0 => exact ⟨(step (b := ⟨k4MkD 1 3 (by decide), rfl⟩) 0 0 rfl rfl rfl).some.comp
          (step 2 1 rfl rfl rfl).some⟩
      | 1 => exact (hne rfl).elim | 2 => exact ⟨.nil⟩ | 3 => exact step 0 0 rfl rfl rfl
    | 2 =>
      refine mkConn 2 ⟨k4MkD 2 3 (by decide), rfl⟩ ?_
      rintro ⟨⟨⟨u, w⟩, hne⟩, hu⟩; have hu2 : u = 2 := hu; subst hu2
      match w with
      | 0 => exact ⟨(step (b := ⟨k4MkD 2 1 (by decide), rfl⟩) 0 1 rfl rfl rfl).some.comp
          (step 3 1 rfl rfl rfl).some⟩
      | 1 => exact step 0 1 rfl rfl rfl | 2 => exact (hne rfl).elim | 3 => exact ⟨.nil⟩
    | 3 =>
      refine mkConn 3 ⟨k4MkD 3 1 (by decide), rfl⟩ ?_
      rintro ⟨⟨⟨u, w⟩, hne⟩, hu⟩; have hu3 : u = 3 := hu; subst hu3
      match w with
      | 0 => exact ⟨(step (b := ⟨k4MkD 3 2 (by decide), rfl⟩) 0 2 rfl rfl rfl).some.comp
          (step 1 1 rfl rfl rfl).some⟩
      | 1 => exact ⟨.nil⟩ | 2 => exact step 0 2 rfl rfl rfl | 3 => exact (hne rfl).elim
  { Face := Fin 4
    sides := fun _ ↦ 3
    sides_pos := fun _ ↦ by decide
    side := k4SideFn
    tgt_side := k4Complex.tgt_side
    connected := by
      let Γ := (⊤ : SimpleGraph (Fin 4)).toSerreGraph
      let _ : Quiver Γ.V := Γ.toQuiver
      refine Γ.connected_iff.mpr ⟨⟨(0 : Fin 4)⟩,
        Γ.preconnected_of_forall_nonempty_path (0 : Fin 4) fun v ↦ ?_⟩
      by_cases hv : (0 : Fin 4) = v
      · subst hv; exact ⟨.nil⟩
      · exact ⟨(Γ.dart (k4MkD 0 v hv)).toPath⟩
    hasSurfaceLink := hlink
    isClosed := isClosed_iff_forall_linkDegree_eq_two.mpr fun e ↦ by
      have _ : Finite k4Complex.Corner := inferInstance
      let e' : k4Complex.graph.E := e
      change k4Complex.linkDegree e' = 2
      rw [k4Complex.linkDegree_eq_sideCount_rev_add_sideCount, hsc, hsc] }

/-- The tetrahedral plane graph on $K_4$ (`⊤ : SimpleGraph (Fin 4)`) with outer face `0`. -/
def completeGraphFin4PlaneGraph : (⊤ : SimpleGraph (Fin 4)).PlaneGraph.{0, 0} where
  toSurfaceEmbedding := k4SurfaceEmbedding
  genus_eq_zero := by
    have hχ : k4SurfaceEmbedding.eulerChar = 2 := by
      rw [SurfaceEmbedding.eulerChar_def, PolygonalComplex.eulerChar_def]
      have hsum := k4SurfaceEmbedding.sum_sides_eq_two_mul_edgeCard
      have hV : Nat.card (⊤ : SimpleGraph (Fin 4)).toSerreGraph.V = 4 := Nat.card_fin 4
      have hF : Nat.card k4SurfaceEmbedding.Face = 4 := Nat.card_fin 4
      have hE : Nat.card (⊤ : SimpleGraph (Fin 4)).toSerreGraph.GeomEdge = 6 := by
        rw [SurfaceEmbedding.natCard_geomEdge_eq_ncard_edgeSet]
        have h12 : (∑ᶠ f : k4SurfaceEmbedding.Face, k4SurfaceEmbedding.sides f) = 12 := by
          change (∑ᶠ _f : Fin 4, 3) = 12
          rw [finsum_eq_sum_of_fintype]; decide
        omega
      change (Nat.card (⊤ : SimpleGraph (Fin 4)).toSerreGraph.V : ℤ) -
        Nat.card (⊤ : SimpleGraph (Fin 4)).toSerreGraph.GeomEdge +
        Nat.card k4SurfaceEmbedding.Face = 2
      rw [hV, hE, hF]; decide
    have ho : k4SurfaceEmbedding.IsOrientable :=
      k4SurfaceEmbedding.isOrientable_of_eulerChar_eq_two hχ
    have h := k4SurfaceEmbedding.eulerChar_eq_two_sub_two_mul_genus ho
    omega
  outerFace := (0 : Fin 4)
  outgoing_bijective := k4Complex_bijective_outgoing

/-- The tetrahedral plane graph on $K_4$ has `3` inner faces (matching `ν(K₄) = 3`). -/
theorem natCard_innerFace_completeGraphFin4PlaneGraph :
    Nat.card completeGraphFin4PlaneGraph.InnerFace = 3 := by
  rw [completeGraphFin4PlaneGraph.natCard_innerFace_eq_cyclomaticNumber,
    SimpleGraph.cyclomaticNumber_completeGraph_fin_four]

/-- The tetrahedral plane graph on $K_4$ is strong. -/
theorem isStrong_completeGraphFin4PlaneGraph : completeGraphFin4PlaneGraph.IsStrong :=
  completeGraphFin4PlaneGraph.isStrong_of_isVertexConnected_two
    (isVertexConnected_top_iff.mpr (by rw [ENat.card_eq_coe_natCard, Nat.card_fin]; decide))

end Witness

end SimpleGraph
