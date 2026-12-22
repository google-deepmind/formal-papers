/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SurfaceEmbedding.Homology
public import PaperLib.Combinatorics.SurfaceEmbedding.SphereOrientability

import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal

/-!
# Connected Components of Cut-and-Cap Surfaces and Shared-Face Cycle Bounds

This module extends the cycle-cutting infrastructure of `SurfaceCutting`/`Homology` to arbitrary
(possibly separating) finite families of pairwise vertex-disjoint simple cycles in a closed 2-cell
surface embedding `Φ : G.SurfaceEmbedding`:

1. **Sphere orientability & non-orientable genus lower bound** (lifted to `SurfaceEmbedding`):
   * `isOrientable_of_eulerChar_eq_two`: `Φ.eulerChar = 2 → Φ.IsOrientable`.
   * `one_le_genus_of_not_isOrientable`: `¬ Φ.IsOrientable → 1 ≤ Φ.genus`.
2. **Face-sum boundary characterization (`faceSumEdges_eq_empty_iff`)**:
   In any closed connected 2-cell surface embedding `Φ`, `Φ.faceSumEdges Ψ = ∅` if and only if
   `Ψ = ∅` or `Ψ = Set.univ`.
3. **Component decomposition of `CycleCut.capComplex`**:
   Without assuming homological independence, cutting along a finite family of pairwise
   vertex-disjoint simple cycles and capping each boundary circle produces a finite disjoint union
   of closed `TauCeti.SurfaceModel` components `K.compModel c` (`c : K.CutComp`). Summing
   `eulerChar ≤ 2` over components gives
   `Φ.eulerChar + Nat.card K.BComp ≤ 2 * Nat.card K.CutComp`.
4. **Shared-face nonseparating cycle bound
   (`card_le_two_sub_eulerChar_of_shared_face_nonseparating`)**:
   If every cycle `cyc i` shares an edge with a single face `F₀ : Φ.Face` and no singleton `{i}` is
   surface-separating in `Φ`, then `Fintype.card ι ≤ 2 - Φ.eulerChar`.

## Main declarations

* `SimpleGraph.SurfaceEmbedding.isOrientable_of_eulerChar_eq_two`,
  `SimpleGraph.SurfaceEmbedding.one_le_genus_of_not_isOrientable`,
  `SimpleGraph.SurfaceEmbedding.isOrientable_of_genus_eq_zero`.
* `SimpleGraph.SurfaceEmbedding.faceSumEdges_eq_empty_iff`.
* `SimpleGraph.SurfaceEmbedding.CycleCut.CutComp`,
  `SimpleGraph.SurfaceEmbedding.CycleCut.compModel`,
  `SimpleGraph.SurfaceEmbedding.CycleCut.compModel_isClosed`,
  `SimpleGraph.SurfaceEmbedding.CycleCut.eulerChar_add_natCard_BComp_le_two_mul_natCard_CutComp`.
* `SimpleGraph.SurfaceEmbedding.card_le_two_sub_eulerChar_of_shared_face_nonseparating`.
-/

public section

universe u w

namespace SimpleGraph.SurfaceEmbedding

open TauCeti TauCeti.PolygonalComplex TauCeti.SurfaceModel

section BasicHelpers

variable {V : Type u} {G : SimpleGraph V} (Φ : G.SurfaceEmbedding.{u, w})

/-- Every closed 2-cell surface embedding of Euler characteristic `2` is orientable. -/
theorem isOrientable_of_eulerChar_eq_two (hχ : Φ.eulerChar = 2) : Φ.IsOrientable := by
  rw [Φ.isOrientable_iff]
  rw [Φ.eulerChar_def] at hχ
  exact TauCeti.SurfaceModel.isOrientable_of_eulerChar_eq_two
    Φ.toSurfaceModel Φ.toSurfaceModel_isClosed hχ

/-- Every closed non-orientable 2-cell surface embedding has genus at least `1`. -/
theorem one_le_genus_of_not_isOrientable (hno : ¬ Φ.IsOrientable) : 1 ≤ Φ.genus := by
  rw [Φ.genus_def]
  rw [Φ.isOrientable_iff] at hno
  exact TauCeti.SurfaceModel.one_le_genus_of_not_isOrientable
    Φ.toSurfaceModel_isClosed hno

/-- Every closed 2-cell surface embedding of genus `0` is orientable. -/
theorem isOrientable_of_genus_eq_zero (hg : Φ.genus = 0) : Φ.IsOrientable := by
  by_contra hno
  have := Φ.one_le_genus_of_not_isOrientable hno
  omega

/-- In a closed connected 2-cell surface embedding, the $\mathbb{F}_2$ face-sum boundary of a face
set `Ψ` is empty if and only if `Ψ = ∅` or `Ψ = Set.univ`. -/
theorem faceSumEdges_eq_empty_iff (Ψ : Set Φ.Face) :
    Φ.faceSumEdges Ψ = ∅ ↔ Ψ = ∅ ∨ Ψ = Set.univ := by
  classical
  constructor
  · intro hempty
    by_cases hne : Ψ.Nonempty
    · right
      obtain ⟨f₀, hf₀⟩ := hne
      let S := Φ.toSurfaceModel
      have hsame_edge : ∀ c₁ c₂ : S.Corner,
          (S.outgoing c₁ : G.Dart).edge = (S.outgoing c₂ : G.Dart).edge →
          (c₁.1 ∈ Ψ ↔ c₂.1 ∈ Ψ) := fun c₁ c₂ heq ↦ by
        constructor <;> intro hm
        · by_contra hm2
          have hmem := (Φ.mem_faceSumEdges_iff_exists_corners).mpr
            ⟨(S.outgoing c₁ : G.Dart).edge_mem, c₁, c₂, rfl, heq.symm, hm, hm2⟩
          rw [hempty] at hmem; exact hmem
        · by_contra hm1
          have hmem := (Φ.mem_faceSumEdges_iff_exists_corners).mpr
            ⟨(S.outgoing c₁ : G.Dart).edge_mem, c₂, c₁, heq.symm, rfl, hm, hm1⟩
          rw [hempty] at hmem; exact hmem
      have hsame_link : ∀ (v : V) (d₁ d₂ : (S.vertexLink v).V) (c₁ c₂ : S.Corner),
          (S.outgoing c₁ : G.Dart).edge = d₁.val.edge →
          (S.outgoing c₂ : G.Dart).edge = d₂.val.edge →
          (c₁.1 ∈ Ψ ↔ c₂.1 ∈ Ψ) := by
        intro v d₁ d₂
        obtain ⟨-, hconn, -⟩ := (S.hasSurfaceLink_iff v).mp (Φ.hasSurfaceLink v)
        obtain ⟨p⟩ := ((S.vertexLink v).preconnected_iff.mp
          ((S.vertexLink v).connected_iff.mp hconn).2) d₁ d₂
        induction p with
        | nil =>
          intro c₁ c₂ h1 h2
          exact hsame_edge c₁ c₂ (h1.trans h2.symm)
        | @cons a b q e ih =>
          intro c₁ c₂ h1 h2
          obtain ⟨⟨⟨c, hc⟩, s⟩, hsrc, htgt⟩ := e
          have he_a : (S.outgoing (cond s c (S.prevCorner c)) : G.Dart).edge = a.val.edge := by
            cases s
            · have h0 : (S.incoming c : G.Dart).symm = a.val :=
                (S.vertexLink_src_false ⟨c, hc⟩).symm.trans (congrArg Subtype.val hsrc)
              let di : G.Dart := S.incoming c
              have hinc : (S.outgoing (S.prevCorner c) : G.Dart) = di :=
                (S.incoming_eq_outgoing_prevCorner c).symm
              change (S.outgoing (S.prevCorner c) : G.Dart).edge = a.val.edge
              rw [hinc, ← di.edge_symm]; exact congrArg Dart.edge h0
            · exact congrArg Dart.edge
                ((S.vertexLink_src_true ⟨c, hc⟩).symm.trans (congrArg Subtype.val hsrc))
          have he_b : (S.outgoing (cond s (S.prevCorner c) c) : G.Dart).edge = b.val.edge := by
            cases s
            · have hsrc' : (S.vertexLink v).src (⟨c, hc⟩, true) = b := htgt
              exact congrArg Dart.edge
                ((S.vertexLink_src_true ⟨c, hc⟩).symm.trans (congrArg Subtype.val hsrc'))
            · have hsrc' : (S.vertexLink v).src (⟨c, hc⟩, false) = b := htgt
              have h0 : (S.incoming c : G.Dart).symm = b.val :=
                (S.vertexLink_src_false ⟨c, hc⟩).symm.trans (congrArg Subtype.val hsrc')
              let di : G.Dart := S.incoming c
              have hinc : (S.outgoing (S.prevCorner c) : G.Dart) = di :=
                (S.incoming_eq_outgoing_prevCorner c).symm
              change (S.outgoing (S.prevCorner c) : G.Dart).edge = b.val.edge
              rw [hinc, ← di.edge_symm]; exact congrArg Dart.edge h0
          have hface_eq : (cond s c (S.prevCorner c)).1 = (cond s (S.prevCorner c) c).1 := by
            cases s
            · exact S.prevCorner_fst c
            · exact (S.prevCorner_fst c).symm
          have hstep : (cond s c (S.prevCorner c)).1 ∈ Ψ ↔ (cond s (S.prevCorner c) c).1 ∈ Ψ := by
            rw [hface_eq]
          exact (ih c₁ (cond s c (S.prevCorner c)) h1 he_a).trans
            (hstep.trans (hsame_edge _ c₂ (he_b.trans h2.symm)))
      have hsame_vert : ∀ (v : V) (c₁ c₂ : S.Corner),
          S.cornerVertex c₁ = v → S.cornerVertex c₂ = v → (c₁.1 ∈ Ψ ↔ c₂.1 ∈ Ψ) :=
        fun v c₁ c₂ hv1 hv2 ↦
          hsame_link v ⟨S.outgoing c₁, (S.src_outgoing c₁).trans hv1⟩
            ⟨S.outgoing c₂, (S.src_outgoing c₂).trans hv2⟩ c₁ c₂ rfl rfl
      have hsame_dart : ∀ (d : G.Dart) (c₁ c₂ : S.Corner),
          S.cornerVertex c₁ = d.fst → S.cornerVertex c₂ = d.snd → (c₁.1 ∈ Ψ ↔ c₂.1 ∈ Ψ) := by
        intro d c₁ c₂ hv1 hv2
        obtain ⟨c, hc | hc⟩ := S.exists_outgoing_eq d
        · have hu : S.cornerVertex c = d.fst :=
            (S.src_outgoing c).symm.trans (congrArg (fun x : G.Dart ↦ x.fst) hc)
          have hv : S.cornerVertex (S.nextCorner c) = d.snd :=
            (S.tgt_outgoing c).symm.trans (congrArg (fun x : G.Dart ↦ x.snd) hc)
          have h1 := hsame_vert d.fst c₁ c hv1 hu
          have h2 := hsame_vert d.snd (S.nextCorner c) c₂ hv hv2
          rw [S.nextCorner_fst] at h2
          exact h1.trans h2
        · have hv : S.cornerVertex c = d.snd :=
            (S.src_outgoing c).symm.trans (congrArg (fun x : G.Dart ↦ x.fst) hc)
          have hu : S.cornerVertex (S.nextCorner c) = d.fst :=
            (S.tgt_outgoing c).symm.trans (congrArg (fun x : G.Dart ↦ x.snd) hc)
          have h1 := hsame_vert d.fst c₁ (S.nextCorner c) hv1 hu
          have h2 := hsame_vert d.snd c c₂ hv hv2
          rw [S.nextCorner_fst] at h1
          exact h1.trans h2
      have hsame_all : ∀ c₁ c₂ : S.Corner, c₁.1 ∈ Ψ ↔ c₂.1 ∈ Ψ := by
        intro c₁ c₂
        obtain ⟨p⟩ := (G.toSerreGraph.preconnected_iff.mp
          ((G.toSerreGraph.connected_iff.mp Φ.connected).2))
          (S.cornerVertex c₁) (S.cornerVertex c₂)
        have hpath : ∀ {a b : V} (q : G.toSerreGraph.Path a b) (ca cb : S.Corner),
            S.cornerVertex ca = a → S.cornerVertex cb = b → (ca.1 ∈ Ψ ↔ cb.1 ∈ Ψ) := by
          intro a b q
          induction q with
          | nil => exact fun ca cb ha hb ↦ hsame_vert _ ca cb ha hb
          | @cons m n q' d ih =>
            intro ca cn ha hn
            obtain ⟨c, hc | hc⟩ := S.exists_outgoing_eq d.val
            · have hm : S.cornerVertex c = m :=
                (S.src_outgoing c).symm.trans
                  ((congrArg (fun x : G.Dart ↦ x.fst) hc).trans d.property.1)
              have hstep : c.1 ∈ Ψ ↔ cn.1 ∈ Ψ :=
                hsame_dart d.val c cn (hm.trans d.property.1.symm) (hn.trans d.property.2.symm)
              exact (ih ca c ha hm).trans hstep
            · have hm : S.cornerVertex (S.nextCorner c) = m :=
                (S.tgt_outgoing c).symm.trans
                  ((congrArg (fun x : G.Dart ↦ x.snd) hc).trans d.property.1)
              have hstep : (S.nextCorner c).1 ∈ Ψ ↔ cn.1 ∈ Ψ :=
                hsame_dart d.val (S.nextCorner c) cn (hm.trans d.property.1.symm)
                    (hn.trans d.property.2.symm)
              exact (ih ca (S.nextCorner c) ha hm).trans hstep
        exact hpath p c₁ c₂ rfl rfl
      ext f
      simp only [Set.mem_univ, iff_true]
      exact (hsame_all ⟨f₀, ⟨0, Φ.sides_pos f₀⟩⟩ ⟨f, ⟨0, Φ.sides_pos f⟩⟩).mp hf₀
    · left; exact Set.not_nonempty_iff_eq_empty.mp hne
  · rintro (rfl | rfl)
    · ext e; simp only [Set.mem_empty_iff_false, iff_false]
      intro he
      obtain ⟨_, c₁, _, _, _, hc1, _⟩ := (Φ.mem_faceSumEdges_iff_exists_corners).mp he
      exact hc1
    · ext e; simp only [Set.mem_empty_iff_false, iff_false]
      intro he
      obtain ⟨_, _, c₂, _, _, _, hc2⟩ := (Φ.mem_faceSumEdges_iff_exists_corners).mp he
      exact hc2 trivial

end BasicHelpers

/-! ### Component Decomposition of `CycleCut.capComplex` -/

namespace CycleCut

variable {V : Type u} {G : SimpleGraph V} {Φ : G.SurfaceEmbedding.{u, w}}
variable {ι : Type*} [Fintype ι] {base : ι → V} {cyc : ∀ i, G.Walk (base i) (base i)}
variable (K : CycleCut Φ base cyc)

/-- Connected-component equivalence relation on `K.cutGraph.V`. -/
def cutCompSetoid : Setoid K.cutGraph.V where
  r u v := Nonempty (K.cutGraph.Path u v)
  iseqv :=
    ⟨fun _ ↦ ⟨Quiver.Path.nil⟩,
     fun {u v} ⟨p⟩ ↦ by
       have hrev : ∀ {a b : K.cutGraph.V}, K.cutGraph.Path a b → K.cutGraph.Path b a := by
         intro a b q
         induction q with
         | nil => exact Quiver.Path.nil
         | @cons m n _ e ih =>
           exact (Quiver.Hom.toPath (⟨K.cutGraph.rev e.val, e.property.2,
             by rw [K.cutGraph.tgt_rev]; exact e.property.1⟩ : Quiver.Hom n m)).comp ih
       exact ⟨hrev p⟩,
     fun ⟨p⟩ ⟨q⟩ ↦ ⟨p.comp q⟩⟩

/-- The finite type of connected components of the cut one-skeleton `K.cutGraph`. -/
@[expose] def CutComp : Type u := Quotient K.cutCompSetoid

private lemma finite_cutGraph_V : Finite K.cutGraph.V := by
  have _ : Finite V := Φ.finite_vertex
  exact inferInstanceAs (Finite ({v : V // v ∉ K.cv} ⊕ (K.cv × Bool)))

private lemma finite_cutGraph_E : Finite K.cutGraph.E := by
  have _ : Finite G.Dart := Φ.finite_dart
  exact inferInstanceAs (Finite ({d : G.Dart // d.edge ∉ K.ce} ⊕ K.BDart))

instance : Finite K.CutComp :=
  have _ : Finite K.cutGraph.V := finite_cutGraph_V K
  Quotient.finite K.cutCompSetoid

/-- The connected component of a vertex in `K.cutGraph`. -/
@[expose] def compOfV (u : K.cutGraph.V) : K.CutComp := Quotient.mk K.cutCompSetoid u

@[simp]
theorem compOfV_eq_iff {u v : K.cutGraph.V} :
    K.compOfV u = K.compOfV v ↔ Nonempty (K.cutGraph.Path u v) :=
  Quotient.eq (r := K.cutCompSetoid)

@[simp]
theorem compOfV_src_eq_tgt (e : K.cutGraph.E) :
    K.compOfV (K.cutGraph.src e) = K.compOfV (K.cutGraph.tgt e) :=
  K.compOfV_eq_iff.mpr ⟨(K.cutGraph.dart e).toPath⟩

/-- The connected component of a face of `K.capComplex`. -/
@[expose] noncomputable def compOfFace (f : K.capComplex.Face) : K.CutComp :=
  K.compOfV (K.cutGraph.src (K.capComplex.side f ⟨0, K.capComplex.sides_pos f⟩))

@[simp]
theorem compOfFace_side (f : K.capComplex.Face) (k : Fin (K.capComplex.sides f)) :
    K.compOfV (K.cutGraph.src (K.capComplex.side f k)) = K.compOfFace f := by
  have hstep : ∀ (m : ℕ) (x : Fin (K.capComplex.sides f)),
      K.compOfV (K.cutGraph.src (K.capComplex.side f (((finRotate (K.capComplex.sides f)) ^ m) x)))
        = K.compOfV (K.cutGraph.src (K.capComplex.side f x)) := by
    intro m; induction m with
    | zero => intro x; simp
    | succ m ih =>
      intro x; rw [pow_succ', Equiv.Perm.mul_apply]
      let e : K.cutGraph.E := K.capComplex.side f (((finRotate (K.capComplex.sides f)) ^ m) x)
      have h1 : K.cutGraph.tgt e =
          K.cutGraph.src
            (K.capComplex.side f (finRotate (K.capComplex.sides f)
              (((finRotate (K.capComplex.sides f)) ^ m) x))) :=
        K.capComplex.tgt_side f (((finRotate (K.capComplex.sides f)) ^ m) x)
      rw [← h1, ← K.compOfV_src_eq_tgt e]
      exact ih x
  have hn : 0 < K.capComplex.sides f := K.capComplex.sides_pos f
  have h1 : ∀ (m : ℕ) (x : Fin (K.capComplex.sides f)),
      (((finRotate (K.capComplex.sides f)) ^ m) x : ℕ) = (x.val + m) % K.capComplex.sides f := by
    intro m; induction m with
    | zero => intro x; simp [Nat.mod_eq_of_lt x.isLt]
    | succ m ih =>
      intro x; rw [pow_succ', Equiv.Perm.mul_apply]
      have _ : NeZero (K.capComplex.sides f) := ⟨hn.ne'⟩
      have hfin : ∀ y : Fin (K.capComplex.sides f),
          (finRotate (K.capComplex.sides f) y : ℕ) = (y.val + 1) % K.capComplex.sides f :=
              fun y ↦ by
        rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
      rw [hfin, ih x, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
  have hrot : ((finRotate (K.capComplex.sides f)) ^ k.val) ⟨0, hn⟩ = k := by
    ext; rw [h1, zero_add, Nat.mod_eq_of_lt k.isLt]
  rw [← hrot, hstep k.val ⟨0, hn⟩]; rfl

/-- The connected one-skeleton of component `c : K.CutComp`. -/
@[expose] noncomputable def compGraph (c : K.CutComp) : SerreGraph.{u, max u w} where
  V := {u : K.cutGraph.V // K.compOfV u = c}
  E := {e : K.cutGraph.E // K.compOfV (K.cutGraph.src e) = c}
  src e := ⟨K.cutGraph.src e.val, e.property⟩
  rev e := ⟨K.cutGraph.rev e.val, (K.compOfV_src_eq_tgt e.val).symm.trans e.property⟩
  rev_rev e := Subtype.ext (K.cutGraph.rev_rev e.val)
  rev_ne e h := K.cutGraph.rev_ne e.val (congrArg Subtype.val h)

private lemma compGraph_connected (c : K.CutComp) : (K.compGraph c).Connected := by
  obtain ⟨u₀, rfl⟩ := Quotient.exists_rep c
  refine (K.compGraph (K.compOfV u₀)).connected_iff.mpr ⟨⟨⟨u₀, rfl⟩⟩, ?_⟩
  refine (K.compGraph (K.compOfV u₀)).preconnected_iff.mpr fun a b ↦ ?_
  obtain ⟨p⟩ := K.compOfV_eq_iff.mp (a.property.trans b.property.symm)
  have hlift : ∀ {x y : K.cutGraph.V} (q : K.cutGraph.Path x y)
      (hx : K.compOfV x = K.compOfV u₀) (hy : K.compOfV y = K.compOfV u₀),
      Nonempty ((K.compGraph (K.compOfV u₀)).Path ⟨x, hx⟩ ⟨y, hy⟩) := by
    intro x y q
    induction q with
    | nil => intro hx hy; exact ⟨Quiver.Path.nil⟩
    | @cons m n q d ih =>
      intro hx hy
      have hm' : K.compOfV m = K.compOfV u₀ := by
        have hd := K.compOfV_src_eq_tgt d.val
        rw [d.property.1, d.property.2] at hd
        exact hd.trans hy
      obtain ⟨pq⟩ := ih hx hm'
      refine ⟨pq.comp (Quiver.Hom.toPath (⟨⟨d.val, by rw [d.property.1]; exact hm'⟩,
        Subtype.ext d.property.1, Subtype.ext d.property.2⟩))⟩
  exact hlift p a.property b.property

/-- The restricted polygonal complex of component `c : K.CutComp`. -/
@[expose] noncomputable def compComplex (c : K.CutComp) : PolygonalComplex.{u, max u w, w} where
  graph := K.compGraph c
  Face := {f : K.capComplex.Face // K.compOfFace f = c}
  sides f := K.capComplex.sides f.val
  sides_pos f := K.capComplex.sides_pos f.val
  side f k := ⟨K.capComplex.side f.val k, (K.compOfFace_side f.val k).trans f.property⟩
  tgt_side f k := Subtype.ext (K.capComplex.tgt_side f.val k)

private lemma compComplex_sideCount_eq (c : K.CutComp) (e : (K.compComplex c).graph.E) :
    (K.compComplex c).sideCount e = K.capComplex.sideCount e.val := by
  let CC := K.compComplex c
  let Cap := K.capComplex
  change CC.sideCount e = Cap.sideCount e.val
  rw [CC.sideCount_def e, Cap.sideCount_def e.val]
  refine Nat.card_congr
    { toFun := fun ⟨⟨⟨f, hf⟩, k⟩, hk⟩ ↦
        ⟨⟨f, k⟩, (Cap.outgoing_def ⟨f, k⟩).trans
          (congrArg Subtype.val ((CC.outgoing_def ⟨⟨f, hf⟩, k⟩).symm.trans hk))⟩
      invFun := fun ⟨⟨f, k⟩, hk⟩ ↦
        have hfk : K.compOfFace f = c :=
          (K.compOfFace_side f k).symm.trans ((congrArg (fun d ↦ K.compOfV (K.cutGraph.src d))
            ((Cap.outgoing_def ⟨f, k⟩).symm.trans hk)).trans e.property)
        ⟨⟨⟨f, hfk⟩, k⟩,
          (CC.outgoing_def ⟨⟨f, hfk⟩, k⟩).trans
            (Subtype.ext ((Cap.outgoing_def ⟨f, k⟩).symm.trans hk))⟩
      left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }

private lemma compComplex_hasSurfaceLink (c : K.CutComp) (u : (K.compComplex c).graph.V) :
    (K.compComplex c).HasSurfaceLink u := by
  let CC := K.compComplex c
  let Cap := K.capComplex
  have _ : Finite CC.Face := inferInstanceAs (Finite {f : Cap.Face // K.compOfFace f = c})
  have _ : Finite CC.Corner := inferInstance
  have hlinkDeg : ∀ e : CC.graph.E, CC.linkDegree e = Cap.linkDegree e.val := fun e ↦ by
    rw [CC.linkDegree_eq_sideCount_rev_add_sideCount e,
      Cap.linkDegree_eq_sideCount_rev_add_sideCount e.val]
    exact congrArg₂ (· + ·) (compComplex_sideCount_eq K c (CC.graph.rev e))
      (compComplex_sideCount_eq K c e)
  obtain ⟨_, hconn, hdeg⟩ := (Cap.hasSurfaceLink_iff u.val).mp (K.capComplex_hasSurfaceLink u.val)
  have _ : Finite (CC.vertexLink u).E :=
    inferInstanceAs (Finite ({x : CC.Corner // CC.cornerVertex x = u} × Bool))
  refine (CC.hasSurfaceLink_iff u).mpr ⟨inferInstance, ?_, ?_⟩
  · let hfk_fn : ∀ (f : Cap.Face) (k : Fin (Cap.sides f)),
        Cap.cornerVertex ⟨f, k⟩ = u.val → K.compOfFace f = c := fun f k hc ↦ by
      have hsrc : K.cutGraph.src (Cap.side f k) = u.val :=
        (congrArg K.cutGraph.src (Cap.outgoing_def ⟨f, k⟩).symm).trans
          ((Cap.src_outgoing ⟨f, k⟩).trans hc)
      exact (K.compOfFace_side f k).symm.trans ((congrArg K.compOfV hsrc).trans u.property)
    let hcv_fn : ∀ (f : Cap.Face) (k : Fin (Cap.sides f)) (hc : Cap.cornerVertex ⟨f, k⟩ = u.val),
        CC.cornerVertex ⟨⟨f, hfk_fn f k hc⟩, k⟩ = u := fun f k hc ↦ by
      apply Subtype.ext
      have h1 : CC.cornerVertex ⟨⟨f, hfk_fn f k hc⟩, k⟩ =
          CC.graph.src (CC.side ⟨f, hfk_fn f k hc⟩ k) :=
        (CC.src_outgoing ⟨⟨f, hfk_fn f k hc⟩, k⟩).symm.trans
          (congrArg CC.graph.src (CC.outgoing_def ⟨⟨f, hfk_fn f k hc⟩, k⟩))
      have h2 : Cap.cornerVertex ⟨f, k⟩ = Cap.graph.src (Cap.side f k) :=
        (Cap.src_outgoing ⟨f, k⟩).symm.trans
          (congrArg Cap.graph.src (Cap.outgoing_def ⟨f, k⟩))
      exact (congrArg Subtype.val h1).trans (h2.symm.trans hc)
    let hom : (Cap.vertexLink u.val).Hom (CC.vertexLink u) :=
      { mapV := fun ⟨e, he⟩ ↦ ⟨⟨e, (congrArg K.compOfV he).trans u.property⟩, Subtype.ext he⟩
        mapE := fun ⟨⟨⟨f, k⟩, hc⟩, b⟩ ↦ (⟨⟨⟨f, hfk_fn f k hc⟩, k⟩, hcv_fn f k hc⟩, b)
        map_src := fun ⟨⟨⟨f, k⟩, hc⟩, b⟩ ↦ by
          apply Subtype.ext; apply Subtype.ext
          cases b
          · have h1 := CC.vertexLink_src_false ⟨⟨⟨f, hfk_fn f k hc⟩, k⟩, hcv_fn f k hc⟩
            have h2 := Cap.vertexLink_src_false ⟨⟨f, k⟩, hc⟩
            have hinc : (CC.incoming ⟨⟨f, hfk_fn f k hc⟩, k⟩).val = Cap.incoming ⟨f, k⟩ := by
              rw [CC.incoming_def, Cap.incoming_def]; rfl
            exact (congrArg Subtype.val h1).trans
              ((congrArg K.cutGraph.rev hinc).trans h2.symm)
          · have h1 := CC.vertexLink_src_true ⟨⟨⟨f, hfk_fn f k hc⟩, k⟩, hcv_fn f k hc⟩
            have h2 := Cap.vertexLink_src_true ⟨⟨f, k⟩, hc⟩
            have hout : (CC.outgoing ⟨⟨f, hfk_fn f k hc⟩, k⟩).val = Cap.outgoing ⟨f, k⟩ := by
              rw [CC.outgoing_def, Cap.outgoing_def]; rfl
            exact (congrArg Subtype.val h1).trans (hout.trans h2.symm)
        map_rev := fun _ ↦ rfl }
    have hsurj : Function.Surjective hom.mapV := by
      rintro ⟨⟨e, he_c⟩, he_u⟩
      exact ⟨⟨e, congrArg Subtype.val he_u⟩, rfl⟩
    exact hom.connected_of_surjective hsurj hconn
  · rcases hdeg with hcirc | ⟨e₁, e₂, hne, hs₁, hs₂, h1, h2, hrest⟩
    · exact .inl fun e he ↦ (hlinkDeg e).trans (hcirc e.val (congrArg Subtype.val he))
    · exact .inr ⟨⟨e₁, (congrArg K.compOfV hs₁).trans u.property⟩,
        ⟨e₂, (congrArg K.compOfV hs₂).trans u.property⟩,
        fun h ↦ hne (congrArg Subtype.val h), Subtype.ext hs₁, Subtype.ext hs₂,
        (hlinkDeg _).trans h1, (hlinkDeg _).trans h2,
        fun e he hne1 hne2 ↦ (hlinkDeg e).trans
          (hrest e.val (congrArg Subtype.val he) (fun h ↦ hne1 (Subtype.ext h))
            (fun h ↦ hne2 (Subtype.ext h)))⟩

/-- Each connected component `c : K.CutComp` of the cut-and-cap complex forms a closed
`TauCeti.SurfaceModel`. -/
@[expose] noncomputable def compModel (c : K.CutComp) : SurfaceModel.{u, max u w, w} where
  toPolygonalComplex := K.compComplex c
  finite_face := inferInstanceAs (Finite {f : K.capComplex.Face // K.compOfFace f = c})
  connected := by exact compGraph_connected K c
  hasSurfaceLink := by exact compComplex_hasSurfaceLink K c

theorem compModel_isClosed (c : K.CutComp) : (K.compModel c).IsClosed :=
  isClosed_iff_forall_sideCount_eq_two.mpr fun e ↦ by
    change (K.compComplex c).sideCount ((K.compComplex c).graph.rev e) +
      (K.compComplex c).sideCount e = 2
    rw [compComplex_sideCount_eq K c ((K.compComplex c).graph.rev e),
      compComplex_sideCount_eq K c e]
    exact K.capComplex_sideCount_eq_two e.val

/-- **Component Euler-characteristic inequality for cut-and-cap complexes**:
`Φ.eulerChar + Nat.card K.BComp ≤ 2 * Nat.card K.CutComp`. -/
theorem eulerChar_add_natCard_BComp_le_two_mul_natCard_CutComp :
    Φ.eulerChar + (Nat.card K.BComp : ℤ) ≤ 2 * (Nat.card K.CutComp : ℤ) := by
  classical
  have _ : Finite K.cutGraph.V := finite_cutGraph_V K
  have _ : Finite K.cutGraph.E := finite_cutGraph_E K
  have _ : Finite K.cutGraph.GeomEdge := Finite.of_surjective _ K.cutGraph.toGeomEdge_surjective
  let _ : Fintype K.CutComp := Fintype.ofFinite K.CutComp
  have hsum_V : ∑ c : K.CutComp, Nat.card (K.compModel c).graph.V = Nat.card K.cutGraph.V := by
    let _ : Fintype K.cutGraph.V := Fintype.ofFinite K.cutGraph.V
    have h1 := Finset.card_eq_sum_card_fiberwise (f := K.compOfV)
      (s := (Finset.univ : Finset K.cutGraph.V)) (t := (Finset.univ : Finset K.CutComp))
      (fun _ _ ↦ Finset.mem_univ _)
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ, h1]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    change Nat.card {u : K.cutGraph.V // K.compOfV u = c} = _
    rw [Nat.card_eq_fintype_card]; exact Fintype.card_subtype _
  have hsum_F : ∑ c : K.CutComp, Nat.card (K.compModel c).Face = Nat.card K.capComplex.Face := by
    let _ : Fintype K.capComplex.Face := Fintype.ofFinite K.capComplex.Face
    have h1 := Finset.card_eq_sum_card_fiberwise (f := K.compOfFace)
      (s := (Finset.univ : Finset K.capComplex.Face)) (t := (Finset.univ : Finset K.CutComp))
      (fun _ _ ↦ Finset.mem_univ _)
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ, h1]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    change Nat.card {f : K.capComplex.Face // K.compOfFace f = c} = _
    rw [Nat.card_eq_fintype_card]; exact Fintype.card_subtype _
  let compOfG : K.cutGraph.GeomEdge → K.CutComp :=
    SerreGraph.GeomEdge.lift K.cutGraph (fun e ↦ K.compOfV (K.cutGraph.src e))
      (fun e ↦ (K.compOfV_src_eq_tgt e).symm)
  have hsum_E : ∑ c : K.CutComp, Nat.card (K.compModel c).graph.GeomEdge =
      Nat.card K.cutGraph.GeomEdge := by
    let _ : Fintype K.cutGraph.GeomEdge := Fintype.ofFinite K.cutGraph.GeomEdge
    have h1 := Finset.card_eq_sum_card_fiberwise (f := compOfG)
      (s := (Finset.univ : Finset K.cutGraph.GeomEdge)) (t := (Finset.univ : Finset K.CutComp))
      (fun _ _ ↦ Finset.mem_univ _)
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ, h1]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    let CG := K.compGraph c
    let toF_raw : CG.E → {x : K.cutGraph.GeomEdge // compOfG x = c} := fun e ↦
      ⟨K.cutGraph.toGeomEdge e.val,
          (SerreGraph.GeomEdge.lift_toGeomEdge _ _ _ e.val).trans e.property⟩
    let toF : CG.GeomEdge → {x : K.cutGraph.GeomEdge // compOfG x = c} :=
      SerreGraph.GeomEdge.lift CG toF_raw (fun e ↦ Subtype.ext (K.cutGraph.toGeomEdge_rev e.val))
    have htoF : ∀ e : CG.E, toF (CG.toGeomEdge e) = toF_raw e := fun e ↦
      SerreGraph.GeomEdge.lift_toGeomEdge CG toF_raw _ e
    have htoF_bij : Function.Bijective toF := by
      constructor
      · intro y₁ y₂ h
        obtain ⟨e₁, rfl⟩ := CG.toGeomEdge_surjective y₁
        obtain ⟨e₂, rfl⟩ := CG.toGeomEdge_surjective y₂
        rw [htoF, htoF] at h
        have hge : K.cutGraph.toGeomEdge e₁.val = K.cutGraph.toGeomEdge e₂.val :=
          congrArg Subtype.val h
        apply CG.toGeomEdge_eq_toGeomEdge_iff.mpr
        rcases K.cutGraph.toGeomEdge_eq_toGeomEdge_iff.mp hge with heq | heq
        · exact .inl (Subtype.ext heq)
        · exact .inr (Subtype.ext heq)
      · rintro ⟨x, hx⟩
        obtain ⟨e, rfl⟩ := K.cutGraph.toGeomEdge_surjective x
        have he : K.compOfV (K.cutGraph.src e) = c :=
          (SerreGraph.GeomEdge.lift_toGeomEdge _ _ _ e).symm.trans hx
        exact ⟨CG.toGeomEdge ⟨e, he⟩, (htoF ⟨e, he⟩).trans (Subtype.ext rfl)⟩
    let heqv : CG.GeomEdge ≃ {x : K.cutGraph.GeomEdge // compOfG x = c} :=
      Equiv.ofBijective toF htoF_bij
    change Nat.card CG.GeomEdge = _
    rw [Nat.card_congr heqv, Nat.card_eq_fintype_card]
    exact Fintype.card_subtype _
  have hsum_euler : ∑ c : K.CutComp, (K.compModel c).eulerChar = K.capComplex.eulerChar := by
    simp_rw [PolygonalComplex.eulerChar_def]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hV : (∑ c : K.CutComp, (Nat.card (K.compModel c).graph.V : ℤ)) =
        (Nat.card K.cutGraph.V : ℤ) := by rw [← Nat.cast_sum, hsum_V]
    have hE : (∑ c : K.CutComp, (Nat.card (K.compModel c).graph.GeomEdge : ℤ)) =
        (Nat.card K.cutGraph.GeomEdge : ℤ) := by rw [← Nat.cast_sum, hsum_E]
    have hF : (∑ c : K.CutComp, (Nat.card (K.compModel c).Face : ℤ)) =
        (Nat.card K.capComplex.Face : ℤ) := by rw [← Nat.cast_sum, hsum_F]
    rw [hV, hE, hF]; rfl
  have hle : ∑ c : K.CutComp, (K.compModel c).eulerChar ≤ ∑ _c : K.CutComp, (2 : ℤ) :=
    Finset.sum_le_sum fun c _ ↦ (K.compModel c).eulerChar_le_two (K.compModel_isClosed c)
  rw [hsum_euler, K.capComplex_eulerChar, Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, nsmul_eq_mul, mul_comm] at hle
  exact hle

end CycleCut

/-! ### Shared-Face Nonseparating Cycle Bound -/

/-- **Shared-face nonseparating cycle bound**: if `cyc` is a finite family of pairwise
vertex-disjoint simple cycles in `Φ` such that every `cyc i` shares an edge with a single face
`F₀ : Φ.Face` and no singleton `{i}` is surface-separating in `Φ`, then
`(Fintype.card ι : ℤ) ≤ 2 - Φ.eulerChar`. -/
theorem card_le_two_sub_eulerChar_of_shared_face_nonseparating
    {V : Type u} {G : SimpleGraph V} (Φ : G.SurfaceEmbedding.{u, w})
    {ι : Type*} [Fintype ι] {base : ι → V} {cyc : ∀ i, G.Walk (base i) (base i)}
    (hcyc : ∀ i, (cyc i).IsCycle)
    (hdisj : Pairwise fun i j ↦ Disjoint {v | v ∈ (cyc i).support} {v | v ∈ (cyc j).support})
    (F₀ : Φ.Face)
    (htouch : ∀ i : ι, ∃ e ∈ (cyc i).edges, e ∈ Φ.faceEdges F₀)
    (hnonsep : ∀ i : ι, ¬ Φ.IsSurfaceSeparating base cyc {i}) :
    (Fintype.card ι : ℤ) ≤ 2 - Φ.eulerChar := by
  classical
  let K : CycleCut Φ base cyc := CycleCut.build Φ hcyc hdisj
  let S := Φ.toSurfaceModel
  let c₀ : K.CutComp := K.compOfFace (.inl F₀)
  let compOfB : K.BComp → K.CutComp := fun q ↦ K.compOfFace (.inr q)
  let cycOfBComp : K.BComp → ι := fun q ↦ K.cycOfB (K.repB q)
  have hex_bComp : ∀ d : K.BDart, ∃ q : K.BComp,
      compOfB q = K.compOfV (.inr (K.bSrc d)) ∧ cycOfBComp q = K.cycOfB d := by
    intro d
    obtain ⟨⟨q, k⟩, hqk, _⟩ := K.existsUnique_capSide d
    refine ⟨q, ?_, ?_⟩
    · have hside := K.compOfFace_side (.inr q) k
      change K.compOfV (K.cutGraph.src (.inr ((K.bStep ^ (k : ℕ)) (K.repB q)))) = compOfB q at hside
      rw [← hside]
      rcases hqk with h | h
      · rw [h]; rfl
      · rw [h]
        have hrev := K.compOfV_src_eq_tgt (.inr d)
        have htgt : K.cutGraph.tgt (.inr d) = .inr (K.bSrc (K.bRev d)) := rfl
        rw [htgt] at hrev
        exact hrev.symm
    · have hk_cyc : K.cycOfB ((K.bStep ^ (k : ℕ)) (K.repB q)) = cycOfBComp q := by
        have h1 := K.cycOfB_bStep_zpow (k : ℤ) (K.repB q)
        rwa [zpow_natCast] at h1
      rcases hqk with h | h
      · rw [← hk_cyc, h]
      · rw [← hk_cyc, h, K.cycOfB_bRev]
  -- Step 1: `c₀` contains at least `Fintype.card ι` boundary components (one per `i : ι`).
  have hc₀_ge : Fintype.card ι ≤ Nat.card {q : K.BComp // compOfB q = c₀} := by
    have hex_q : ∀ i : ι, ∃ q : {q : K.BComp // compOfB q = c₀}, cycOfBComp q.val = i := by
      intro i
      obtain ⟨e, he_cyc, he_F₀⟩ := htouch i
      obtain ⟨k, hk⟩ := Φ.mem_faceEdges_iff.mp he_F₀
      have hout_eq : (S.outgoing ⟨F₀, k⟩ : G.Dart) = Φ.side F₀ k := S.outgoing_def ⟨F₀, k⟩
      have hce : (S.outgoing ⟨F₀, k⟩).edge ∈ K.ce := by
        rw [hout_eq, hk]; exact mem_cycleFamilyEdges_iff.mpr ⟨i, trivial, he_cyc⟩
      let d : K.BDart := (⟨⟨F₀, k⟩, hce⟩, false)
      have hlift : K.liftOut ⟨F₀, k⟩ = .inr d := K.liftOut_of_mem hce
      obtain ⟨q, hq_comp, hq_cyc⟩ := hex_bComp d
      have hcomp_d : compOfB q = c₀ := by
        rw [hq_comp]
        have hsrc := K.compOfFace_side (.inl F₀) k
        change K.compOfV (K.cutGraph.src (K.liftOut ⟨F₀, k⟩)) = c₀ at hsrc
        rw [hlift, K.cutGraph_src_inr] at hsrc
        exact hsrc
      have hcyc_d : cycOfBComp q = i := by
        rw [hq_cyc]
        refine K.cycOfB_eq_of_mem ?_
        have hv : (K.bDartVal d).edge = e := by
          change (S.outgoing ⟨F₀, k⟩).edge = e; rw [hout_eq]; exact hk
        exact hv ▸ he_cyc
      exact ⟨⟨q, hcomp_d⟩, hcyc_d⟩
    let _ : Fintype {q : K.BComp // compOfB q = c₀} := Fintype.ofFinite _
    let f : ι → {q : K.BComp // compOfB q = c₀} := fun i ↦ (hex_q i).choose
    have hf_inj : Function.Injective f := fun i₁ i₂ h ↦ by
      have h1 := (hex_q i₁).choose_spec
      have h2 := (hex_q i₂).choose_spec
      exact h1.symm.trans
        ((congrArg (fun x : {q : K.BComp // compOfB q = c₀} ↦ cycOfBComp x.val) h).trans h2)
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective f hf_inj
  -- Step 2: Every other component `c ≠ c₀` contains at least `2` boundary components.
  have hother_ge : ∀ c : K.CutComp, c ≠ c₀ → 2 ≤ Nat.card {q : K.BComp // compOfB q = c} := by
    intro c hcne
    let Ψ : Set Φ.Face := {f : Φ.Face | K.compOfFace (.inl f) = c}
    have hF₀_not : F₀ ∉ Ψ := fun h ↦ hcne h.symm
    have hΨ_ne : Ψ.Nonempty := by
      obtain ⟨u, rfl⟩ := Quotient.exists_rep c
      rcases u with ⟨v, hv⟩ | ⟨v, s⟩
      · obtain ⟨-, hconn, -⟩ := (S.hasSurfaceLink_iff v).mp (Φ.hasSurfaceLink v)
        obtain ⟨⟨⟨d, hd⟩⟩, -⟩ := (S.vertexLink v).connected_iff.mp hconn
        obtain ⟨cr, hcr | hcr⟩ := S.exists_outgoing_eq d
        · have hcv : S.cornerVertex cr = v := (S.src_outgoing cr).symm.trans (hcr ▸ hd)
          refine ⟨cr.1, (K.compOfFace_side (.inl cr.1) cr.2).symm.trans ?_⟩
          change K.compOfV (K.cutGraph.src (K.liftOut cr)) = K.compOfV (.inl ⟨v, hv⟩)
          rw [K.liftOut_src, K.vOfCorner_of_notMem (hcv.symm ▸ hv)]
          exact congrArg (fun x ↦ K.compOfV (.inl x)) (Subtype.ext hcv)
        · have hcv : S.cornerVertex (S.nextCorner cr) = v :=
            (S.tgt_outgoing cr).symm.trans (hcr ▸ hd)
          refine ⟨(S.nextCorner cr).1,
            (K.compOfFace_side (.inl (S.nextCorner cr).1) (S.nextCorner cr).2).symm.trans ?_⟩
          change K.compOfV (K.cutGraph.src (K.liftOut (S.nextCorner cr))) =
            K.compOfV (.inl ⟨v, hv⟩)
          rw [K.liftOut_src, K.vOfCorner_of_notMem (hcv.symm ▸ hv)]
          exact congrArg (fun x ↦ K.compOfV (.inl x)) (Subtype.ext hcv)
      · obtain ⟨⟨⟨⟨cr, hcv⟩, _⟩, _, hside⟩, _⟩ :=
          Nat.card_eq_one_iff_exists.mp (K.card_germA_side v s)
        refine ⟨cr.1, (K.compOfFace_side (.inl cr.1) cr.2).symm.trans ?_⟩
        change K.compOfV (K.cutGraph.src (K.liftOut cr)) = K.compOfV (.inr (v, s))
        rw [K.liftOut_src, K.vOfCorner_of_mem hcv, hside]
    have hc_Ψ_iff : ∀ cr : S.Corner, (cr.1 : Φ.Face) ∈ Ψ ↔ K.compOfV (K.vOfCorner cr) = c := by
      intro cr
      have hs := K.compOfFace_side (.inl cr.1) cr.2
      change K.compOfV (K.cutGraph.src (K.liftOut cr)) = K.compOfFace (.inl cr.1) at hs
      rw [K.liftOut_src] at hs
      change K.compOfFace (.inl cr.1) = c ↔ K.compOfV (K.vOfCorner cr) = c
      rw [hs]
    have hsum_sub_CE : Φ.faceSumEdges Ψ ⊆ K.ce := by
      intro e he; by_contra hnotCE
      obtain ⟨_, c₁, c₂, h1, h2, hΨ1, hΨ2⟩ := (Φ.mem_faceSumEdges_iff_exists_corners).mp he
      have hnot1 : (S.outgoing c₁).edge ∉ K.ce := h1.symm ▸ hnotCE
      have hnot2 : (S.outgoing c₂).edge ∉ K.ce := h2.symm ▸ hnotCE
      have hC1 : K.compOfV (K.vOfCorner c₁) = c := (hc_Ψ_iff c₁).mp hΨ1
      have hC2 : K.compOfV (K.vOfCorner c₂) ≠ c := fun h ↦ hΨ2 ((hc_Ψ_iff c₂).mpr h)
      have hpair : s((S.outgoing c₁).fst, (S.outgoing c₁).snd) =
          s((S.outgoing c₂).fst, (S.outgoing c₂).snd) := h1.trans h2.symm
      rcases Sym2.eq_iff.mp hpair with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have hd_eq : (S.outgoing c₁ : G.Dart) = S.outgoing c₂ := Dart.ext _ _ (Prod.ext ha hb)
        have hlift_eq : K.liftOut c₁ = K.liftOut c₂ := by
          rw [K.liftOut_of_notMem hnot1, K.liftOut_of_notMem hnot2]
          exact congrArg Sum.inl (Subtype.ext hd_eq)
        have hv_eq : K.vOfCorner c₁ = K.vOfCorner c₂ :=
          (K.liftOut_src c₁).symm.trans
            ((congrArg K.cutGraph.src hlift_eq).trans (K.liftOut_src c₂))
        exact hC2 (hv_eq ▸ hC1)
      · have hd_eq : (S.outgoing c₁ : G.Dart) = (S.outgoing c₂ : G.Dart).symm :=
          Dart.ext _ _ (Prod.ext ha hb)
        have hlift_eq : K.liftOut c₁ = K.cutGraph.rev (K.liftOut c₂) := by
          rw [K.liftOut_of_notMem hnot1, K.liftOut_of_notMem hnot2]
          exact congrArg Sum.inl (Subtype.ext hd_eq)
        have h1' : K.compOfV (K.cutGraph.src (K.liftOut c₁)) = c := (K.liftOut_src c₁).symm ▸ hC1
        rw [hlift_eq] at h1'
        have h2' : K.compOfV (K.cutGraph.src (K.liftOut c₂)) = c :=
          (K.compOfV_src_eq_tgt (K.liftOut c₂)).trans h1'
        exact hC2 ((K.liftOut_src c₂) ▸ h2')
    have hcycle_const : ∀ (i : ι) (e₁ e₂ : Sym2 V),
        e₁ ∈ (cyc i).edges → e₂ ∈ (cyc i).edges →
        (e₁ ∈ Φ.faceSumEdges Ψ ↔ e₂ ∈ Φ.faceSumEdges Ψ) := by
      have hedge_vert_iff : ∀ (i : ι) (e : Sym2 V) (he : e ∈ (cyc i).edges) (v : V) (hv : v ∈ e),
          let hvCV : v ∈ K.cv :=
            mem_cycleFamilyVertices_iff.mpr ⟨i, trivial, (cyc i).mem_support_of_mem_edges he hv⟩
          e ∈ Φ.faceSumEdges Ψ ↔
            ¬ (K.compOfV (.inr (⟨v, hvCV⟩, false)) = c ↔
               K.compOfV (.inr (⟨v, hvCV⟩, true)) = c) := by
        intro i e he v hv hvCV
        have heG : e ∈ G.edgeSet := Walk.edges_subset_edgeSet (cyc i) he
        obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hv
        have hadj : G.Adj v w := G.mem_edgeSet.mp heG
        let d : G.Dart := ⟨(v, w), hadj⟩
        have hd_CE : d.edge ∈ K.ce := mem_cycleFamilyEdges_iff.mpr ⟨i, trivial, he⟩
        have hex_side : ∀ s : Bool, ∃ cr : S.Corner,
            (S.outgoing cr).edge = s(v, w) ∧
            ((cr.1 : Φ.Face) ∈ Ψ ↔ K.compOfV (.inr (⟨v, hvCV⟩, s)) = c) := by
          intro s
          have hcard1 : Nat.card {e' : (S.vertexLink v).E //
              (S.vertexLink v).src e' = ⟨d, rfl⟩ ∧ K.side ⟨v, hvCV⟩ e'.1 = s} = 1 := by
            rcases K.germ_eq_or ⟨v, hvCV⟩ d rfl hd_CE with hA | hB
            · have hEq : (⟨d, rfl⟩ : (S.vertexLink v).V) = K.germA ⟨v, hvCV⟩ := Subtype.ext hA
              rw [hEq]; exact K.card_germA_side ⟨v, hvCV⟩ s
            · have hEq : (⟨d, rfl⟩ : (S.vertexLink v).V) = K.germB ⟨v, hvCV⟩ := Subtype.ext hB
              rw [hEq]; exact K.card_germB_side ⟨v, hvCV⟩ s
          obtain ⟨⟨⟨⟨cr, hcr⟩, false | true⟩, hsrc, hside⟩, _⟩ :=
            Nat.card_eq_one_iff_exists.mp hcard1
          · refine ⟨S.prevCorner cr, ?_, ?_⟩
            · have h1 : (S.incoming cr : G.Dart).symm = d :=
                (S.vertexLink_src_false ⟨cr, hcr⟩).symm.trans (congrArg Subtype.val hsrc)
              let di : G.Dart := S.incoming cr
              have hinc : (S.outgoing (S.prevCorner cr) : G.Dart) = di :=
                (S.incoming_eq_outgoing_prevCorner cr).symm
              rw [hinc, ← di.edge_symm]; exact congrArg Dart.edge h1
            · rw [S.prevCorner_fst, hc_Ψ_iff cr, K.vOfCorner_of_mem (v := ⟨v, hvCV⟩) hcr, hside]
          · refine ⟨cr, ?_, ?_⟩
            · exact congrArg Dart.edge
                ((S.vertexLink_src_true ⟨cr, hcr⟩).symm.trans (congrArg Subtype.val hsrc))
            · rw [hc_Ψ_iff cr, K.vOfCorner_of_mem (v := ⟨v, hvCV⟩) hcr, hside]
        obtain ⟨cF, hcF_e, hcF_iff⟩ := hex_side false
        obtain ⟨cT, hcT_e, hcT_iff⟩ := hex_side true
        have hall_c : ∀ cr : S.Corner, (S.outgoing cr).edge = s(v, w) →
            ((cr.1 : Φ.Face) ∈ Ψ ↔ K.compOfV (.inr (⟨v, hvCV⟩, false)) = c) ∨
            ((cr.1 : Φ.Face) ∈ Ψ ↔ K.compOfV (.inr (⟨v, hvCV⟩, true)) = c) := by
          intro cr hcr
          rcases Sym2.eq_iff.mp hcr with ⟨h1, _⟩ | ⟨_, h2⟩
          · have hcv : S.cornerVertex cr = v := (S.src_outgoing cr).symm.trans h1
            rw [hc_Ψ_iff cr, K.vOfCorner_of_mem (v := ⟨v, hvCV⟩) hcv]
            cases K.side ⟨v, hvCV⟩ ⟨cr, hcv⟩
            · exact .inl Iff.rfl
            · exact .inr Iff.rfl
          · have hnc : S.cornerVertex (S.nextCorner cr) = v := (S.tgt_outgoing cr).symm.trans h2
            rw [← S.nextCorner_fst cr, hc_Ψ_iff (S.nextCorner cr),
              K.vOfCorner_of_mem (v := ⟨v, hvCV⟩) hnc]
            cases K.side ⟨v, hvCV⟩ ⟨S.nextCorner cr, hnc⟩
            · exact .inl Iff.rfl
            · exact .inr Iff.rfl
        rw [Φ.mem_faceSumEdges_iff_exists_corners]
        constructor
        · rintro ⟨_, c₁, c₂, h1, h2, hΨ1, hΨ2⟩ hsame
          rcases hall_c c₁ h1 with ha | ha <;> rcases hall_c c₂ h2 with hb | hb
          · exact hΨ2 (hb.mpr (ha.mp hΨ1))
          · exact hΨ2 (hb.mpr (hsame.mp (ha.mp hΨ1)))
          · exact hΨ2 (hb.mpr (hsame.mpr (ha.mp hΨ1)))
          · exact hΨ2 (hb.mpr (ha.mp hΨ1))
        · intro hdiff; refine ⟨heG, ?_⟩
          by_cases hF : K.compOfV (.inr (⟨v, hvCV⟩, false)) = c
          · have hT : K.compOfV (.inr (⟨v, hvCV⟩, true)) ≠ c :=
              fun h ↦ hdiff ⟨fun _ ↦ h, fun _ ↦ hF⟩
            exact ⟨cF, cT, hcF_e, hcT_e, hcF_iff.mpr hF, mt hcT_iff.mp hT⟩
          · have hT : K.compOfV (.inr (⟨v, hvCV⟩, true)) = c := by
              by_contra hT; exact hdiff ⟨fun h ↦ (hF h).elim, fun h ↦ (hT h).elim⟩
            exact ⟨cT, cF, hcT_e, hcF_e, hcT_iff.mpr hT, mt hcF_iff.mp hF⟩
      intro i e₁ e₂ he₁ he₂
      have hlen_d : (cyc i).darts.length = (cyc i).length := Walk.length_darts (cyc i)
      have hlen_pos : 0 < (cyc i).length := by have := (K.isCycle i).three_le_length; omega
      have hstep_m : ∀ (m : ℕ) (hm : m < (cyc i).length),
          ((cyc i).darts[0]'(by omega)).edge ∈ Φ.faceSumEdges Ψ ↔
            ((cyc i).darts[m]'(by omega)).edge ∈ Φ.faceSumEdges Ψ := by
        intro m; induction m with
        | zero => intro _; exact Iff.rfl
        | succ m ih =>
          intro hm; refine (ih (by omega)).trans ?_
          set w := (cyc i).getVert (m + 1)
          have hw1 : w ∈ ((cyc i).darts[m]'(by omega)).edge := by
            have hsnd : ((cyc i).darts[m]'(by omega)).snd = w :=
              congrArg (fun d : G.Dart ↦ d.snd) (Walk.darts_getElem_eq_getVert m (by omega))
            rw [← hsnd]; exact Sym2.mem_mk_right _ _
          have hw2 : w ∈ ((cyc i).darts[m + 1]'(by omega)).edge := by
            have hfst : ((cyc i).darts[m + 1]'(by omega)).fst = w :=
              congrArg (fun d : G.Dart ↦ d.fst) (Walk.darts_getElem_eq_getVert (m + 1) (by omega))
            rw [← hfst]; exact Sym2.mem_mk_left _ _
          have hm1 : ((cyc i).darts[m]'(by omega)).edge ∈ (cyc i).edges := by
            rw [Walk.edges, List.mem_map]; exact ⟨_, List.getElem_mem _, rfl⟩
          have hm2 : ((cyc i).darts[m + 1]'(by omega)).edge ∈ (cyc i).edges := by
            rw [Walk.edges, List.mem_map]; exact ⟨_, List.getElem_mem _, rfl⟩
          exact (hedge_vert_iff i _ hm1 w hw1).trans (hedge_vert_iff i _ hm2 w hw2).symm
      rw [Walk.edges, List.mem_map] at he₁ he₂
      obtain ⟨d₁', hd₁', rfl⟩ := he₁; obtain ⟨d₂', hd₂', rfl⟩ := he₂
      obtain ⟨m₁, hm₁, rfl⟩ := List.mem_iff_getElem.mp hd₁'
      obtain ⟨m₂, hm₂, rfl⟩ := List.mem_iff_getElem.mp hd₂'
      exact (hstep_m m₁ (by omega)).symm.trans (hstep_m m₂ (by omega))
    let S_sep : Set ι := {i : ι | ∃ e ∈ (cyc i).edges, e ∈ Φ.faceSumEdges Ψ}
    have hsum_eq : Φ.faceSumEdges Ψ = cycleFamilyEdges base cyc S_sep := by
      ext e; constructor
      · intro he
        obtain ⟨i, _, hi⟩ := mem_cycleFamilyEdges_iff.mp (hsum_sub_CE he)
        exact mem_cycleFamilyEdges_iff.mpr ⟨i, ⟨e, hi, he⟩, hi⟩
      · intro he
        obtain ⟨i, ⟨e', he', he'_sum⟩, hi⟩ := mem_cycleFamilyEdges_iff.mp he
        exact (hcycle_const i e' e he' hi).mp he'_sum
    have hS_ne : S_sep.Nonempty := by
      have hne_empty : Φ.faceSumEdges Ψ ≠ ∅ := fun h ↦ by
        rcases (Φ.faceSumEdges_eq_empty_iff Ψ).mp h with h | h
        · exact hΨ_ne.ne_empty h
        · exact hF₀_not (h ▸ trivial)
      obtain ⟨e, he⟩ := Set.ne_empty_iff_nonempty.mp hne_empty
      rw [hsum_eq] at he
      obtain ⟨i, hi, _⟩ := mem_cycleFamilyEdges_iff.mp he
      exact ⟨i, hi⟩
    obtain ⟨i₁, hi₁⟩ := hS_ne
    have hex_i₂ : ∃ i₂ ∈ S_sep, i₂ ≠ i₁ := by
      by_contra hnone; push Not at hnone
      have hS_eq : S_sep = {i₁} := Set.ext fun i ↦
        ⟨fun hi ↦ hnone i hi, fun hi ↦ hi ▸ hi₁⟩
      exact hnonsep i₁ ((Φ.isSurfaceSeparating_iff base cyc {i₁}).mpr
        ⟨Set.singleton_nonempty i₁, Ψ, hS_eq ▸ hsum_eq⟩)
    obtain ⟨i₂, hi₂, hi₂_ne⟩ := hex_i₂
    have hex_q_of_mem : ∀ i ∈ S_sep, ∃ q : {q : K.BComp // compOfB q = c}, cycOfBComp q.val =
        i := by
      intro i ⟨e, he_cyc, he_sum⟩
      obtain ⟨_, c₁, _, h1, _, hΨ1, _⟩ := (Φ.mem_faceSumEdges_iff_exists_corners).mp he_sum
      have hce : (S.outgoing c₁).edge ∈ K.ce :=
        h1.symm ▸ mem_cycleFamilyEdges_iff.mpr ⟨i, trivial, he_cyc⟩
      let d : K.BDart := (⟨c₁, hce⟩, false)
      have hlift : K.liftOut c₁ = .inr d := K.liftOut_of_mem hce
      obtain ⟨q, hq_comp, hq_cyc⟩ := hex_bComp d
      have hcomp_d : compOfB q = c := by
        rw [hq_comp]
        have hsrc := (hc_Ψ_iff c₁).mp hΨ1
        rw [← K.liftOut_src c₁, hlift, K.cutGraph_src_inr] at hsrc
        exact hsrc
      have hcyc_d : cycOfBComp q = i := by
        rw [hq_cyc]
        refine K.cycOfB_eq_of_mem ?_
        have hv : (K.bDartVal d).edge = e := h1
        exact hv ▸ he_cyc
      exact ⟨⟨q, hcomp_d⟩, hcyc_d⟩
    obtain ⟨q₁, hq₁⟩ := hex_q_of_mem i₁ hi₁
    obtain ⟨q₂, hq₂⟩ := hex_q_of_mem i₂ hi₂
    have hq_ne : q₁ ≠ q₂ := fun h ↦
      hi₂_ne (hq₂.symm.trans ((congrArg (fun x ↦ cycOfBComp x.val) h.symm).trans hq₁))
    let _ : Fintype {q : K.BComp // compOfB q = c} := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card]
    have hpair : ({q₁, q₂} : Finset {q : K.BComp // compOfB q = c}).card = 2 :=
      Finset.card_pair hq_ne
    exact hpair ▸ Finset.card_le_univ _
  -- Step 3: Sum boundary components across all `c : K.CutComp` and combine with Euler bound.
  let _ : Fintype K.CutComp := Fintype.ofFinite K.CutComp
  let _ : Fintype K.BComp := Fintype.ofFinite K.BComp
  have hsum_B : ∑ c : K.CutComp, Nat.card {q : K.BComp // compOfB q = c} = Nat.card K.BComp := by
    have h1 := Finset.card_eq_sum_card_fiberwise (f := compOfB)
      (s := (Finset.univ : Finset K.BComp)) (t := (Finset.univ : Finset K.CutComp))
      (fun _ _ ↦ Finset.mem_univ _)
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ, h1]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Nat.card_eq_fintype_card]; exact Fintype.card_subtype _
  have hsplit := Finset.add_sum_erase (s := (Finset.univ : Finset K.CutComp))
    (f := fun c ↦ Nat.card {q : K.BComp // compOfB q = c}) (Finset.mem_univ c₀)
  have herase_ge : 2 * (Nat.card K.CutComp - 1) ≤
      ∑ c ∈ Finset.univ.erase c₀, Nat.card {q : K.BComp // compOfB q = c} := by
    calc 2 * (Nat.card K.CutComp - 1)
        = ∑ _c ∈ Finset.univ.erase c₀, 2 := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ c₀), Finset.card_univ,
            ← Nat.card_eq_fintype_card, smul_eq_mul, mul_comm]
      _ ≤ ∑ c ∈ Finset.univ.erase c₀, Nat.card {q : K.BComp // compOfB q = c} :=
          Finset.sum_le_sum fun c hc ↦ hother_ge c (Finset.mem_erase.mp hc).1
  have hB_ge : Fintype.card ι + 2 * (Nat.card K.CutComp - 1) ≤ Nat.card K.BComp := by omega
  have hComp_pos : 1 ≤ Nat.card K.CutComp := by
    rw [Nat.card_eq_fintype_card]; exact Fintype.card_pos_iff.mpr ⟨c₀⟩
  have heuler := K.eulerChar_add_natCard_BComp_le_two_mul_natCard_CutComp
  omega

end SimpleGraph.SurfaceEmbedding
