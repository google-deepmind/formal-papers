module

public import PaperLib.Topology.SurfaceMappingClass.WalkHomotopy
public import TauCeti.Combinatorics.Graph.Serre.Aut
public import TauCeti.Combinatorics.PolygonalComplex.Basic

import Mathlib.GroupTheory.Torsion

/-!
# Combinatorial Homotopy, Edge-Path Groupoid, Cellular Actions, and Commuting-Generator Fibers

Combinatorial path homotopy for `TauCeti.PolygonalComplex`, its edge-path `CategoryTheory.Groupoid`
and fundamental group, equivalence with `SimpleGraph.IsRelSimplyConnected`, cellular $1$-skeleton
maps (`OneSkeletonMap`), cellular group actions (`CellularAction`) with the orbit-permutation
stabilizer exact sequence and torsion-free freeness theorem, commuting-generator vertical fiber
contraction, and nontrivial digon/circle witnesses.

## Main declarations

- Homotopy: `serrePath_eq_of_darts_eq`, `dartPath`, `darts_dartPath`, `dartPath_rev`,
  `faceBase`, `faceBoundary`, `darts_faceBoundary`, `PathHomotopic`, `pathSetoid`,
  `polygonalComplexOfPaths`, `polygonalComplexOfPaths_graph`, `polygonalComplexOfPaths_face`,
  `polygonalComplexOfPaths_sides`, `faceBase_polygonalComplexOfPaths`,
  `faceBoundary_polygonalComplexOfPaths`, `polygonalComplexOfPaths_pathHomotopic_nil`.
- Groupoid: `PathGroupoid`, `PathClass`, `instGroupoidPathGroupoid`, `FundamentalGroup`,
  `instGroupFundamentalGroup`, `IsPathConnected`, `IsSimplyConnected`,
  `isSimplyConnected_iff_nonempty_and_unique_hom`, `isSimplyConnected_of_connected_basepoint`,
  `subsingleton_fundamentalGroup_of_isSimplyConnected`,
  `isSimplyConnected_iff_connected_and_forall_subsingleton_fundamentalGroup`.
- `SimpleGraph` bridge: `ofSimpleGraph`, `pathHomotopic_ofSimpleGraph_iff`,
  `isSimplyConnected_ofSimpleGraph_iff`.
- Cellular maps & actions: `OneSkeletonMap`, `OneSkeletonMap.mapPath`,
  `OneSkeletonMap.IsVerticalPath`, `Cell`, `cellVertices`, `CellularAction`,
  `CellularAction.orbitPermHom`, `CellularAction.exact_cellPointStabilizer_orbitPerm`,
  `CellularAction.finite_stabilizer_of_finite_vert_stabilizers`,
  `CellularAction.isCancelSMul_of_finite_vert_stabilizers`.
- Commuting generators: `CommutingLatticeAction`, `wordExponent`, `CommutingLatticeAction.wordPath`,
  `CommutingLatticeAction.wordPath_homotopic_nil_of_wordExponent_eq_zero`.
- Witnesses: `digonComplex`, `isSimplyConnected_digonComplex`, `circleComplex`,
  `isPathConnected_circleComplex`, `not_isSimplyConnected_circleComplex`.
-/

@[expose] public section

universe u v w

namespace TauCeti.SerreGraph.Aut
/-- Action of a Serre graph automorphism on a geometric edge represented by a dart. -/
@[grind =] theorem smul_toGeomEdge_homotopy {Γ : SerreGraph.{u, v}} (φ : Γ.Aut) (e : Γ.E) :
    φ • Γ.toGeomEdge e = Γ.toGeomEdge (φ • e) := smul_toGeomEdge φ e
end TauCeti.SerreGraph.Aut

namespace TauCeti.PolygonalComplex

/-! ### 1. Face Boundary Paths and Combinatorial Path Homotopy -/

section Homotopy
/-- Two paths in a Serre graph with the same endpoints and equal dart lists are equal. -/
theorem serrePath_eq_of_darts_eq {Γ : SerreGraph.{u, v}} {a b : Γ.V} {p q : Γ.Path a b}
    (h : SerreGraph.Path.darts Γ p = SerreGraph.Path.darts Γ q) : p = q := by
  match p, q with
  | .nil, .nil => rfl
  | .nil, .cons _ _ | .cons _ _, .nil => exact absurd (congrArg List.length h) (by simp)
  | .cons p e₁, .cons q e₂ =>
      rw [SerreGraph.Path.darts_cons, SerreGraph.Path.darts_cons] at h
      have he' : e₁.val = e₂.val := List.singleton_inj.mp (List.append_inj_right' h rfl)
      have hb := e₁.property.1.symm.trans ((congrArg Γ.src he').trans e₂.property.1)
      subst hb; rw [serrePath_eq_of_darts_eq (List.append_inj_left' h rfl), Subtype.ext he']

variable (C : PolygonalComplex.{u, v, w})

/-- A single dart `e` of `C` with explicit endpoint proofs as a one-step path. -/
def dartPath (e : C.graph.E) {a b : C.graph.V}
    (hs : C.graph.src e = a) (ht : C.graph.tgt e = b) : C.graph.Path a b :=
  Quiver.Hom.toPath (⟨e, hs, ht⟩ : @Quiver.Hom C.graph.V C.graph.toQuiver a b)

/-- The dart list of a single-dart path `C.dartPath e hs ht` is `[e]`. -/
@[simp, grind =] theorem darts_dartPath (e : C.graph.E) {a b : C.graph.V}
    (hs : C.graph.src e = a) (ht : C.graph.tgt e = b) :
    SerreGraph.Path.darts C.graph (C.dartPath e hs ht) = [e] :=
  SerreGraph.Path.darts_toPath C.graph ⟨e, hs, ht⟩

/-- Reversing a single-dart path coincides with the single-dart path of the reversed dart. -/
theorem dartPath_rev (e : C.graph.E) :
    (C.dartPath (C.graph.rev e) rfl rfl).cast (C.graph.src_rev e) (C.graph.tgt_rev e) =
      (C.dartPath e rfl rfl).reverse :=
  serrePath_eq_of_darts_eq <| by
    rw [SerreGraph.Path.darts_cast, darts_dartPath, SerreGraph.Path.darts_reverse, darts_dartPath]
    rfl

/-- The base vertex of a face `f`, namely the source of its `0`-th attaching side. -/
def faceBase (f : C.Face) : C.graph.V := C.graph.src (C.side f ⟨0, C.sides_pos f⟩)

/-- Definitional unfolding of `faceBase`. -/
theorem faceBase_def (f : C.Face) :
    C.faceBase f = C.graph.src (C.side f ⟨0, C.sides_pos f⟩) := rfl

/-- Vertex at step `k` along the boundary of face `f`, closing at `faceBase f`. -/
def faceVertex (f : C.Face) (k : ℕ) : C.graph.V :=
  if h : k < C.sides f then C.graph.src (C.side f ⟨k, h⟩) else C.faceBase f

private theorem finRotate_val_eq {n k : ℕ} (hk : k < n) :
    (finRotate n ⟨k, hk⟩).val = if k + 1 < n then k + 1 else 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  by_cases h1 : k + 1 < m + 1
  · rw [ite_eq_left h1, finRotate_of_lt (by omega)]
  · obtain rfl : k = m := by omega
    rw [ite_eq_right h1, finRotate_last']

/-- The target of side `k` of face `f` is `faceVertex f (k + 1)`. -/
theorem faceVertex_tgt (f : C.Face) {k : ℕ} (hk : k < C.sides f) :
    C.graph.tgt (C.side f ⟨k, hk⟩) = C.faceVertex f (k + 1) := by
  rw [C.tgt_side f ⟨k, hk⟩]; have hr := finRotate_val_eq hk; by_cases h1 : k + 1 < C.sides f
  · rw [ite_eq_left h1] at hr
    rw [show finRotate _ ⟨k, hk⟩ = ⟨k + 1, h1⟩ from Fin.ext hr, faceVertex, dite_eq_left h1]
  · rw [ite_eq_right h1] at hr
    rw [show finRotate _ ⟨k, hk⟩ = ⟨0, C.sides_pos f⟩ from Fin.ext hr,
      faceVertex, dite_eq_right h1, faceBase]

/-- Initial segment of the boundary path of face `f` traversing its first `k` sides. -/
def facePrefix (f : C.Face) :
    (k : ℕ) → (hk : k ≤ C.sides f) → C.graph.Path (C.faceVertex f 0) (C.faceVertex f k)
  | 0, _ => .nil
  | k + 1, hk => (facePrefix f k (Nat.le_of_succ_le hk)).cons
      ⟨C.side f ⟨k, hk⟩, by rw [faceVertex, dite_eq_left (Nat.lt_of_succ_le hk)],
        C.faceVertex_tgt f hk⟩

private theorem darts_facePrefix (f : C.Face) : ∀ (k : ℕ) (hk : k ≤ C.sides f),
    SerreGraph.Path.darts C.graph (C.facePrefix f k hk) =
      List.ofFn (fun i : Fin k ↦ C.side f ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩)
  | 0, _ => by simp [facePrefix]
  | k + 1, hk => by
      simp only [facePrefix, SerreGraph.Path.darts_cons,
        darts_facePrefix f k (Nat.le_of_succ_le hk), List.ofFn_succ', List.concat_eq_append]; rfl

/-- The closed boundary path of a face `f`, traversing its attaching sides in cyclic order. -/
def faceBoundary (f : C.Face) : C.graph.Path (C.faceBase f) (C.faceBase f) :=
  (C.facePrefix f (C.sides f) le_rfl).cast
    (by simp [faceVertex, C.sides_pos f, faceBase]) (by simp [faceVertex])

/-- The darts traversed by `faceBoundary f` are exactly `List.ofFn (C.side f)`. -/
@[simp, grind =] theorem darts_faceBoundary (f : C.Face) :
    SerreGraph.Path.darts C.graph (C.faceBoundary f) = List.ofFn (C.side f) := by
  simp only [faceBoundary, SerreGraph.Path.darts_cast, C.darts_facePrefix f (C.sides f) le_rfl]

/-- The length of the boundary path of a face `f` equals `C.sides f`. -/
@[simp] theorem length_faceBoundary (f : C.Face) : (C.faceBoundary f).length = C.sides f := by
  rw [← SerreGraph.Path.length_darts, darts_faceBoundary, List.length_ofFn]

/-- Combinatorial path homotopy in `C`, generated by backtrack and face-boundary cancellation. -/
inductive PathHomotopic : ∀ {u v : C.graph.V}, C.graph.Path u v → C.graph.Path u v → Prop
  /-- Reflexivity. -/
  | refl {u v : C.graph.V} (p : C.graph.Path u v) : PathHomotopic p p
  /-- Symmetry. -/
  | symm {u v : C.graph.V} {p q : C.graph.Path u v} : PathHomotopic p q → PathHomotopic q p
  /-- Transitivity. -/
  | trans {u v : C.graph.V} {p q r : C.graph.Path u v} :
      PathHomotopic p q → PathHomotopic q r → PathHomotopic p r
  /-- Cancelling a dart followed immediately by its reverse inside a path. -/
  | cancel_backtrack {u x y v : C.graph.V} (p : C.graph.Path u x)
      (e : @Quiver.Hom C.graph.V C.graph.toQuiver x y) (q : C.graph.Path x v) :
      PathHomotopic (((p.cons e).cons (Quiver.reverse e)).comp q) (p.comp q)
  /-- Cancelling the boundary path of a face `f` inside a path. -/
  | cancel_face {u v : C.graph.V} (f : C.Face)
      (p : C.graph.Path u (C.faceBase f)) (q : C.graph.Path (C.faceBase f) v) :
      PathHomotopic ((p.comp (C.faceBoundary f)).comp q) (p.comp q)

variable {C}
/-- Prepending a fixed path preserves `PathHomotopic`. -/
theorem PathHomotopic.comp_left {s u v : C.graph.V} (r : C.graph.Path s u)
    {p q : C.graph.Path u v} (h : C.PathHomotopic p q) : C.PathHomotopic (r.comp p) (r.comp q) := by
  induction h with
  | refl _ => exact .refl _ | symm _ ih => exact ih.symm | trans _ _ h₁ h₂ => exact h₁.trans h₂
  | cancel_backtrack p e q =>
      simp only [← Quiver.Path.comp_assoc]; exact .cancel_backtrack (r.comp p) e q
  | cancel_face f p q => simp only [← Quiver.Path.comp_assoc]; exact .cancel_face f (r.comp p) q

/-- Appending a fixed path preserves `PathHomotopic`. -/
theorem PathHomotopic.comp_right {u v t : C.graph.V} {p q : C.graph.Path u v}
    (h : C.PathHomotopic p q) (r : C.graph.Path v t) : C.PathHomotopic (p.comp r) (q.comp r) := by
  induction h with
  | refl _ => exact .refl _ | symm _ ih => exact (ih r).symm
  | trans _ _ h₁ h₂ => exact (h₁ r).trans (h₂ r)
  | cancel_backtrack p e q =>
      simp only [Quiver.Path.comp_assoc]; exact .cancel_backtrack p e (q.comp r)
  | cancel_face f p q =>
      rw [Quiver.Path.comp_assoc (p.comp _) q r, Quiver.Path.comp_assoc p q r]
      exact .cancel_face f p (q.comp r)

/-- Concatenation respects `PathHomotopic` in both arguments. -/
theorem PathHomotopic.comp {u v t : C.graph.V} {p₁ p₂ : C.graph.Path u v}
    {q₁ q₂ : C.graph.Path v t} (hp : C.PathHomotopic p₁ p₂) (hq : C.PathHomotopic q₁ q₂) :
    C.PathHomotopic (p₁.comp q₁) (p₂.comp q₂) := (hp.comp_right q₁).trans (hq.comp_left p₂)

/-- Every path concatenated with its reverse is null-homotopic via backtrack cancellation. -/
theorem PathHomotopic.comp_reverse_self {u v : C.graph.V} (p : C.graph.Path u v) :
    C.PathHomotopic (p.comp p.reverse) .nil := by
  induction p with
  | nil => exact .refl .nil
  | cons p e ih =>
      rw [Quiver.Path.reverse, ← Quiver.Path.comp_assoc, Quiver.Path.comp_toPath_eq_cons]
      exact (PathHomotopic.cancel_backtrack p e p.reverse).trans ih

/-- Every path's reverse concatenated with itself is null-homotopic via backtrack cancellation. -/
theorem PathHomotopic.reverse_comp_self {u v : C.graph.V} (p : C.graph.Path u v) :
    C.PathHomotopic (p.reverse.comp p) .nil := by
  simpa only [Quiver.Path.reverse_reverse] using PathHomotopic.comp_reverse_self (C := C) p.reverse

/-- Reversing paths preserves `PathHomotopic`. -/
theorem PathHomotopic.reverse {u v : C.graph.V} {p q : C.graph.Path u v}
    (h : C.PathHomotopic p q) : C.PathHomotopic p.reverse q.reverse := by
  refine (by simpa only [Quiver.Path.comp_nil] using
    (PathHomotopic.comp_reverse_self (C := C) q).symm.comp_left p.reverse :
    C.PathHomotopic p.reverse (p.reverse.comp (q.comp q.reverse))).trans
    (((h.symm.comp_right q.reverse).comp_left p.reverse).trans ?_)
  rw [← Quiver.Path.comp_assoc]
  simpa only [Quiver.Path.nil_comp] using (PathHomotopic.reverse_comp_self (C := C) p).comp_right _

/-- Every face boundary path is null-homotopic. -/
theorem PathHomotopic.face_boundary (f : C.Face) : C.PathHomotopic (C.faceBoundary f) .nil := by
  simpa only [Quiver.Path.nil_comp, Quiver.Path.comp_nil] using
    PathHomotopic.cancel_face (C := C) f .nil .nil

/-- Cyclic-shift invariance of null-homotopy: `p.comp q ~ .nil` implies `q.comp p ~ .nil`. -/
theorem PathHomotopic.nil_of_comp_swap {u v : C.graph.V} {p : C.graph.Path u v}
    {q : C.graph.Path v u} (h : C.PathHomotopic (p.comp q) .nil) :
    C.PathHomotopic (q.comp p) .nil := by
  refine (by simpa only [Quiver.Path.nil_comp] using
    (PathHomotopic.reverse_comp_self (C := C) p).symm.comp_right (q.comp p) :
    C.PathHomotopic (q.comp p) ((p.reverse.comp p).comp (q.comp p))).trans
    (PathHomotopic.trans ?_ (PathHomotopic.reverse_comp_self p))
  rw [Quiver.Path.comp_assoc, ← Quiver.Path.comp_assoc p q p]
  simpa only [Quiver.Path.nil_comp] using (h.comp_right p).comp_left p.reverse

/-- Endpoint casts preserve `PathHomotopic`. -/
theorem PathHomotopic.cast {u v u' v' : C.graph.V} (hu : u = u') (hv : v = v')
    {p q : C.graph.Path u v} (h : C.PathHomotopic p q) :
    C.PathHomotopic (p.cast hu hv) (q.cast hu hv) := by subst hu hv; exact h

/-- Setoid of paths from `u` to `v` modulo combinatorial path homotopy in `C`. -/
def pathSetoid (C : PolygonalComplex.{u, v, w}) (u v : C.graph.V) : Setoid (C.graph.Path u v) :=
  ⟨C.PathHomotopic, .refl, .symm, .trans⟩
end Homotopy

section PolygonalOfPaths
private theorem darts_head_src {Γ : SerreGraph.{u, v}} {a b : Γ.V} (p : Γ.Path a b)
    (hp : 0 < (SerreGraph.Path.darts Γ p).length) :
    Γ.src ((SerreGraph.Path.darts Γ p)[0]'hp) = a :=
  SerreGraph.Path.src_eq_of_mem_head?_darts Γ p (by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hp]; rfl)

private theorem darts_last_tgt {Γ : SerreGraph.{u, v}} {a b : Γ.V} (p : Γ.Path a b)
    (hp : 0 < (SerreGraph.Path.darts Γ p).length) :
    Γ.tgt ((SerreGraph.Path.darts Γ p)[(SerreGraph.Path.darts Γ p).length - 1]'(by omega)) = b :=
  SerreGraph.Path.tgt_eq_of_mem_getLast?_darts Γ p (by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]; rfl)

private theorem darts_adj_tgt_eq_src {Γ : SerreGraph.{u, v}} {a b : Γ.V} (p : Γ.Path a b) :
    ∀ (i : ℕ) (h1 : i + 1 < (SerreGraph.Path.darts Γ p).length),
      Γ.tgt ((SerreGraph.Path.darts Γ p)[i]'(by omega)) =
        Γ.src ((SerreGraph.Path.darts Γ p)[i + 1]'h1) := by
  induction p with
  | nil => intro _ h1; simp at h1
  | cons p e ih =>
      intro i h1
      have hlen : (SerreGraph.Path.darts Γ (p.cons e)).length =
          (SerreGraph.Path.darts Γ p).length + 1 := by simp [SerreGraph.Path.darts_cons]
      by_cases hi : i + 1 < (SerreGraph.Path.darts Γ p).length
      · simp only [SerreGraph.Path.darts_cons]
        rw [List.getElem_append_left (by omega), List.getElem_append_left hi]; exact ih i hi
      · have hieq : i = (SerreGraph.Path.darts Γ p).length - 1 := by omega
        simp only [SerreGraph.Path.darts_cons]
        rw [List.getElem_append_left (by omega),
          List.getElem_append_right (by omega : (SerreGraph.Path.darts Γ p).length ≤ i + 1)]
        simp only [hieq, show (SerreGraph.Path.darts Γ p).length - 1 + 1 -
          (SerreGraph.Path.darts Γ p).length = 0 by omega, List.getElem_cons_zero]
        exact (darts_last_tgt p (by omega)).trans e.property.1.symm

/-- Construct a `PolygonalComplex` from a `SerreGraph` and a family of positive-length closed
boundary paths. -/
def polygonalComplexOfPaths (Γ : SerreGraph.{u, v}) (Face : Type w) (base : Face → Γ.V)
    (bdry : ∀ f : Face, Γ.Path (base f) (base f))
    (hpos : ∀ f : Face, 0 < (bdry f).length) : PolygonalComplex.{u, v, w} where
  graph := Γ
  Face := Face
  sides f := (bdry f).length
  sides_pos f := hpos f
  side f i := (SerreGraph.Path.darts Γ (bdry f))[i.val]'(by
    rw [SerreGraph.Path.length_darts]; exact i.isLt)
  tgt_side f i := by
    have hlen : (SerreGraph.Path.darts Γ (bdry f)).length = (bdry f).length :=
      SerreGraph.Path.length_darts Γ (bdry f)
    have hrot := finRotate_val_eq i.isLt
    by_cases h1 : i.val + 1 < (bdry f).length
    · rw [ite_eq_left h1] at hrot
      rw [show finRotate _ i = ⟨i.val + 1, h1⟩ from Fin.ext hrot]
      exact darts_adj_tgt_eq_src (bdry f) i.val (by omega)
    · rw [ite_eq_right h1] at hrot
      rw [show finRotate _ i = ⟨0, hpos f⟩ from Fin.ext hrot]
      have hi : i.val = (SerreGraph.Path.darts Γ (bdry f)).length - 1 := by omega
      simp only [hi]
      exact (darts_last_tgt (bdry f) (by omega)).trans (darts_head_src (bdry f) (by omega)).symm

/-- The $1$-skeleton of `polygonalComplexOfPaths` is the given Serre graph `Γ`. -/
@[simp] theorem polygonalComplexOfPaths_graph (Γ : SerreGraph.{u, v}) (Face : Type w)
    (base : Face → Γ.V) (bdry : ∀ f : Face, Γ.Path (base f) (base f))
    (hpos : ∀ f : Face, 0 < (bdry f).length) :
    (polygonalComplexOfPaths Γ Face base bdry hpos).graph = Γ := rfl

/-- The face index type of `polygonalComplexOfPaths` is `Face`. -/
@[simp] theorem polygonalComplexOfPaths_face (Γ : SerreGraph.{u, v}) (Face : Type w)
    (base : Face → Γ.V) (bdry : ∀ f : Face, Γ.Path (base f) (base f))
    (hpos : ∀ f : Face, 0 < (bdry f).length) :
    (polygonalComplexOfPaths Γ Face base bdry hpos).Face = Face := rfl

/-- The number of sides of face `f` in `polygonalComplexOfPaths` is `(bdry f).length`. -/
@[simp] theorem polygonalComplexOfPaths_sides (Γ : SerreGraph.{u, v}) (Face : Type w)
    (base : Face → Γ.V) (bdry : ∀ f : Face, Γ.Path (base f) (base f))
    (hpos : ∀ f : Face, 0 < (bdry f).length) (f : Face) :
    (polygonalComplexOfPaths Γ Face base bdry hpos).sides f = (bdry f).length := rfl

/-- The base vertex of face `f` in `polygonalComplexOfPaths` equals `base f`. -/
theorem faceBase_polygonalComplexOfPaths (Γ : SerreGraph.{u, v}) (Face : Type w)
    (base : Face → Γ.V) (bdry : ∀ f : Face, Γ.Path (base f) (base f))
    (hpos : ∀ f : Face, 0 < (bdry f).length) (f : Face) :
    (polygonalComplexOfPaths Γ Face base bdry hpos).faceBase f = base f :=
  darts_head_src (bdry f) (by rw [SerreGraph.Path.length_darts]; exact hpos f)

/-- The face boundary path of `f` in `polygonalComplexOfPaths` casts to `bdry f`. -/
theorem faceBoundary_polygonalComplexOfPaths (Γ : SerreGraph.{u, v}) (Face : Type w)
    (base : Face → Γ.V) (bdry : ∀ f : Face, Γ.Path (base f) (base f))
    (hpos : ∀ f : Face, 0 < (bdry f).length) (f : Face) :
    ((polygonalComplexOfPaths Γ Face base bdry hpos).faceBoundary f).cast
      (faceBase_polygonalComplexOfPaths Γ Face base bdry hpos f)
      (faceBase_polygonalComplexOfPaths Γ Face base bdry hpos f) = bdry f := by
  let C := polygonalComplexOfPaths Γ Face base bdry hpos
  refine serrePath_eq_of_darts_eq (Γ := C.graph) ?_
  refine (SerreGraph.Path.darts_cast C.graph _ _ (C.faceBoundary f)).trans
    ((C.darts_faceBoundary f).trans ?_)
  exact List.ext_getElem (List.length_ofFn.trans (SerreGraph.Path.length_darts Γ (bdry f)).symm)
    fun i _ _ ↦ by rw [List.getElem_ofFn]; rfl

/-- Every defining face boundary path of `polygonalComplexOfPaths` is null-homotopic. -/
theorem polygonalComplexOfPaths_pathHomotopic_nil (Γ : SerreGraph.{u, v}) (Face : Type w)
    (base : Face → Γ.V) (bdry : ∀ f : Face, Γ.Path (base f) (base f))
    (hpos : ∀ f : Face, 0 < (bdry f).length) (f : Face) :
    (polygonalComplexOfPaths Γ Face base bdry hpos).PathHomotopic (bdry f) .nil := by
  let C := polygonalComplexOfPaths Γ Face base bdry hpos
  have hbase : C.faceBase f = base f := faceBase_polygonalComplexOfPaths Γ Face base bdry hpos f
  have hcast := (PathHomotopic.face_boundary (C := C) f).cast hbase hbase
  exact (faceBoundary_polygonalComplexOfPaths Γ Face base bdry hpos f) ▸
    (Quiver.Path.cast_nil (U := C.graph.V) hbase) ▸ hcast
end PolygonalOfPaths

/-! ### 2. Edge-Path Groupoid, Fundamental Group, and Simple Connectivity -/

section Groupoid
variable (C : PolygonalComplex.{u, v, w})
/-- Quotient type of path homotopy classes from `u` to `v` in a polygonal complex `C`. -/
def PathClass (u v : C.graph.V) : Type (max u v) := Quotient (C.pathSetoid u v)

namespace PathClass
variable {C}
/-- Canonical projection sending a path to its homotopy class. -/
def mk {u v : C.graph.V} (p : C.graph.Path u v) : C.PathClass u v :=
  Quotient.mk (C.pathSetoid u v) p

/-- Definitional unfolding of `PathClass.mk`. -/
theorem mk_def {u v : C.graph.V} (p : C.graph.Path u v) :
    mk (C := C) p = Quotient.mk (C.pathSetoid u v) p := rfl

@[simp, grind =] theorem mk_eq_mk_iff {u v : C.graph.V} {p q : C.graph.Path u v} :
    mk (C := C) p = mk (C := C) q ↔ C.PathHomotopic p q := Quotient.eq (r := C.pathSetoid u v)

/-- The identity path homotopy class at a vertex `v`. -/
def id (v : C.graph.V) : C.PathClass v v := mk .nil

/-- Definitional unfolding of `PathClass.id`. -/
theorem id_def (v : C.graph.V) : id (C := C) v = mk .nil := rfl

/-- Composition of path homotopy classes induced by path concatenation. -/
def comp {u v t : C.graph.V} (a : C.PathClass u v) (b : C.PathClass v t) : C.PathClass u t :=
  Quotient.liftOn₂ a b (fun p q ↦ mk (p.comp q)) fun _ _ _ _ hp hq ↦ Quotient.sound (hp.comp hq)

@[simp, grind =] theorem comp_mk {u v t : C.graph.V} (p : C.graph.Path u v) (q : C.graph.Path v t) :
    (mk (C := C) p).comp (mk (C := C) q) = mk (p.comp q) := rfl

/-- Inversion of path homotopy classes induced by path reversal. -/
def inv {u v : C.graph.V} (a : C.PathClass u v) : C.PathClass v u :=
  Quotient.liftOn a (fun p ↦ mk p.reverse) fun _ _ h ↦ Quotient.sound h.reverse

@[simp, grind =] theorem inv_mk {u v : C.graph.V} (p : C.graph.Path u v) :
    (mk (C := C) p).inv = mk p.reverse := rfl

@[simp, grind =] theorem id_comp {u v : C.graph.V} (a : C.PathClass u v) : (id u).comp a = a :=
  Quotient.inductionOn a fun p ↦ congrArg mk (Quiver.Path.nil_comp p)

@[simp, grind =] theorem comp_id {u v : C.graph.V} (a : C.PathClass u v) : a.comp (id v) = a :=
  Quotient.inductionOn a fun p ↦ congrArg mk (Quiver.Path.comp_nil p)

theorem comp_assoc {s u v t : C.graph.V} (a : C.PathClass s u) (b : C.PathClass u v)
    (c : C.PathClass v t) : (a.comp b).comp c = a.comp (b.comp c) :=
  Quotient.inductionOn₃ a b c fun p q r ↦ congrArg mk (Quiver.Path.comp_assoc p q r)

@[simp, grind =] theorem inv_comp {u v : C.graph.V} (a : C.PathClass u v) : a.inv.comp a = id v :=
  Quotient.inductionOn a fun p ↦ Quotient.sound (PathHomotopic.reverse_comp_self p)

@[simp, grind =] theorem comp_inv {u v : C.graph.V} (a : C.PathClass u v) : a.comp a.inv = id u :=
  Quotient.inductionOn a fun p ↦ Quotient.sound (PathHomotopic.comp_reverse_self p)

@[simp, grind =] theorem inv_inv {u v : C.graph.V} (a : C.PathClass u v) : a.inv.inv = a :=
  Quotient.inductionOn a fun p ↦ congrArg mk (Quiver.Path.reverse_reverse p)

@[simp] theorem inv_comp_eq {u v t : C.graph.V} (a : C.PathClass u v) (b : C.PathClass v t) :
    (a.comp b).inv = b.inv.comp a.inv :=
  Quotient.inductionOn₂ a b fun p q ↦ congrArg mk (Quiver.Path.reverse_comp p q)
end PathClass

/-- Object wrapper for the edge-path groupoid of a polygonal complex `C`. -/
@[ext] structure PathGroupoid where
  /-- The underlying vertex of the $1$-skeleton. -/
  as : C.graph.V

/-- Canonical `CategoryTheory.Groupoid` instance on `PathGroupoid C`. -/
instance instGroupoidPathGroupoid : CategoryTheory.Groupoid.{max u v, u} (PathGroupoid C) where
  Hom x y := C.PathClass x.as y.as; id x := PathClass.id x.as; comp f g := f.comp g
  id_comp := PathClass.id_comp; comp_id := PathClass.comp_id; assoc := PathClass.comp_assoc
  inv f := f.inv; inv_comp := PathClass.inv_comp; comp_inv := PathClass.comp_inv

/-- Combinatorial fundamental group $\pi_1(C, v)$ of closed path homotopy classes based at `v`. -/
abbrev FundamentalGroup (v : C.graph.V) : Type (max u v) := C.PathClass v v

/-- Canonical `Group` instance on `C.FundamentalGroup v`. -/
instance instGroupFundamentalGroup (v : C.graph.V) : Group (C.FundamentalGroup v) where
  one := PathClass.id v; mul := PathClass.comp; inv := PathClass.inv
  mul_assoc := PathClass.comp_assoc; one_mul := PathClass.id_comp
  mul_one := PathClass.comp_id; inv_mul_cancel := PathClass.inv_comp

@[simp] theorem fundamentalGroup_one (v : C.graph.V) :
    (1 : C.FundamentalGroup v) = PathClass.mk .nil := rfl

@[simp, grind =] theorem fundamentalGroup_mul_mk {v : C.graph.V} (p q : C.graph.Path v v) :
    (PathClass.mk (C := C) p : C.FundamentalGroup v) * PathClass.mk (C := C) q =
      PathClass.mk (p.comp q) := rfl

@[simp, grind =] theorem fundamentalGroup_inv_mk {v : C.graph.V} (p : C.graph.Path v v) :
    (PathClass.mk (C := C) p : C.FundamentalGroup v)⁻¹ = PathClass.mk p.reverse := rfl

/-- `C` is *path-connected* when `C.graph.V` is nonempty and all vertex pairs are path-joined. -/
def IsPathConnected : Prop :=
  Nonempty C.graph.V ∧ ∀ u v : C.graph.V, Nonempty (C.graph.Path u v)

/-- Definitional characterization of `IsPathConnected`. -/
theorem isPathConnected_iff :
    C.IsPathConnected ↔ Nonempty C.graph.V ∧ ∀ u v : C.graph.V, Nonempty (C.graph.Path u v) :=
  Iff.rfl

/-- Path-connectedness of a polygonal complex coincides with connectedness of its $1$-skeleton. -/
theorem isPathConnected_iff_connected : C.IsPathConnected ↔ C.graph.Connected := by
  rw [isPathConnected_iff, C.graph.connected_iff, C.graph.preconnected_iff]

/-- `C` is *simply connected* if it is path-connected and every closed path is null-homotopic. -/
def IsSimplyConnected : Prop :=
  C.IsPathConnected ∧ ∀ (v : C.graph.V) (p : C.graph.Path v v), C.PathHomotopic p .nil

/-- Definitional characterization of `IsSimplyConnected`. -/
theorem isSimplyConnected_iff :
    C.IsSimplyConnected ↔
      C.IsPathConnected ∧ ∀ (v : C.graph.V) (p : C.graph.Path v v), C.PathHomotopic p .nil :=
  Iff.rfl

/-- In a simply connected polygonal complex, any two paths with the same endpoints are homotopic. -/
theorem IsSimplyConnected.pathHomotopic_of_same_endpoints {C : PolygonalComplex.{u, v, w}}
    (h : C.IsSimplyConnected) {u v : C.graph.V} (p q : C.graph.Path u v) : C.PathHomotopic p q :=
  (PathClass.mk_eq_mk_iff (C := C)).mp <| by
    have hl : PathClass.mk (C := C) (p.comp q.reverse) = PathClass.id u :=
      (PathClass.mk_eq_mk_iff (C := C)).mpr (h.2 u _)
    rw [← PathClass.comp_id (PathClass.mk p), ← PathClass.inv_comp (PathClass.mk q),
      ← PathClass.comp_assoc, PathClass.inv_mk, PathClass.comp_mk, hl, PathClass.id_comp]

/-- Simple connectivity of `C` is equivalent to `C.graph.V` being nonempty and `PathGroupoid C`
having a unique morphism between every pair of objects. -/
theorem isSimplyConnected_iff_nonempty_and_unique_hom :
    C.IsSimplyConnected ↔
      Nonempty C.graph.V ∧ ∀ x y : C.PathGroupoid, Nonempty (x ⟶ y) ∧ Subsingleton (x ⟶ y) :=
  ⟨fun h ↦ ⟨h.1.1, fun x y ↦ ⟨⟨PathClass.mk (h.1.2 x.as y.as).some⟩,
    ⟨fun a b ↦ Quotient.inductionOn₂ a b fun p q ↦
      Quotient.sound (h.pathHomotopic_of_same_endpoints p q)⟩⟩⟩, fun ⟨hne, huniq⟩ ↦
    ⟨⟨hne, fun u v ↦ Quotient.inductionOn (huniq ⟨u⟩ ⟨v⟩).1.some fun p ↦ ⟨p⟩⟩, fun v p ↦ by
      have _ := (huniq ⟨v⟩ ⟨v⟩).2
      exact (PathClass.mk_eq_mk_iff (C := C)).mp (Subsingleton.elim _ _)⟩⟩

/-- Basepoint reduction: path-connectedness plus null-homotopy of all loops at one basepoint `v₀`
implies `C.IsSimplyConnected`. -/
theorem isSimplyConnected_of_connected_basepoint (hconn : C.IsPathConnected) (v₀ : C.graph.V)
    (hloop : ∀ p : C.graph.Path v₀ v₀, C.PathHomotopic p .nil) : C.IsSimplyConnected := by
  refine ⟨hconn, fun v p ↦ ?_⟩; obtain ⟨r⟩ := hconn.2 v₀ v
  have hl : PathClass.mk (C := C) (r.comp (p.comp r.reverse)) = PathClass.id v₀ :=
    (PathClass.mk_eq_mk_iff (C := C)).mpr (hloop _)
  exact (PathClass.mk_eq_mk_iff (C := C)).mp <| by
    calc PathClass.mk p = (PathClass.mk r).inv.comp
          ((PathClass.mk (r.comp (p.comp r.reverse))).comp (PathClass.mk r)) := by
          rw [← PathClass.comp_mk, ← PathClass.comp_mk, ← PathClass.inv_mk, PathClass.comp_assoc,
            PathClass.comp_assoc, PathClass.inv_comp, PathClass.comp_id, ← PathClass.comp_assoc,
            PathClass.inv_comp, PathClass.id_comp]
      _ = PathClass.id v := by rw [hl, PathClass.id_comp, PathClass.inv_comp]

/-- Every fundamental group of a simply connected polygonal complex is trivial. -/
theorem subsingleton_fundamentalGroup_of_isSimplyConnected {C : PolygonalComplex.{u, v, w}}
    (h : C.IsSimplyConnected) (v : C.graph.V) : Subsingleton (C.FundamentalGroup v) :=
  ((C.isSimplyConnected_iff_nonempty_and_unique_hom.mp h).2 ⟨v⟩ ⟨v⟩).2

/-- Simple connectivity is equivalent to path-connectedness plus triviality of every fundamental
group `C.FundamentalGroup v`. -/
theorem isSimplyConnected_iff_connected_and_forall_subsingleton_fundamentalGroup :
    C.IsSimplyConnected ↔
      C.IsPathConnected ∧ ∀ v : C.graph.V, Subsingleton (C.FundamentalGroup v) :=
  ⟨fun h ↦ ⟨h.1, subsingleton_fundamentalGroup_of_isSimplyConnected h⟩, fun ⟨hconn, hsub⟩ ↦
    ⟨hconn, fun v p ↦ by
      have _ := hsub v; exact (PathClass.mk_eq_mk_iff (C := C)).mp (Subsingleton.elim _ _)⟩⟩
end Groupoid

/-! ### 3. Canonical Bridge from `SimpleGraph` $2$-Complexes -/

section SimpleGraphBridge
variable {V : Type u} (G : SimpleGraph V)
/-- A quiver arrow in `G.toSerreGraph` from `a` to `b` induced by `G.Adj a b`. -/
def simpleArrow {a b : V} (h : G.Adj a b) :
    @Quiver.Hom G.toSerreGraph.V G.toSerreGraph.toQuiver a b := ⟨⟨(a, b), h⟩, rfl, rfl⟩

/-- Convert a `SimpleGraph.Walk` into a path in `G.toSerreGraph`. -/
def walkToSerrePath : ∀ {a b : V}, G.Walk a b → G.toSerreGraph.Path a b
  | _, _, .nil => .nil
  | _, _, .cons h w => (simpleArrow G h).toPath.comp (walkToSerrePath w)

@[simp, grind =] theorem walkToSerrePath_nil (a : V) :
    walkToSerrePath G (SimpleGraph.Walk.nil : G.Walk a a) = .nil := rfl

@[simp, grind =] theorem walkToSerrePath_cons {a b c : V} (h : G.Adj a b) (w : G.Walk b c) :
    walkToSerrePath G (.cons h w) = (simpleArrow G h).toPath.comp (walkToSerrePath G w) := rfl

@[simp, grind =] theorem walkToSerrePath_append {a b c : V} (w₁ : G.Walk a b) (w₂ : G.Walk b c) :
    walkToSerrePath G (w₁.append w₂) = (walkToSerrePath G w₁).comp (walkToSerrePath G w₂) := by
  induction w₁ with
  | nil => exact (Quiver.Path.nil_comp (V := G.toSerreGraph.V) _).symm
  | cons h w ih =>
      rw [SimpleGraph.Walk.cons_append, walkToSerrePath_cons, walkToSerrePath_cons, ih]
      exact (Quiver.Path.comp_assoc (V := G.toSerreGraph.V) _ _ _).symm

@[simp, grind =] theorem darts_walkToSerrePath {a b : V} (w : G.Walk a b) :
    SerreGraph.Path.darts G.toSerreGraph (walkToSerrePath G w) = w.darts := by
  induction w with
  | nil => exact SerreGraph.Path.darts_nil G.toSerreGraph _
  | cons h w ih =>
      exact (SerreGraph.Path.darts_comp G.toSerreGraph (simpleArrow G h).toPath _).trans
        (by rw [SerreGraph.Path.darts_toPath G.toSerreGraph (simpleArrow G h), ih]; rfl)

/-- Convert a path in `G.toSerreGraph` back to a `SimpleGraph.Walk`. -/
def serrePathToWalk {a : G.toSerreGraph.V} :
    ∀ {b : G.toSerreGraph.V}, G.toSerreGraph.Path a b → G.Walk a b
  | _, .nil => .nil
  | _, .cons p e =>
      (serrePathToWalk p).append (.cons (by rcases e with ⟨d, rfl, rfl⟩; exact d.adj) .nil)

@[simp, grind =] theorem serrePathToWalk_nil (a : G.toSerreGraph.V) :
    serrePathToWalk G (Quiver.Path.nil : G.toSerreGraph.Path a a) = .nil := rfl

@[simp, grind =] theorem serrePathToWalk_comp {a b c : G.toSerreGraph.V}
    (p : G.toSerreGraph.Path a b) (q : G.toSerreGraph.Path b c) :
    serrePathToWalk G (p.comp q) = (serrePathToWalk G p).append (serrePathToWalk G q) := by
  induction q with
  | nil => exact (SimpleGraph.Walk.append_nil _).symm
  | @cons b' c' q e ih =>
      exact (congrArg (fun w : G.Walk a b' ↦ w.append _) ih).trans
        (SimpleGraph.Walk.append_assoc _ _ _).symm

@[simp, grind =] theorem serrePathToWalk_walkToSerrePath {a b : V} (w : G.Walk a b) :
    serrePathToWalk G (walkToSerrePath G w) = w := by
  induction w with
  | nil => rfl
  | cons h w ih => exact (serrePathToWalk_comp G (simpleArrow G h).toPath _).trans (by rw [ih]; rfl)

@[simp, grind =] theorem walkToSerrePath_serrePathToWalk {a b : G.toSerreGraph.V}
    (p : G.toSerreGraph.Path a b) : walkToSerrePath G (serrePathToWalk G p) = p := by
  induction p with
  | nil => rfl
  | @cons b c p e ih =>
      rcases e with ⟨⟨⟨x, y⟩, hadj⟩, hsrc, htgt⟩
      change x = b at hsrc; change y = c at htgt; subst hsrc htgt
      refine (walkToSerrePath_append G (serrePathToWalk G p) (.cons hadj .nil)).trans ?_
      rw [ih, show walkToSerrePath G (.cons hadj .nil) = (simpleArrow G hadj).toPath from
        Quiver.Path.comp_nil (V := G.toSerreGraph.V) _]
      exact Quiver.Path.comp_toPath_eq_cons (V := G.toSerreGraph.V) p (simpleArrow G hadj)

/-- The polygonal complex associated to a `SimpleGraph` `G` and a family `Cells` of positive-length
closed $2$-cell boundary walks. -/
def ofSimpleGraph (Cells : ∀ {v : V}, G.Walk v v → Prop)
    (hpos : ∀ {v : V} (w : G.Walk v v), Cells w → 0 < w.length) : PolygonalComplex.{u, u, u} where
  graph := G.toSerreGraph; Face := Σ v : V, {w : G.Walk v v // Cells w}
  sides f := f.2.val.length; sides_pos f := hpos f.2.val f.2.property
  side f i := f.2.val.darts[i.val]'(by rw [f.2.val.length_darts]; exact i.isLt)
  tgt_side f i := by
    rcases f with ⟨v, w, hw⟩; have hi : i.val < w.length := i.isLt
    change (w.darts[i.val]'_).snd = (w.darts[(finRotate w.length i).val]'_).fst
    rw [SimpleGraph.Walk.darts_getElem_eq_getVert, SimpleGraph.Walk.darts_getElem_eq_getVert]
    dsimp only; rw [finRotate_val_eq hi]; split_ifs with hlt
    · rfl
    · rw [SimpleGraph.Walk.getVert_zero, show i.val + 1 = w.length by omega,
        SimpleGraph.Walk.getVert_length]

private theorem faceBase_ofSimpleGraph (Cells : ∀ {v : V}, G.Walk v v → Prop)
    (hpos : ∀ {v : V} (w : G.Walk v v), Cells w → 0 < w.length)
    (f : (ofSimpleGraph G Cells hpos).Face) : (ofSimpleGraph G Cells hpos).faceBase f = f.1 := by
  rcases f with ⟨v, w, hw⟩
  change (w.darts[0]'(by rw [w.length_darts]; exact hpos w hw)).fst = v
  rw [SimpleGraph.Walk.darts_getElem_eq_getVert]; exact SimpleGraph.Walk.getVert_zero w

private theorem faceBoundary_ofSimpleGraph (Cells : ∀ {v : V}, G.Walk v v → Prop)
    (hpos : ∀ {v : V} (w : G.Walk v v), Cells w → 0 < w.length)
    (f : (ofSimpleGraph G Cells hpos).Face) :
    ((ofSimpleGraph G Cells hpos).faceBoundary f).cast
      (faceBase_ofSimpleGraph G Cells hpos f) (faceBase_ofSimpleGraph G Cells hpos f) =
      walkToSerrePath G f.2.val := by
  let C := ofSimpleGraph G Cells hpos; rcases f with ⟨v, w, hw⟩
  refine serrePath_eq_of_darts_eq (Γ := C.graph) ?_
  refine (SerreGraph.Path.darts_cast C.graph _ _ _).trans
    ((darts_faceBoundary C ⟨v, w, hw⟩).trans (Eq.trans ?_ (darts_walkToSerrePath G w).symm))
  exact List.ext_getElem (List.length_ofFn.trans w.length_darts.symm) fun i _ _ ↦ by
    rw [List.getElem_ofFn]; rfl

/-- Combinatorial path homotopy in `ofSimpleGraph G Cells hpos` agrees with
`SimpleGraph.Walk.RelHomotopic Cells`. -/
theorem pathHomotopic_ofSimpleGraph_iff (Cells : ∀ {v : V}, G.Walk v v → Prop)
    (hpos : ∀ {v : V} (w : G.Walk v v), Cells w → 0 < w.length)
    {u v : (ofSimpleGraph G Cells hpos).graph.V}
    (p q : (ofSimpleGraph G Cells hpos).graph.Path u v) :
    (ofSimpleGraph G Cells hpos).PathHomotopic p q ↔
      (serrePathToWalk G p).RelHomotopic Cells (serrePathToWalk G q) := by
  let C := ofSimpleGraph G Cells hpos; constructor
  · intro h; induction h with
    | refl _ => exact .refl _ | symm _ ih => exact ih.symm | trans _ _ h₁ h₂ => exact h₁.trans h₂
    | cancel_backtrack p e q =>
        rcases e with ⟨⟨⟨a, b⟩, hadj⟩, hsrc, htgt⟩
        change a = _ at hsrc; change b = _ at htgt; subst hsrc htgt
        have hstep : serrePathToWalk G
            (((p.cons (simpleArrow G hadj)).cons (Quiver.reverse (simpleArrow G hadj))).comp q) =
            (serrePathToWalk G p).append (.cons hadj (.cons hadj.symm (serrePathToWalk G q))) :=
          (serrePathToWalk_comp G _ q).trans ((SimpleGraph.Walk.append_assoc _ _ _).symm.trans
            (SimpleGraph.Walk.append_assoc _ _ _).symm)
        exact hstep ▸ (serrePathToWalk_comp G p q) ▸
          SimpleGraph.Walk.RelHomotopic.cancel_backtrack (serrePathToWalk G p) hadj _
    | cancel_face f p q =>
        have hb := faceBase_ofSimpleGraph G Cells hpos f
        have hfb : serrePathToWalk G ((C.faceBoundary f).cast hb hb) = f.2.val :=
          (congrArg (serrePathToWalk G) (faceBoundary_ofSimpleGraph G Cells hpos f)).trans
            (serrePathToWalk_walkToSerrePath G f.2.val)
        have hcast : ∀ {u' v' a b : V} (hab : a = b) (p' : G.toSerreGraph.Path u' a)
            (c' : G.toSerreGraph.Path a a) (q' : G.toSerreGraph.Path a v')
            (_ : Cells (serrePathToWalk G (c'.cast hab hab))),
            (serrePathToWalk G ((p'.comp c').comp q')).RelHomotopic Cells
              (serrePathToWalk G (p'.comp q')) := by
          rintro u' v' a _ rfl p' c' q' hc
          exact ((serrePathToWalk_comp G (p'.comp c') q').trans
            ((congrArg (fun w : G.Walk u' a ↦ w.append _) (serrePathToWalk_comp G p' c')).trans
              (SimpleGraph.Walk.append_assoc _ _ _).symm)) ▸ (serrePathToWalk_comp G p' q') ▸
            SimpleGraph.Walk.RelHomotopic.cell (serrePathToWalk G p') hc (serrePathToWalk G q')
        exact hcast hb p (C.faceBoundary f) q (hfb.symm ▸ f.2.property)
  · intro h
    suffices ∀ {a b : V} {w₁ w₂ : G.Walk a b}, w₁.RelHomotopic Cells w₂ →
        C.PathHomotopic (walkToSerrePath G w₁) (walkToSerrePath G w₂) by
      exact (walkToSerrePath_serrePathToWalk G p) ▸ (walkToSerrePath_serrePathToWalk G q) ▸ this h
    intro a b w₁ w₂ hw; induction hw with
    | refl _ => exact .refl _ | symm _ ih => exact ih.symm | trans _ _ h₁ h₂ => exact h₁.trans h₂
    | @cancel_backtrack x y p hadj q =>
        have hbt : ∀ {s t u' v' : G.toSerreGraph.V} (p' : G.toSerreGraph.Path s t)
            (e₁ : @Quiver.Hom G.toSerreGraph.V G.toSerreGraph.toQuiver t u')
            (e₂ : @Quiver.Hom G.toSerreGraph.V G.toSerreGraph.toQuiver u' t)
            (q' : G.toSerreGraph.Path t v'),
            p'.comp (e₁.toPath.comp (e₂.toPath.comp q')) = ((p'.cons e₁).cons e₂).comp q' :=
          fun _ _ _ _ ↦ by simp [← Quiver.Path.comp_assoc, Quiver.Path.comp_toPath_eq_cons]
        have hrev : simpleArrow G hadj.symm = Quiver.reverse (simpleArrow G hadj) :=
          Subtype.ext (G.toSerreGraph.reverse_val (simpleArrow G hadj)).symm
        have hstep := (walkToSerrePath_append G p (.cons hadj (.cons hadj.symm q))).trans
          ((hbt (walkToSerrePath G p) (simpleArrow G hadj) (simpleArrow G hadj.symm)
            (walkToSerrePath G q)).trans
            (congrArg (fun e ↦ (((walkToSerrePath G p).cons (simpleArrow G hadj)).cons e).comp _)
              hrev))
        exact hstep.symm ▸ (walkToSerrePath_append G p q).symm ▸
          PathHomotopic.cancel_backtrack (C := C) (walkToSerrePath G p) (simpleArrow G hadj) _
    | @cell x p c hc q =>
        let f : C.Face := ⟨x, c, hc⟩
        have hfc : ∀ {y : C.graph.V} (hy : C.faceBase f = y)
            (p' : C.graph.Path a y) (q' : C.graph.Path y b),
            C.PathHomotopic ((p'.comp ((C.faceBoundary f).cast hy hy)).comp q') (p'.comp q') := by
          rintro _ rfl p' q'; exact .cancel_face f p' q'
        have hcomp : walkToSerrePath G (p.append (c.append q)) =
            ((walkToSerrePath G p).comp (walkToSerrePath G c)).comp (walkToSerrePath G q) :=
          (walkToSerrePath_append G p _).trans ((congrArg (Quiver.Path.comp _)
            (walkToSerrePath_append G c q)).trans
            (Quiver.Path.comp_assoc (V := G.toSerreGraph.V) _ _ _).symm)
        exact hcomp.symm ▸ (walkToSerrePath_append G p q).symm ▸
          (faceBoundary_ofSimpleGraph G Cells hpos f) ▸
          hfc (faceBase_ofSimpleGraph G Cells hpos f) (walkToSerrePath G p) (walkToSerrePath G q)

/-- Simple connectivity of `ofSimpleGraph G Cells hpos` is equivalent to
`G.IsRelSimplyConnected Cells`. -/
theorem isSimplyConnected_ofSimpleGraph_iff (Cells : ∀ {v : V}, G.Walk v v → Prop)
    (hpos : ∀ {v : V} (w : G.Walk v v), Cells w → 0 < w.length) :
    (ofSimpleGraph G Cells hpos).IsSimplyConnected ↔ G.IsRelSimplyConnected Cells := by
  rw [isSimplyConnected_iff, SimpleGraph.isRelSimplyConnected_iff, isPathConnected_iff]
  refine ⟨fun ⟨⟨hne, hreach⟩, hloop⟩ ↦ ?_, fun ⟨hconn, hloop⟩ ↦
    ⟨⟨hconn.nonempty, fun u v ↦ ⟨walkToSerrePath G (hconn.preconnected u v).some⟩⟩, fun v p ↦
      (pathHomotopic_ofSimpleGraph_iff G Cells hpos p .nil).mpr (hloop (serrePathToWalk G p))⟩⟩
  have _ : Nonempty V := hne
  exact ⟨⟨fun u v ↦ ⟨serrePathToWalk G (hreach u v).some⟩⟩, fun {v} w ↦
    serrePathToWalk_walkToSerrePath G w ▸
      (pathHomotopic_ofSimpleGraph_iff G Cells hpos (walkToSerrePath G w) .nil).mp (hloop v _)⟩
end SimpleGraphBridge

/-! ### 4. Cellular $1$-Skeleton Maps and Cellular Group Actions -/

section OneSkeletonMaps
/-- A cellular map on $1$-skeletons between polygonal complexes `M` and `B`, collapsing vertical
darts (`none`) and mapping horizontal darts to darts (`some b`). -/
@[ext] structure OneSkeletonMap (M B : PolygonalComplex) where
  /-- Map on vertices. -/ mapV : M.graph.V → B.graph.V
  /-- Map on darts (`none` for vertical darts). -/ mapE : M.graph.E → Option B.graph.E
  /-- Compatibility with dart reversal. -/
  mapE_rev : ∀ e, mapE (M.graph.rev e) = (mapE e).map B.graph.rev
  /-- Source compatibility on non-collapsed darts. -/
  src_mapE_eq_some : ∀ {e b}, mapE e = some b → B.graph.src b = mapV (M.graph.src e)
  /-- Target compatibility on non-collapsed darts. -/
  tgt_mapE_eq_some : ∀ {e b}, mapE e = some b → B.graph.tgt b = mapV (M.graph.tgt e)
  /-- Collapsed darts have equal source and target images. -/
  src_eq_tgt_of_mapE_eq_none : ∀ {e}, mapE e = none → mapV (M.graph.src e) = mapV (M.graph.tgt e)

namespace OneSkeletonMap
variable {M B : PolygonalComplex}
/-- Endpoint equality induced by a collapsed quiver arrow. -/
theorem mapV_eq_of_arrow_none (π : OneSkeletonMap M B) {v w : M.graph.V}
    (e : @Quiver.Hom M.graph.V M.graph.toQuiver v w) (h : π.mapE e.val = none) :
    π.mapV v = π.mapV w :=
  (congrArg π.mapV e.property.1.symm).trans
    ((π.src_eq_tgt_of_mapE_eq_none h).trans (congrArg π.mapV e.property.2))

/-- Push a path in `M` forward along a $1$-skeleton map `π`, dropping vertical darts. -/
def mapPath (π : OneSkeletonMap M B) {u : M.graph.V} :
    ∀ {v : M.graph.V}, M.graph.Path u v → B.graph.Path (π.mapV u) (π.mapV v)
  | _, .nil => .nil
  | _, .cons p e =>
      match h : π.mapE e.val with
      | none => (mapPath π p).cast rfl (π.mapV_eq_of_arrow_none e h)
      | some b => (mapPath π p).cons ⟨b, (π.src_mapE_eq_some h).trans
          (congrArg π.mapV e.property.1),
            (π.tgt_mapE_eq_some h).trans (congrArg π.mapV e.property.2)⟩
variable (π : OneSkeletonMap M B)
@[simp, grind =] theorem mapPath_nil (u : M.graph.V) :
    π.mapPath (Quiver.Path.nil : M.graph.Path u u) = .nil := rfl

@[simp] theorem mapPath_cons_none {u v w : M.graph.V} (p : M.graph.Path u v)
    (e : @Quiver.Hom M.graph.V M.graph.toQuiver v w) (h : π.mapE e.val = none) :
    π.mapPath (p.cons e) = (π.mapPath p).cast rfl (π.mapV_eq_of_arrow_none e h) := by
  dsimp only [mapPath]; split <;> [rfl; (rename_i _ hb; cases h.symm.trans hb)]

@[simp] theorem mapPath_cons_some {u v w : M.graph.V} (p : M.graph.Path u v)
    (e : @Quiver.Hom M.graph.V M.graph.toQuiver v w) {b : B.graph.E} (h : π.mapE e.val = some b) :
    π.mapPath (p.cons e) = (π.mapPath p).cons
      ⟨b, (π.src_mapE_eq_some h).trans (congrArg π.mapV e.property.1),
        (π.tgt_mapE_eq_some h).trans (congrArg π.mapV e.property.2)⟩ := by
  dsimp only [mapPath]; split
  · rename_i h'; cases h.symm.trans h'
  · rename_i _ hb; cases Option.some.inj (h.symm.trans hb); rfl

@[simp, grind =] theorem mapPath_comp {u v w : M.graph.V} (p : M.graph.Path u v)
    (q : M.graph.Path v w) : π.mapPath (p.comp q) = (π.mapPath p).comp (π.mapPath q) := by
  induction q with
  | nil => exact (Quiver.Path.comp_nil (V := B.graph.V) _).symm
  | @cons a c q e ih =>
      rcases h : π.mapE e.val with _ | b
      · have hc : ∀ {x y z z' : B.graph.V} (p' : B.graph.Path x y) (q' : B.graph.Path y z)
            (hz : z = z'), (p'.comp q').cast rfl hz = p'.comp (q'.cast rfl hz) := by
          rintro x y z _ p' q' rfl; rfl
        rw [Quiver.Path.comp_cons, π.mapPath_cons_none _ e h, π.mapPath_cons_none q e h, ih, hc]
      · rw [Quiver.Path.comp_cons, π.mapPath_cons_some _ e h, π.mapPath_cons_some q e h, ih]; rfl

@[simp, grind =] theorem mapPath_reverse {u v : M.graph.V} (p : M.graph.Path u v) :
    π.mapPath p.reverse = (π.mapPath p).reverse := by
  induction p with
  | nil => rfl
  | @cons a c p e ih =>
      rw [Quiver.Path.reverse, π.mapPath_comp, ih]; rcases h : π.mapE e.val with _ | b
      · have hrev : π.mapE (Quiver.reverse e).val = none := by
          rw [M.graph.reverse_val, π.mapE_rev, h]; rfl
        have haux : ∀ {x y z : B.graph.V} (r : B.graph.Path x y) (hyz : y = z),
            ((Quiver.Path.nil : B.graph.Path z z).cast rfl hyz.symm).comp r.reverse =
              (r.cast rfl hyz).reverse := by rintro x y _ r rfl; exact Quiver.Path.nil_comp _
        rw [Quiver.Hom.toPath, π.mapPath_cons_none .nil _ hrev, π.mapPath_cons_none p e h,
          mapPath_nil, haux]
      · have hrev : π.mapE (Quiver.reverse e).val = some (B.graph.rev b) := by
          rw [M.graph.reverse_val, π.mapE_rev, h]; rfl
        rw [Quiver.Hom.toPath, π.mapPath_cons_some .nil _ hrev, π.mapPath_cons_some p e h,
          Quiver.Path.reverse, mapPath_nil]
        congr 1; simp only [Quiver.Hom.toPath]; congr 1
        exact Subtype.ext (by simp [SerreGraph.reverse_val])

/-- A path in `M` is *vertical* for `π` when every dart it traverses is collapsed to `none`. -/
def IsVerticalPath {u v : M.graph.V} (p : M.graph.Path u v) : Prop :=
  ∀ e ∈ SerreGraph.Path.darts M.graph p, π.mapE e = none

/-- Characterization of vertical paths. -/
theorem isVerticalPath_iff {u v : M.graph.V} (p : M.graph.Path u v) :
    π.IsVerticalPath p ↔ ∀ e ∈ SerreGraph.Path.darts M.graph p, π.mapE e = none := Iff.rfl

/-- A vertical path starts and ends in the same vertex fiber of `π`. -/
theorem mapV_eq_of_isVerticalPath {u v : M.graph.V} {p : M.graph.Path u v}
    (hp : π.IsVerticalPath p) : π.mapV u = π.mapV v := by
  induction p with
  | nil => rfl
  | cons p e ih =>
      exact (ih fun d hd ↦ hp d (by simp [hd])).trans (π.mapV_eq_of_arrow_none e (hp e.val
          (by simp)))

/-- The image of a vertical path under `π.mapPath` is trivial (up to endpoint equality). -/
theorem mapPath_eq_nil_of_isVerticalPath {u v : M.graph.V} {p : M.graph.Path u v}
    (hp : π.IsVerticalPath p) :
    (π.mapPath p).cast rfl (π.mapV_eq_of_isVerticalPath hp).symm = .nil := by
  induction p with
  | nil => rfl
  | cons p e ih =>
      rw [π.mapPath_cons_none p e (hp e.val (by simp)), Quiver.Path.cast_cast]
      exact ih fun d hd ↦ hp d (by simp [hd])
end OneSkeletonMap
end OneSkeletonMaps

section CellsAndActions
variable (C : PolygonalComplex.{u, v, w})
/-- Cells of `C`: $0$-cells (vertices), $1$-cells (geometric edges), and $2$-cells (faces). -/
abbrev Cell : Type (max u v w) := C.graph.V ⊕ C.graph.GeomEdge ⊕ C.Face

/-- The finite set of $0$-cells (vertices) incident to a cell `c` of `C`. -/
def cellVertices [DecidableEq C.graph.V] : C.Cell → Finset C.graph.V
  | .inl v => {v}
  | .inr (.inl e) => SerreGraph.GeomEdge.lift C.graph (fun d ↦ {C.graph.src d, C.graph.tgt d})
      (fun d ↦ by simp [Finset.pair_comm]) e
  | .inr (.inr f) => Finset.univ.image fun i : Fin (C.sides f) ↦ C.graph.src (C.side f i)

@[simp, grind =] theorem cellVertices_vertex [DecidableEq C.graph.V] (v : C.graph.V) :
    C.cellVertices (.inl v) = {v} := rfl

@[simp, grind =] theorem cellVertices_geomEdge [DecidableEq C.graph.V] (e : C.graph.E) :
    C.cellVertices (.inr (.inl (C.graph.toGeomEdge e))) = {C.graph.src e, C.graph.tgt e} := by
  simp [cellVertices]

@[simp, grind =] theorem cellVertices_face [DecidableEq C.graph.V] (f : C.Face) :
    C.cellVertices (.inr (.inr f)) =
      Finset.univ.image (fun i : Fin (C.sides f) ↦ C.graph.src (C.side f i)) := rfl

/-- Every cell of a polygonal complex has at least one incident vertex. -/
theorem cellVertices_nonempty [DecidableEq C.graph.V] (c : C.Cell) :
    (C.cellVertices c).Nonempty := by
  rcases c with v | e | f
  · exact ⟨v, by simp⟩
  · obtain ⟨d, rfl⟩ := C.graph.toGeomEdge_surjective e; exact ⟨C.graph.src d, by simp⟩
  · exact ⟨C.faceBase f, Finset.mem_image.mpr ⟨⟨0, C.sides_pos f⟩, Finset.mem_univ _, rfl⟩⟩

/-- The set of vertices incident to any cell of `C` is finite. -/
theorem finite_cellVertices [DecidableEq C.graph.V] (c : C.Cell) :
    (C.cellVertices c : Set C.graph.V).Finite := (C.cellVertices c).finite_toSet

/-- A cellular action of `G` on `C` via `autHom : G →* C.graph.Aut` and a compatible `MulAction`
on `C.Face` preserving incident vertex sets. -/
structure CellularAction (G : Type*) [Group G] (C : PolygonalComplex.{u, v, w}) where
  /-- Action on the $1$-skeleton via Serre graph automorphisms. -/ autHom : G →* C.graph.Aut
  /-- Group action on the $2$-cells (faces). -/ faceAction : MulAction G C.Face
  /-- The face action sends the incident vertices of `f` to the images under `autHom g`. -/
  face_vertices_smul : ∀ (g : G) (f : C.Face) (v : C.graph.V),
    (∃ i : Fin (C.sides (faceAction.smul g f)), C.graph.src (C.side (faceAction.smul g f) i) = v) ↔
    (∃ i : Fin (C.sides f), (autHom g) • C.graph.src (C.side f i) = v)

namespace CellularAction
variable {G : Type*} [Group G] {C : PolygonalComplex.{u, v, w}} (A : CellularAction G C)
/-- Induced `MulAction` of `G` on the vertices of `C`. -/
@[instance_reducible] def vertexAction : MulAction G C.graph.V :=
  MulAction.compHom C.graph.V A.autHom

/-- Induced `MulAction` of `G` on the geometric edges of `C`. -/
@[instance_reducible] def geomEdgeAction : MulAction G C.graph.GeomEdge :=
  MulAction.compHom C.graph.GeomEdge A.autHom

/-- Action of `g : G` on a cell of `C`. -/
def smulCell (g : G) : C.Cell → C.Cell
  | .inl v => .inl (A.autHom g • v)
  | .inr (.inl e) => .inr (.inl (A.autHom g • e))
  | .inr (.inr f) => .inr (.inr (A.faceAction.smul g f))

@[simp, grind =] theorem smulCell_vertex (g : G) (v : C.graph.V) :
    A.smulCell g (.inl v) = .inl (A.autHom g • v) := rfl

@[simp, grind =] theorem smulCell_geomEdge (g : G) (e : C.graph.GeomEdge) :
    A.smulCell g (.inr (.inl e)) = .inr (.inl (A.autHom g • e)) := rfl

@[simp, grind =] theorem smulCell_face (g : G) (f : C.Face) :
    A.smulCell g (.inr (.inr f)) = .inr (.inr (A.faceAction.smul g f)) := rfl

/-- Induced `MulAction` of `G` on `C.Cell`. -/
@[instance_reducible] def cellAction : MulAction G C.Cell where
  smul := A.smulCell
  one_smul c := by
    rcases c with v | e | f <;>
      [exact congrArg Sum.inl (by simp); exact congrArg (Sum.inr ∘ Sum.inl) (by simp);
       exact congrArg (Sum.inr ∘ Sum.inr) (A.faceAction.one_smul f)]
  mul_smul g₁ g₂ c := by
    rcases c with v | e | f <;>
      [exact congrArg Sum.inl (by simp [mul_smul]);
       exact congrArg (Sum.inr ∘ Sum.inl) (by simp [mul_smul]);
       exact congrArg (Sum.inr ∘ Sum.inr) (A.faceAction.mul_smul g₁ g₂ f)]

/-- A cellular action preserves incident vertex sets of cells. -/
theorem mem_cellVertices_smulCell_iff [DecidableEq C.graph.V] (g : G) (c : C.Cell)
    (v : C.graph.V) :
    A.autHom g • v ∈ C.cellVertices (A.smulCell g c) ↔ v ∈ C.cellVertices c := by
  rcases c with w | e | f
  · simp [smulCell, smul_left_cancel_iff]
  · obtain ⟨d, rfl⟩ := C.graph.toGeomEdge_surjective e
    simp [smulCell_geomEdge, SerreGraph.Aut.src_smul, SerreGraph.Aut.tgt_smul, smul_left_cancel_iff]
  · simp only [smulCell_face, cellVertices_face, Finset.mem_image, Finset.mem_univ, true_and]
    rw [A.face_vertices_smul]; simp only [smul_left_cancel_iff]

/-- The stabilizer in `G` of a $0$-cell `v : C.graph.V` under `A.vertexAction`. -/
def vertexStabilizer (v : C.graph.V) : Subgroup G :=
  @MulAction.stabilizer G C.graph.V _ A.vertexAction v

@[simp, grind =] theorem mem_vertexStabilizer_iff (v : C.graph.V) (g : G) :
    g ∈ A.vertexStabilizer v ↔ A.autHom g • v = v := Iff.rfl

/-- The `MulAction.stabilizer G x`-orbit of a vertex `p` under `A.vertexAction`. -/
def stabVertexOrbit {X : Type*} [MulAction G X] (x : X) (p : C.graph.V) : Set C.graph.V :=
  @MulAction.orbit (MulAction.stabilizer G x) C.graph.V
    (MulAction.compHom C.graph.V (A.autHom.comp (MulAction.stabilizer G x).subtype)).toSMul p

@[simp, grind =] theorem mem_stabVertexOrbit_iff {X : Type*} [MulAction G X] (x : X)
    (p q : C.graph.V) :
    q ∈ A.stabVertexOrbit x p ↔ ∃ g : MulAction.stabilizer G x, A.autHom g.val • p = q := Iff.rfl

theorem self_mem_stabVertexOrbit {X : Type*} [MulAction G X] (x : X) (p : C.graph.V) :
    p ∈ A.stabVertexOrbit x p := ⟨1, by simp⟩

/-- If `cellOf : X → C.Cell` is `G`-equivariant and `p ∈ C.cellVertices (cellOf x)`, then
`A.stabVertexOrbit x p` stays inside `C.cellVertices (cellOf x)` and is finite. -/
theorem finite_stabVertexOrbit [DecidableEq C.graph.V] {X : Type*} [MulAction G X]
    (cellOf : X → C.Cell) (hcell : ∀ (g : G) (x : X), cellOf (g • x) = A.smulCell g (cellOf x))
    (x : X) {p : C.graph.V} (hp : p ∈ C.cellVertices (cellOf x)) :
    (A.stabVertexOrbit x p).Finite :=
  (C.finite_cellVertices (cellOf x)).subset fun _ ⟨⟨g, hg⟩, hq⟩ ↦ by
    have hfix : A.smulCell g (cellOf x) = cellOf x := by rw [← hcell g x, hg]
    rw [← hq]; change A.autHom g • p ∈ C.cellVertices (cellOf x)
    simpa only [hfix] using (A.mem_cellVertices_smulCell_iff g (cellOf x) p).mpr hp

/-- Permutation representation of `MulAction.stabilizer G x` on `A.stabVertexOrbit x p`. -/
def orbitPermHom {X : Type*} [MulAction G X] (x : X) (p : C.graph.V) :
    MulAction.stabilizer G x →* Equiv.Perm (A.stabVertexOrbit x p) :=
  let act (g : MulAction.stabilizer G x) (q : A.stabVertexOrbit x p) : A.stabVertexOrbit x p :=
    ⟨A.autHom g.val • q.val, by
      obtain ⟨h, hh⟩ := (A.mem_stabVertexOrbit_iff x p q.val).mp q.property
      exact (A.mem_stabVertexOrbit_iff x p _).mpr
        ⟨g * h, by rw [Subgroup.coe_mul, map_mul, mul_smul, hh]⟩⟩
  { toFun := fun g ↦ ⟨act g, act g⁻¹, fun q ↦ Subtype.ext (by simp [act]),
      fun q ↦ Subtype.ext (by simp [act])⟩
    map_one' := by ext q; simp [act]
    map_mul' := fun g₁ g₂ ↦ by ext q; simp [act, mul_smul] }

@[simp, grind =] theorem orbitPermHom_apply {X : Type*} [MulAction G X] (x : X) (p : C.graph.V)
    (g : MulAction.stabilizer G x) (q : A.stabVertexOrbit x p) :
    ((A.orbitPermHom x p g) q).val = A.autHom g.val • q.val := rfl

/-- Exact sequence for a point stabilizer: `K := stabilizer G x ⊓ ⨅ q ∈ O, vertexStabilizer q`
embeds injectively into `stabilizer G x` with range equal to `(A.orbitPermHom x p).ker`. -/
theorem exact_cellPointStabilizer_orbitPerm {X : Type*} [MulAction G X] (x : X) (p : C.graph.V) :
    let O := A.stabVertexOrbit x p
    let K : Subgroup G := MulAction.stabilizer G x ⊓ ⨅ q ∈ O, A.vertexStabilizer q
    Function.Injective (Subgroup.inclusion (inf_le_left : K ≤ MulAction.stabilizer G x)) ∧
      (Subgroup.inclusion (inf_le_left : K ≤ MulAction.stabilizer G x)).range =
        (A.orbitPermHom x p).ker := by
  refine ⟨Subgroup.inclusion_injective _, ?_⟩; ext g
  simp only [MonoidHom.mem_range, Subgroup.coe_inclusion, MonoidHom.mem_ker, Equiv.ext_iff,
    Equiv.Perm.coe_one, id_eq, Subtype.ext_iff, orbitPermHom_apply]
  refine ⟨fun ⟨⟨k, _, hk₂⟩, hkg⟩ q ↦ ?_, fun hfix ↦
    ⟨⟨g.val, g.property, Subgroup.mem_iInf.mpr fun q ↦ Subgroup.mem_iInf.mpr fun hq ↦ hfix ⟨q,
        hq⟩⟩, rfl⟩⟩
  change k = g.val at hkg; subst hkg; exact Subgroup.mem_iInf.mp
      (Subgroup.mem_iInf.mp hk₂ q.val) q.property

/-- If every $0$-cell stabilizer is finite, then for any `G`-space `X` admitting a `G`-equivariant
cell projection `cellOf : X → C.Cell`, every stabilizer `MulAction.stabilizer G x` is finite. -/
theorem finite_stabilizer_of_finite_vert_stabilizers {X : Type*} [MulAction G X]
    (cellOf : X → C.Cell) (hcell : ∀ (g : G) (x : X), cellOf (g • x) = A.smulCell g (cellOf x))
    (hfin : ∀ v : C.graph.V, Finite (A.vertexStabilizer v)) (x : X) :
    Finite (MulAction.stabilizer G x) := by
  classical
  obtain ⟨p, hp⟩ := C.cellVertices_nonempty (cellOf x)
  let O := A.stabVertexOrbit x p; let f := A.orbitPermHom x p
  let K : Subgroup G := MulAction.stabilizer G x ⊓ ⨅ q ∈ O, A.vertexStabilizer q
  have _ : Finite O := (A.finite_stabVertexOrbit cellOf hcell x hp).to_subtype
  have _ : Fintype O := Fintype.ofFinite O
  have _ : Finite K := Finite.of_injective _ (Subgroup.inclusion_injective
    (inf_le_right.trans (iInf₂_le p (A.self_mem_stabVertexOrbit x p)) : K ≤ A.vertexStabilizer p))
  have _ : Finite f.ker := by
    rw [← (A.exact_cellPointStabilizer_orbitPerm x p).2]
    exact Finite.of_surjective _ (MonoidHom.rangeRestrict_surjective _)
  refine Set.finite_univ_iff.mp <|
    Set.Finite.of_finite_fibers f (Set.toFinite _) fun σ ⟨g₀, _, hσ⟩ ↦ ?_
  subst hσ
  exact Set.finite_coe_iff.mp (Finite.of_injective
    (fun s : (Set.univ ∩ f ⁻¹' {f g₀} : Set (MulAction.stabilizer G x)) ↦
      (⟨g₀⁻¹ * s.val, by simp [MonoidHom.mem_ker, show f s.val = f g₀ from s.property.2]⟩ : f.ker))
    fun _ _ hab ↦ Subtype.ext (mul_left_cancel (congrArg Subtype.val hab)))

/-- If all $0$-cell stabilizers are finite, every torsion-free subgroup `H : Subgroup G` acts
freely (`IsCancelSMul H X`) on any `G`-space `X` with a `G`-equivariant `cellOf : X → C.Cell`. -/
theorem isCancelSMul_of_finite_vert_stabilizers {X : Type*} [MulAction G X]
    (cellOf : X → C.Cell) (hcell : ∀ (g : G) (x : X), cellOf (g • x) = A.smulCell g (cellOf x))
    (hfin : ∀ v : C.graph.V, Finite (A.vertexStabilizer v))
    (H : Subgroup G) [IsMulTorsionFree H] : IsCancelSMul H X where
  right_cancel' h₁ h₂ x hx := by
    have hstab : ((h₂⁻¹ * h₁ : H) : G) ∈ MulAction.stabilizer G x := by
      change (h₂⁻¹ * h₁) • x = x; rw [mul_smul, hx, inv_smul_smul]
    have _ := A.finite_stabilizer_of_finite_vert_stabilizers cellOf hcell hfin x
    obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp
      (isMulTorsion_of_finite (⟨((h₂⁻¹ * h₁ : H) : G), hstab⟩ : MulAction.stabilizer G x))
    have hHpow : (h₂⁻¹ * h₁) ^ n = 1 := Subtype.ext <| by
      simpa only [SubmonoidClass.coe_pow, OneMemClass.coe_one] using congrArg Subtype.val hpow
    exact (inv_mul_eq_one.mp (IsMulTorsionFree.eq_of_pow_eq_pow_of_commute (Nat.ne_of_gt hn)
      (Commute.one_right _) (by simpa only [one_pow] using hHpow))).symm

/-- Every torsion-free subgroup acts freely on `C.Cell` when all $0$-cell stabilizers are finite. -/
theorem isCancelSMul_cell_of_finite_vert_stabilizers
    (hfin : ∀ v : C.graph.V, Finite (A.vertexStabilizer v)) (H : Subgroup G) [IsMulTorsionFree H] :
    let _ := A.cellAction; IsCancelSMul H C.Cell :=
  let _ := A.cellAction; A.isCancelSMul_of_finite_vert_stabilizers id (fun _ _ ↦ rfl) hfin H

/-- Every torsion-free subgroup acts freely on `C.graph.V` when $0$-cell stabilizers are finite. -/
theorem isCancelSMul_vertex_of_finite_vert_stabilizers
    (hfin : ∀ v : C.graph.V, Finite (A.vertexStabilizer v)) (H : Subgroup G) [IsMulTorsionFree H] :
    let _ := A.vertexAction; IsCancelSMul H C.graph.V :=
  let _ := A.vertexAction; A.isCancelSMul_of_finite_vert_stabilizers Sum.inl (fun _ _ ↦ rfl) hfin H

/-- Every torsion-free subgroup acts freely on `C.graph.GeomEdge` when $0$-cell stabilizers are
finite. -/
theorem isCancelSMul_geomEdge_of_finite_vert_stabilizers
    (hfin : ∀ v : C.graph.V, Finite (A.vertexStabilizer v)) (H : Subgroup G) [IsMulTorsionFree H] :
    let _ := A.geomEdgeAction; IsCancelSMul H C.graph.GeomEdge :=
  let _ := A.geomEdgeAction
  A.isCancelSMul_of_finite_vert_stabilizers (Sum.inr ∘ Sum.inl) (fun _ _ ↦ rfl) hfin H

/-- Every torsion-free subgroup acts freely on `C.Face` when $0$-cell stabilizers are finite. -/
theorem isCancelSMul_face_of_finite_vert_stabilizers
    (hfin : ∀ v : C.graph.V, Finite (A.vertexStabilizer v)) (H : Subgroup G) [IsMulTorsionFree H] :
    let _ := A.faceAction; IsCancelSMul H C.Face :=
  let _ := A.faceAction
  A.isCancelSMul_of_finite_vert_stabilizers (Sum.inr ∘ Sum.inr) (fun _ _ ↦ rfl) hfin H
end CellularAction
end CellsAndActions

/-! ### 5. Commuting-Generator Vertical Fiber Contraction -/

section CommutingGenerators
/-- Net signed exponent of generator `i` in a signed word `w : List (ι × Bool)`. -/
def wordExponent {ι : Type*} [DecidableEq ι] (w : List (ι × Bool)) (i : ι) : ℤ :=
  (w.count (i, true) : ℤ) - (w.count (i, false) : ℤ)

@[simp, grind =] theorem wordExponent_nil {ι : Type*} [DecidableEq ι] (i : ι) :
    wordExponent ([] : List (ι × Bool)) i = 0 := rfl

@[simp, grind =] theorem wordExponent_append {ι : Type*} [DecidableEq ι]
    (w₁ w₂ : List (ι × Bool)) (i : ι) :
    wordExponent (w₁ ++ w₂) i = wordExponent w₁ i + wordExponent w₂ i := by
  simp only [wordExponent, List.count_append, Nat.cast_add]; ring

@[simp, grind =] theorem wordExponent_cons {ι : Type*} [DecidableEq ι]
    (j : ι) (b : Bool) (w : List (ι × Bool)) (i : ι) :
    wordExponent ((j, b) :: w) i =
      wordExponent w i + if j = i then (if b then 1 else -1) else 0 := by
  by_cases h : j = i
  · subst h; cases b <;> simp [wordExponent] <;> omega
  · cases b <;> simp [wordExponent, h]

private theorem exists_mem_flip_of_wordExponent_eq_zero {ι : Type*} [DecidableEq ι]
    (i : ι) (b : Bool) (w : List (ι × Bool)) (hw : wordExponent ((i, b) :: w) i = 0) :
    (i, !b) ∈ w := by
  rw [wordExponent_cons, ite_eq_left rfl] at hw
  cases b <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hw ⊢ <;>
    exact List.count_pos_iff.mp (by unfold wordExponent at hw; omega)

private theorem wordExponent_delete_pair {ι : Type*} [DecidableEq ι]
    (i : ι) (b : Bool) (u v : List (ι × Bool)) (j : ι) :
    wordExponent ((i, b) :: (u ++ (i, !b) :: v)) j = wordExponent (u ++ v) j := by
  cases b <;> simp only [Bool.not_false, Bool.not_true, wordExponent_cons, wordExponent_append,
    Bool.false_eq_true, ↓reduceIte] <;> split_ifs <;> ring

/-- Pairwise commuting permutations `act : ι → Equiv.Perm α` realized by darts in `C` whose
pairwise commutator squares are combinatorially homotopic. -/
structure CommutingLatticeAction (C : PolygonalComplex.{u, v, w}) (ι α : Type*) where
  /-- Pairwise commuting generating permutations on `α`. -/ act : ι → Equiv.Perm α
  /-- Pairwise commutativity of the generators. -/
  comm : ∀ (i j : ι) (x : α), act i (act j x) = act j (act i x)
  /-- Vertex map realizing states of `α` in `C`. -/ embed : α → C.graph.V
  /-- Directed edge in `C` realizing `act i` from `x`. -/ genDart : ι → α → C.graph.E
  /-- Source of `genDart i x` is `embed x`. -/
  src_genDart : ∀ i x, C.graph.src (genDart i x) = embed x
  /-- Target of `genDart i x` is `embed (act i x)`. -/
  tgt_genDart : ∀ i x, C.graph.tgt (genDart i x) = embed (act i x)
  /-- Pairwise commutator squares are combinatorially homotopic in `C`. -/
  comm_square : ∀ (i j : ι) (x : α), C.PathHomotopic
    ((C.dartPath (genDart i x) (src_genDart i x) (tgt_genDart i x)).comp
      (C.dartPath (genDart j (act i x)) (src_genDart j _) (tgt_genDart j _)))
    (((C.dartPath (genDart j x) (src_genDart j x) (tgt_genDart j x)).comp
      (C.dartPath (genDart i (act j x)) (src_genDart i _) (tgt_genDart i _))).cast
      rfl (congrArg embed (comm i j x)))

namespace CommutingLatticeAction
variable {C : PolygonalComplex.{u, v, w}} {ι α : Type*}
/-- Single signed generator step on `α`. -/
def signedStep (L : CommutingLatticeAction C ι α) : ι × Bool → α → α
  | (i, true), x => L.act i x
  | (i, false), x => (L.act i).symm x

/-- Evaluate a signed word `w` starting at `x : α`. -/
def evalWord (L : CommutingLatticeAction C ι α) : List (ι × Bool) → α → α
  | [], x => x
  | a :: w, x => evalWord L w (L.signedStep a x)

/-- Quiver arrow in `C` realizing a single signed generator step `a` from `x`. -/
def signedArrow (L : CommutingLatticeAction C ι α) : (a : ι × Bool) → (x : α) →
    @Quiver.Hom C.graph.V C.graph.toQuiver (L.embed x) (L.embed (L.signedStep a x))
  | (i, true), x => ⟨L.genDart i x, L.src_genDart i x, L.tgt_genDart i x⟩
  | (i, false), x => ⟨C.graph.rev (L.genDart i ((L.act i).symm x)),
      by rw [SerreGraph.src_rev, L.tgt_genDart, Equiv.apply_symm_apply],
      by rw [SerreGraph.tgt_rev, L.src_genDart]; rfl⟩

/-- Path in `C` realizing a signed word `w` starting at `x : α`. -/
def wordPath (L : CommutingLatticeAction C ι α) : (w : List (ι × Bool)) → (x : α) →
    C.graph.Path (L.embed x) (L.embed (L.evalWord w x))
  | [], _ => .nil
  | a :: w, x => (L.signedArrow a x).toPath.comp (wordPath L w (L.signedStep a x))

variable (L : CommutingLatticeAction C ι α)
@[simp, grind =] theorem signedStep_true (i : ι) (x : α) :
    L.signedStep (i, true) x = L.act i x := rfl

@[simp, grind =] theorem signedStep_false (i : ι) (x : α) :
    L.signedStep (i, false) x = (L.act i).symm x := rfl

theorem signedStep_cancel (i : ι) (b : Bool) (x : α) :
    L.signedStep (i, !b) (L.signedStep (i, b) x) = x := by cases b <;> simp

theorem signedStep_comm (a c : ι × Bool) (x : α) :
    L.signedStep a (L.signedStep c x) = L.signedStep c (L.signedStep a x) := by
  rcases a with ⟨i, bi⟩; rcases c with ⟨j, bj⟩; cases bi <;> cases bj
  · apply (L.act i).injective; apply (L.act j).injective
    simp only [signedStep_false, Equiv.apply_symm_apply]; rw [← L.comm i j]; simp
  · apply (L.act i).injective; simp [L.comm i j]
  · apply (L.act j).injective; simp [L.comm j i]
  · exact L.comm i j x

@[simp, grind =] theorem evalWord_nil (x : α) : L.evalWord [] x = x := rfl

@[simp, grind =] theorem evalWord_cons (a : ι × Bool) (w : List (ι × Bool)) (x : α) :
    L.evalWord (a :: w) x = L.evalWord w (L.signedStep a x) := rfl

@[simp, grind =] theorem evalWord_append (w₁ w₂ : List (ι × Bool)) (x : α) :
    L.evalWord (w₁ ++ w₂) x = L.evalWord w₂ (L.evalWord w₁ x) := by
  induction w₁ generalizing x with | nil => rfl | cons a w₁ ih => exact ih (L.signedStep a x)

theorem evalWord_cons_eq_signedStep (a : ι × Bool) (w : List (ι × Bool)) (x : α) :
    L.evalWord (a :: w) x = L.signedStep a (L.evalWord w x) := by
  induction w generalizing x with
  | nil => rfl
  | cons c w ih => simp only [evalWord_cons, L.signedStep_comm c a x]; exact ih (L.signedStep c x)

@[simp, grind =] theorem wordPath_nil (x : α) : L.wordPath [] x = .nil := rfl

@[simp, grind =] theorem wordPath_cons (a : ι × Bool) (w : List (ι × Bool)) (x : α) :
    L.wordPath (a :: w) x = (L.signedArrow a x).toPath.comp (L.wordPath w (L.signedStep a x)) := rfl

private theorem cast_iff_heq {u₁ v₁ u₂ v₂ : C.graph.V} (hu : u₁ = u₂) (hv : v₁ = v₂)
    (p : C.graph.Path u₁ v₁) (q : C.graph.Path u₂ v₂) :
    C.PathHomotopic (p.cast hu hv) q ↔ HEq (PathClass.mk (C := C) p) (PathClass.mk (C := C) q) := by
  subst hu hv; simp [PathClass.mk_eq_mk_iff]

private theorem comp_heq {u₁ v₁ t₁ u₂ v₂ t₂ : C.graph.V} {a₁ : C.PathClass u₁ v₁}
    {a₂ : C.PathClass u₂ v₂} {b₁ : C.PathClass v₁ t₁} {b₂ : C.PathClass v₂ t₂}
    (hu : u₁ = u₂) (hv : v₁ = v₂) (ht : t₁ = t₂) (ha : HEq a₁ a₂) (hb : HEq b₁ b₂) :
    HEq (a₁.comp b₁) (a₂.comp b₂) := by subst hu hv ht; cases ha; cases hb; rfl

private theorem sq_inv_left {u u' v v' w w₁ w₂ z₁ z₂ : C.graph.V} (hu : u' = u) (hv : v' = v)
    (hw₁ : w₁ = w) (hw₂ : w₂ = w) (hz : z₁ = z₂) {a : C.PathClass u v} {b : C.PathClass v z₁}
    {c : C.PathClass u w} {d : C.PathClass w z₂} {a' : C.PathClass v' u'} {c' : C.PathClass u' w₁}
    {b' : C.PathClass v' z₁} {d' : C.PathClass z₁ w₂} (ha : HEq a' a.inv) (hc : HEq c' c)
    (hb : HEq b' b) (hd : HEq d' d.inv) (h : HEq (a.comp b) (c.comp d)) :
    HEq (a'.comp c') (b'.comp d') := by
  subst hu hv hw₁ hw₂ hz; rw [eq_of_heq ha, eq_of_heq hc, eq_of_heq hb, eq_of_heq hd]
  exact heq_of_eq <| by
    calc a.inv.comp c = (a.inv.comp (c.comp d)).comp d.inv := by simp [PathClass.comp_assoc]
      _ = b.comp d.inv := by
        rw [← eq_of_heq h, ← PathClass.comp_assoc, PathClass.inv_comp, PathClass.id_comp]

private theorem sq_inv_both {u u₁ u₂ v v' w w' z₁ z₂ : C.graph.V} (hu₁ : u₁ = u) (hu₂ : u₂ = u)
    (hv : v' = v) (hw : w' = w) (hz : z₁ = z₂) {a : C.PathClass u v} {b : C.PathClass v z₁}
    {c : C.PathClass u w} {d : C.PathClass w z₂} {a' : C.PathClass v' u₁} {b' : C.PathClass z₁ v'}
    {c' : C.PathClass w' u₂} {d' : C.PathClass z₁ w'} (ha : HEq a' a.inv) (hb : HEq b' b.inv)
    (hc : HEq c' c.inv) (hd : HEq d' d.inv) (h : HEq (a.comp b) (c.comp d)) :
    HEq (b'.comp a') (d'.comp c') := by
  subst hu₁ hu₂ hv hw hz; rw [eq_of_heq ha, eq_of_heq hb, eq_of_heq hc, eq_of_heq hd]
  exact heq_of_eq (by rw [← PathClass.inv_comp_eq, ← PathClass.inv_comp_eq, eq_of_heq h])

private def signedClass (a : ι × Bool) (x : α) :
    C.PathClass (L.embed x) (L.embed (L.signedStep a x)) := PathClass.mk (L.signedArrow a x).toPath

private def wordClass (w : List (ι × Bool)) (x : α) :
    C.PathClass (L.embed x) (L.embed (L.evalWord w x)) := PathClass.mk (L.wordPath w x)

private theorem wordClass_cons (a : ι × Bool) (w : List (ι × Bool)) (x : α) :
    L.wordClass (a :: w) x = (L.signedClass a x).comp (L.wordClass w (L.signedStep a x)) := rfl

private theorem signedClass_true_heq (i : ι) {x y : α} (h : x = y) :
    HEq (L.signedClass (i, true) x) (L.signedClass (i, true) y) := by subst h; rfl

private theorem signedClass_false_heq (i : ι) {x y : α} (h : x = L.act i y) :
    HEq (L.signedClass (i, false) x) (L.signedClass (i, true) y).inv := by
  subst h; rw [signedClass, signedClass, PathClass.inv_mk, Quiver.Path.reverse_toPath]
  have heq : ∀ {u v : C.graph.V} (_ : u = v)
      (e₁ : @Quiver.Hom C.graph.V C.graph.toQuiver (L.embed (L.act i y)) u)
      (e₂ : @Quiver.Hom C.graph.V C.graph.toQuiver (L.embed (L.act i y)) v), e₁.val = e₂.val →
      HEq (PathClass.mk (C := C) e₁.toPath) (PathClass.mk (C := C) e₂.toPath) := by
    rintro u _ rfl e₁ e₂ h
    exact heq_of_eq (congrArg (PathClass.mk ∘ Quiver.Hom.toPath) (Subtype.ext h))
  exact heq (congrArg L.embed (Equiv.symm_apply_apply (L.act i) y)) _ _
    (by simp [signedArrow, SerreGraph.reverse_val])

private theorem wordClass_pair_cancel (i : ι) (b : Bool) (x : α) :
    HEq ((L.signedClass (i, b) x).comp (L.signedClass (i, !b) (L.signedStep (i, b) x)))
      (PathClass.id (L.embed x)) := by
  cases b
  · obtain ⟨y, rfl⟩ := (L.act i).surjective x; have h := Equiv.symm_apply_apply (L.act i) y
    exact (comp_heq rfl (congrArg L.embed h) (congrArg L.embed (by simp [signedStep]))
      (L.signedClass_false_heq i rfl) (L.signedClass_true_heq i h)).trans
      (heq_of_eq (PathClass.inv_comp _))
  · exact (comp_heq rfl rfl (congrArg L.embed (Equiv.symm_apply_apply (L.act i) x))
      HEq.rfl (L.signedClass_false_heq i rfl)).trans (heq_of_eq (PathClass.comp_inv _))

private theorem signedClass_comm_sq (i j : ι) (y : α) :
    HEq ((L.signedClass (i, true) y).comp (L.signedClass (j, true) (L.act i y)))
      ((L.signedClass (j, true) y).comp (L.signedClass (i, true) (L.act j y))) :=
  ((cast_iff_heq (C := C) rfl (congrArg L.embed (L.comm i j y)) _ _).mp
    (L.comm_square i j y).symm).symm

private theorem wordClass_swap_ft (i j : ι) (x : α) :
    HEq ((L.signedClass (i, false) x).comp (L.signedClass (j, true) (L.signedStep (i, false) x)))
      ((L.signedClass (j, true) x).comp (L.signedClass (i, false) (L.signedStep (j, true) x))) := by
  obtain ⟨y, rfl⟩ := (L.act i).surjective x; have h := Equiv.symm_apply_apply (L.act i) y
  exact sq_inv_left (congrArg L.embed h) rfl (congrArg L.embed (congrArg (L.act j) h))
    (congrArg L.embed (by simp [L.comm j i y])) (congrArg L.embed (L.comm j i y))
    (L.signedClass_false_heq i rfl) (L.signedClass_true_heq j h) HEq.rfl
    (L.signedClass_false_heq i (L.comm j i y)) (L.signedClass_comm_sq i j y)

private theorem signedClass_swap (a c : ι × Bool) (x : α) :
    HEq ((L.signedClass a x).comp (L.signedClass c (L.signedStep a x)))
      ((L.signedClass c x).comp (L.signedClass a (L.signedStep c x))) := by
  rcases a with ⟨i, bi⟩; rcases c with ⟨j, bj⟩; cases bi <;> cases bj
  · obtain ⟨y, rfl⟩ := ((L.act j).trans (L.act i)).surjective x
    exact sq_inv_both (congrArg L.embed (by simp [signedStep]))
      (congrArg L.embed (by simp [signedStep, L.comm i j y]))
      (congrArg L.embed (by simp [signedStep]))
      (congrArg L.embed (by simp [signedStep, L.comm i j y])) (congrArg L.embed (L.comm i j y))
      (L.signedClass_false_heq j (by simp [signedStep])) (L.signedClass_false_heq i rfl)
      (L.signedClass_false_heq i (by simp [signedStep, L.comm i j y]))
      (L.signedClass_false_heq j (L.comm i j y)) (L.signedClass_comm_sq j i y)
  · exact L.wordClass_swap_ft i j x
  · exact (L.wordClass_swap_ft j i x).symm
  · exact L.signedClass_comm_sq i j x

/-- Swapping any two signed generators preserves `wordPath` up to `PathHomotopic`. -/
theorem wordPath_swap_homotopic (a c : ι × Bool) (x : α) :
    C.PathHomotopic (L.wordPath [a, c] x)
      ((L.wordPath [c, a] x).cast rfl (congrArg L.embed (L.signedStep_comm a c x))) :=
  ((cast_iff_heq (C := C) rfl (congrArg L.embed (L.signedStep_comm a c x))
    (L.wordPath [c, a] x) (L.wordPath [a, c] x)).mpr <| by
      change HEq (L.wordClass [c, a] x) (L.wordClass [a, c] x)
      have h2 : ∀ p q y, L.wordClass [p, q] y =
          (L.signedClass p y).comp (L.signedClass q (L.signedStep p y)) := fun p q y ↦ by
        rw [wordClass_cons, wordClass_cons]; exact congrArg (PathClass.comp _) (PathClass.comp_id _)
      rw [h2, h2]; exact (L.signedClass_swap a c x).symm).symm

private theorem evalWord_delete_pair (i : ι) (b : Bool) (u v : List (ι × Bool)) (x : α) :
    L.evalWord ((i, b) :: (u ++ (i, !b) :: v)) x = L.evalWord (u ++ v) x := by
  rw [show (i, b) :: (u ++ (i, !b) :: v) = ((i, b) :: u) ++ ((i, !b) :: v) from rfl,
    evalWord_append, evalWord_append, evalWord_cons, L.evalWord_cons_eq_signedStep,
    L.signedStep_cancel]

private theorem wordClass_delete_pair (i : ι) (b : Bool) (u v : List (ι × Bool)) (x : α) :
    HEq (L.wordClass ((i, b) :: (u ++ (i, !b) :: v)) x) (L.wordClass (u ++ v) x) := by
  induction u generalizing x with
  | nil =>
      rw [List.nil_append, List.nil_append, wordClass_cons, wordClass_cons]
      have hcan := L.signedStep_cancel i b x
      exact (heq_of_eq (PathClass.comp_assoc _ _ _).symm).trans
        ((comp_heq rfl (congrArg L.embed hcan) (congrArg L.embed (by rw [hcan]))
          (L.wordClass_pair_cancel i b x) (by rw [hcan])).trans (heq_of_eq (PathClass.id_comp _)))
  | cons c u ih =>
      rw [List.cons_append, List.cons_append]; have hcm := L.signedStep_comm c (i, b) x
      refine ((by
        rw [wordClass_cons, wordClass_cons, wordClass_cons, wordClass_cons]
        exact (heq_of_eq (PathClass.comp_assoc _ _ _).symm).trans
          ((comp_heq rfl (congrArg L.embed hcm) (congrArg L.embed (by rw [hcm]; rfl))
            (L.signedClass_swap (i, b) c x) (by rw [hcm]; exact HEq.rfl)).trans
            (heq_of_eq (PathClass.comp_assoc _ _ _))) :
        HEq (L.wordClass ((i, b) :: c :: (u ++ (i, !b) :: v)) x)
          (L.wordClass (c :: (i, b) :: (u ++ (i, !b) :: v)) x))).trans (by
        rw [wordClass_cons, wordClass_cons]
        exact comp_heq rfl rfl
          (congrArg L.embed (L.evalWord_delete_pair i b u v (L.signedStep c x)))
          HEq.rfl (ih (L.signedStep c x)))

private theorem evalWord_and_wordClass_of_wordExponent_eq_zero [DecidableEq ι]
    (w : List (ι × Bool)) (hw : ∀ i : ι, wordExponent w i = 0) (x : α) :
    L.evalWord w x = x ∧ HEq (L.wordClass w x) (PathClass.id (L.embed x)) := by
  induction hn : w.length using Nat.strong_induction_on generalizing w x with
  | ind n ih =>
      cases w with
      | nil => exact ⟨rfl, HEq.rfl⟩
      | cons a w' =>
          rcases a with ⟨i, b⟩
          obtain ⟨u, v, rfl⟩ := List.append_of_mem
            (exists_mem_flip_of_wordExponent_eq_zero i b w' (hw i))
          obtain ⟨he, hc⟩ := ih (u ++ v).length (by rw [← hn]; simp) (u ++ v)
            (fun j ↦ by rw [← wordExponent_delete_pair i b u v j]; exact hw j) x rfl
          exact ⟨(L.evalWord_delete_pair i b u v x).trans he,
            (L.wordClass_delete_pair i b u v x).trans hc⟩

/-- A signed word with zero net exponent in every generator fixes every state `x : α`. -/
theorem evalWord_eq_self_of_wordExponent_eq_zero [DecidableEq ι]
    (w : List (ι × Bool)) (hw : ∀ i : ι, wordExponent w i = 0) (x : α) : L.evalWord w x = x :=
  (L.evalWord_and_wordClass_of_wordExponent_eq_zero w hw x).1

/-- Commuting-generator contraction theorem: any signed word path in a `CommutingLatticeAction`
whose net exponent in every generator `i : ι` is `0` is combinatorially null-homotopic in `C`. -/
theorem wordPath_homotopic_nil_of_wordExponent_eq_zero [DecidableEq ι]
    (w : List (ι × Bool)) (hw : ∀ i : ι, wordExponent w i = 0) (x : α) :
    C.PathHomotopic ((L.wordPath w x).cast rfl
      (congrArg L.embed (L.evalWord_eq_self_of_wordExponent_eq_zero w hw x))) .nil :=
  (cast_iff_heq (C := C) rfl
    (congrArg L.embed (L.evalWord_eq_self_of_wordExponent_eq_zero w hw x)) _ _).mpr
    (L.evalWord_and_wordClass_of_wordExponent_eq_zero w hw x).2
end CommutingLatticeAction
end CommutingGenerators

/-! ### 6. Nontrivial Concrete Witnesses (`digonComplex` and `circleComplex`) -/

section Witnesses
/-- Two-element vertex type for the concrete digon and circle polygonal complexes. -/
inductive DigonVertex : Type
  /-- First vertex. -/ | left
  /-- Second vertex. -/ | right
  deriving DecidableEq

/-- Swap the two vertices of `DigonVertex`. -/
def DigonVertex.swap : DigonVertex → DigonVertex | .left => .right | .right => .left

/-- The $1$-skeleton with two vertices (`DigonVertex`) and two parallel edges. -/
def digonGraph : SerreGraph.{0, 0} where
  V := DigonVertex; E := Bool × DigonVertex; src e := e.2; rev e := (e.1, e.2.swap)
  rev_rev e := by rcases e with ⟨k, s⟩; cases s <;> rfl
  rev_ne e h := by rcases e with ⟨k, s⟩; cases s <;> simp [DigonVertex.swap] at h

/-- The digon polygonal complex: two vertices, two parallel edges, and one $2$-gon face. -/
def digonComplex : PolygonalComplex.{0, 0, 0} where
  graph := digonGraph; Face := Unit; sides _ := 2; sides_pos _ := by decide
  side _ i := if i.val = 0 then (false, .left) else (true, .right)
  tgt_side _ i := by fin_cases i <;> rfl

/-- The faceless $2$-edge circle polygonal complex on `digonGraph` with no $2$-cells. -/
def circleComplex : PolygonalComplex.{0, 0, 0} where
  graph := digonGraph; Face := PEmpty
  sides f := f.elim; sides_pos f := f.elim; side f := f.elim; tgt_side f := f.elim

private def digonV₀ : digonComplex.graph.V := DigonVertex.left

private def digonV₁ : digonComplex.graph.V := DigonVertex.right

private def digonArrowL (k : Bool) :
    @Quiver.Hom digonComplex.graph.V digonComplex.graph.toQuiver digonV₀ digonV₁ :=
  ⟨(k, .left), rfl, rfl⟩

private def digonArrowR (k : Bool) :
    @Quiver.Hom digonComplex.graph.V digonComplex.graph.toQuiver digonV₁ digonV₀ :=
  ⟨(k, .right), rfl, rfl⟩

private theorem digonGraph_connected : digonGraph.Connected := by
  rw [digonGraph.connected_iff, digonGraph.preconnected_iff]; refine ⟨⟨digonV₀⟩, fun u v ↦ ?_⟩
  cases u <;> cases v <;> first | exact ⟨.nil⟩ | exact ⟨(digonArrowL false).toPath⟩ |
    exact ⟨(digonArrowR false).toPath⟩

/-- Positive `[Nontrivial]` witness: `digonComplex` is simply connected. -/
theorem isSimplyConnected_digonComplex : digonComplex.IsSimplyConnected := by
  refine digonComplex.isSimplyConnected_of_connected_basepoint
    (digonComplex.isPathConnected_iff_connected.mpr digonGraph_connected) digonV₀ fun p ↦ ?_
  let a : digonComplex.PathClass digonV₀ digonV₁ := PathClass.mk (digonArrowL false).toPath
  have hR : ∀ k, PathClass.mk (C := digonComplex) (digonArrowR k).toPath = a.inv := by
    intro k; cases k
    · rw [PathClass.inv_mk, Quiver.Path.reverse_toPath]
      exact congrArg (PathClass.mk ∘ Quiver.Hom.toPath)
        (Subtype.ext (digonComplex.graph.reverse_val (digonArrowL false)).symm)
    · have hf : a.comp (PathClass.mk (C := digonComplex) (digonArrowR true).toPath) =
          PathClass.id digonV₀ :=
        Quotient.sound (PathHomotopic.face_boundary (C := digonComplex) ())
      rw [← PathClass.id_comp (PathClass.mk (digonArrowR true).toPath), ← PathClass.inv_comp a,
        PathClass.comp_assoc, hf, PathClass.comp_id]
  have hL : ∀ k, PathClass.mk (C := digonComplex) (digonArrowL k).toPath = a := by
    intro k; cases k
    · rfl
    · have hr := congrArg PathClass.inv (hR true)
      rw [PathClass.inv_inv, PathClass.inv_mk, Quiver.Path.reverse_toPath,
        show Quiver.reverse (digonArrowR true) = digonArrowL true from
          Subtype.ext (digonComplex.graph.reverse_val (digonArrowR true))] at hr; exact hr
  have hmain : ∀ {v : digonComplex.graph.V} (q : digonComplex.graph.Path digonV₀ v),
      match v with
      | .left => PathClass.mk (C := digonComplex) q = PathClass.id digonV₀
      | .right => PathClass.mk (C := digonComplex) q = a := by
    intro v q; induction q with
    | nil => rfl
    | @cons b c q e ih =>
        rcases e with ⟨⟨k, s⟩, hsrc, htgt⟩; cases s
        · change digonV₀ = b at hsrc; change digonV₁ = c at htgt; subst hsrc htgt
          change PathClass.mk (C := digonComplex) q = PathClass.id digonV₀ at ih
          change PathClass.mk (C := digonComplex) (q.cons (digonArrowL k)) = a
          rw [← Quiver.Path.comp_toPath_eq_cons, ← PathClass.comp_mk, ih, PathClass.id_comp, hL k]
        · change digonV₁ = b at hsrc; change digonV₀ = c at htgt; subst hsrc htgt
          change PathClass.mk (C := digonComplex) q = a at ih
          change PathClass.mk (C := digonComplex) (q.cons (digonArrowR k)) = PathClass.id digonV₀
          rw [← Quiver.Path.comp_toPath_eq_cons, ← PathClass.comp_mk, ih, hR k, PathClass.comp_inv]
  exact (PathClass.mk_eq_mk_iff (C := digonComplex)).mp (hmain p)

/-- `circleComplex` is path-connected. -/
theorem isPathConnected_circleComplex : circleComplex.IsPathConnected :=
  circleComplex.isPathConnected_iff_connected.mpr digonGraph_connected

private def circleWeight (e : circleComplex.graph.E) : ℤ :=
  if e.1 = false then (match e.2 with | .left => 1 | .right => -1) else 0

private def circlePathWeight {u v : circleComplex.graph.V} (p : circleComplex.graph.Path u v) : ℤ :=
  ((SerreGraph.Path.darts circleComplex.graph p).map circleWeight).sum

private theorem circlePathWeight_eq_of_pathHomotopic {u v : circleComplex.graph.V}
    {p q : circleComplex.graph.Path u v} (h : circleComplex.PathHomotopic p q) :
    circlePathWeight p = circlePathWeight q := by
  induction h with
  | refl _ => rfl | symm _ ih => exact ih.symm | trans _ _ h₁ h₂ => exact h₁.trans h₂
  | cancel_backtrack p e q =>
      simp only [circlePathWeight, SerreGraph.Path.darts_comp, SerreGraph.Path.darts_cons,
        List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        SerreGraph.reverse_val]
      rcases e.val with ⟨k, s⟩
      cases k <;> cases s <;> simp [circleWeight, circleComplex, digonGraph, DigonVertex.swap]
  | cancel_face f _ _ => exact f.elim

/-- Negative `[Nontrivial]` witness: `circleComplex` is path-connected but not simply connected. -/
theorem not_isSimplyConnected_circleComplex : ¬ circleComplex.IsSimplyConnected := by
  intro hsc
  let loop : circleComplex.graph.Path digonV₀ digonV₀ :=
    (digonArrowL false).toPath.comp (digonArrowR true).toPath
  have hwt := circlePathWeight_eq_of_pathHomotopic (hsc.2 digonV₀ loop)
  have h1 : circlePathWeight loop = 1 := by
    have hd : SerreGraph.Path.darts circleComplex.graph loop =
        [(false, DigonVertex.left), (true, DigonVertex.right)] :=
      (SerreGraph.Path.darts_comp digonGraph _ _).trans (congrArg₂ (· ++ ·)
        (SerreGraph.Path.darts_toPath digonGraph _) (SerreGraph.Path.darts_toPath digonGraph _))
    exact (congrArg (fun l ↦ (l.map circleWeight).sum) hd).trans rfl
  have h0 : circlePathWeight (Quiver.Path.nil : circleComplex.graph.Path digonV₀ digonV₀) = 0 :=
    (congrArg (fun l ↦ (l.map circleWeight).sum) (SerreGraph.Path.darts_nil _ _)).trans rfl
  omega
end Witnesses

end TauCeti.PolygonalComplex
