module

public import PaperLib.Combinatorics.Digraph.Eulerian
public import PaperLib.Combinatorics.Digraph.Metric
public import PaperLib.Combinatorics.RibbonGraph.EdgeDeletion

/-!
# Hypermaps, Canonical Orientations, Leftmost Geodesics, and Cyclic Covers

Face-bicolored ribbon graphs, canonical/boundary-relaxed orientations, leftmost directed geodesics,
and cyclic universal covers on `PaperLib.RibbonGraph`.

## Main declarations

* `IsProperFaceColoring`, `IsEdgeOrientation`, `IsFaceConsistent`,
  `properFaceColoringEquivFaceConsistent`, `IsInnerFaceConsistent`, `orientedDigraph`,
  `IsOrientedWalk`, `OrientedWalk`, `edist_orientedDigraph_eq_iInf_orientedWalk`
* `IsFaceConsistent.outDartCount_eq_inDartCount`, `IsFaceConsistent.isBalanced_orientedDigraph`,
  `IsConnected.isStronglyConnected_orientedDigraph`,
  `IsConnected.exists_boundary_reachable_of_isInnerFaceConsistent`
* `IsGeodesicDart`, `leftmostGeodesicStep`, `leftmostGeodesic`, `cornerAfter`,
  `leftmostGeodesic_drop_eq_of_cornerAfter_eq`, `leftmostGeodesic_drop_eq_of_getElem_eq`
* `IsCocycle`, `faceCirculation`, `coverRot`, `coverEdgeRev`, `coverFacePerm`, `deckShift`,
  `liftOrientation`, `coverFacePerm_pow_faceDegree`, `IsConnected.exists_separating_cocycle`,
  `triangleMap`, `exists_nontrivial_hypermap_witnesses`, `exists_planarBouquet_separating_cocycle`

## References

* Marie Albenque, Jérémie Bouttier, *The slice decomposition of planar hypermaps*,
  arXiv:2509.06850 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Equiv Equiv.Perm Finset Relation

namespace PaperLib.RibbonGraph
open TauCeti
universe u

/-! ### 1. Proper Face Bicolorings and Canonical Edge Orientations -/

section FaceColoringAndOrientation
variable (M : RibbonGraph.{u})

private theorem vertexOf_facePerm (d : M.D) :
    M.vertexOf (M.facePerm d) = M.vertexOf (M.edgeRev d) := by
  rw [M.facePerm_eq_rot_inv_mul_edgeRev, Perm.mul_apply]
  simpa using (M.vertexOf_rot (M.rot⁻¹ (M.edgeRev d))).symm

/-- A face `2`-coloring (`true` = black, `false` = white) is proper if adjacent faces differ. -/
def IsProperFaceColoring (color : M.Face → Bool) : Prop :=
  ∀ d : M.D, color (M.faceOf (M.edgeRev d)) ≠ color (M.faceOf d)

theorem isProperFaceColoring_iff (color : M.Face → Bool) :
    M.IsProperFaceColoring color ↔ ∀ d, color (M.faceOf (M.edgeRev d)) ≠ color (M.faceOf d) := .rfl

/-- `isFwd` is an edge orientation if it assigns opposite directions to `d` and `M.edgeRev d`. -/
def IsEdgeOrientation (isFwd : M.D → Bool) : Prop := ∀ d : M.D, isFwd (M.edgeRev d) = !isFwd d

theorem isEdgeOrientation_iff (isFwd : M.D → Bool) :
    M.IsEdgeOrientation isFwd ↔ ∀ d, isFwd (M.edgeRev d) = !isFwd d := .rfl

/-- An edge orientation is face-consistent when `isFwd` is `facePerm`-invariant on every face. -/
def IsFaceConsistent (isFwd : M.D → Bool) : Prop :=
  M.IsEdgeOrientation isFwd ∧ ∀ d : M.D, isFwd (M.facePerm d) = isFwd d

theorem isFaceConsistent_iff (isFwd : M.D → Bool) :
    M.IsFaceConsistent isFwd ↔ M.IsEdgeOrientation isFwd ∧ ∀ d, isFwd (M.facePerm d) = isFwd d :=
  .rfl

/-- Under `IsEdgeOrientation`, `facePerm`-invariance is equivalent to `rot`-alternation. -/
theorem isFaceConsistent_iff_rot_alternating {isFwd : M.D → Bool} (h : M.IsEdgeOrientation isFwd) :
    (∀ d : M.D, isFwd (M.facePerm d) = isFwd d) ↔ ∀ d : M.D, isFwd (M.rot d) = !isFwd d := by
  refine ⟨fun hfp d ↦ ?_, fun hrot d ↦ ?_⟩
  · have h1 := hfp (M.edgeRev (M.rot d))
    rw [M.facePerm_eq_rot_inv_mul_edgeRev, Perm.mul_apply, M.edgeRev_apply_apply, Perm.inv_def,
      M.rot.symm_apply_apply, h (M.rot d)] at h1
    exact Bool.not_inj (by rw [Bool.not_not, h1])
  · have h1 := hrot (M.facePerm d)
    have hc : M.rot (M.facePerm d) = M.edgeRev d := by
      rw [M.facePerm_eq_rot_inv_mul_edgeRev, Perm.mul_apply, Perm.inv_def, M.rot.apply_symm_apply]
    rw [hc, h d] at h1; exact Bool.not_inj h1.symm

/-- A face-consistent orientation alternates around every vertex under `M.rot`. -/
theorem IsFaceConsistent.rot_eq {M : RibbonGraph.{u}} {isFwd : M.D → Bool}
    (h : M.IsFaceConsistent isFwd) (d : M.D) : isFwd (M.rot d) = !isFwd d :=
  (M.isFaceConsistent_iff_rot_alternating h.1).mp h.2 d

/-- Bijection between proper face bicolorings (`c`) and face-consistent orientations
(`c ∘ faceOf`). -/
def properFaceColoringEquivFaceConsistent :
    { color : M.Face → Bool // M.IsProperFaceColoring color } ≃
      { isFwd : M.D → Bool // M.IsFaceConsistent isFwd } where
  toFun c := ⟨fun d ↦ c.val (M.faceOf d), ⟨fun d ↦ by
    have hne := c.property d
    cases h1 : c.val (M.faceOf d) <;> cases h2 : c.val (M.faceOf (M.edgeRev d)) <;> simp_all,
    fun d ↦ by dsimp only; rw [M.faceOf_facePerm]⟩⟩
  invFun o := ⟨Quotient.lift o.val (fun d₁ _ hsc ↦ by
      obtain ⟨k, rfl⟩ := hsc; induction k using Int.induction_on with
      | zero => rfl
      | succ k ih => rw [add_comm
          (k : ℤ) 1, zpow_add, zpow_one, Perm.mul_apply, o.property.2]; exact ih
      | pred k ih =>
        rw [sub_eq_add_neg, add_comm (-k : ℤ) (-1), zpow_add, zpow_neg_one, Perm.mul_apply]
        exact ih.trans (by simpa using o.property.2 (M.facePerm⁻¹ ((M.facePerm ^ (-k : ℤ)) d₁)))),
    fun d ↦ by change o.val (M.edgeRev d) ≠ o.val d; rw [o.property.1 d]; cases o.val d <;> decide⟩
  left_inv _ := Subtype.ext <| funext fun f ↦ Quotient.inductionOn f fun _ ↦ rfl
  right_inv _ := Subtype.ext <| funext fun _ ↦ rfl

@[simp] theorem properFaceColoringEquivFaceConsistent_apply
    (c : { color : M.Face → Bool // M.IsProperFaceColoring color }) (d : M.D) :
    (M.properFaceColoringEquivFaceConsistent c).val d = c.val (M.faceOf d) := (rfl)

@[simp] theorem properFaceColoringEquivFaceConsistent_symm_apply_faceOf
    (o : { isFwd : M.D → Bool // M.IsFaceConsistent isFwd }) (d : M.D) :
    (M.properFaceColoringEquivFaceConsistent.symm o).val (M.faceOf d) = o.val d := (rfl)

/-- A ribbon graph is face-bipartite iff it admits a face-consistent edge orientation. -/
theorem isFaceBipartite_iff_exists_isFaceConsistent :
    M.IsFaceBipartite ↔ ∃ isFwd : M.D → Bool, M.IsFaceConsistent isFwd :=
  M.isFaceBipartite_iff.trans
    ⟨fun ⟨c, hc⟩ ↦ ⟨_, (M.properFaceColoringEquivFaceConsistent ⟨c, hc⟩).property⟩,
      fun ⟨o, ho⟩ ↦ ⟨_, (M.properFaceColoringEquivFaceConsistent.symm ⟨o, ho⟩).property⟩⟩
end FaceColoringAndOrientation

/-! ### 2. Boundary-Relaxed Orientations, Digraph, Oriented Walks, Balance, and Accessibility -/

section DigraphBalanceAndAccessibility
variable (M : RibbonGraph.{u})

/-- Edge orientation whose inner faces (outside `boundaries`) are `facePerm`-consistent cycles. -/
def IsInnerFaceConsistent (boundaries : Set M.Face) (isFwd : M.D → Bool) : Prop :=
  M.IsEdgeOrientation isFwd ∧ ∀ d : M.D, M.faceOf d ∉ boundaries → isFwd (M.facePerm d) = isFwd d

theorem isInnerFaceConsistent_iff (boundaries : Set M.Face) (isFwd : M.D → Bool) :
    M.IsInnerFaceConsistent boundaries isFwd ↔
      M.IsEdgeOrientation isFwd ∧ ∀ d, M.faceOf d ∉ boundaries → isFwd (M.facePerm d) = isFwd d :=
  .rfl

@[simp] theorem isInnerFaceConsistent_empty_iff (isFwd : M.D → Bool) :
    M.IsInnerFaceConsistent ∅ isFwd ↔ M.IsFaceConsistent isFwd := by
  simp [isInnerFaceConsistent_iff, isFaceConsistent_iff]

/-- Every face-consistent orientation is inner-face-consistent for any boundary set. -/
theorem IsFaceConsistent.isInnerFaceConsistent {M : RibbonGraph.{u}} {isFwd : M.D → Bool}
    (h : M.IsFaceConsistent isFwd) (boundaries : Set M.Face) :
    M.IsInnerFaceConsistent boundaries isFwd := ⟨h.1, fun d _ ↦ h.2 d⟩

/-- Directed graph on `M.Vertex` induced by forward darts of `isFwd`. -/
def orientedDigraph (isFwd : M.D → Bool) : Digraph M.Vertex where
  Adj u v := ∃ d : M.D, isFwd d = true ∧ M.vertexOf d = u ∧ M.vertexOf (M.edgeRev d) = v

@[simp] theorem orientedDigraph_adj (isFwd : M.D → Bool) (u v : M.Vertex) :
    (M.orientedDigraph isFwd).Adj u v ↔
      ∃ d : M.D, isFwd d = true ∧ M.vertexOf d = u ∧ M.vertexOf (M.edgeRev d) = v := .rfl

/-- Reversing an edge orientation reverses the induced digraph. -/
theorem orientedDigraph_not_eq_reverse {M : RibbonGraph.{u}} {isFwd : M.D → Bool}
    (hori : M.IsEdgeOrientation isFwd) :
    M.orientedDigraph (fun d ↦ !isFwd d) = (M.orientedDigraph isFwd).reverse := by
  ext u v; simp only [orientedDigraph_adj, Digraph.reverse_adj]
  exact ⟨fun ⟨d, hd, hu, hv⟩ ↦ ⟨M.edgeRev d, by rwa [hori d], hv, by rwa [M.edgeRev_apply_apply]⟩,
    fun ⟨d, hd, hu, hv⟩ ↦ ⟨M.edgeRev d, by rwa [hori d, Bool.not_not], hv,
      by rwa [M.edgeRev_apply_apply]⟩⟩

/-- Chained dart-level directed walk from `u` to `v` of forward darts under `isFwd`. -/
def IsOrientedWalk (isFwd : M.D → Bool) : M.Vertex → M.Vertex → List M.D → Prop
  | u, v, [] => u = v
  | u, v, d :: ds =>
    isFwd d = true ∧ M.vertexOf d = u ∧ IsOrientedWalk isFwd (M.vertexOf (M.edgeRev d)) v ds

@[simp] theorem isOrientedWalk_nil (isFwd : M.D → Bool) (u v : M.Vertex) :
    M.IsOrientedWalk isFwd u v [] ↔ u = v := .rfl

@[simp] theorem isOrientedWalk_cons (isFwd : M.D → Bool) (u v : M.Vertex) (d : M.D)
    (ds : List M.D) : M.IsOrientedWalk isFwd u v (d :: ds) ↔
      isFwd d = true ∧ M.vertexOf d = u ∧
        M.IsOrientedWalk isFwd (M.vertexOf (M.edgeRev d)) v ds := .rfl

/-- Concatenating two dart-level oriented walks yields an oriented walk. -/
theorem IsOrientedWalk.append {M : RibbonGraph.{u}} {isFwd : M.D → Bool} {u v w : M.Vertex}
    {ds₁ ds₂ : List M.D} (h₁ : M.IsOrientedWalk isFwd u v ds₁)
    (h₂ : M.IsOrientedWalk isFwd v w ds₂) : M.IsOrientedWalk isFwd u w (ds₁ ++ ds₂) := by
  induction ds₁ generalizing u with
  | nil => exact h₁ ▸ h₂
  | cons _ _ ih => exact ⟨h₁.1, h₁.2.1, ih h₁.2.2⟩

/-- Bundled dart-level directed walk in `(M, isFwd)` with `start`, `target`, and `darts`. -/
structure OrientedWalk (isFwd : M.D → Bool) where
  /-- Starting vertex of the walk. -/
  start : M.Vertex
  /-- Target vertex of the walk. -/
  target : M.Vertex
  /-- Sequence of traversed forward darts. -/
  darts : List M.D
  /-- Chaining and forward-orientation validity of `darts`. -/
  valid : M.IsOrientedWalk isFwd start target darts

@[ext] theorem OrientedWalk.ext {M : RibbonGraph.{u}} {isFwd : M.D → Bool}
    {w₁ w₂ : M.OrientedWalk isFwd} (hs : w₁.start = w₂.start) (ht : w₁.target = w₂.target)
    (hd : w₁.darts = w₂.darts) : w₁ = w₂ := by
  cases w₁; cases w₂; simp only at hs ht hd; subst hs ht hd; rfl

/-- The length (number of darts) of an oriented walk. -/
def OrientedWalk.length {M : RibbonGraph.{u}} {isFwd : M.D → Bool} (w : M.OrientedWalk isFwd) : ℕ :=
  w.darts.length

theorem OrientedWalk.length_def {M : RibbonGraph.{u}} {isFwd : M.D → Bool}
    (w : M.OrientedWalk isFwd) : w.length = w.darts.length := (rfl)

/-- Sequence of `ds.length + 1` vertices visited along `ds` starting at `u`. -/
def vertexTrace : M.Vertex → List M.D → List M.Vertex
  | u, [] => [u]
  | u, d :: ds => u :: vertexTrace (M.vertexOf (M.edgeRev d)) ds

/-- Sequence of vertices visited along an `OrientedWalk`. -/
def OrientedWalk.vertexTrace {M : RibbonGraph.{u}} {isFwd : M.D → Bool}
    (w : M.OrientedWalk isFwd) : List M.Vertex := M.vertexTrace w.start w.darts

@[simp] theorem length_vertexTrace (u : M.Vertex) (ds : List M.D) :
    (M.vertexTrace u ds).length = ds.length + 1 := by
  induction ds generalizing u with | nil => rfl | cons _ _ ih => simp [vertexTrace, ih]

/-- Every dart-level oriented walk induces reachability in `M.orientedDigraph isFwd`. -/
theorem IsOrientedWalk.reflTransGen {M : RibbonGraph.{u}} {isFwd : M.D → Bool}
    {u v : M.Vertex} {ds : List M.D} (h : M.IsOrientedWalk isFwd u v ds) :
    ReflTransGen (M.orientedDigraph isFwd).Adj u v := by
  induction ds generalizing u with
  | nil => exact h ▸ .refl
  | cons d _ ih => exact .head ⟨d, h.1, h.2.1, rfl⟩ (ih h.2.2)

private theorem exists_isOrientedWalk_of_arrowWalk {M : RibbonGraph.{u}} {isFwd : M.D → Bool}
    {u v : M.Vertex} (p : TauCeti.ArrowWalk (M.orientedDigraph isFwd).AdjHom u v) :
    ∃ ds : List M.D, M.IsOrientedWalk isFwd u v ds ∧ ds.length = p.length := by
  induction p with
  | nil => exact ⟨[], rfl, rfl⟩
  | @cons _ _ _ e ih =>
    obtain ⟨ds, hds, hlen⟩ := ih; obtain ⟨d, hd, hx, hy⟩ := e.down
    exact ⟨ds ++ [d], hds.append ⟨hd, hx, hy⟩, by rw [List.length_append, hlen]; rfl⟩

/-- Directed distance is bounded above by the length of any dart-level oriented walk. -/
theorem IsOrientedWalk.edist_le_length {M : RibbonGraph.{u}} {isFwd : M.D → Bool}
    {u v : M.Vertex} {ds : List M.D} (h : M.IsOrientedWalk isFwd u v ds) :
    (M.orientedDigraph isFwd).edist u v ≤ ds.length := by
  induction ds generalizing u with
  | nil => subst h; simp
  | cons d ds ih =>
    have htri := Digraph.edist_triangle (M.orientedDigraph isFwd) u (M.vertexOf (M.edgeRev d)) v
    have hadj := Digraph.edist_le_of_adj (D := M.orientedDigraph isFwd) ⟨d, h.1, h.2.1, rfl⟩
    simpa [add_comm] using htri.trans (add_le_add hadj (ih h.2.2))

/-- Reachability in `M.orientedDigraph isFwd` is equivalent to existence of an `OrientedWalk`. -/
theorem reflTransGen_orientedDigraph_iff_exists_orientedWalk (isFwd : M.D → Bool)
    (u v : M.Vertex) : ReflTransGen (M.orientedDigraph isFwd).Adj u v ↔
      ∃ w : M.OrientedWalk isFwd, w.start = u ∧ w.target = v := by
  refine ⟨fun h ↦ ?_, fun ⟨w, hs, ht⟩ ↦ (hs ▸ ht ▸ w.valid).reflTransGen⟩
  obtain ⟨p⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr h
  obtain ⟨ds, hds, _⟩ := exists_isOrientedWalk_of_arrowWalk p; exact ⟨⟨u, v, ds, hds⟩, rfl, rfl⟩

/-- `(M.orientedDigraph isFwd).edist u v ≤ n` iff an oriented walk of length `≤ n` exists. -/
theorem edist_le_iff_exists_isOrientedWalk (isFwd : M.D → Bool) (u v : M.Vertex) (n : ℕ) :
    (M.orientedDigraph isFwd).edist u v ≤ n ↔
      ∃ ds : List M.D, M.IsOrientedWalk isFwd u v ds ∧ ds.length ≤ n := by
  rw [Digraph.edist_le_iff_exists_arrowWalk]
  exact ⟨fun ⟨p, hp⟩ ↦ let ⟨ds, hds, hlen⟩ := exists_isOrientedWalk_of_arrowWalk p
    ⟨ds, hds, hlen.le.trans hp⟩, fun ⟨_, hds, hlen⟩ ↦ Digraph.edist_le_iff_exists_arrowWalk.mp
      (hds.edist_le_length.trans (Nat.cast_le.mpr hlen))⟩

/-- `(M.orientedDigraph isFwd).edist u v` equals the infimum of lengths of `OrientedWalk`s. -/
theorem edist_orientedDigraph_eq_iInf_orientedWalk (isFwd : M.D → Bool) (u v : M.Vertex) :
    (M.orientedDigraph isFwd).edist u v =
      ⨅ w : { w : M.OrientedWalk isFwd // w.start = u ∧ w.target = v }, (w.val.length : ℕ∞) := by
  refine le_antisymm (le_iInf fun ⟨w, hs, ht⟩ ↦ (hs ▸ ht ▸ w.valid).edist_le_length) ?_
  rw [Digraph.edist_def]; refine le_iInf fun p ↦ ?_
  obtain ⟨ds, hds, hlen⟩ := exists_isOrientedWalk_of_arrowWalk p
  exact (iInf_le (fun w : { w : M.OrientedWalk isFwd // w.start = u ∧ w.target = v } ↦
    (w.val.length : ℕ∞)) ⟨⟨u, v, ds, hds⟩, rfl, rfl⟩).trans
    (by simp [OrientedWalk.length_def, hlen])

/-- **Dart-level balance away from boundaries**: non-boundary vertices have equal out/in darts. -/
theorem outDartCount_eq_inDartCount_of_not_incident {M : RibbonGraph.{u}}
    {boundaries : Set M.Face} {isFwd : M.D → Bool}
    (hcons : M.IsInnerFaceConsistent boundaries isFwd) (v : M.Vertex)
    (hv : ∀ d : M.D, M.vertexOf d = v → M.faceOf d ∉ boundaries) :
    (univ.filter fun d : M.D ↦ M.vertexOf d = v ∧ isFwd d = true).card =
      (univ.filter fun d : M.D ↦ M.vertexOf (M.edgeRev d) = v ∧ isFwd d = true).card := by
  refine card_bij (fun d _ ↦ M.facePerm⁻¹ d) ?_ (fun _ _ _ _ h ↦ M.facePerm⁻¹.injective h) ?_
  · intro d hd; obtain ⟨_, hdv, hdf⟩ := mem_filter.mp hd
    have hvp := vertexOf_facePerm M (M.facePerm⁻¹ d)
    have hf : M.faceOf (M.facePerm⁻¹ d) = M.faceOf d := by
      simpa using (M.faceOf_facePerm (M.facePerm⁻¹ d)).symm
    have hfp := hcons.2 (M.facePerm⁻¹ d) (hf.symm ▸ hv d hdv)
    rw [Perm.inv_def, M.facePerm.apply_symm_apply] at hvp hfp
    exact mem_filter.mpr ⟨mem_univ _, hvp.symm.trans hdv, hfp.symm.trans hdf⟩
  · intro d' hd'; obtain ⟨_, hd'v, hd'f⟩ := mem_filter.mp hd'
    have hvp : M.vertexOf (M.facePerm d') = v := (vertexOf_facePerm M d').trans hd'v
    exact ⟨M.facePerm d', mem_filter.mpr ⟨mem_univ _, hvp,
      (hcons.2 d' ((M.faceOf_facePerm d') ▸ hv (M.facePerm d') hvp)).trans hd'f⟩,
      by rw [Perm.inv_def, M.facePerm.symm_apply_apply]⟩

/-- **Vertex out/in balance**: under `IsFaceConsistent`, every vertex has equal out/in darts. -/
theorem IsFaceConsistent.outDartCount_eq_inDartCount {M : RibbonGraph.{u}} {isFwd : M.D → Bool}
    (hcons : M.IsFaceConsistent isFwd) (v : M.Vertex) :
    (univ.filter fun d : M.D ↦ M.vertexOf d = v ∧ isFwd d = true).card =
      (univ.filter fun d : M.D ↦ M.vertexOf (M.edgeRev d) = v ∧ isFwd d = true).card :=
  outDartCount_eq_inDartCount_of_not_incident (hcons.isInnerFaceConsistent ∅) v (fun _ _ ↦ id)

/-- Without parallel forward darts, `IsFaceConsistent` implies `Digraph.IsBalanced`. -/
theorem IsFaceConsistent.isBalanced_orientedDigraph {M : RibbonGraph.{u}} {isFwd : M.D → Bool}
    (hcons : M.IsFaceConsistent isFwd)
    (hinj : ∀ d₁ d₂ : M.D, isFwd d₁ = true → isFwd d₂ = true →
      M.vertexOf d₁ = M.vertexOf d₂ → M.vertexOf (M.edgeRev d₁) = M.vertexOf (M.edgeRev d₂) →
      d₁ = d₂) : (M.orientedDigraph isFwd).IsBalanced := fun v ↦ by
  classical
  have hbij : ∀ (s t : M.D → M.Vertex),
      (∀ d₁ d₂, isFwd d₁ = true → isFwd d₂ = true → s d₁ = s d₂ → t d₁ = t d₂ → d₁ = d₂) →
      (univ.filter fun d : M.D ↦ s d = v ∧ isFwd d = true).card =
        (univ.filter fun w ↦ ∃ d, isFwd d = true ∧ s d = v ∧ t d = w).card := fun s t hi ↦
    card_bij (fun d _ ↦ t d)
      (fun d hd ↦ let ⟨_, hv, hf⟩ := mem_filter.mp hd; mem_filter.mpr ⟨mem_univ _, d, hf, hv, rfl⟩)
      (fun d₁ h₁ d₂ h₂ h ↦ hi d₁ d₂ (mem_filter.mp h₁).2.2 (mem_filter.mp h₂).2.2
        ((mem_filter.mp h₁).2.1.trans (mem_filter.mp h₂).2.1.symm) h)
      (fun w hw ↦ let ⟨_, d, hf, hv, h⟩ := mem_filter.mp hw
        ⟨d, mem_filter.mpr ⟨mem_univ _, hv, hf⟩, h⟩)
  rw [Digraph.inDegree_eq_card_filter, Digraph.outDegree_eq_card_filter]
  have h1 : (univ.filter fun u ↦ (M.orientedDigraph isFwd).Adj u v) = univ.filter fun w ↦
      ∃ d, isFwd d = true ∧ M.vertexOf (M.edgeRev d) = v ∧ M.vertexOf d = w := by
    ext u; simp only [mem_filter, mem_univ, true_and, orientedDigraph_adj]
    exact ⟨fun ⟨d, hf, h₁, h₂⟩ ↦ ⟨d, hf, h₂, h₁⟩, fun ⟨d, hf, h₁, h₂⟩ ↦ ⟨d, hf, h₂, h₁⟩⟩
  have h2 : (univ.filter fun w ↦
      ∃ d, isFwd d = true ∧ M.vertexOf d = v ∧ M.vertexOf (M.edgeRev d) = w) =
      univ.filter fun w ↦ (M.orientedDigraph isFwd).Adj v w := by
    ext w; simp only [mem_filter, mem_univ, true_and, orientedDigraph_adj]
  rw [h1, ← hbij (fun d ↦ M.vertexOf (M.edgeRev d)) M.vertexOf
      (fun d₁ d₂ f₁ f₂ h₁ h₂ ↦ hinj d₁ d₂ f₁ f₂ h₂ h₁),
    ← hcons.outDartCount_eq_inDartCount,
    hbij M.vertexOf (fun d ↦ M.vertexOf (M.edgeRev d)) hinj, h2]

private theorem forall_reflTransGen_of_balanced_reachable {M : RibbonGraph.{u}}
    {isFwd : M.D → Bool} (hM : M.IsConnected) (hori : M.IsEdgeOrientation isFwd) (u : M.Vertex)
    (hbal : ∀ v : M.Vertex, ReflTransGen (M.orientedDigraph isFwd).Adj u v →
      (univ.filter fun d : M.D ↦ M.vertexOf d = v ∧ isFwd d = true).card =
        (univ.filter fun d : M.D ↦ M.vertexOf (M.edgeRev d) = v ∧ isFwd d = true).card) :
    ∀ w : M.Vertex, ReflTransGen (M.orientedDigraph isFwd).Adj u w := by
  classical
  let R := univ.filter fun w : M.Vertex ↦ ReflTransGen (M.orientedDigraph isFwd).Adj u w
  have hfsum : ∀ p : M.D → M.Vertex, (univ.filter fun d : M.D ↦ p d ∈ R ∧ isFwd d = true).card =
      ∑ v ∈ R, (univ.filter fun d : M.D ↦ p d = v ∧ isFwd d = true).card := fun p ↦ by
    rw [← card_biUnion]; · congr 1; ext d; simp [and_comm]
    exact fun _ _ _ _ hne ↦ disjoint_left.mpr fun _ h₁ h₂ ↦
      hne ((mem_filter.mp h₁).2.1.symm.trans (mem_filter.mp h₂).2.1)
  have heq : (univ.filter fun d : M.D ↦ M.vertexOf d ∈ R ∧ isFwd d = true).card =
      (univ.filter fun d : M.D ↦ M.vertexOf (M.edgeRev d) ∈ R ∧ isFwd d = true).card := by
    rw [hfsum M.vertexOf, hfsum (fun d ↦ M.vertexOf (M.edgeRev d))]
    exact sum_congr rfl fun v hv ↦ hbal v (mem_filter.mp hv).2
  have hsub : (univ.filter fun d : M.D ↦ M.vertexOf d ∈ R ∧ isFwd d = true) ⊆
      (univ.filter fun d : M.D ↦ M.vertexOf (M.edgeRev d) ∈ R ∧ isFwd d = true) :=
    fun d hd ↦ let ⟨_, hdR, hdf⟩ := mem_filter.mp hd
      mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _,
        (mem_filter.mp hdR).2.tail ⟨d, hdf, rfl, rfl⟩⟩, hdf⟩
  have hsetEq := eq_of_subset_of_card_le hsub heq.ge
  have hdir : ∀ d : M.D, M.vertexOf (M.edgeRev d) ∈ R → M.vertexOf d ∈ R := fun d hd ↦ by
    cases hf : isFwd d
    · have hm := hsub (mem_filter.mpr ⟨mem_univ _, hd, by rw [hori d, hf]; rfl⟩)
      rw [mem_filter, M.edgeRev_apply_apply] at hm; exact hm.2.1
    · have hm : d ∈ univ.filter (fun x : M.D ↦ M.vertexOf (M.edgeRev x) ∈ R ∧ isFwd x = true) :=
        mem_filter.mpr ⟨mem_univ _, hd, hf⟩
      rw [← hsetEq, mem_filter] at hm; exact hm.2.1
  let H : Subgroup (Perm M.D) :=
    { carrier := { τ | ∀ d : M.D, M.vertexOf (τ d) ∈ R ↔ M.vertexOf d ∈ R }
      one_mem' := fun _ ↦ Iff.rfl, mul_mem' := fun h₁ h₂ d ↦ (h₁ _).trans (h₂ d)
      inv_mem' := fun {τ} h d ↦ (h (τ⁻¹ d)).symm.trans (by rw [Perm.inv_def, τ.apply_symm_apply]) }
  have hle : M.monodromyGroup ≤ H := by
    rw [M.monodromyGroup_def, Subgroup.closure_le]
    rintro τ (rfl | rfl) d; · rw [M.vertexOf_rot]
    · exact ⟨hdir d, fun h ↦ hdir (M.edgeRev d) (by rwa [M.edgeRev_apply_apply])⟩
  intro w; obtain ⟨d₀, hd₀⟩ := M.vertexOf_surjective u; obtain ⟨dw, hdw⟩ := M.vertexOf_surjective w
  obtain ⟨g, hg⟩ := (M.isConnected_iff.mp hM).2.exists_smul_eq d₀ dw
  have hg' : (g : Perm M.D) d₀ = dw := hg
  exact hdw ▸ (mem_filter.mp
    (hg' ▸ (hle g.property d₀).mpr (mem_filter.mpr ⟨mem_univ _, hd₀ ▸ .refl⟩))).2

/-- **Strong connectivity of monochromatic hypermaps** (`IsConnected` + `IsFaceConsistent`). -/
theorem IsConnected.isStronglyConnected_orientedDigraph {M : RibbonGraph.{u}}
    {isFwd : M.D → Bool} (hM : M.IsConnected) (hcons : M.IsFaceConsistent isFwd) :
    (M.orientedDigraph isFwd).IsStronglyConnected :=
  Digraph.isStronglyConnected_iff_forall_reflTransGen.mpr fun u ↦
    forall_reflTransGen_of_balanced_reachable hM hcons.1 u fun v _ ↦
      hcons.outDartCount_eq_inDartCount v

/-- **Boundary accessibility**: every vertex reaches a vertex incident to `boundaries`. -/
theorem IsConnected.exists_boundary_reachable_of_isInnerFaceConsistent {M : RibbonGraph.{u}}
    {boundaries : Set M.Face} {isFwd : M.D → Bool} (hM : M.IsConnected)
    (hcons : M.IsInnerFaceConsistent boundaries isFwd) (hb : boundaries.Nonempty) (u : M.Vertex) :
    ∃ w : M.Vertex, (∃ d : M.D, M.faceOf d ∈ boundaries ∧ M.vertexOf d = w) ∧
      ReflTransGen (M.orientedDigraph isFwd).Adj u w := by
  by_contra hno; push Not at hno
  have hall := forall_reflTransGen_of_balanced_reachable hM hcons.1 u fun v hv ↦
    outDartCount_eq_inDartCount_of_not_incident hcons v fun d hdv hdb ↦ hno v ⟨d, hdb, hdv⟩ hv
  obtain ⟨f, hf⟩ := hb; obtain ⟨d, rfl⟩ := M.faceOf_surjective f
  exact hno (M.vertexOf d) ⟨d, hf, rfl⟩ (hall (M.vertexOf d))
end DigraphBalanceAndAccessibility

/-! ### 3. Leftmost Directed Geodesics and Coalescence -/

section LeftmostGeodesic
variable (M : RibbonGraph.{u})

/-- Outgoing forward dart `d` stepping 1 unit closer to a reachable `target` in `edist`. -/
def IsGeodesicDart (isFwd : M.D → Bool) (d : M.D) (target : M.Vertex) : Prop :=
  isFwd d = true ∧ (M.orientedDigraph isFwd).edist (M.vertexOf d) target ≠ ⊤ ∧
    (M.orientedDigraph isFwd).edist (M.vertexOf (M.edgeRev d)) target + 1 =
      (M.orientedDigraph isFwd).edist (M.vertexOf d) target

@[grind =] theorem isGeodesicDart_iff (isFwd : M.D → Bool) (d : M.D) (target : M.Vertex) :
    M.IsGeodesicDart isFwd d target ↔
      isFwd d = true ∧ (M.orientedDigraph isFwd).edist (M.vertexOf d) target ≠ ⊤ ∧
        (M.orientedDigraph isFwd).edist (M.vertexOf (M.edgeRev d)) target + 1 =
          (M.orientedDigraph isFwd).edist (M.vertexOf d) target := .rfl

private theorem vertexOf_rot_inv_pow (κ : M.D) (k : ℕ) :
    M.vertexOf ((M.rot⁻¹ ^ k) κ) = M.vertexOf κ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply]
    have h := (M.vertexOf_rot (M.rot⁻¹ ((M.rot⁻¹ ^ k) κ))).symm
    rw [Perm.inv_def, M.rot.apply_symm_apply] at h; exact h.trans ih

private theorem exists_rot_inv_pow_lt_vertexDegree {M : RibbonGraph.{u}} {κ d : M.D}
    (h : M.vertexOf d = M.vertexOf κ) :
    ∃ k < M.vertexDegree (M.vertexOf κ), (M.rot⁻¹ ^ k) κ = d := by
  have hsc := (Equiv.Perm.sameCycle_inv (f := M.rot)).mpr ((M.vertexOf_eq_vertexOf_iff.mp h).symm)
  obtain ⟨m, -, hm⟩ :=
    hsc.exists_pos_pow_eq_of_mem_periodicPts (M.rot⁻¹.injective.mem_periodicPts κ)
  have hper : Function.minimalPeriod (M.rot⁻¹ : Perm M.D) κ = M.vertexDegree (M.vertexOf κ) := by
    rw [M.vertexDegree_vertexOf_eq_minimalPeriod]
    exact Function.minimalPeriod_eq_minimalPeriod_iff.mpr fun n ↦ by
      simp only [Function.IsPeriodicPt, Function.IsFixedPt, ← Perm.coe_pow]
      rw [inv_pow, Perm.inv_def, Equiv.symm_apply_eq, eq_comm]
  exact ⟨m % M.vertexDegree (M.vertexOf κ), Nat.mod_lt m (M.vertexDegree_pos _), by
    rw [Perm.coe_pow, ← hper, Function.iterate_mod_minimalPeriod_eq, ← Perm.coe_pow]; exact hm⟩

/-- Clockwise-first (`M.rot⁻¹`) outgoing geodesic dart from corner `κ` toward `target`. -/
noncomputable def leftmostGeodesicStep (isFwd : M.D → Bool) (κ : M.D) (target : M.Vertex) :
    Option M.D := by
  classical
  exact if h : ∃ k < M.vertexDegree (M.vertexOf κ), M.IsGeodesicDart isFwd ((M.rot⁻¹ ^ k) κ) target
    then some ((M.rot⁻¹ ^ Nat.find h) κ) else none

/-- Exact minimal-clockwise-step specification of `leftmostGeodesicStep`. -/
theorem leftmostGeodesicStep_eq_some_iff (isFwd : M.D → Bool) (κ d : M.D) (target : M.Vertex) :
    M.leftmostGeodesicStep isFwd κ target = some d ↔
      ∃ k < M.vertexDegree (M.vertexOf κ), (M.rot⁻¹ ^ k) κ = d ∧ M.IsGeodesicDart isFwd d target ∧
        ∀ j < k, ¬ M.IsGeodesicDart isFwd ((M.rot⁻¹ ^ j) κ) target := by
  classical
  simp only [leftmostGeodesicStep]; split_ifs with h
  · refine ⟨fun hEq ↦ ?_, fun ⟨k, hkdeg, hkd, hgd, hmin⟩ ↦ ?_⟩
    · have hs := Nat.find_spec h; have hd := Option.some.inj hEq
      exact ⟨Nat.find h, hs.1, hd, hd ▸ hs.2, fun j hj hg ↦ Nat.find_min h hj ⟨hj.trans hs.1, hg⟩⟩
    · have hle := Nat.find_min' h ⟨hkdeg, hkd.symm ▸ hgd⟩
      have hge : k ≤ Nat.find h := by
        by_contra hlt; exact hmin _ (Nat.lt_of_not_ge hlt) (Nat.find_spec h).2
      rw [le_antisymm hle hge, hkd]
  · simp only [false_iff]; rintro ⟨k, hkdeg, hkd, hgd, _⟩; exact h ⟨k, hkdeg, hkd.symm ▸ hgd⟩

/-- Any dart selected by `leftmostGeodesicStep` starts at `M.vertexOf κ` and is geodesic. -/
theorem leftmostGeodesicStep_spec {M : RibbonGraph.{u}} {isFwd : M.D → Bool} {κ d : M.D}
    {target : M.Vertex} (hd : M.leftmostGeodesicStep isFwd κ target = some d) :
    M.vertexOf d = M.vertexOf κ ∧ M.IsGeodesicDart isFwd d target :=
  let ⟨k, _, hk, hgd, _⟩ := (M.leftmostGeodesicStep_eq_some_iff isFwd κ d target).mp hd
  ⟨hk ▸ vertexOf_rot_inv_pow M κ k, hgd⟩

/-- If `target` is reachable from `M.vertexOf κ` and `≠ M.vertexOf κ`, a geodesic step exists. -/
theorem exists_leftmostGeodesicStep_of_ne_of_reflTransGen (isFwd : M.D → Bool) {κ : M.D}
    {target : M.Vertex} (hne : M.vertexOf κ ≠ target)
    (hreach : ReflTransGen (M.orientedDigraph isFwd).Adj (M.vertexOf κ) target) :
    ∃ d : M.D, M.leftmostGeodesicStep isFwd κ target = some d := by
  have hneTop := Digraph.edist_ne_top_iff_reflTransGen.mpr hreach
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (M.orientedDigraph isFwd).edist (M.vertexOf κ) target = m :=
    ⟨_, (ENat.natCast_toNat hneTop).symm⟩
  have hm0 : m ≠ 0 := fun h0 ↦ hne (Digraph.edist_eq_zero_iff.mp (hm.trans (by simp [h0])))
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
  obtain ⟨ds, hds, hlen⟩ :=
    (M.edist_le_iff_exists_isOrientedWalk isFwd (M.vertexOf κ) target (n + 1)).mp hm.le
  cases ds with
  | nil => exact (hne hds).elim
  | cons d ds' =>
    have htri := Digraph.edist_triangle (M.orientedDigraph isFwd) (M.vertexOf κ)
      (M.vertexOf (M.edgeRev d)) target
    have hadj := Digraph.edist_le_of_adj (D := M.orientedDigraph isFwd) ⟨d, hds.1, hds.2.1, rfl⟩
    have hrem : (M.orientedDigraph isFwd).edist (M.vertexOf (M.edgeRev d)) target ≤ n :=
      hds.2.2.edist_le_length.trans (Nat.cast_le.mpr (by simpa using hlen))
    have hle' : ((n + 1 : ℕ) : ℕ∞) ≤
        (M.orientedDigraph isFwd).edist (M.vertexOf (M.edgeRev d)) target + 1 := by
      rw [add_comm _ (1 : ℕ∞)]; exact hm ▸ htri.trans (add_le_add hadj le_rfl)
    rw [Nat.cast_add, Nat.cast_one] at hle'
    have hgd : M.IsGeodesicDart isFwd d target := ⟨hds.1, hds.2.1.symm ▸ hneTop, by
      rw [le_antisymm hrem ((ENat.add_le_add_iff_right (by simp)).mp hle'), hds.2.1, hm,
        Nat.cast_succ]⟩
    obtain ⟨k, hkdeg, hkd⟩ := exists_rot_inv_pow_lt_vertexDegree hds.2.1
    have hex : ∃ k < M.vertexDegree (M.vertexOf κ),
        M.IsGeodesicDart isFwd ((M.rot⁻¹ ^ k) κ) target := ⟨k, hkdeg, hkd.symm ▸ hgd⟩
    classical
    exact ⟨(M.rot⁻¹ ^ Nat.find hex) κ, by simp only [leftmostGeodesicStep, hex, ↓reduceDIte]⟩

/-- Fuel-indexed recursion building up to `n` steps of the leftmost directed geodesic. -/
noncomputable def leftmostGeodesicAux (isFwd : M.D → Bool) (target : M.Vertex) :
    ℕ → M.D → List M.D
  | 0, _ => []
  | n + 1, κ => (M.leftmostGeodesicStep isFwd κ target).elim []
      fun d ↦ d :: leftmostGeodesicAux isFwd target n (M.facePerm d)

/-- **Leftmost directed geodesic** from corner `κ` to `target` (`[]` if equal or unreachable). -/
noncomputable def leftmostGeodesic (isFwd : M.D → Bool) (κ : M.D) (target : M.Vertex) : List M.D :=
  M.leftmostGeodesicAux isFwd target ((M.orientedDigraph isFwd).dist (M.vertexOf κ) target) κ

@[simp] theorem leftmostGeodesic_of_eq (isFwd : M.D → Bool) {κ : M.D} {target : M.Vertex}
    (heq : M.vertexOf κ = target) : M.leftmostGeodesic isFwd κ target = [] := by
  simp [leftmostGeodesic, heq, leftmostGeodesicAux]

/-- When `target` is unreachable from `M.vertexOf κ`, `leftmostGeodesic` returns `[]`. -/
theorem leftmostGeodesic_of_not_reflTransGen (isFwd : M.D → Bool) {κ : M.D} {target : M.Vertex}
    (hnr : ¬ ReflTransGen (M.orientedDigraph isFwd).Adj (M.vertexOf κ) target) :
    M.leftmostGeodesic isFwd κ target = [] := by
  simp [leftmostGeodesic, Digraph.dist_def, Digraph.edist_eq_top_iff_not_reflTransGen.mpr hnr,
    leftmostGeodesicAux]

/-- Recursive unfolding of `leftmostGeodesic` whenever `leftmostGeodesicStep` returns `some d`. -/
theorem leftmostGeodesic_eq_cons_of_step (isFwd : M.D → Bool) {κ d : M.D} {target : M.Vertex}
    (hd : M.leftmostGeodesicStep isFwd κ target = some d) :
    M.leftmostGeodesic isFwd κ target = d :: M.leftmostGeodesic isFwd (M.facePerm d) target := by
  obtain ⟨hdv, hgd⟩ := leftmostGeodesicStep_spec hd
  have hstep : (M.orientedDigraph isFwd).edist (M.vertexOf (M.facePerm d)) target + 1 =
      (M.orientedDigraph isFwd).edist (M.vertexOf κ) target := by
    rw [vertexOf_facePerm, ← hdv]; exact hgd.2.2
  have hnext : (M.orientedDigraph isFwd).edist (M.vertexOf (M.facePerm d)) target ≠ ⊤ :=
    fun htop ↦ (hdv ▸ hgd.2.1) (by rw [htop, top_add] at hstep; exact hstep.symm)
  have hdist : (M.orientedDigraph isFwd).dist (M.vertexOf κ) target =
      (M.orientedDigraph isFwd).dist (M.vertexOf (M.facePerm d)) target + 1 := by
    simp only [Digraph.dist_def]; rw [← hstep, ENat.toNat_add hnext (by simp), ENat.toNat_one]
  simp only [leftmostGeodesic, hdist, leftmostGeodesicAux, hd, Option.elim]

private theorem geodesic_props_of_reflTransGen (isFwd : M.D → Bool) (κ : M.D) (target : M.Vertex)
    (hreach : ReflTransGen (M.orientedDigraph isFwd).Adj (M.vertexOf κ) target) :
    M.IsOrientedWalk isFwd (M.vertexOf κ) target (M.leftmostGeodesic isFwd κ target) ∧
      ((M.leftmostGeodesic isFwd κ target).length : ℕ∞) =
        (M.orientedDigraph isFwd).edist (M.vertexOf κ) target ∧
      (M.vertexTrace (M.vertexOf κ) (M.leftmostGeodesic isFwd κ target)).Nodup ∧
      ∀ v ∈ (M.vertexTrace (M.vertexOf κ) (M.leftmostGeodesic isFwd κ target)).tail,
        (M.orientedDigraph isFwd).dist v target <
          (M.orientedDigraph isFwd).dist (M.vertexOf κ) target := by
  generalize hn : (M.orientedDigraph isFwd).dist (M.vertexOf κ) target = n
  induction n generalizing κ with
  | zero =>
    have h0 : (M.orientedDigraph isFwd).edist (M.vertexOf κ) target = 0 := by
      rw [← ENat.natCast_toNat (Digraph.edist_ne_top_iff_reflTransGen.mpr hreach),
        ← Digraph.dist_def, hn]; rfl
    simp [Digraph.edist_eq_zero_iff.mp h0, vertexTrace]
  | succ m ih =>
    have hne : M.vertexOf κ ≠ target := fun heq ↦ by
      rw [heq, Digraph.dist_self] at hn; exact Nat.zero_ne_add_one m hn
    obtain ⟨d, hd⟩ := M.exists_leftmostGeodesicStep_of_ne_of_reflTransGen isFwd hne hreach
    obtain ⟨hdv, hgd⟩ := leftmostGeodesicStep_spec hd
    have hstep : (M.orientedDigraph isFwd).edist (M.vertexOf (M.facePerm d)) target + 1 =
        (M.orientedDigraph isFwd).edist (M.vertexOf κ) target := by
      rw [vertexOf_facePerm, ← hdv]; exact hgd.2.2
    have hnext : (M.orientedDigraph isFwd).edist (M.vertexOf (M.facePerm d)) target ≠ ⊤ :=
      fun htop ↦ (hdv ▸ hgd.2.1) (by rw [htop, top_add] at hstep; exact hstep.symm)
    have hdist : (M.orientedDigraph isFwd).dist (M.vertexOf (M.facePerm d)) target = m := by
      have : (M.orientedDigraph isFwd).dist (M.vertexOf κ) target =
          (M.orientedDigraph isFwd).dist (M.vertexOf (M.facePerm d)) target + 1 := by
        simp only [Digraph.dist_def]; rw [← hstep, ENat.toNat_add hnext (by simp), ENat.toNat_one]
      omega
    obtain ⟨hw, hl, hnd, hlt⟩ := ih (M.facePerm d)
      (Digraph.edist_ne_top_iff_reflTransGen.mp hnext) hdist
    rw [M.leftmostGeodesic_eq_cons_of_step isFwd hd, vertexTrace, ← vertexOf_facePerm]
    have htail : ∀ v ∈ M.vertexTrace (M.vertexOf (M.facePerm d))
        (M.leftmostGeodesic isFwd (M.facePerm d) target),
        (M.orientedDigraph isFwd).dist v target < m + 1 := fun v hv ↦ by
      have hht : ∀ (u : M.Vertex) (ds : List M.D),
          M.vertexTrace u ds = u :: (M.vertexTrace u ds).tail := fun _ ds ↦ by cases ds <;> rfl
      rw [hht, List.mem_cons] at hv; rcases hv with rfl | hv; · omega
      · exact Nat.lt_succ_of_lt (hlt v hv)
    exact ⟨⟨hgd.1, hdv, by rwa [← vertexOf_facePerm]⟩,
      by rw [List.length_cons, Nat.cast_add, Nat.cast_one, hl, hstep],
      List.nodup_cons.mpr ⟨fun hmem ↦ (lt_self_iff_false _).mp (hn ▸ htail _ hmem), hnd⟩, htail⟩

/-- Whenever `target` is reachable, `leftmostGeodesic` is a valid oriented walk to `target`. -/
theorem isOrientedWalk_leftmostGeodesic (isFwd : M.D → Bool) (κ : M.D) (target : M.Vertex)
    (hreach : ReflTransGen (M.orientedDigraph isFwd).Adj (M.vertexOf κ) target) :
    M.IsOrientedWalk isFwd (M.vertexOf κ) target (M.leftmostGeodesic isFwd κ target) :=
  (M.geodesic_props_of_reflTransGen isFwd κ target hreach).1

/-- Whenever `target` is reachable, `leftmostGeodesic` attains `(M.orientedDigraph isFwd).edist`. -/
theorem length_leftmostGeodesic (isFwd : M.D → Bool) (κ : M.D) (target : M.Vertex)
    (hreach : ReflTransGen (M.orientedDigraph isFwd).Adj (M.vertexOf κ) target) :
    ((M.leftmostGeodesic isFwd κ target).length : ℕ∞) =
      (M.orientedDigraph isFwd).edist (M.vertexOf κ) target :=
  (M.geodesic_props_of_reflTransGen isFwd κ target hreach).2.1

@[simp] theorem length_leftmostGeodesic_eq_dist (isFwd : M.D → Bool) (κ : M.D) (target : M.Vertex) :
    (M.leftmostGeodesic isFwd κ target).length =
      (M.orientedDigraph isFwd).dist (M.vertexOf κ) target := by
  by_cases hr : ReflTransGen (M.orientedDigraph isFwd).Adj (M.vertexOf κ) target
  · simpa [Digraph.dist_def] using congrArg ENat.toNat (M.length_leftmostGeodesic isFwd κ target hr)
  · simp [M.leftmostGeodesic_of_not_reflTransGen isFwd hr, Digraph.dist_def,
      Digraph.edist_eq_top_iff_not_reflTransGen.mpr hr]

/-- The vertex trace of `leftmostGeodesic` is duplicate-free (`List.Nodup`). -/
theorem nodup_vertexTrace_leftmostGeodesic (isFwd : M.D → Bool) (κ : M.D) (target : M.Vertex) :
    (M.vertexTrace (M.vertexOf κ) (M.leftmostGeodesic isFwd κ target)).Nodup := by
  by_cases hr : ReflTransGen (M.orientedDigraph isFwd).Adj (M.vertexOf κ) target
  · exact (M.geodesic_props_of_reflTransGen isFwd κ target hr).2.2.1
  · simp [M.leftmostGeodesic_of_not_reflTransGen isFwd hr, vertexTrace]

/-- Corner reached after starting at `κ` and stepping along `ds` via `facePerm`. -/
def cornerAfter (κ : M.D) : List M.D → M.D
  | [] => κ
  | d :: ds => cornerAfter (M.facePerm d) ds

@[simp] theorem cornerAfter_nil (κ : M.D) : M.cornerAfter κ [] = κ := (rfl)

@[simp] theorem cornerAfter_cons (κ d : M.D) (ds : List M.D) :
    M.cornerAfter κ (d :: ds) = M.cornerAfter (M.facePerm d) ds := (rfl)

/-- Dropping `k` steps of `leftmostGeodesic` equals `leftmostGeodesic` from `cornerAfter` `k`. -/
theorem drop_leftmostGeodesic (isFwd : M.D → Bool) (κ : M.D) (target : M.Vertex) (k : ℕ) :
    (M.leftmostGeodesic isFwd κ target).drop k =
      M.leftmostGeodesic isFwd
        (M.cornerAfter κ ((M.leftmostGeodesic isFwd κ target).take k)) target := by
  induction k generalizing κ with
  | zero => simp
  | succ k ih =>
    cases hs : M.leftmostGeodesicStep isFwd κ target with
    | none =>
      have hnil : M.leftmostGeodesic isFwd κ target = [] := by
        simp only [leftmostGeodesic]
        cases (M.orientedDigraph isFwd).dist (M.vertexOf κ) target <;>
          simp [leftmostGeodesicAux, hs]
      simp [hnil]
    | some d =>
      rw [M.leftmostGeodesic_eq_cons_of_step isFwd hs, List.drop_succ_cons, List.take_succ_cons,
        cornerAfter_cons]
      exact ih (M.facePerm d)

/-- **Corner coalescence**: leftmost geodesics reaching the same corner share their suffixes. -/
theorem leftmostGeodesic_drop_eq_of_cornerAfter_eq (isFwd : M.D → Bool)
    (κ₁ κ₂ : M.D) (target : M.Vertex) (k₁ k₂ : ℕ)
    (hcorner : M.cornerAfter κ₁ ((M.leftmostGeodesic isFwd κ₁ target).take k₁) =
      M.cornerAfter κ₂ ((M.leftmostGeodesic isFwd κ₂ target).take k₂)) :
    (M.leftmostGeodesic isFwd κ₁ target).drop k₁ =
      (M.leftmostGeodesic isFwd κ₂ target).drop k₂ := by
  rw [M.drop_leftmostGeodesic isFwd κ₁ target k₁, M.drop_leftmostGeodesic isFwd κ₂ target k₂,
    hcorner]

/-- **Step coalescence**: leftmost geodesics sharing a dart at `i` and `j` share their suffixes. -/
theorem leftmostGeodesic_drop_eq_of_getElem_eq (isFwd : M.D → Bool)
    (κ₁ κ₂ : M.D) (target : M.Vertex) {i j : ℕ}
    (hi : i < (M.leftmostGeodesic isFwd κ₁ target).length)
    (hj : j < (M.leftmostGeodesic isFwd κ₂ target).length)
    (heq : (M.leftmostGeodesic isFwd κ₁ target)[i] = (M.leftmostGeodesic isFwd κ₂ target)[j]) :
    (M.leftmostGeodesic isFwd κ₁ target).drop i =
      (M.leftmostGeodesic isFwd κ₂ target).drop j := by
  have happ : ∀ (κ : M.D) (ds₁ ds₂ : List M.D),
      M.cornerAfter κ (ds₁ ++ ds₂) = M.cornerAfter (M.cornerAfter κ ds₁) ds₂ := fun κ ds₁ ds₂ ↦ by
    induction ds₁ generalizing κ with | nil => rfl | cons d _ ih => exact ih (M.facePerm d)
  have hcorner : M.cornerAfter κ₁ ((M.leftmostGeodesic isFwd κ₁ target).take (i + 1)) =
      M.cornerAfter κ₂ ((M.leftmostGeodesic isFwd κ₂ target).take (j + 1)) := by
    rw [List.take_succ_eq_append_getElem hi, List.take_succ_eq_append_getElem hj, happ, happ,
      cornerAfter_cons, cornerAfter_nil, cornerAfter_cons, cornerAfter_nil, heq]
  rw [List.drop_eq_getElem_cons hi, List.drop_eq_getElem_cons hj, heq,
    M.leftmostGeodesic_drop_eq_of_cornerAfter_eq isFwd κ₁ κ₂ target (i + 1) (j + 1) hcorner]
end LeftmostGeodesic

/-! ### 4. Combinatorial Cyclic Universal Cover (`ℤ × M.D`) and Separating Cocycles -/

section CyclicCover
variable (M : RibbonGraph.{u})

/-- Antisymmetric integer dart cocycle on `M` (`α (M.edgeRev d) = -α d`). -/
def IsCocycle (α : M.D → ℤ) : Prop := ∀ d : M.D, α (M.edgeRev d) = -α d

theorem isCocycle_iff (α : M.D → ℤ) :
    M.IsCocycle α ↔ ∀ d, α (M.edgeRev d) = -α d := .rfl

/-- Circulation of `α : M.D → ℤ` around face `f`, summed over all darts incident to `f`. -/
def faceCirculation (α : M.D → ℤ) (f : M.Face) : ℤ :=
  ∑ d ∈ univ.filter (fun d : M.D ↦ M.faceOf d = f), α d

theorem faceCirculation_def (α : M.D → ℤ) (f : M.Face) :
    M.faceCirculation α f = ∑ d ∈ univ.filter (fun d : M.D ↦ M.faceOf d = f), α d := (rfl)

/-- Lifted vertex rotation `(n, d) ↦ (n, M.rot d)` on `ℤ × M.D`. -/
def coverRot : Perm (ℤ × M.D) := (Equiv.refl ℤ).prodCongr M.rot

@[simp, grind =] theorem coverRot_apply (n : ℤ) (d : M.D) :
    M.coverRot (n, d) = (n, M.rot d) := (rfl)

@[simp] theorem coverRot_inv_apply (n : ℤ) (d : M.D) :
    M.coverRot⁻¹ (n, d) = (n, M.rot⁻¹ d) := (rfl)

/-- Lifted edge reversal `(n, d) ↦ (n + α d, M.edgeRev d)` on `ℤ × M.D` for cocycle `α`. -/
def coverEdgeRev (α : M.D → ℤ) (hα : M.IsCocycle α) : Perm (ℤ × M.D) :=
  { toFun := fun p ↦ (p.1 + α p.2, M.edgeRev p.2), invFun := fun p ↦ (p.1 + α p.2, M.edgeRev p.2)
    left_inv := fun p ↦ Prod.ext (by dsimp only; rw [hα p.2]; ring) (M.edgeRev_apply_apply p.2)
    right_inv := fun p ↦ Prod.ext (by dsimp only; rw [hα p.2]; ring) (M.edgeRev_apply_apply p.2) }

@[simp, grind =] theorem coverEdgeRev_apply (α : M.D → ℤ) (hα : M.IsCocycle α) (n : ℤ) (d : M.D) :
    M.coverEdgeRev α hα (n, d) = (n + α d, M.edgeRev d) := (rfl)

/-- `coverEdgeRev` is an involution on `ℤ × M.D`. -/
theorem involutive_coverEdgeRev (α : M.D → ℤ) (hα : M.IsCocycle α) :
    Function.Involutive (M.coverEdgeRev α hα) :=
  fun ⟨_, d⟩ ↦ Prod.ext (by simp [hα d]) (M.edgeRev_apply_apply d)

@[simp] theorem coverEdgeRev_ne (α : M.D → ℤ) (hα : M.IsCocycle α) (p : ℤ × M.D) :
    M.coverEdgeRev α hα p ≠ p := fun h ↦ M.edgeRev_ne p.2 (congrArg Prod.snd h)

/-- `coverEdgeRev` is a fixed-point-free involution (`TauCeti.IsPerfectMatching`) on `ℤ × M.D`. -/
theorem isPerfectMatching_coverEdgeRev (α : M.D → ℤ) (hα : M.IsCocycle α) :
    IsPerfectMatching (M.coverEdgeRev α hα) :=
  isPerfectMatching_iff.mpr ⟨M.involutive_coverEdgeRev α hα, M.coverEdgeRev_ne α hα⟩

/-- Lifted face permutation `(coverEdgeRev * coverRot)⁻¹` on `ℤ × M.D`. -/
def coverFacePerm (α : M.D → ℤ) (hα : M.IsCocycle α) : Perm (ℤ × M.D) :=
  (M.coverEdgeRev α hα * M.coverRot)⁻¹

theorem coverFacePerm_def (α : M.D → ℤ) (hα : M.IsCocycle α) :
    M.coverFacePerm α hα = (M.coverEdgeRev α hα * M.coverRot)⁻¹ := (rfl)

@[simp, grind =] theorem coverFacePerm_apply (α : M.D → ℤ) (hα : M.IsCocycle α) (n : ℤ)
    (d : M.D) : M.coverFacePerm α hα (n, d) = (n + α d, M.facePerm d) := by
  have hinv : (M.coverEdgeRev α hα)⁻¹ = M.coverEdgeRev α hα :=
    inv_eq_iff_mul_eq_one.mpr (Equiv.ext fun p ↦ M.involutive_coverEdgeRev α hα p)
  rw [coverFacePerm_def, mul_inv_rev, hinv, Perm.mul_apply, coverEdgeRev_apply, coverRot_inv_apply,
    M.facePerm_eq_rot_inv_mul_edgeRev, Perm.mul_apply]

/-- Deck transformation `(n, d) ↦ (n + k, d)` on `ℤ × M.D`. -/
def deckShift (k : ℤ) : Perm (ℤ × M.D) := (Equiv.addRight k).prodCongr (Equiv.refl M.D)

@[simp, grind =] theorem deckShift_apply (k n : ℤ) (d : M.D) :
    M.deckShift k (n, d) = (n + k, d) := (rfl)

@[simp] theorem deckShift_zero : M.deckShift 0 = 1 := by ext ⟨n, d⟩ <;> simp

/-- Deck shifts compose additively (`deckShift (j + k) = deckShift k * deckShift j`). -/
theorem deckShift_add (j k : ℤ) : M.deckShift (j + k) = M.deckShift k * M.deckShift j := by
  ext ⟨n, d⟩ <;> simp [add_assoc]

/-- Deck transformations commute with `coverRot`. -/
theorem deckShift_comm_coverRot (k : ℤ) :
    M.deckShift k * M.coverRot = M.coverRot * M.deckShift k := by ext ⟨n, d⟩ <;> simp

/-- Deck transformations commute with `coverEdgeRev`. -/
theorem deckShift_comm_coverEdgeRev (α : M.D → ℤ) (hα : M.IsCocycle α) (k : ℤ) :
    M.deckShift k * M.coverEdgeRev α hα = M.coverEdgeRev α hα * M.deckShift k := by
  ext ⟨n, d⟩ <;> simp [add_right_comm]

/-- Deck transformations commute with `coverFacePerm`. -/
theorem deckShift_comm_coverFacePerm (α : M.D → ℤ) (hα : M.IsCocycle α) (k : ℤ) :
    M.deckShift k * M.coverFacePerm α hα = M.coverFacePerm α hα * M.deckShift k := by
  ext ⟨n, d⟩ <;> simp [add_right_comm]

/-- Lifted dart orientation `(n, d) ↦ isFwd d` on `ℤ × M.D`. -/
def liftOrientation (isFwd : M.D → Bool) : ℤ × M.D → Bool := fun p ↦ isFwd p.2

@[simp, grind =] theorem liftOrientation_apply (isFwd : M.D → Bool) (n : ℤ) (d : M.D) :
    M.liftOrientation isFwd (n, d) = isFwd d := (rfl)

@[simp] theorem liftOrientation_deckShift (isFwd : M.D → Bool) (k : ℤ) (p : ℤ × M.D) :
    M.liftOrientation isFwd (M.deckShift k p) = M.liftOrientation isFwd p := (rfl)

/-- Lifting an edge orientation is antisymmetric under `coverEdgeRev`. -/
theorem liftOrientation_coverEdgeRev {M : RibbonGraph.{u}} {α : M.D → ℤ} (hα : M.IsCocycle α)
    {isFwd : M.D → Bool} (hori : M.IsEdgeOrientation isFwd) (p : ℤ × M.D) :
    M.liftOrientation isFwd (M.coverEdgeRev α hα p) = !M.liftOrientation isFwd p := hori p.2

/-- Lifting a face-consistent orientation is `coverFacePerm`-invariant. -/
theorem liftOrientation_coverFacePerm {M : RibbonGraph.{u}} {α : M.D → ℤ} (hα : M.IsCocycle α)
    {isFwd : M.D → Bool} (hcons : M.IsFaceConsistent isFwd) (p : ℤ × M.D) :
    M.liftOrientation isFwd (M.coverFacePerm α hα p) = M.liftOrientation isFwd p := by
  rcases p with ⟨n, d⟩; simp [hcons.2]

/-- Explicit `m`-fold iteration of `coverFacePerm`. -/
theorem coverFacePerm_pow_apply (α : M.D → ℤ) (hα : M.IsCocycle α) (m : ℕ) (n : ℤ) (d : M.D) :
    ((M.coverFacePerm α hα) ^ m) (n, d) =
      (n + ∑ i ∈ range m, α ((M.facePerm ^ i) d), (M.facePerm ^ m) d) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Perm.mul_apply, ih, coverFacePerm_apply, sum_range_succ, add_assoc,
      ← Perm.mul_apply, ← pow_succ']

/-- **Face-period shift law**: `faceDegree f` steps of `coverFacePerm` apply `deckShift` by
`M.faceCirculation α f`. -/
theorem coverFacePerm_pow_faceDegree (α : M.D → ℤ) (hα : M.IsCocycle α) (n : ℤ) (d : M.D) :
    ((M.coverFacePerm α hα) ^ M.faceDegree (M.faceOf d)) (n, d) =
      M.deckShift (M.faceCirculation α (M.faceOf d)) (n, d) := by
  rw [M.coverFacePerm_pow_apply, M.facePerm_pow_faceDegree, deckShift_apply, M.faceCirculation_def]
  congr 2; refine sum_bij (fun i _ ↦ (M.facePerm ^ i) d) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro i hi; rw [← M.faceCycleEquiv_apply_val d ⟨i, mem_range.mp hi⟩]
    exact mem_filter.mpr ⟨mem_univ _, (M.faceCycleEquiv d ⟨i, mem_range.mp hi⟩).property⟩
  · intro i₁ hi₁ i₂ hi₂ hEq
    have hfin : M.faceCycleEquiv d ⟨i₁, mem_range.mp hi₁⟩ =
        M.faceCycleEquiv d ⟨i₂, mem_range.mp hi₂⟩ := Subtype.ext <| by
      rw [M.faceCycleEquiv_apply_val, M.faceCycleEquiv_apply_val]; exact hEq
    exact congrArg Fin.val ((M.faceCycleEquiv d).injective hfin)
  · intro x hx; let idx := (M.faceCycleEquiv d).symm ⟨x, (mem_filter.mp hx).2⟩
    exact ⟨idx.val, mem_range.mpr idx.isLt, by
      rw [← M.faceCycleEquiv_apply_val d idx]
      exact congrArg Subtype.val ((M.faceCycleEquiv d).apply_symm_apply _)⟩

private theorem coverFacePerm_zpow_mul_faceDegree (α : M.D → ℤ) (hα : M.IsCocycle α)
    (q n : ℤ) (d : M.D) :
    ((M.coverFacePerm α hα) ^ (q * (M.faceDegree (M.faceOf d) : ℤ))) (n, d) =
      (n + q * M.faceCirculation α (M.faceOf d), d) := by
  have hfg : M.coverFacePerm α hα ^ M.faceDegree (M.faceOf d) =
      (M.coverFacePerm α hα) ^ (M.faceDegree (M.faceOf d) : ℤ) := (zpow_natCast _ _).symm
  induction q using Int.induction_on with
  | zero => simp
  | succ q ih =>
    rw [add_mul, one_mul, add_comm, zpow_add, Perm.mul_apply, ih, ← hfg,
      M.coverFacePerm_pow_faceDegree, deckShift_apply]
    exact Prod.ext (by ring) rfl
  | pred q ih =>
    rw [sub_mul, one_mul, sub_eq_add_neg, add_comm, zpow_add, Perm.mul_apply, ih]
    apply (M.coverFacePerm α hα ^ M.faceDegree (M.faceOf d)).injective
    rw [hfg, ← Perm.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, Perm.one_apply, ← hfg,
      M.coverFacePerm_pow_faceDegree, deckShift_apply]
    exact Prod.ext (by ring) rfl

private theorem coverFacePerm_zpow_snd (α : M.D → ℤ) (hα : M.IsCocycle α) (z n : ℤ) (d : M.D) :
    (((M.coverFacePerm α hα) ^ z) (n, d)).2 = (M.facePerm ^ z) d := by
  have hs : ∀ p : ℤ × M.D, (M.coverFacePerm α hα p).2 = M.facePerm p.2 := fun ⟨m, x⟩ ↦ by
    rw [coverFacePerm_apply]
  induction z using Int.induction_on with
  | zero => simp
  | succ z ih => rw [add_comm (z : ℤ) 1, zpow_add, zpow_add, zpow_one, zpow_one, Perm.mul_apply,
      Perm.mul_apply, hs, ih]
  | pred z ih =>
    rw [sub_eq_add_neg, add_comm (-z : ℤ) (-1), zpow_add, zpow_add, zpow_neg_one, zpow_neg_one,
      Perm.mul_apply, Perm.mul_apply, ← ih]
    exact M.facePerm.injective (by
      rw [← hs, Perm.inv_def, Perm.inv_def, (M.coverFacePerm α hα).apply_symm_apply,
        M.facePerm.apply_symm_apply])

private theorem coverFacePerm_zpow_eq_self_iff (α : M.D → ℤ) (hα : M.IsCocycle α)
    (z n₁ n₂ : ℤ) (d : M.D) :
    ((M.coverFacePerm α hα) ^ z) (n₁, d) = (n₂, d) ↔
      ∃ q : ℤ, z = q * M.faceDegree (M.faceOf d) ∧
        n₂ = n₁ + q * M.faceCirculation α (M.faceOf d) := by
  let k : ℕ := M.faceDegree (M.faceOf d)
  have hkpos : (0 : ℤ) < k := Nat.cast_pos.mpr (M.faceDegree_pos _)
  refine ⟨fun hz ↦ ?_, fun ⟨q, hq, hn⟩ ↦ hq ▸ hn ▸ M.coverFacePerm_zpow_mul_faceDegree α hα q n₁ d⟩
  have hq : z = (z / k) * k + z % k := by linarith [Int.mul_ediv_add_emod z k]
  let r : ℕ := (z % k).toNat
  have hrc : (r : ℤ) = z % k := Int.toNat_of_nonneg (Int.emod_nonneg z hkpos.ne')
  conv_lhs at hz => rw [hq, add_comm, zpow_add, Perm.mul_apply, ← hrc, zpow_natCast,
    M.coverFacePerm_zpow_mul_faceDegree, M.coverFacePerm_pow_apply]
  have hr0 : r = 0 := by
    have hper := M.faceDegree_faceOf_eq_minimalPeriod d
    exact Function.iterate_injOn_Iio_minimalPeriod
      (by rw [← hper]; exact Int.ofNat_lt.mp (hrc.symm ▸ Int.emod_lt_of_pos z hkpos))
      (by rw [← hper]; exact M.faceDegree_pos _)
      (by simpa [Perm.coe_pow] using congrArg Prod.snd hz)
  exact ⟨z / k, by linarith [hq, (by rw [← hrc, hr0]; rfl : z % k = 0)],
    by simpa [hr0] using (congrArg Prod.fst hz).symm⟩

private theorem exists_sheet_sameCycle_coverFacePerm (α : M.D → ℤ) (hα : M.IsCocycle α)
    (d : M.D) (m : ℤ) (x : M.D) (hx : M.faceOf x = M.faceOf d) :
    ∃ n : ℤ, (M.coverFacePerm α hα).SameCycle (n, d) (m, x) := by
  let idx := (M.faceCycleEquiv d).symm ⟨x, hx⟩
  have hpow : (M.facePerm ^ idx.val) d = x := by
    rw [← M.faceCycleEquiv_apply_val d idx]
    exact congrArg Subtype.val ((M.faceCycleEquiv d).apply_symm_apply ⟨x, hx⟩)
  exact ⟨m - ∑ i ∈ range idx.val, α ((M.facePerm ^ i) d), ⟨(idx.val : ℤ), by
    rw [zpow_natCast, M.coverFacePerm_pow_apply, hpow]; exact Prod.ext (by ring) rfl⟩⟩

/-- Zero-circulation faces lift to finite `coverFacePerm`-cycles of minimal period
`faceDegree f`. -/
theorem minimalPeriod_coverFacePerm_of_faceCirculation_eq_zero (α : M.D → ℤ) (hα : M.IsCocycle α)
    (n : ℤ) (d : M.D) (hzero : M.faceCirculation α (M.faceOf d) = 0) :
    Function.minimalPeriod (M.coverFacePerm α hα) (n, d) = M.faceDegree (M.faceOf d) := by
  have hper : Function.IsPeriodicPt (M.coverFacePerm α hα) (M.faceDegree (M.faceOf d)) (n, d) := by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Perm.coe_pow,
      M.coverFacePerm_pow_faceDegree, hzero, deckShift_apply, add_zero]
  have hbase : Function.IsPeriodicPt M.facePerm
      (Function.minimalPeriod (M.coverFacePerm α hα) (n, d)) d := by
    have h1 := Function.iterate_minimalPeriod (f := M.coverFacePerm α hα) (x := (n, d))
    rw [← Perm.coe_pow, M.coverFacePerm_pow_apply] at h1
    rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Perm.coe_pow]; exact congrArg Prod.snd h1
  exact Nat.dvd_antisymm (Function.IsPeriodicPt.minimalPeriod_dvd hper)
    (M.faceDegree_faceOf_eq_minimalPeriod d ▸ Function.IsPeriodicPt.minimalPeriod_dvd hbase)

/-- Over a zero-circulation face, `(n₁, d)` and `(n₂, d)` share a cycle iff `n₁ = n₂`. -/
theorem sameCycle_coverFacePerm_iff_of_faceCirculation_eq_zero (α : M.D → ℤ) (hα : M.IsCocycle α)
    (n₁ n₂ : ℤ) (d : M.D) (hzero : M.faceCirculation α (M.faceOf d) = 0) :
    (M.coverFacePerm α hα).SameCycle (n₁, d) (n₂, d) ↔ n₁ = n₂ := by
  refine ⟨fun ⟨z, hz⟩ ↦ ?_, fun h ↦ h ▸ SameCycle.refl _ _⟩
  obtain ⟨_, _, hn⟩ := (M.coverFacePerm_zpow_eq_self_iff α hα z n₁ n₂ d).mp hz
  simp [hzero] at hn; exact hn.symm

/-- Over a zero-circulation face, every lifted dart lies in the cycle of `(n, d)` for unique `n`. -/
theorem existsUnique_sameCycle_coverFacePerm_of_faceCirculation_eq_zero (α : M.D → ℤ)
    (hα : M.IsCocycle α) (d : M.D) (hzero : M.faceCirculation α (M.faceOf d) = 0)
    (m : ℤ) (x : M.D) (hx : M.faceOf x = M.faceOf d) :
    ∃! n : ℤ, (M.coverFacePerm α hα).SameCycle (n, d) (m, x) :=
  let ⟨n, hn⟩ := M.exists_sheet_sameCycle_coverFacePerm α hα d m x hx
  ⟨n, hn, fun n' hn' ↦ (M.sameCycle_coverFacePerm_iff_of_faceCirculation_eq_zero α hα n' n d
    hzero).mp (hn'.trans hn.symm)⟩

/-- Over a unit-circulation face (`c ∈ {1, -1}`), all lifted darts lie in a single cycle. -/
theorem sameCycle_coverFacePerm_of_faceCirculation_unit (α : M.D → ℤ) (hα : M.IsCocycle α)
    {f : M.Face} (hunit : M.faceCirculation α f = 1 ∨ M.faceCirculation α f = -1)
    {p q : ℤ × M.D} (hp : M.faceOf p.2 = f) (hq : M.faceOf q.2 = f) :
    (M.coverFacePerm α hα).SameCycle p q := by
  obtain ⟨d, rfl⟩ := M.faceOf_surjective f
  have hsq : M.faceCirculation α (M.faceOf d) * M.faceCirculation α (M.faceOf d) = 1 := by
    rcases hunit with h | h <;> rw [h] <;> rfl
  obtain ⟨n₁, hn₁⟩ := M.exists_sheet_sameCycle_coverFacePerm α hα d p.1 p.2 hp
  obtain ⟨n₂, hn₂⟩ := M.exists_sheet_sameCycle_coverFacePerm α hα d q.1 q.2 hq
  refine hn₁.symm.trans (SameCycle.trans ⟨((n₂ - n₁) * M.faceCirculation α (M.faceOf d)) *
    M.faceDegree (M.faceOf d), ?_⟩ hn₂)
  rw [M.coverFacePerm_zpow_mul_faceDegree]
  exact Prod.ext (by rw [mul_assoc, hsq, mul_one]; ring) rfl

/-- Over any nonzero-circulation face, `z ↦ ((M.coverFacePerm α hα) ^ z) (n, d)` is injective. -/
theorem injective_coverFacePerm_zpow_of_faceCirculation_ne_zero (α : M.D → ℤ) (hα : M.IsCocycle α)
    (n : ℤ) (d : M.D) (hne : M.faceCirculation α (M.faceOf d) ≠ 0) :
    Function.Injective fun z : ℤ ↦ ((M.coverFacePerm α hα) ^ z) (n, d) := by
  intro z₁ z₂ hEq; dsimp only at hEq
  have hdiff : ((M.coverFacePerm α hα) ^ (z₁ - z₂)) (n, d) = (n, d) := by
    rw [sub_eq_add_neg, add_comm, zpow_add, Perm.mul_apply, hEq, ← Perm.mul_apply, ← zpow_add,
      neg_add_cancel, zpow_zero, Perm.one_apply]
  obtain ⟨q, hq, hn⟩ := (M.coverFacePerm_zpow_eq_self_iff α hα (z₁ - z₂) n n d).mp hdiff
  rw [(mul_eq_zero.mp (by linarith : q * M.faceCirculation α (M.faceOf d) = 0)).resolve_right hne,
    zero_mul] at hq; linarith

/-- **Bi-infinite lift of a unit-circulation face** (`c ∈ {1, -1}`), shifted by `deckShift c` in
`faceDegree` steps. -/
theorem bijective_coverFacePerm_zpow_of_faceCirculation_unit (α : M.D → ℤ) (hα : M.IsCocycle α)
    (n : ℤ) (d : M.D)
    (hunit : M.faceCirculation α (M.faceOf d) = 1 ∨ M.faceCirculation α (M.faceOf d) = -1) :
    Function.Bijective
      (fun z : ℤ ↦ (⟨((M.coverFacePerm α hα) ^ z) (n, d), by
        rw [M.coverFacePerm_zpow_snd, M.faceOf_eq_faceOf_iff]
        exact SameCycle.symm ⟨z, rfl⟩⟩ : { p : ℤ × M.D // M.faceOf p.2 = M.faceOf d })) ∧
      ∀ z : ℤ, ((M.coverFacePerm α hα) ^ (z + M.faceDegree (M.faceOf d))) (n, d) =
        M.deckShift (M.faceCirculation α (M.faceOf d)) (((M.coverFacePerm α hα) ^ z) (n, d)) := by
  have hne : M.faceCirculation α (M.faceOf d) ≠ 0 := by
    rcases hunit with h | h <;> rw [h] <;> decide
  refine ⟨⟨fun z₁ z₂ h ↦ M.injective_coverFacePerm_zpow_of_faceCirculation_ne_zero α hα n d hne
      (congrArg Subtype.val h), fun ⟨p, hp⟩ ↦ ?_⟩, fun z ↦ ?_⟩
  · obtain ⟨z, hz⟩ := M.sameCycle_coverFacePerm_of_faceCirculation_unit α hα hunit
      (p := (n, d)) (q := p) rfl hp
    exact ⟨z, Subtype.ext hz⟩
  · have hcomm : M.deckShift (M.faceCirculation α (M.faceOf d)) * (M.coverFacePerm α hα) ^ z =
        (M.coverFacePerm α hα) ^ z * M.deckShift (M.faceCirculation α (M.faceOf d)) :=
      Commute.zpow_right (M.deckShift_comm_coverFacePerm α hα _) z
    rw [zpow_add, Perm.mul_apply, zpow_natCast, M.coverFacePerm_pow_faceDegree]
    exact (congrFun (congrArg DFunLike.coe hcomm) (n, d)).symm

/-- Elementary cocycle supported on `{e, M.edgeRev e}`: `+1` on `e`, `-1` on `M.edgeRev e`. -/
def elemCocycle (e d : M.D) : ℤ := (if d = e then 1 else 0) - (if d = M.edgeRev e then 1 else 0)

/-- Every elementary cocycle is antisymmetric under `M.edgeRev`. -/
theorem isCocycle_elemCocycle (e : M.D) : M.IsCocycle (M.elemCocycle e) := fun d ↦ by
  have h1 : (M.edgeRev d = e) ↔ (d = M.edgeRev e) :=
    ⟨fun h ↦ by rw [← h, M.edgeRev_apply_apply], fun h ↦ by rw [h, M.edgeRev_apply_apply]⟩
  simp only [elemCocycle, h1, M.edgeRev.injective.eq_iff]; ring

/-- Circulation of `M.elemCocycle e` on `f`: `δ_{M.faceOf e, f} - δ_{M.faceOf (edgeRev e), f}`. -/
theorem faceCirculation_elemCocycle (e : M.D) (f : M.Face) :
    M.faceCirculation (M.elemCocycle e) f =
      (if M.faceOf e = f then 1 else 0) - (if M.faceOf (M.edgeRev e) = f then 1 else 0) := by
  simp only [faceCirculation_def, elemCocycle, sum_sub_distrib, sum_ite_eq', mem_filter, mem_univ,
    true_and]

/-- **Separating cocycle**: for `f₁ ≠ f₂` on connected `M`, some cocycle `α` has circulation `+1` on
`f₁`, `-1` on `f₂`, and `0` elsewhere. -/
theorem IsConnected.exists_separating_cocycle {M : RibbonGraph.{u}} (hM : M.IsConnected)
    {f₁ f₂ : M.Face} (hne : f₁ ≠ f₂) :
    ∃ α : M.D → ℤ, M.IsCocycle α ∧ M.faceCirculation α f₁ = 1 ∧ M.faceCirculation α f₂ = -1 ∧
      ∀ f : M.Face, f ≠ f₁ → f ≠ f₂ → M.faceCirculation α f = 0 := by
  let adj : M.Face → M.Face → Prop :=
    fun g h ↦ ∃ e : M.D, M.faceOf e = g ∧ M.faceOf (M.edgeRev e) = h
  have hreach : ReflTransGen adj f₁ f₂ := by
    let H : Subgroup (Perm M.D) :=
      { carrier := { τ | ∀ d,
          ReflTransGen adj f₁ (M.faceOf (τ d)) ↔ ReflTransGen adj f₁ (M.faceOf d) }
        one_mem' := fun _ ↦ Iff.rfl, mul_mem' := fun h₁ h₂ d ↦ (h₁ _).trans (h₂ d)
        inv_mem' := fun {τ} h d ↦
          (h (τ⁻¹ d)).symm.trans (by rw [Perm.inv_def, τ.apply_symm_apply]) }
    have hedge : M.edgeRev ∈ H := fun d ↦
      ⟨fun h ↦ h.tail ⟨M.edgeRev d, rfl, congrArg M.faceOf (M.edgeRev_apply_apply d)⟩,
        fun h ↦ h.tail ⟨d, rfl, rfl⟩⟩
    have hEq : M.rot = M.edgeRev * M.facePerm⁻¹ := by
      rw [M.facePerm_eq_rot_inv_mul_edgeRev, mul_inv_rev, inv_inv, M.edgeRev_inv, ← mul_assoc,
        M.edgeRev_mul_self, one_mul]
    have hle : M.monodromyGroup ≤ H := by
      rw [M.monodromyGroup_def, Subgroup.closure_le]; rintro τ (rfl | rfl)
      exacts [hEq ▸ H.mul_mem hedge (H.inv_mem fun d ↦ by rw [M.faceOf_facePerm]), hedge]
    obtain ⟨d₁, hd₁⟩ := M.faceOf_surjective f₁; obtain ⟨d₂, hd₂⟩ := M.faceOf_surjective f₂
    obtain ⟨g, hg⟩ := (M.isConnected_iff.mp hM).2.exists_smul_eq d₁ d₂
    have hg' : (g : Perm M.D) d₁ = d₂ := hg
    exact hd₂ ▸ (hg' ▸ (hle g.property d₁).mpr (hd₁ ▸ .refl))
  have hgen : ∀ g, ReflTransGen adj f₁ g → ∃ α : M.D → ℤ, M.IsCocycle α ∧
      ∀ f, M.faceCirculation α f = (if f = f₁ then 1 else 0) - (if f = g then 1 else 0) :=
    fun g hg ↦ by
      induction hg with
      | refl => exact ⟨0, fun _ ↦ rfl, fun _ ↦ by simp [faceCirculation_def]⟩
      | @tail _ _ _ hstep ih =>
        obtain ⟨α, hα, hc⟩ := ih; obtain ⟨e, rfl, rfl⟩ := hstep
        refine ⟨α + M.elemCocycle e, fun d ↦ by
          simp only [Pi.add_apply, hα d, M.isCocycle_elemCocycle e d]; ring, fun f ↦ ?_⟩
        have hadd : M.faceCirculation (α + M.elemCocycle e) f =
            M.faceCirculation α f + M.faceCirculation (M.elemCocycle e) f := by
          simp only [faceCirculation_def, Pi.add_apply, sum_add_distrib]
        rw [hadd, hc f, M.faceCirculation_elemCocycle e f]
        simp only [eq_comm (a := M.faceOf e), eq_comm (a := M.faceOf (M.edgeRev e))]; ring
  obtain ⟨α, hα, hc⟩ := hgen f₂ hreach
  exact ⟨α, hα, by simp [hc f₁, hne], by simp [hc f₂, hne.symm],
    fun f h₁ h₂ ↦ by simp [hc f, h₁, h₂]⟩
end CyclicCover

/-! ### 5. Nontrivial Witnesses -/

section Witnesses

/-- Planar triangle ribbon graph on `Fin 6` (3 vertices, 3 edges, 2 triangular faces). -/
def triangleMap : RibbonGraph.{0} where
  D := Fin 6; fintypeD := inferInstance; decidableEqD := inferInstance
  rot := Equiv.swap 0 5 * Equiv.swap 1 2 * Equiv.swap 3 4
  edgeRev := Equiv.swap 0 1 * Equiv.swap 2 3 * Equiv.swap 4 5
  isPerfectMatching_edgeRev := by rw [isPerfectMatching_iff]; decide

@[simp] theorem card_D_triangleMap : Fintype.card triangleMap.D = 6 := Fintype.card_fin 6

/-- `triangleMap` is connected. -/
theorem isConnected_triangleMap : triangleMap.IsConnected := by
  rw [triangleMap.isConnected_iff]
  let ρ : Perm (Fin 6) := Equiv.swap 0 5 * Equiv.swap 1 2 * Equiv.swap 3 4
  let ε : Perm (Fin 6) := Equiv.swap 0 1 * Equiv.swap 2 3 * Equiv.swap 4 5
  let d0 : triangleMap.D := (0 : Fin 6)
  refine ⟨⟨d0⟩, ⟨fun x y ↦ ?_⟩⟩
  let σ : triangleMap.monodromyGroup := ⟨triangleMap.rot * triangleMap.edgeRev,
    triangleMap.monodromyGroup.mul_mem triangleMap.rot_mem_monodromyGroup
      triangleMap.edgeRev_mem_monodromyGroup⟩
  let τ : triangleMap.monodromyGroup :=
    ⟨triangleMap.edgeRev, triangleMap.edgeRev_mem_monodromyGroup⟩
  have hm : ∀ z : triangleMap.D, ∃ g : triangleMap.monodromyGroup,
      (g : Perm triangleMap.D) d0 = z := fun ⟨v, hv⟩ ↦ by
    interval_cases v
    exacts [⟨1, rfl⟩, ⟨τ, by change ε 0 = 1; decide⟩, ⟨σ, by change (ρ * ε) 0 = 2; decide⟩,
      ⟨τ * σ, by change (ε * (ρ * ε)) 0 = 3; decide⟩,
      ⟨σ * σ, by change ((ρ * ε) * (ρ * ε)) 0 = 4; decide⟩,
      ⟨τ * (σ * σ), by change (ε * ((ρ * ε) * (ρ * ε))) 0 = 5; decide⟩]
  obtain ⟨gx, hgx⟩ := hm x; obtain ⟨gy, hgy⟩ := hm y; refine ⟨gy * gx⁻¹, ?_⟩
  change (gy : Perm triangleMap.D) ((gx : Perm triangleMap.D)⁻¹ x) = y
  rw [← hgx, Perm.inv_def, (gx : Perm triangleMap.D).symm_apply_apply, hgy]

/-- Canonical face-consistent orientation on `triangleMap` (`d.val % 2 == 0`). -/
def triangleMapFwd : triangleMap.D → Bool := fun d : Fin 6 ↦ d.val % 2 == 0

/-- `triangleMapFwd` is a face-consistent edge orientation on `triangleMap`. -/
theorem isFaceConsistent_triangleMapFwd : triangleMap.IsFaceConsistent triangleMapFwd := by
  refine ⟨fun d ↦ by revert d; decide, fun d ↦ ?_⟩
  rw [triangleMap.facePerm_eq_rot_inv_mul_edgeRev]; revert d; decide

/-- Non-vacuity and sharpness witnesses on `triangleMap` (`Fin 6`) and `torusBouquet` (`Fin 4`). -/
theorem exists_nontrivial_hypermap_witnesses :
    (Nontrivial triangleMap.D ∧
      (∃ c : triangleMap.Face → Bool, triangleMap.IsProperFaceColoring c) ∧
      ¬ triangleMap.IsProperFaceColoring (fun _ ↦ true) ∧
      (triangleMap.orientedDigraph triangleMapFwd).IsStronglyConnected) ∧
    (∃ (boundaries : Set triangleMap.Face) (isFwd : triangleMap.D → Bool),
      boundaries.Nonempty ∧ triangleMap.IsInnerFaceConsistent boundaries isFwd ∧
      ¬ (triangleMap.orientedDigraph isFwd).IsStronglyConnected) ∧
    (Nontrivial torusBouquet.D ∧ torusBouquet.IsConnected ∧ ¬ torusBouquet.IsFaceBipartite) := by
  let ρ : Perm (Fin 6) := Equiv.swap 0 5 * Equiv.swap 1 2 * Equiv.swap 3 4
  let ε : Perm (Fin 6) := Equiv.swap 0 1 * Equiv.swap 2 3 * Equiv.swap 4 5
  let d0 : triangleMap.D := (0 : Fin 6); let d1 : triangleMap.D := (1 : Fin 6)
  let d2 : triangleMap.D := (2 : Fin 6)
  let isFwdFlip : triangleMap.D → Bool := fun d : Fin 6 ↦
    if d = 0 then false else if d = 1 then true else triangleMapFwd d
  have hinner : triangleMap.IsInnerFaceConsistent
      {triangleMap.faceOf d0, triangleMap.faceOf d1} isFwdFlip := by
    refine ⟨fun d ↦ by revert d; decide, fun d hd ↦ ?_⟩
    rcases (by decide : ∀ x : Fin 6, (ε * ρ)⁻¹.SameCycle x 0 ∨ (ε * ρ)⁻¹.SameCycle x 1) d with h | h
    exacts [(hd (.inl (triangleMap.faceOf_eq_faceOf_iff.mpr h))).elim,
      (hd (.inr (triangleMap.faceOf_eq_faceOf_iff.mpr h))).elim]
  have hnotStrong : ¬ (triangleMap.orientedDigraph isFwdFlip).IsStronglyConnected := fun hsc ↦ by
    rcases ReflTransGen.cases_head (Digraph.isStronglyConnected_iff_forall_reflTransGen.mp hsc
        (triangleMap.vertexOf d0) (triangleMap.vertexOf d2)) with hEq | ⟨_, ⟨d, hdf, hdv, _⟩, _⟩
    · exact (by decide : ¬ ρ.SameCycle 0 2) (triangleMap.vertexOf_eq_vertexOf_iff.mp hEq)
    · have hbad : ∀ x : Fin 6, ρ.SameCycle x 0 →
          (if x = 0 then false else if x = 1 then true else x.val % 2 == 0) = false := by decide
      exact Bool.false_ne_true
        ((hbad d (triangleMap.vertexOf_eq_vertexOf_iff.mp hdv)).symm.trans hdf)
  have hnotBip : ¬ torusBouquet.IsFaceBipartite := by
    rw [torusBouquet.isFaceBipartite_iff]; rintro ⟨c, hc⟩
    have : Subsingleton torusBouquet.Face := Fintype.card_le_one_iff_subsingleton.mp
      (by rw [← torusBouquet.faceCount_def, faceCount_torusBouquet])
    exact hc (0 : Fin 4) (congrArg c (Subsingleton.elim _ _))
  exact ⟨⟨Fintype.one_lt_card_iff_nontrivial.mp (by rw [card_D_triangleMap]; decide),
      ⟨_, (triangleMap.properFaceColoringEquivFaceConsistent.symm
        ⟨triangleMapFwd, isFaceConsistent_triangleMapFwd⟩).property⟩, fun h ↦ h d0 rfl,
      isConnected_triangleMap.isStronglyConnected_orientedDigraph isFaceConsistent_triangleMapFwd⟩,
    ⟨{triangleMap.faceOf d0, triangleMap.faceOf d1}, isFwdFlip,
      ⟨triangleMap.faceOf d0, by simp⟩, hinner, hnotStrong⟩,
    ⟨Fintype.one_lt_card_iff_nontrivial.mp (by rw [card_D_torusBouquet]; decide),
      isConnected_torusBouquet, hnotBip⟩⟩

/-- 2-boundary cylinder witness on `planarBouquet` (`+1` on `1`, `-1` on `3`, `0` on `0`). -/
theorem exists_planarBouquet_separating_cocycle :
    planarBouquet.IsPlanar ∧
      planarBouquet.faceOf (1 : Fin 4) ≠ planarBouquet.faceOf (3 : Fin 4) ∧
      ∃ α : planarBouquet.D → ℤ, planarBouquet.IsCocycle α ∧
        planarBouquet.faceCirculation α (planarBouquet.faceOf (1 : Fin 4)) = 1 ∧
        planarBouquet.faceCirculation α (planarBouquet.faceOf (3 : Fin 4)) = -1 ∧
        planarBouquet.faceCirculation α (planarBouquet.faceOf (0 : Fin 4)) = 0 := by
  let β : Perm (Fin 4) := Equiv.swap 0 3 * Equiv.swap 1 2
  have hne : ∀ x y : Fin 4, ¬ (β * finRotate 4)⁻¹.SameCycle x y →
      planarBouquet.faceOf x ≠ planarBouquet.faceOf y :=
    fun _ _ h hEq ↦ h (planarBouquet.faceOf_eq_faceOf_iff.mp hEq)
  have h13 := hne 1 3 (by decide)
  obtain ⟨α, hα, h1, h3, hr⟩ := isConnected_planarBouquet.exists_separating_cocycle h13
  exact ⟨isPlanar_planarBouquet, h13, α, hα, h1, h3,
    hr _ (hne 0 1 (by decide)) (hne 0 3 (by decide))⟩
end Witnesses

end PaperLib.RibbonGraph
