module

public import PaperLib.Combinatorics.PolygonalComplex.Cochain
public import Mathlib.GroupTheory.PresentedGroup

/-!
# Permutation Covering Complexes and Group Presentation Complexes

Construction and classification of $n$-sheeted permutation covering complexes `C.permCover α hα`
associated to non-abelian $1$-cocycles `α : Cochain1 C (Equiv.Perm (Fin n))`, finite-index subgroup
correspondence for $\pi_1(C, v_0)$, covering composition cocycles, and $1$-vertex group
presentation complexes `presentationComplex S R hR` whose $1$-cocycles and fundamental group are
canonically identified with `PresentedGroup`.

## Main declarations

- Covering complexes: `coverGraph`, `permCover`, `coverVert`, `coverDart`, `coverFace`,
  `permCoverVertEquiv`, `permCoverDartEquiv`, `permCoverFaceEquiv`, `liftCoverPath`,
  `permCoverProj`, `permCover_path_snd_and_eq_lift`, `permCoverProj_faceBoundary_homotopic_nil`,
  `permCoverFundamentalGroupHom`, `permCover_isPathConnected_iff`,
  `permCoverFundamentalGroupHom_injective`, `permCoverFundamentalGroupHom_range`,
  `permCoverSubgroup`, `permCoverSubgroup_index`, `isCoboundary1_comap_permCoverProj_of_le`,
  `forall_perm_isCoboundary1_iff_no_finiteIndex_subgroup`, `compCoverCocycle`,
  `isCocycle1_compCoverCocycle`, `circleSignCover_isPathConnected`.
- Presentation complexes: `presentationGraph`, `evalSignedGen`, `evalRelatorWord`,
  `relatorWordToFreeGroup`, `presentationComplex`, `presentationCochain1Equiv`,
  `presentationCocycleEquiv`, `presentationCocycleEquivPresentedGroupHom`,
  `presentationFundamentalGroupMulEquiv`, `isCoboundary1_presentationComplex_iff`.

## References

* Michael Chapman, Alexander Lubotzky, *Stability of Homomorphisms, Coverings and Cocycles II:
  Examples, Applications and Open problems*, arXiv:2311.06706 (2023) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

universe u v w z

namespace TauCeti.PolygonalComplex

/-! ### 1. $n$-Sheeted Permutation Covering Complexes -/

section PermCover

variable (C : PolygonalComplex.{u, v, w}) {n : ℕ}

/-- The $n$-sheeted Serre covering graph associated to a permutation $1$-cochain
`α : Cochain1 C (Equiv.Perm (Fin n))`: dart `(e, i)` has source `(src e, i)`, target
`(tgt e, (α e)⁻¹ i)`, and reverse `(rev e, (α e)⁻¹ i)`. -/
def coverGraph (α : Cochain1 C (Equiv.Perm (Fin n))) : SerreGraph.{u, v} where
  V := C.graph.V × Fin n
  E := C.graph.E × Fin n
  src d := (C.graph.src d.1, d.2)
  rev d := (C.graph.rev d.1, (α d.1)⁻¹ d.2)
  rev_rev d := by
    rcases d with ⟨e, i⟩
    ext
    · exact C.graph.rev_rev e
    · simp only [Cochain1.map_rev, inv_inv, Equiv.Perm.coe_inv, Equiv.apply_symm_apply]
  rev_ne d h := C.graph.rev_ne d.1 (congrArg Prod.fst h)

@[simp] theorem coverGraph_src (α : Cochain1 C (Equiv.Perm (Fin n)))
    (d : (C.coverGraph α).E) : (C.coverGraph α).src d = (C.graph.src d.1, d.2) := rfl

@[simp] theorem coverGraph_rev (α : Cochain1 C (Equiv.Perm (Fin n)))
    (d : (C.coverGraph α).E) : (C.coverGraph α).rev d = (C.graph.rev d.1, (α d.1)⁻¹ d.2) := rfl

@[simp] theorem coverGraph_tgt (α : Cochain1 C (Equiv.Perm (Fin n)))
    (d : (C.coverGraph α).E) : (C.coverGraph α).tgt d = (C.graph.tgt d.1, (α d.1)⁻¹ d.2) := rfl

/-- Vertex `(v, i)` typed in `(C.coverGraph α).V`. -/
def rawCoverV (α : Cochain1 C (Equiv.Perm (Fin n))) (v : C.graph.V) (i : Fin n) :
    (C.coverGraph α).V := (v, i)

theorem rawCoverV_ext (α : Cochain1 C (Equiv.Perm (Fin n))) {v₁ v₂ : C.graph.V}
    {i₁ i₂ : Fin n} (hv : v₁ = v₂) (hi : i₁ = i₂) :
    C.rawCoverV α v₁ i₁ = C.rawCoverV α v₂ i₂ := hv ▸ hi ▸ rfl

/-- Lift a base arrow `e : v ⟶ t` in `C.graph` starting at sheet `k` into `C.coverGraph α`. -/
def rawLiftHom (α : Cochain1 C (Equiv.Perm (Fin n))) {v t : C.graph.V}
    (e : @Quiver.Hom C.graph.V C.graph.toQuiver v t) (k : Fin n) :
    @Quiver.Hom (C.coverGraph α).V (C.coverGraph α).toQuiver
      (C.rawCoverV α v k) (C.rawCoverV α t ((α e.val)⁻¹ k)) :=
  ⟨(e.val, k), Prod.ext e.property.1 rfl, Prod.ext e.property.2 rfl⟩

/-- Lift a base path `p` starting at `(u, i)` into `C.coverGraph α`. -/
def rawLiftPath (α : Cochain1 C (Equiv.Perm (Fin n))) {u : C.graph.V} (i : Fin n) :
    ∀ {v : C.graph.V} (p : C.graph.Path u v),
      (C.coverGraph α).Path (C.rawCoverV α u i) (C.rawCoverV α v ((evalPath α p)⁻¹ i))
  | _, .nil =>
      (@Quiver.Path.nil (C.coverGraph α).V (C.coverGraph α).toQuiver (C.rawCoverV α u i)).cast
        rfl (C.rawCoverV_ext α rfl (by simp))
  | _, .cons p e =>
      ((rawLiftPath α i p).cons (C.rawLiftHom α e ((evalPath α p)⁻¹ i))).cast rfl
        (C.rawCoverV_ext α rfl (by simp [evalPath_cons, mul_inv_rev, Equiv.Perm.mul_apply]))

theorem darts_rawLiftPath_fst (α : Cochain1 C (Equiv.Perm (Fin n))) {u v : C.graph.V}
    (i : Fin n) (p : C.graph.Path u v) :
    ((SerreGraph.Path.darts (C.coverGraph α) (C.rawLiftPath α i p)).map
      (fun d : (C.coverGraph α).E ↦ d.1)) = SerreGraph.Path.darts C.graph p := by
  induction p with
  | nil => simp [rawLiftPath]
  | cons p e ih =>
      rw [rawLiftPath, SerreGraph.Path.darts_cast, SerreGraph.Path.darts_cons,
        SerreGraph.Path.darts_cons, List.map_append, List.map_singleton, ih]
      rfl

/-- Closed lift of `C.faceBoundary fi.1` starting at `(C.faceBase fi.1, fi.2)`. -/
def rawCoverFaceBoundary (α : Cochain1 C (Equiv.Perm (Fin n)))
    (hα : IsCocycle1 α) (fi : C.Face × Fin n) :
    (C.coverGraph α).Path (C.rawCoverV α (C.faceBase fi.1) fi.2)
      (C.rawCoverV α (C.faceBase fi.1) fi.2) :=
  (C.rawLiftPath α fi.2 (C.faceBoundary fi.1)).cast rfl
    (C.rawCoverV_ext α rfl (by rw [← coboundary1_def, hα fi.1, inv_one, Equiv.Perm.one_apply]))

theorem length_rawCoverFaceBoundary
    (α : Cochain1 C (Equiv.Perm (Fin n))) (hα : IsCocycle1 α) (fi : C.Face × Fin n) :
    (C.rawCoverFaceBoundary α hα fi).length = C.sides fi.1 := by
  rw [← SerreGraph.Path.length_darts, rawCoverFaceBoundary, SerreGraph.Path.darts_cast,
    ← List.length_map (f := fun d : (C.coverGraph α).E ↦ d.1), C.darts_rawLiftPath_fst,
    C.darts_faceBoundary, List.length_ofFn]

/-- The $n$-sheeted permutation covering polygonal complex `C.permCover α hα` associated to a
$1$-cocycle `α : Cochain1 C (Equiv.Perm (Fin n))`, with vertices `C.graph.V × Fin n`, darts
`C.graph.E × Fin n`, and faces `C.Face × Fin n`. -/
def permCover (α : Cochain1 C (Equiv.Perm (Fin n))) (hα : IsCocycle1 α) :
    PolygonalComplex.{u, v, w} :=
  polygonalComplexOfPaths (C.coverGraph α) (C.Face × Fin n)
    (fun fi ↦ C.rawCoverV α (C.faceBase fi.1) fi.2)
    (C.rawCoverFaceBoundary α hα)
    (fun fi ↦ by rw [C.length_rawCoverFaceBoundary α hα fi]; exact C.sides_pos fi.1)

/-- Vertex `(v, i)` typed in `(C.permCover α hα).graph.V`. -/
def coverVert (α : Cochain1 C (Equiv.Perm (Fin n))) (hα : IsCocycle1 α)
    (v : C.graph.V) (i : Fin n) : (C.permCover α hα).graph.V := (v, i)

theorem coverVert_ext (α : Cochain1 C (Equiv.Perm (Fin n))) (hα : IsCocycle1 α)
    {v₁ v₂ : C.graph.V} {i₁ i₂ : Fin n} (hv : v₁ = v₂) (hi : i₁ = i₂) :
    C.coverVert α hα v₁ i₁ = C.coverVert α hα v₂ i₂ := hv ▸ hi ▸ rfl

/-- Dart `(e, i)` typed in `(C.permCover α hα).graph.E`. -/
def coverDart (α : Cochain1 C (Equiv.Perm (Fin n))) (hα : IsCocycle1 α)
    (e : C.graph.E) (i : Fin n) : (C.permCover α hα).graph.E := (e, i)

theorem coverDart_ext (α : Cochain1 C (Equiv.Perm (Fin n))) (hα : IsCocycle1 α)
    {e₁ e₂ : C.graph.E} {i₁ i₂ : Fin n} (he : e₁ = e₂) (hi : i₁ = i₂) :
    C.coverDart α hα e₁ i₁ = C.coverDart α hα e₂ i₂ := he ▸ hi ▸ rfl

/-- Face `(f, i)` typed in `(C.permCover α hα).Face`. -/
def coverFace (α : Cochain1 C (Equiv.Perm (Fin n))) (hα : IsCocycle1 α)
    (f : C.Face) (i : Fin n) : (C.permCover α hα).Face := (f, i)

/-- Equivalence `(C.permCover α hα).graph.V ≃ C.graph.V × Fin n`. -/
def permCoverVertEquiv (α : Cochain1 C (Equiv.Perm (Fin n))) (hα : IsCocycle1 α) :
    (C.permCover α hα).graph.V ≃ C.graph.V × Fin n := Equiv.refl _

/-- Equivalence `(C.permCover α hα).graph.E ≃ C.graph.E × Fin n`. -/
def permCoverDartEquiv (α : Cochain1 C (Equiv.Perm (Fin n))) (hα : IsCocycle1 α) :
    (C.permCover α hα).graph.E ≃ C.graph.E × Fin n := Equiv.refl _

/-- Equivalence `(C.permCover α hα).Face ≃ C.Face × Fin n`. -/
def permCoverFaceEquiv (α : Cochain1 C (Equiv.Perm (Fin n))) (hα : IsCocycle1 α) :
    (C.permCover α hα).Face ≃ C.Face × Fin n := Equiv.refl _

@[simp] theorem permCoverVertEquiv_coverVert (α : Cochain1 C (Equiv.Perm (Fin n)))
    (hα : IsCocycle1 α) (v : C.graph.V) (i : Fin n) :
    C.permCoverVertEquiv α hα (C.coverVert α hα v i) = (v, i) := rfl

@[simp] theorem coverVert_permCoverVertEquiv (α : Cochain1 C (Equiv.Perm (Fin n)))
    (hα : IsCocycle1 α) (x : (C.permCover α hα).graph.V) :
    C.coverVert α hα (C.permCoverVertEquiv α hα x).1 (C.permCoverVertEquiv α hα x).2 = x := rfl

@[simp] theorem permCoverDartEquiv_coverDart (α : Cochain1 C (Equiv.Perm (Fin n)))
    (hα : IsCocycle1 α) (e : C.graph.E) (i : Fin n) :
    C.permCoverDartEquiv α hα (C.coverDart α hα e i) = (e, i) := rfl

@[simp] theorem coverDart_permCoverDartEquiv (α : Cochain1 C (Equiv.Perm (Fin n)))
    (hα : IsCocycle1 α) (d : (C.permCover α hα).graph.E) :
    C.coverDart α hα (C.permCoverDartEquiv α hα d).1 (C.permCoverDartEquiv α hα d).2 = d := rfl

@[simp] theorem permCoverFaceEquiv_coverFace (α : Cochain1 C (Equiv.Perm (Fin n)))
    (hα : IsCocycle1 α) (f : C.Face) (i : Fin n) :
    C.permCoverFaceEquiv α hα (C.coverFace α hα f i) = (f, i) := rfl

@[simp] theorem permCover_src (α : Cochain1 C (Equiv.Perm (Fin n))) (hα : IsCocycle1 α)
    (e : C.graph.E) (i : Fin n) :
    (C.permCover α hα).graph.src (C.coverDart α hα e i) = C.coverVert α hα (C.graph.src e) i := rfl

@[simp] theorem permCover_tgt (α : Cochain1 C (Equiv.Perm (Fin n))) (hα : IsCocycle1 α)
    (e : C.graph.E) (i : Fin n) :
    (C.permCover α hα).graph.tgt (C.coverDart α hα e i) =
      C.coverVert α hα (C.graph.tgt e) ((α e)⁻¹ i) := rfl

@[simp] theorem permCover_rev (α : Cochain1 C (Equiv.Perm (Fin n))) (hα : IsCocycle1 α)
    (e : C.graph.E) (i : Fin n) :
    (C.permCover α hα).graph.rev (C.coverDart α hα e i) =
      C.coverDart α hα (C.graph.rev e) ((α e)⁻¹ i) := rfl

/-- Lift a base arrow `e : v ⟶ t` in `C.graph` starting at sheet `k` into `(C.permCover α hα)`. -/
def liftCoverHom (α : Cochain1 C (Equiv.Perm (Fin n))) (hα : IsCocycle1 α) {v t : C.graph.V}
    (e : @Quiver.Hom C.graph.V C.graph.toQuiver v t) (k : Fin n) :
    @Quiver.Hom (C.permCover α hα).graph.V (C.permCover α hα).graph.toQuiver
      (C.coverVert α hα v k) (C.coverVert α hα t ((α e.val)⁻¹ k)) :=
  ⟨C.coverDart α hα e.val k, C.coverVert_ext α hα e.property.1 rfl, C.coverVert_ext α hα
      e.property.2 rfl⟩

theorem liftCoverPath_nil_idx (α : Cochain1 C (Equiv.Perm (Fin n))) (hα : IsCocycle1 α)
    (u : C.graph.V) (i : Fin n) :
    C.coverVert α hα u i = C.coverVert α hα u ((evalPath α (.nil : C.graph.Path u u))⁻¹ i) :=
  C.coverVert_ext α hα rfl (by simp)

theorem liftCoverPath_cons_idx (α : Cochain1 C (Equiv.Perm (Fin n))) (hα : IsCocycle1 α)
    {u v t : C.graph.V} (i : Fin n) (p : C.graph.Path u v)
    (e : @Quiver.Hom C.graph.V C.graph.toQuiver v t) :
    C.coverVert α hα t ((α e.val)⁻¹ ((evalPath α p)⁻¹ i)) =
      C.coverVert α hα t ((evalPath α (p.cons e))⁻¹ i) :=
  C.coverVert_ext α hα rfl (by simp [evalPath_cons, mul_inv_rev, Equiv.Perm.mul_apply])

/-- Lift a base path `p : C.graph.Path u v` starting at `coverVert α hα u i` in
`(C.permCover α hα).graph` to a path ending at `coverVert α hα v ((evalPath α p)⁻¹ i)`. -/
def liftCoverPath (α : Cochain1 C (Equiv.Perm (Fin n))) (hα : IsCocycle1 α)
    {u : C.graph.V} (i : Fin n) :
    ∀ {v : C.graph.V} (p : C.graph.Path u v),
      (C.permCover α hα).graph.Path (C.coverVert α hα u i)
        (C.coverVert α hα v ((evalPath α p)⁻¹ i)) :=
  C.rawLiftPath α i

@[simp] theorem liftCoverPath_nil (α : Cochain1 C (Equiv.Perm (Fin n))) (hα : IsCocycle1 α)
    (u : C.graph.V) (i : Fin n) :
    C.liftCoverPath α hα i (.nil : C.graph.Path u u) =
      (@Quiver.Path.nil (C.permCover α hα).graph.V (C.permCover α hα).graph.toQuiver
        (C.coverVert α hα u i)).cast rfl (C.liftCoverPath_nil_idx α hα u i) := rfl

@[simp] theorem liftCoverPath_cons (α : Cochain1 C (Equiv.Perm (Fin n))) (hα : IsCocycle1 α)
    {u v t : C.graph.V} (i : Fin n) (p : C.graph.Path u v)
    (e : @Quiver.Hom C.graph.V C.graph.toQuiver v t) :
    C.liftCoverPath α hα i (p.cons e) =
      ((C.liftCoverPath α hα i p).cons (C.liftCoverHom α hα e ((evalPath α p)⁻¹ i))).cast
        rfl (C.liftCoverPath_cons_idx α hα i p e) := rfl

private theorem darts_liftCoverPath_fst (α : Cochain1 C (Equiv.Perm (Fin n)))
    (hα : IsCocycle1 α) {u v : C.graph.V} (i : Fin n) (p : C.graph.Path u v) :
    ((SerreGraph.Path.darts (C.permCover α hα).graph (C.liftCoverPath α hα i p)).map
      (fun d ↦ (C.permCoverDartEquiv α hα d).1)) =
      SerreGraph.Path.darts C.graph p :=
  C.darts_rawLiftPath_fst α i p

private theorem darts_liftCoverPath_comp (α : Cochain1 C (Equiv.Perm (Fin n)))
    (hα : IsCocycle1 α) {u v t : C.graph.V} (i : Fin n)
    (p : C.graph.Path u v) (q : C.graph.Path v t) :
    SerreGraph.Path.darts (C.permCover α hα).graph (C.liftCoverPath α hα i (p.comp q)) =
      SerreGraph.Path.darts (C.permCover α hα).graph (C.liftCoverPath α hα i p) ++
        SerreGraph.Path.darts (C.permCover α hα).graph
          (C.liftCoverPath α hα ((evalPath α p)⁻¹ i) q) := by
  induction q with
  | nil => simp
  | cons q e ih =>
      rw [Quiver.Path.comp_cons, liftCoverPath_cons, liftCoverPath_cons,
        SerreGraph.Path.darts_cast, SerreGraph.Path.darts_cast, SerreGraph.Path.darts_cons,
        SerreGraph.Path.darts_cons, ih, List.append_assoc]
      have hd : (C.liftCoverHom α hα e ((evalPath α (p.comp q))⁻¹ i)).val =
          (C.liftCoverHom α hα e ((evalPath α q)⁻¹ ((evalPath α p)⁻¹ i))).val :=
        C.coverDart_ext α hα rfl (by simp [evalPath_comp, mul_inv_rev, Equiv.Perm.mul_apply])
      exact congrArg₂ List.append rfl (congrArg₂ List.append rfl (congrArg List.singleton hd))

/-- Canonical $1$-skeleton covering projection `(C.permCover α hα) → C` forgetting the sheet
index in `Fin n`. -/
def permCoverProj (α : Cochain1 C (Equiv.Perm (Fin n))) (hα : IsCocycle1 α) :
    OneSkeletonMap (C.permCover α hα) C where
  mapV x := (C.permCoverVertEquiv α hα x).1
  mapE d := some (C.permCoverDartEquiv α hα d).1
  mapE_rev _ := rfl
  src_mapE_eq_some h := by cases h; rfl
  tgt_mapE_eq_some h := by cases h; rfl
  src_eq_tgt_of_mapE_eq_none h := by cases h

@[simp] theorem permCoverProj_mapV (α : Cochain1 C (Equiv.Perm (Fin n))) (hα : IsCocycle1 α)
    (x : (C.permCover α hα).graph.V) :
    (C.permCoverProj α hα).mapV x = (C.permCoverVertEquiv α hα x).1 := rfl

@[simp] theorem permCoverProj_mapE (α : Cochain1 C (Equiv.Perm (Fin n))) (hα : IsCocycle1 α)
    (d : (C.permCover α hα).graph.E) :
    (C.permCoverProj α hα).mapE d = some (C.permCoverDartEquiv α hα d).1 := rfl

@[simp] theorem darts_mapPath_permCoverProj (α : Cochain1 C (Equiv.Perm (Fin n)))
    (hα : IsCocycle1 α) {x y : (C.permCover α hα).graph.V}
    (P : (C.permCover α hα).graph.Path x y) :
    SerreGraph.Path.darts C.graph ((C.permCoverProj α hα).mapPath P) =
      (SerreGraph.Path.darts (C.permCover α hα).graph P).map
        (fun d ↦ (C.permCoverDartEquiv α hα d).1) := by
  induction P with
  | nil => simp
  | cons P d ih =>
      rw [(C.permCoverProj α hα).mapPath_cons_some P d (permCoverProj_mapE C α hα d.val),
        SerreGraph.Path.darts_cons, SerreGraph.Path.darts_cons, List.map_append,
        List.map_singleton, ih]

@[simp] theorem mapPath_permCoverProj_liftCoverPath
    (α : Cochain1 C (Equiv.Perm (Fin n))) (hα : IsCocycle1 α) {u v : C.graph.V} (i : Fin n)
    (p : C.graph.Path u v) :
    (C.permCoverProj α hα).mapPath (C.liftCoverPath α hα i p) = p := by
  refine serrePath_eq_of_darts_eq ?_
  rw [C.darts_mapPath_permCoverProj α hα]
  exact C.darts_liftCoverPath_fst α hα i p

/-- Unique path-lifting endpoint formula in `C.permCover α hα`: every path `P` from `x` to `y`
satisfies `y.2 = (evalPath α (proj.mapPath P))⁻¹ x.2` and equals `liftCoverPath` of its base
projection. -/
theorem permCover_path_snd_and_eq_lift (α : Cochain1 C (Equiv.Perm (Fin n)))
    (hα : IsCocycle1 α) {x y : (C.permCover α hα).graph.V}
    (P : (C.permCover α hα).graph.Path x y) :
    ∃ h : (C.permCoverVertEquiv α hα y).2 =
        (evalPath α ((C.permCoverProj α hα).mapPath P))⁻¹ (C.permCoverVertEquiv α hα x).2,
      P = (C.liftCoverPath α hα (C.permCoverVertEquiv α hα x).2
        ((C.permCoverProj α hα).mapPath P)).cast
        ((C.coverVert_ext α hα (C.permCoverProj_mapV α hα x) rfl).trans
          (C.coverVert_permCoverVertEquiv α hα x))
        ((C.coverVert_ext α hα (C.permCoverProj_mapV α hα y) h.symm).trans
          (C.coverVert_permCoverVertEquiv α hα y)) := by
  induction P with
  | nil =>
      refine ⟨?_, serrePath_eq_of_darts_eq ?_⟩
      · rw [(C.permCoverProj α hα).mapPath_nil, evalPath_nil, inv_one, Equiv.Perm.one_apply]
      · rw [SerreGraph.Path.darts_cast, (C.permCoverProj α hα).mapPath_nil, liftCoverPath_nil,
          SerreGraph.Path.darts_cast, SerreGraph.Path.darts_nil, SerreGraph.Path.darts_nil]
  | @cons b c P d ih =>
      obtain ⟨hb, hP⟩ := ih
      let e : C.graph.E := (C.permCoverDartEquiv α hα d.val).1
      let k : Fin n := (C.permCoverDartEquiv α hα d.val).2
      have hd1 : d.val = C.coverDart α hα e k := (C.coverDart_permCoverDartEquiv α hα d.val).symm
      have hk : k = (C.permCoverVertEquiv α hα b).2 := by
        have hs := congrArg (fun v ↦ (C.permCoverVertEquiv α hα v).2) d.property.1
        rw [hd1, permCover_src, permCoverVertEquiv_coverVert] at hs
        exact hs
      have hmap : (C.permCoverProj α hα).mapE d.val = some e := rfl
      have hc2 : (C.permCoverVertEquiv α hα c).2 =
          (evalPath α ((C.permCoverProj α hα).mapPath (P.cons d)))⁻¹
            (C.permCoverVertEquiv α hα x).2 := by
        have ht := congrArg (fun v ↦ (C.permCoverVertEquiv α hα v).2) d.property.2
        rw [hd1, permCover_tgt, permCoverVertEquiv_coverVert] at ht
        rw [(C.permCoverProj α hα).mapPath_cons_some P d hmap, evalPath_cons, mul_inv_rev,
          Equiv.Perm.mul_apply, ← hb, ← hk]
        exact ht.symm
      refine ⟨hc2, serrePath_eq_of_darts_eq ?_⟩
      rw [SerreGraph.Path.darts_cast]
      have hcons := (C.permCoverProj α hα).mapPath_cons_some P d hmap
      have hstep : SerreGraph.Path.darts (C.permCover α hα).graph
          (C.liftCoverPath α hα (C.permCoverVertEquiv α hα x).2
            ((C.permCoverProj α hα).mapPath (P.cons d))) =
          SerreGraph.Path.darts (C.permCover α hα).graph
            (C.liftCoverPath α hα (C.permCoverVertEquiv α hα x).2
              ((C.permCoverProj α hα).mapPath P)) ++
            [C.coverDart α hα e
              ((evalPath α ((C.permCoverProj α hα).mapPath P))⁻¹
                (C.permCoverVertEquiv α hα x).2)] := by
        rw [hcons, liftCoverPath_cons, SerreGraph.Path.darts_cast, SerreGraph.Path.darts_cons]
        rfl
      rw [hstep]
      have hdP : SerreGraph.Path.darts (C.permCover α hα).graph P =
          SerreGraph.Path.darts (C.permCover α hα).graph
            (C.liftCoverPath α hα (C.permCoverVertEquiv α hα x).2
              ((C.permCoverProj α hα).mapPath P)) :=
        (congrArg (SerreGraph.Path.darts (C.permCover α hα).graph) hP).trans
          (SerreGraph.Path.darts_cast _ _ _ _)
      rw [SerreGraph.Path.darts_cons, hd1]
      exact congrArg₂ List.append hdP (congrArg List.singleton
        (C.coverDart_ext α hα rfl (hk.trans hb)))

private theorem permCover_faceBase_eq (α : Cochain1 C (Equiv.Perm (Fin n)))
    (hα : IsCocycle1 α) (fi : (C.permCover α hα).Face) :
    (C.permCover α hα).faceBase fi =
      C.coverVert α hα (C.faceBase (C.permCoverFaceEquiv α hα fi).1)
        (C.permCoverFaceEquiv α hα fi).2 :=
  faceBase_polygonalComplexOfPaths (C.coverGraph α) (C.Face × Fin n)
    (fun gj ↦ C.rawCoverV α (C.faceBase gj.1) gj.2) (C.rawCoverFaceBoundary α hα)
    (fun gj ↦ by rw [C.length_rawCoverFaceBoundary α hα gj]; exact C.sides_pos gj.1) fi

private theorem permCover_faceBoundary_cast (α : Cochain1 C (Equiv.Perm (Fin n)))
    (hα : IsCocycle1 α) (fi : (C.permCover α hα).Face) :
    ((C.permCover α hα).faceBoundary fi).cast (C.permCover_faceBase_eq α hα fi)
      (C.permCover_faceBase_eq α hα fi) =
      (C.liftCoverPath α hα (C.permCoverFaceEquiv α hα fi).2
        (C.faceBoundary (C.permCoverFaceEquiv α hα fi).1)).cast rfl
        (C.coverVert_ext α hα rfl (by
          rw [← coboundary1_def, hα (C.permCoverFaceEquiv α hα fi).1, inv_one,
            Equiv.Perm.one_apply])) :=
  faceBoundary_polygonalComplexOfPaths (C.coverGraph α) (C.Face × Fin n)
    (fun gj ↦ C.rawCoverV α (C.faceBase gj.1) gj.2) (C.rawCoverFaceBoundary α hα)
    (fun gj ↦ by rw [C.length_rawCoverFaceBoundary α hα gj]; exact C.sides_pos gj.1) fi

/-- Every face boundary of `C.permCover α hα` projects to a null-homotopic closed path in `C`. -/
theorem permCoverProj_faceBoundary_homotopic_nil (α : Cochain1 C (Equiv.Perm (Fin n)))
    (hα : IsCocycle1 α) (fi : (C.permCover α hα).Face) :
    C.PathHomotopic ((C.permCoverProj α hα).mapPath
      ((C.permCover α hα).faceBoundary fi)) .nil := by
  have hbase : (C.permCoverProj α hα).mapV ((C.permCover α hα).faceBase fi) =
      C.faceBase (C.permCoverFaceEquiv α hα fi).1 :=
    congrArg (C.permCoverProj α hα).mapV (C.permCover_faceBase_eq α hα fi)
  have hbdry := C.permCover_faceBoundary_cast α hα fi
  have hmap : ((C.permCoverProj α hα).mapPath ((C.permCover α hα).faceBoundary fi)).cast
      hbase hbase = C.faceBoundary (C.permCoverFaceEquiv α hα fi).1 := by
    refine serrePath_eq_of_darts_eq ?_
    rw [SerreGraph.Path.darts_cast, C.darts_mapPath_permCoverProj α hα]
    have hd := congrArg (SerreGraph.Path.darts (C.permCover α hα).graph) hbdry
    rw [SerreGraph.Path.darts_cast, SerreGraph.Path.darts_cast] at hd
    rw [hd]
    exact C.darts_liftCoverPath_fst α hα _ _
  have hhom := (PathHomotopic.face_boundary (C := C) (C.permCoverFaceEquiv α hα fi).1).cast
    hbase.symm hbase.symm
  rw [← hmap, Quiver.Path.cast_cast, Quiver.Path.cast_rfl_rfl, Quiver.Path.cast_nil] at hhom
  exact hhom

/-- Induced fundamental-group homomorphism at an upstairs basepoint `(v₀, i₀)`. -/
def permCoverFundamentalGroupHom (α : Cochain1 C (Equiv.Perm (Fin n))) (hα : IsCocycle1 α)
    (v₀ : C.graph.V) (i₀ : Fin n) :
    (C.permCover α hα).FundamentalGroup (C.coverVert α hα v₀ i₀) →* C.FundamentalGroup v₀ :=
  (C.permCoverProj α hα).fundamentalGroupHom
    (C.permCoverProj_faceBoundary_homotopic_nil α hα) (C.coverVert α hα v₀ i₀)

@[simp] theorem permCoverFundamentalGroupHom_mk (α : Cochain1 C (Equiv.Perm (Fin n)))
    (hα : IsCocycle1 α) {v₀ : C.graph.V} {i₀ : Fin n}
    (P : (C.permCover α hα).graph.Path (C.coverVert α hα v₀ i₀) (C.coverVert α hα v₀ i₀)) :
    C.permCoverFundamentalGroupHom α hα v₀ i₀ (PathClass.mk P) =
      PathClass.mk ((C.permCoverProj α hα).mapPath P) := rfl

private theorem liftCoverPath_comp_idx (α : Cochain1 C (Equiv.Perm (Fin n))) (hα : IsCocycle1 α)
    {u v t : C.graph.V} (i : Fin n) (p : C.graph.Path u v) (q : C.graph.Path v t) :
    C.coverVert α hα t ((evalPath α q)⁻¹ ((evalPath α p)⁻¹ i)) =
      C.coverVert α hα t ((evalPath α (p.comp q))⁻¹ i) :=
  C.coverVert_ext α hα rfl (by rw [evalPath_comp, mul_inv_rev, Equiv.Perm.mul_apply])

private theorem liftCoverPath_comp_cast (α : Cochain1 C (Equiv.Perm (Fin n))) (hα : IsCocycle1 α)
    {u v t : C.graph.V} (i : Fin n) (p : C.graph.Path u v) (q : C.graph.Path v t) :
    ((C.liftCoverPath α hα i p).comp (C.liftCoverPath α hα ((evalPath α p)⁻¹ i) q)).cast
      rfl (C.liftCoverPath_comp_idx α hα i p q) = C.liftCoverPath α hα i (p.comp q) := by
  refine serrePath_eq_of_darts_eq ?_
  rw [SerreGraph.Path.darts_cast, SerreGraph.Path.darts_comp, C.darts_liftCoverPath_comp]

private theorem liftCoverPath_homotopic_idx (α : Cochain1 C (Equiv.Perm (Fin n)))
    (hα : IsCocycle1 α) {u v : C.graph.V} (i : Fin n) {p q : C.graph.Path u v}
    (h : C.PathHomotopic p q) :
    C.coverVert α hα v ((evalPath α q)⁻¹ i) = C.coverVert α hα v ((evalPath α p)⁻¹ i) :=
  C.coverVert_ext α hα rfl (by rw [hα.evalPath_eq_of_pathHomotopic h])

private theorem liftCoverPath_homotopic (α : Cochain1 C (Equiv.Perm (Fin n)))
    (hα : IsCocycle1 α) {u v : C.graph.V} (i : Fin n) {p q : C.graph.Path u v}
    (h : C.PathHomotopic p q) :
    (C.permCover α hα).PathHomotopic (C.liftCoverPath α hα i p)
      ((C.liftCoverPath α hα i q).cast rfl (C.liftCoverPath_homotopic_idx α hα i h)) := by
  induction h with
  | refl _ => exact .refl _
  | symm hpq ih =>
      have ih' := ih.cast rfl (C.liftCoverPath_homotopic_idx α hα i hpq).symm
      rw [Quiver.Path.cast_cast, Quiver.Path.cast_rfl_rfl] at ih'
      exact ih'.symm
  | @trans _ _ _ _ h₁ _ ih₁ ih₂ =>
      refine ih₁.trans ?_
      have ih₂' := ih₂.cast rfl (C.liftCoverPath_homotopic_idx α hα i h₁)
      rw [Quiver.Path.cast_cast] at ih₂'
      exact ih₂'
  | @cancel_backtrack _ _ v' p e q =>
      let earr := C.liftCoverHom α hα e ((evalPath α p)⁻¹ i)
      have hidx : (evalPath α ((p.cons e).cons (Quiver.reverse e)))⁻¹ i = (evalPath α p)⁻¹ i := by
        simp [evalPath_cons, C.graph.reverse_val, α.map_rev, mul_assoc]
      have hcast_eq : C.coverVert α hα v' ((evalPath α q)⁻¹ ((evalPath α p)⁻¹ i)) =
          C.coverVert α hα v' ((evalPath α (((p.cons e).cons (Quiver.reverse e)).comp q))⁻¹ i) :=
        C.coverVert_ext α hα rfl (by rw [evalPath_comp, mul_inv_rev, Equiv.Perm.mul_apply, hidx])
      have hstep : C.liftCoverPath α hα i (((p.cons e).cons (Quiver.reverse e)).comp q) =
          ((((C.liftCoverPath α hα i p).cons earr).cons (Quiver.reverse earr)).comp
            (C.liftCoverPath α hα ((evalPath α p)⁻¹ i) q)).cast rfl hcast_eq := by
        refine serrePath_eq_of_darts_eq ?_
        rw [SerreGraph.Path.darts_cast, SerreGraph.Path.darts_comp, SerreGraph.Path.darts_cons,
          SerreGraph.Path.darts_cons, C.darts_liftCoverPath_comp, liftCoverPath_cons,
          SerreGraph.Path.darts_cast, SerreGraph.Path.darts_cons, liftCoverPath_cons,
          SerreGraph.Path.darts_cast, SerreGraph.Path.darts_cons, hidx]
        have hd_rev : (Quiver.reverse earr).val =
            (C.liftCoverHom α hα (Quiver.reverse e)
              ((evalPath α (p.cons e))⁻¹ i)).val := by
          have he1 : earr.val = C.coverDart α hα e.val ((evalPath α p)⁻¹ i) := rfl
          rw [(C.permCover α hα).graph.reverse_val, he1, C.permCover_rev α hα]
          exact C.coverDart_ext α hα (C.graph.reverse_val e).symm
            (by rw [evalPath_cons, mul_inv_rev, Equiv.Perm.mul_apply])
        rw [hd_rev]
      rw [hstep]
      refine ((PathHomotopic.cancel_backtrack (C := C.permCover α hα)
        (C.liftCoverPath α hα i p) earr
        (C.liftCoverPath α hα ((evalPath α p)⁻¹ i) q)).cast rfl hcast_eq).trans ?_
      have hcomp := C.liftCoverPath_comp_cast α hα i p q
      have heq : (((C.liftCoverPath α hα i p).comp
          (C.liftCoverPath α hα ((evalPath α p)⁻¹ i) q)).cast rfl hcast_eq) =
          ((C.liftCoverPath α hα i (p.comp q)).cast rfl
            (C.liftCoverPath_homotopic_idx α hα i (.cancel_backtrack p e q))) := by
        rw [← hcomp, Quiver.Path.cast_cast]
      rw [heq]; exact .refl _
  | @cancel_face v' f p q =>
      let j : Fin n := (evalPath α p)⁻¹ i
      let fb : (C.permCover α hα).graph.Path (C.coverVert α hα (C.faceBase f) j)
          (C.coverVert α hα (C.faceBase f) j) :=
        (C.liftCoverPath α hα j (C.faceBoundary f)).cast rfl
          (C.coverVert_ext α hα rfl (by
            rw [← coboundary1_def, hα f, inv_one, Equiv.Perm.one_apply]))
      have hfnil : (C.permCover α hα).PathHomotopic fb .nil :=
        polygonalComplexOfPaths_pathHomotopic_nil (C.coverGraph α) (C.Face × Fin n)
          (fun gj ↦ C.rawCoverV α (C.faceBase gj.1) gj.2) (C.rawCoverFaceBoundary α hα)
          (fun gj ↦ by rw [C.length_rawCoverFaceBoundary α hα gj]; exact C.sides_pos gj.1) (f, j)
      have hmid : (C.permCover α hα).PathHomotopic
          (((C.liftCoverPath α hα i p).comp fb).comp (C.liftCoverPath α hα j q))
          ((C.liftCoverPath α hα i p).comp (C.liftCoverPath α hα j q)) := by
        have hm := (hfnil.comp_left (C.liftCoverPath α hα i p)).comp_right
          (C.liftCoverPath α hα j q)
        rwa [Quiver.Path.comp_nil] at hm
      have hj : (evalPath α (p.comp (C.faceBoundary f)))⁻¹ i = j := by
        simp [j, evalPath_comp, ← coboundary1_def, hα f]
      have hcast_eq : C.coverVert α hα v' ((evalPath α q)⁻¹ j) =
          C.coverVert α hα v' ((evalPath α ((p.comp (C.faceBoundary f)).comp q))⁻¹ i) :=
        C.coverVert_ext α hα rfl (by rw [evalPath_comp, mul_inv_rev, Equiv.Perm.mul_apply, hj])
      have hlhs : C.liftCoverPath α hα i ((p.comp (C.faceBoundary f)).comp q) =
          (((C.liftCoverPath α hα i p).comp fb).comp
            (C.liftCoverPath α hα j q)).cast rfl hcast_eq := by
        refine serrePath_eq_of_darts_eq ?_
        rw [SerreGraph.Path.darts_cast, SerreGraph.Path.darts_comp, SerreGraph.Path.darts_comp,
          SerreGraph.Path.darts_cast, C.darts_liftCoverPath_comp, C.darts_liftCoverPath_comp,
          hj, List.append_assoc]
      rw [hlhs]
      refine (hmid.cast rfl hcast_eq).trans ?_
      have hcomp := C.liftCoverPath_comp_cast α hα i p q
      have hrhs : (((C.liftCoverPath α hα i p).comp (C.liftCoverPath α hα j q)).cast rfl hcast_eq) =
          ((C.liftCoverPath α hα i (p.comp q)).cast rfl
            (C.liftCoverPath_homotopic_idx α hα i (.cancel_face f p q))) := by
        rw [← hcomp, Quiver.Path.cast_cast]
      rw [hrhs]; exact .refl _

/-- Connectedness characterization of the covering complex: for path-connected `C` (`[NeZero n]`),
`C.permCover α hα` is path-connected if and only if the monodromy homomorphism
`hα.fundamentalGroupHom v₀` acts transitively on `Fin n`. -/
theorem permCover_isPathConnected_iff [NeZero n] (hconn : C.IsPathConnected)
    (α : Cochain1 C (Equiv.Perm (Fin n))) (hα : IsCocycle1 α) (v₀ : C.graph.V) :
    (C.permCover α hα).IsPathConnected ↔
      ∀ i j : Fin n, ∃ γ : C.FundamentalGroup v₀, hα.fundamentalGroupHom v₀ γ i = j := by
  constructor
  · intro hcov i j
    obtain ⟨P⟩ := hcov.2 (C.coverVert α hα v₀ j) (C.coverVert α hα v₀ i)
    obtain ⟨hsnd, -⟩ := C.permCover_path_snd_and_eq_lift α hα P
    let pbase : C.graph.Path v₀ v₀ := (C.permCoverProj α hα).mapPath P
    refine ⟨PathClass.mk pbase, ?_⟩
    rw [IsCocycle1.fundamentalGroupHom_mk]
    have h1 : evalPath α pbase i = evalPath α pbase ((evalPath α pbase)⁻¹ j) :=
      congrArg (⇑(evalPath α pbase)) hsnd
    simpa only [Equiv.Perm.coe_inv, Equiv.apply_symm_apply] using h1
  · intro htrans
    refine ⟨⟨C.coverVert α hα v₀ ⟨0, NeZero.pos n⟩⟩, fun x y ↦ ?_⟩
    let u := (C.permCoverVertEquiv α hα x).1
    let i := (C.permCoverVertEquiv α hα x).2
    let v := (C.permCoverVertEquiv α hα y).1
    let j := (C.permCoverVertEquiv α hα y).2
    obtain ⟨pu⟩ := hconn.2 v₀ u; obtain ⟨pv⟩ := hconn.2 v₀ v
    obtain ⟨γ, hγ⟩ := htrans (evalPath α pv j) (evalPath α pu i)
    obtain ⟨loop, rfl⟩ : ∃ l : C.graph.Path v₀ v₀, PathClass.mk l = γ :=
      Quotient.inductionOn γ fun l ↦ ⟨l, rfl⟩
    let basePath : C.graph.Path u v := (pu.reverse.comp loop).comp pv
    have hend : (evalPath α basePath)⁻¹ i = j := by
      simp only [basePath, evalPath_comp, evalPath_reverse, mul_inv_rev, inv_inv,
        Equiv.Perm.mul_apply]
      have hloop : (evalPath α loop)⁻¹ (evalPath α pu i) = evalPath α pv j := by
        rw [IsCocycle1.fundamentalGroupHom_mk] at hγ
        rw [← hγ]; exact Equiv.symm_apply_apply (evalPath α loop) _
      simpa using congrArg (⇑(evalPath α pv)⁻¹) hloop
    exact ⟨(C.liftCoverPath α hα i basePath).cast (C.coverVert_permCoverVertEquiv α hα x)
      ((C.coverVert_ext α hα rfl hend).trans (C.coverVert_permCoverVertEquiv α hα y))⟩

/-- Injectivity of the covering-complex homomorphism on fundamental groups at any upstairs
basepoint `(v₀, i₀)`. -/
theorem permCoverFundamentalGroupHom_injective
    (α : Cochain1 C (Equiv.Perm (Fin n))) (hα : IsCocycle1 α) (v₀ : C.graph.V) (i₀ : Fin n) :
    Function.Injective (C.permCoverFundamentalGroupHom α hα v₀ i₀) := by
  intro γ₁ γ₂ hEq
  obtain ⟨P₁, rfl⟩ : ∃ P : (C.permCover α hα).graph.Path
      (C.coverVert α hα v₀ i₀) (C.coverVert α hα v₀ i₀), PathClass.mk P = γ₁ :=
    Quotient.inductionOn γ₁ fun P ↦ ⟨P, rfl⟩
  obtain ⟨P₂, rfl⟩ : ∃ P : (C.permCover α hα).graph.Path
      (C.coverVert α hα v₀ i₀) (C.coverVert α hα v₀ i₀), PathClass.mk P = γ₂ :=
    Quotient.inductionOn γ₂ fun P ↦ ⟨P, rfl⟩
  have hbase : C.PathHomotopic ((C.permCoverProj α hα).mapPath P₁)
      ((C.permCoverProj α hα).mapPath P₂) := (PathClass.mk_eq_mk_iff (C := C)).mp hEq
  obtain ⟨h₁, hP₁⟩ := C.permCover_path_snd_and_eq_lift α hα P₁
  obtain ⟨h₂, hP₂⟩ := C.permCover_path_snd_and_eq_lift α hα P₂
  have hlift := C.liftCoverPath_homotopic α hα i₀ hbase
  refine (PathClass.mk_eq_mk_iff (C := C.permCover α hα)).mpr ?_
  have hP₁' : P₁ = (C.liftCoverPath α hα i₀ ((C.permCoverProj α hα).mapPath P₁)).cast
      rfl (C.coverVert_ext α hα rfl h₁.symm) := hP₁
  have hP₂' : P₂ = (C.liftCoverPath α hα i₀ ((C.permCoverProj α hα).mapPath P₂)).cast
      rfl (C.coverVert_ext α hα rfl h₂.symm) := hP₂
  rw [hP₁', hP₂']
  have hcast : (C.permCover α hα).PathHomotopic
      ((C.liftCoverPath α hα i₀ ((C.permCoverProj α hα).mapPath P₁)).cast
        rfl (C.coverVert_ext α hα rfl h₁.symm))
      (((C.liftCoverPath α hα i₀ ((C.permCoverProj α hα).mapPath P₂)).cast
        rfl (C.liftCoverPath_homotopic_idx α hα i₀ hbase)).cast
        rfl (C.coverVert_ext α hα rfl h₁.symm)) :=
    hlift.cast rfl (C.coverVert_ext α hα rfl h₁.symm)
  have heq : (((C.liftCoverPath α hα i₀ ((C.permCoverProj α hα).mapPath P₂)).cast
      rfl (C.liftCoverPath_homotopic_idx α hα i₀ hbase)).cast
      rfl (C.coverVert_ext α hα rfl h₁.symm)) =
      (C.liftCoverPath α hα i₀ ((C.permCoverProj α hα).mapPath P₂)).cast
        rfl (C.coverVert_ext α hα rfl h₂.symm) :=
    Quiver.Path.cast_cast _ _ _ _ _
  rw [← heq]
  exact hcast

/-- Image of `permCoverFundamentalGroupHom` at `(v₀, i₀)`: precisely the point stabilizer
`{γ | hα.fundamentalGroupHom v₀ γ i₀ = i₀}`. -/
theorem permCoverFundamentalGroupHom_range
    (α : Cochain1 C (Equiv.Perm (Fin n))) (hα : IsCocycle1 α) (v₀ : C.graph.V) (i₀ : Fin n) :
    Set.range (C.permCoverFundamentalGroupHom α hα v₀ i₀) =
      {γ : C.FundamentalGroup v₀ | hα.fundamentalGroupHom v₀ γ i₀ = i₀} := by
  ext γ
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨δ, rfl⟩
    obtain ⟨P, rfl⟩ : ∃ P : (C.permCover α hα).graph.Path
        (C.coverVert α hα v₀ i₀) (C.coverVert α hα v₀ i₀), PathClass.mk P = δ :=
      Quotient.inductionOn δ fun P ↦ ⟨P, rfl⟩
    obtain ⟨hsnd, -⟩ := C.permCover_path_snd_and_eq_lift α hα P
    let pbase : C.graph.Path v₀ v₀ := (C.permCoverProj α hα).mapPath P
    change hα.fundamentalGroupHom v₀ (PathClass.mk pbase) i₀ = i₀
    rw [IsCocycle1.fundamentalGroupHom_mk]
    have h1 : evalPath α pbase i₀ = evalPath α pbase ((evalPath α pbase)⁻¹ i₀) :=
      congrArg (⇑(evalPath α pbase)) hsnd
    simpa only [Equiv.Perm.coe_inv, Equiv.apply_symm_apply] using h1
  · intro hstab
    obtain ⟨p, rfl⟩ : ∃ p : C.graph.Path v₀ v₀, PathClass.mk p = γ :=
      Quotient.inductionOn γ fun p ↦ ⟨p, rfl⟩
    rw [IsCocycle1.fundamentalGroupHom_mk] at hstab
    have hinv : (evalPath α p)⁻¹ i₀ = i₀ := by
      have h := Equiv.symm_apply_apply (evalPath α p) i₀
      rwa [hstab] at h
    let P : (C.permCover α hα).graph.Path (C.coverVert α hα v₀ i₀) (C.coverVert α hα v₀ i₀) :=
      (C.liftCoverPath α hα i₀ p).cast rfl (C.coverVert_ext α hα rfl hinv)
    refine ⟨PathClass.mk P, ?_⟩
    rw [permCoverFundamentalGroupHom_mk]
    refine congrArg PathClass.mk (serrePath_eq_of_darts_eq ?_)
    rw [C.darts_mapPath_permCoverProj α hα, SerreGraph.Path.darts_cast]
    exact C.darts_liftCoverPath_fst α hα i₀ p

/-- Point-stabilizer subgroup of `C.FundamentalGroup v₀` associated to `(α, i₀)`, equal to the
monoid-homomorphism range `(C.permCoverFundamentalGroupHom α hα v₀ i₀).range`. -/
def permCoverSubgroup (α : Cochain1 C (Equiv.Perm (Fin n))) (hα : IsCocycle1 α)
    (v₀ : C.graph.V) (i₀ : Fin n) : Subgroup (C.FundamentalGroup v₀) :=
  (C.permCoverFundamentalGroupHom α hα v₀ i₀).range

theorem mem_permCoverSubgroup_iff (α : Cochain1 C (Equiv.Perm (Fin n)))
    (hα : IsCocycle1 α) (v₀ : C.graph.V) (i₀ : Fin n) (γ : C.FundamentalGroup v₀) :
    γ ∈ C.permCoverSubgroup α hα v₀ i₀ ↔ hα.fundamentalGroupHom v₀ γ i₀ = i₀ := by
  change γ ∈ Set.range (C.permCoverFundamentalGroupHom α hα v₀ i₀) ↔ _
  rw [C.permCoverFundamentalGroupHom_range α hα v₀ i₀, Set.mem_ofPred_eq]

/-- On path-connected `C` (`[NeZero n]`), if `C.permCover α hα` is path-connected then
`C.permCoverSubgroup α hα v₀ i₀` has index `n` in `C.FundamentalGroup v₀`. -/
theorem permCoverSubgroup_index [NeZero n] (hconn : C.IsPathConnected)
    (α : Cochain1 C (Equiv.Perm (Fin n))) (hα : IsCocycle1 α)
    (hcov : (C.permCover α hα).IsPathConnected) (v₀ : C.graph.V) (i₀ : Fin n) :
    (C.permCoverSubgroup α hα v₀ i₀).index = n := by
  let _ : MulAction (C.FundamentalGroup v₀) (Fin n) :=
    MulAction.compHom (Fin n) (hα.fundamentalGroupHom v₀)
  have hstab : MulAction.stabilizer (C.FundamentalGroup v₀) i₀ =
      C.permCoverSubgroup α hα v₀ i₀ := by
    ext γ; exact (C.mem_permCoverSubgroup_iff α hα v₀ i₀ γ).symm
  have horb : MulAction.orbit (C.FundamentalGroup v₀) i₀ = Set.univ := by
    ext j
    simp only [MulAction.mem_orbit_iff, Set.mem_univ, iff_true]
    exact (C.permCover_isPathConnected_iff hconn α hα v₀).mp hcov i₀ j
  rw [← hstab, Subgroup.index, ← Nat.card_congr
    (MulAction.orbitEquivQuotientStabilizer (C.FundamentalGroup v₀) i₀), horb,
    Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_fin]

/-- Pullback trivialization on a covering complex: if `C.permCover α hα` is path-connected and a
$1$-cocycle `ω : Cochain1 C G` has trivial monodromy on `C.permCoverSubgroup α hα v₀ i₀`, then
`ω.comap (C.permCoverProj α hα)` is a $1$-coboundary on `C.permCover α hα`. -/
theorem isCoboundary1_comap_permCoverProj_of_le {G : Type z} [Group G]
    (α : Cochain1 C (Equiv.Perm (Fin n))) (hα : IsCocycle1 α)
    (hcov : (C.permCover α hα).IsPathConnected) (v₀ : C.graph.V) (i₀ : Fin n)
    {ω : Cochain1 C G} (hω : IsCocycle1 ω)
    (hle : C.permCoverSubgroup α hα v₀ i₀ ≤ (hω.fundamentalGroupHom v₀).ker) :
    IsCoboundary1 (ω.comap (C.permCoverProj α hα)) := by
  have hω' : IsCocycle1 (ω.comap (C.permCoverProj α hα)) :=
    hω.comap (C.permCoverProj_faceBoundary_homotopic_nil α hα)
  refine (hω'.isCoboundary1_iff_fundamentalGroupHom_eq_one hcov
    (C.coverVert α hα v₀ i₀)).mpr fun δ ↦ ?_
  obtain ⟨P, rfl⟩ : ∃ P : (C.permCover α hα).graph.Path
      (C.coverVert α hα v₀ i₀) (C.coverVert α hα v₀ i₀), PathClass.mk P = δ :=
    Quotient.inductionOn δ fun P ↦ ⟨P, rfl⟩
  rw [IsCocycle1.fundamentalGroupHom_mk, evalPath_comap]
  have hmem : C.permCoverFundamentalGroupHom α hα v₀ i₀ (PathClass.mk P) ∈
      C.permCoverSubgroup α hα v₀ i₀ := ⟨PathClass.mk P, rfl⟩
  exact hle hmem

/-- Subgroup characterization of vanishing first permutation cohomology: on path-connected `C`
with basepoint `v₀`, every permutation $1$-cocycle on `C` (across all positive degrees `m ≥ 1`)
is a $1$-coboundary if and only if `C.FundamentalGroup v₀` has no proper finite-index subgroups. -/
theorem forall_perm_isCoboundary1_iff_no_finiteIndex_subgroup (hconn : C.IsPathConnected)
    (v₀ : C.graph.V) :
    (∀ (m : ℕ) [NeZero m] (α : Cochain1 C (Equiv.Perm (Fin m))),
      IsCocycle1 α → IsCoboundary1 α) ↔
      ∀ H : Subgroup (C.FundamentalGroup v₀), H.FiniteIndex → H = ⊤ := by
  classical
  constructor
  · intro hvanish H hfin
    have hpos : 0 < H.index := H.index_pos
    have _ : NeZero H.index := ⟨ne_of_gt hpos⟩
    have hcard : Nat.card (C.FundamentalGroup v₀ ⧸ H) = H.index := rfl
    have _ : Finite (C.FundamentalGroup v₀ ⧸ H) := Nat.finite_of_card_ne_zero (ne_of_gt hpos)
    let e : (C.FundamentalGroup v₀ ⧸ H) ≃ Fin H.index := Finite.equivFinOfCardEq hcard
    let ρ : C.FundamentalGroup v₀ →* Equiv.Perm (Fin H.index) :=
      (Equiv.permCongrHom e).toMonoidHom.comp (MulAction.toPermHom (C.FundamentalGroup v₀)
        (C.FundamentalGroup v₀ ⧸ H))
    obtain ⟨T⟩ := C.graph.exists_spanningTree (C.isPathConnected_iff_connected.mp hconn)
    obtain ⟨hα, hρ⟩ := isCocycle1_cocycleOfFundamentalGroupHom T ρ
    have hcob := hvanish H.index (cocycleOfFundamentalGroupHom T ρ) hα
    have htriv := (hα.isCoboundary1_iff_fundamentalGroupHom_eq_one hconn v₀).mp hcob
    rw [Subgroup.eq_top_iff']
    intro γ
    have hγ : ρ γ = 1 := by rw [← hρ]; exact htriv γ
    let c₀ : C.FundamentalGroup v₀ ⧸ H := QuotientGroup.mk 1
    have h1 : ρ γ (e c₀) = e c₀ := by rw [hγ, Equiv.Perm.one_apply]
    have h2 : e (γ • c₀) = e c₀ := by
      simpa [ρ, Equiv.permCongrHom_coe, Equiv.permCongr_apply] using h1
    have h3 : QuotientGroup.mk (s := H) (γ * 1) = QuotientGroup.mk (s := H) 1 := e.injective h2
    rw [mul_one] at h3
    have h4 : γ⁻¹ * 1 ∈ H := QuotientGroup.eq.mp h3
    rw [mul_one] at h4
    simpa using H.inv_mem h4
  · intro hno m hm α hα
    refine (hα.isCoboundary1_iff_fundamentalGroupHom_eq_one hconn v₀).mpr fun γ ↦ ?_
    ext i
    have hker_fin : (hα.fundamentalGroupHom v₀).ker.FiniteIndex :=
      Subgroup.finiteIndex_ker (hα.fundamentalGroupHom v₀)
    have htop : (hα.fundamentalGroupHom v₀).ker = ⊤ := hno _ hker_fin
    have hmem : γ ∈ (hα.fundamentalGroupHom v₀).ker := htop.symm ▸ Subgroup.mem_top γ
    rw [MonoidHom.mem_ker.mp hmem]

/-- Underlying product-sheet permutation `Fin n × Fin m ≃ Fin n × Fin m` along dart `e`. -/
def compCoverPairPerm {m : ℕ} (α : Cochain1 C (Equiv.Perm (Fin n))) (hα : IsCocycle1 α)
    (α' : Cochain1 (C.permCover α hα) (Equiv.Perm (Fin m))) (e : C.graph.E) :
    Equiv.Perm (Fin n × Fin m) where
  toFun ik := (α e ik.1, α' (C.coverDart α hα e (α e ik.1)) ik.2)
  invFun ik := ((α e)⁻¹ ik.1, (α' (C.coverDart α hα e ik.1))⁻¹ ik.2)
  left_inv ik := by simp
  right_inv ik := by simp

@[simp] theorem compCoverPairPerm_apply {m : ℕ} (α : Cochain1 C (Equiv.Perm (Fin n)))
    (hα : IsCocycle1 α) (α' : Cochain1 (C.permCover α hα) (Equiv.Perm (Fin m)))
    (e : C.graph.E) (i : Fin n) (k : Fin m) :
    C.compCoverPairPerm α hα α' e (i, k) = (α e i, α' (C.coverDart α hα e (α e i)) k) := rfl

@[simp] theorem compCoverPairPerm_symm_apply {m : ℕ} (α : Cochain1 C (Equiv.Perm (Fin n)))
    (hα : IsCocycle1 α) (α' : Cochain1 (C.permCover α hα) (Equiv.Perm (Fin m)))
    (e : C.graph.E) (i : Fin n) (k : Fin m) :
    (C.compCoverPairPerm α hα α' e).symm (i, k) =
      ((α e)⁻¹ i, (α' (C.coverDart α hα e i))⁻¹ k) := rfl

/-- Composite `(n * m)`-sheeted permutation $1$-cochain on `C` representing an `m`-sheeted covering
of the `n`-sheeted covering `C.permCover α hα` via `finProdFinEquiv`. -/
def compCoverCocycle {m : ℕ} (α : Cochain1 C (Equiv.Perm (Fin n))) (hα : IsCocycle1 α)
    (α' : Cochain1 (C.permCover α hα) (Equiv.Perm (Fin m))) :
    Cochain1 C (Equiv.Perm (Fin (n * m))) where
  toFun e := Equiv.permCongr finProdFinEquiv (C.compCoverPairPerm α hα α' e)
  map_rev' e := by
    rw [eq_inv_iff_mul_eq_one]
    ext x
    obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective x
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, Equiv.permCongr_apply,
      Equiv.symm_apply_apply, compCoverPairPerm_apply]
    have hi : α (C.graph.rev e) (α e i) = i := by simp [α.map_rev]
    have hrev : C.coverDart α hα (C.graph.rev e) i =
        (C.permCover α hα).graph.rev (C.coverDart α hα e (α e i)) := by
      rw [permCover_rev]
      exact C.coverDart_ext α hα rfl (by simp)
    refine congrArg (fun p ↦ (finProdFinEquiv p).val) (Prod.ext hi ?_)
    change α' (C.coverDart α hα (C.graph.rev e) (α (C.graph.rev e) (α e i)))
        (α' (C.coverDart α hα e (α e i)) k) = k
    rw [hi, hrev, α'.map_rev]
    simp

@[simp] theorem compCoverCocycle_apply {m : ℕ} (α : Cochain1 C (Equiv.Perm (Fin n)))
    (hα : IsCocycle1 α) (α' : Cochain1 (C.permCover α hα) (Equiv.Perm (Fin m)))
    (e : C.graph.E) (i : Fin n) (k : Fin m) :
    C.compCoverCocycle α hα α' e (finProdFinEquiv (i, k)) =
      finProdFinEquiv (α e i, α' (C.coverDart α hα e (α e i)) k) := by
  simp [compCoverCocycle]

@[simp] theorem compCoverCocycle_inv_apply {m : ℕ} (α : Cochain1 C (Equiv.Perm (Fin n)))
    (hα : IsCocycle1 α) (α' : Cochain1 (C.permCover α hα) (Equiv.Perm (Fin m)))
    (e : C.graph.E) (i : Fin n) (k : Fin m) :
    (C.compCoverCocycle α hα α' e)⁻¹ (finProdFinEquiv (i, k)) =
      finProdFinEquiv ((α e)⁻¹ i, (α' (C.coverDart α hα e i))⁻¹ k) := by
  rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq, C.compCoverCocycle_apply]
  refine congrArg finProdFinEquiv (Prod.ext (by simp) ?_)
  have hi : α e ((α e)⁻¹ i) = i := by simp
  rw [hi]
  simp

theorem evalPath_compCoverCocycle_inv {m : ℕ} (α : Cochain1 C (Equiv.Perm (Fin n)))
    (hα : IsCocycle1 α) (α' : Cochain1 (C.permCover α hα) (Equiv.Perm (Fin m)))
    {u v : C.graph.V} (p : C.graph.Path u v) (i : Fin n) (k : Fin m) :
    (evalPath (C.compCoverCocycle α hα α') p)⁻¹ (finProdFinEquiv (i, k)) =
      finProdFinEquiv ((evalPath α p)⁻¹ i, (evalPath α' (C.liftCoverPath α hα i p))⁻¹ k) := by
  induction p with
  | nil => simp
  | cons p e ih =>
      rw [evalPath_cons, mul_inv_rev, Equiv.Perm.mul_apply, ih, C.compCoverCocycle_inv_apply]
      refine congrArg finProdFinEquiv (Prod.ext ?_ ?_)
      · simp [evalPath_cons, mul_inv_rev, Equiv.Perm.mul_apply]
      · simp only [liftCoverPath_cons, evalPath_cast, evalPath_cons, mul_inv_rev,
          Equiv.Perm.mul_apply]
        rfl

/-- If `α` is a $1$-cocycle on `C` and `α'` is a $1$-cocycle on `C.permCover α hα`, then
`C.compCoverCocycle α hα α'` is a $1$-cocycle on `C`. -/
theorem isCocycle1_compCoverCocycle {m : ℕ} (α : Cochain1 C (Equiv.Perm (Fin n)))
    (hα : IsCocycle1 α) (α' : Cochain1 (C.permCover α hα) (Equiv.Perm (Fin m)))
    (hα' : IsCocycle1 α') : IsCocycle1 (C.compCoverCocycle α hα α') := fun f ↦ by
  rw [← inv_eq_one]
  ext x
  obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective x
  rw [coboundary1_def, C.evalPath_compCoverCocycle_inv α hα α' (C.faceBoundary f) i k,
    Equiv.Perm.one_apply]
  have hbase := C.permCover_faceBase_eq α hα (C.coverFace α hα f i)
  have hbdry := C.permCover_faceBoundary_cast α hα (C.coverFace α hα f i)
  have heval' : evalPath α' (C.liftCoverPath α hα i (C.faceBoundary f)) = 1 := by
    have h1 := hα' (C.coverFace α hα f i)
    rw [coboundary1_def, ← evalPath_cast α' hbase hbase, hbdry, evalPath_cast α'] at h1
    exact h1
  have heval : (evalPath α (C.faceBoundary f))⁻¹ i = i := by
    rw [← coboundary1_def, hα f, inv_one, Equiv.Perm.one_apply]
  rw [heval', inv_one, Equiv.Perm.one_apply, heval]

/-- Concrete `[Nontrivial]` witness: the $2$-sheeted covering of `circleComplex` induced by
`circleSignCocycle` is path-connected. -/
theorem circleSignCover_isPathConnected :
    (circleComplex.permCover circleSignCocycle isCocycle1_circleSignCocycle).IsPathConnected := by
  refine (circleComplex.permCover_isPathConnected_iff isPathConnected_circleComplex
    circleSignCocycle isCocycle1_circleSignCocycle circleBaseV₀).mpr fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij; exact ⟨1, by simp⟩
  · refine ⟨PathClass.mk circleFundamentalLoop, ?_⟩
    rw [IsCocycle1.fundamentalGroupHom_mk, evalPath_circleSignCocycle_loop]
    fin_cases i <;> fin_cases j <;> simp at hij ⊢

end PermCover

/-! ### 2. $1$-Vertex Group Presentation Complexes and `PresentedGroup` Identification -/

section PresentationComplex

variable (S : Type v) {I : Type w}

/-- The $1$-vertex rose Serre graph with vertex `Unit` and signed generator darts `S ⊕ S`. -/
def presentationGraph : SerreGraph.{0, v} where
  V := Unit
  E := S ⊕ S
  src _ := ()
  rev := Sum.swap
  rev_rev e := Sum.swap_swap e
  rev_ne e h := by cases e <;> simp at h

/-- Evaluate `f : S → G` on a signed letter `e : S ⊕ S` (`inl s ↦ f s`, `inr s ↦ (f s)⁻¹`). -/
def evalSignedGen {G : Type z} [Group G] (f : S → G) : S ⊕ S → G
  | .inl s => f s
  | .inr s => (f s)⁻¹

@[simp, grind =] theorem evalSignedGen_inl {G : Type z} [Group G] (f : S → G) (s : S) :
    evalSignedGen S f (.inl s) = f s := rfl

@[simp, grind =] theorem evalSignedGen_inr {G : Type z} [Group G] (f : S → G) (s : S) :
    evalSignedGen S f (.inr s) = (f s)⁻¹ := rfl

@[simp] theorem evalSignedGen_swap {G : Type z} [Group G] (f : S → G) (e : S ⊕ S) :
    evalSignedGen S f e.swap = (evalSignedGen S f e)⁻¹ := by cases e <;> simp

/-- Evaluate `f : S → G` multiplicatively along a relator word `w : List (S ⊕ S)`. -/
def evalRelatorWord {G : Type z} [Group G] (f : S → G) (w : List (S ⊕ S)) : G :=
  (w.map (evalSignedGen S f)).prod

theorem evalRelatorWord_def {G : Type z} [Group G] (f : S → G) (w : List (S ⊕ S)) :
    evalRelatorWord S f w = (w.map (evalSignedGen S f)).prod := rfl

@[simp, grind =] theorem evalRelatorWord_nil {G : Type z} [Group G] (f : S → G) :
    evalRelatorWord S f [] = 1 := rfl

@[simp, grind =] theorem evalRelatorWord_cons {G : Type z} [Group G] (f : S → G) (e : S ⊕ S)
    (w : List (S ⊕ S)) :
    evalRelatorWord S f (e :: w) = evalSignedGen S f e * evalRelatorWord S f w := by
  simp [evalRelatorWord]

@[simp, grind =] theorem evalRelatorWord_append {G : Type z} [Group G] (f : S → G)
    (w₁ w₂ : List (S ⊕ S)) :
    evalRelatorWord S f (w₁ ++ w₂) = evalRelatorWord S f w₁ * evalRelatorWord S f w₂ := by
  simp [evalRelatorWord]

/-- Interpret a relator word `w : List (S ⊕ S)` as an element of `FreeGroup S`. -/
def relatorWordToFreeGroup (w : List (S ⊕ S)) : FreeGroup S :=
  evalRelatorWord S FreeGroup.of w

theorem relatorWordToFreeGroup_def (w : List (S ⊕ S)) :
    relatorWordToFreeGroup S w = evalRelatorWord S FreeGroup.of w := rfl

@[simp] theorem lift_relatorWordToFreeGroup {G : Type z} [Group G] (f : S → G)
    (w : List (S ⊕ S)) :
    FreeGroup.lift f (relatorWordToFreeGroup S w) = evalRelatorWord S f w := by
  rw [relatorWordToFreeGroup]
  induction w with
  | nil => simp
  | cons e w ih => rcases e with s | s <;> simp [evalRelatorWord_cons, ih]

/-- The $1$-vertex presentation polygonal complex associated to generators `S` and nonempty
relator words `R : I → List (S ⊕ S)`. -/
def presentationComplex (R : I → List (S ⊕ S)) (hR : ∀ i : I, R i ≠ []) :
    PolygonalComplex.{0, v, w} where
  graph := presentationGraph S
  Face := I
  sides i := (R i).length
  sides_pos i := List.length_pos_iff.mpr (hR i)
  side i k := (R i)[k.val]'k.isLt
  tgt_side _ _ := rfl

/-- Base vertex `()` typed in `(presentationComplex S R hR).graph.V`. -/
def presentationBase (R : I → List (S ⊕ S)) (hR : ∀ i : I, R i ≠ []) :
    (presentationComplex S R hR).graph.V := ()

instance instSubsingletonPresentationV (R : I → List (S ⊕ S)) (hR : ∀ i : I, R i ≠ []) :
    Subsingleton (presentationComplex S R hR).graph.V := ⟨fun ⟨⟩ ⟨⟩ ↦ rfl⟩

/-- Face `i : I` typed in `(presentationComplex S R hR).Face`. -/
def presentationFace (R : I → List (S ⊕ S)) (hR : ∀ i : I, R i ≠ []) (i : I) :
    (presentationComplex S R hR).Face := i

/-- Positive generator dart `.inl s` typed in `(presentationComplex S R hR).graph.E`. -/
def presentationGenDart (R : I → List (S ⊕ S)) (hR : ∀ i : I, R i ≠ []) (s : S) :
    (presentationComplex S R hR).graph.E := Sum.inl s

/-- Equivalence `(presentationComplex S R hR).graph.E ≃ S ⊕ S`. -/
def presentationDartEquiv (R : I → List (S ⊕ S)) (hR : ∀ i : I, R i ≠ []) :
    (presentationComplex S R hR).graph.E ≃ S ⊕ S := Equiv.refl _

/-- Equivalence `(presentationComplex S R hR).Face ≃ I`. -/
def presentationFaceEquiv (R : I → List (S ⊕ S)) (hR : ∀ i : I, R i ≠ []) :
    (presentationComplex S R hR).Face ≃ I := Equiv.refl _

@[simp] theorem presentationDartEquiv_genDart (R : I → List (S ⊕ S)) (hR : ∀ i, R i ≠ []) (s : S) :
    presentationDartEquiv S R hR (presentationGenDart S R hR s) = .inl s := rfl

@[simp] theorem presentationDartEquiv_rev (R : I → List (S ⊕ S)) (hR : ∀ i, R i ≠ [])
    (e : (presentationComplex S R hR).graph.E) :
    presentationDartEquiv S R hR ((presentationComplex S R hR).graph.rev e) =
      (presentationDartEquiv S R hR e).swap := rfl

@[simp] theorem presentationFaceEquiv_face (R : I → List (S ⊕ S)) (hR : ∀ i, R i ≠ []) (i : I) :
    presentationFaceEquiv S R hR (presentationFace S R hR i) = i := rfl

theorem presentationComplex_darts_faceBoundary (R : I → List (S ⊕ S)) (hR : ∀ i, R i ≠ [])
    (i : (presentationComplex S R hR).Face) :
    (SerreGraph.Path.darts (presentationComplex S R hR).graph
      ((presentationComplex S R hR).faceBoundary i)).map (presentationDartEquiv S R hR) =
      R (presentationFaceEquiv S R hR i) := by
  rw [(presentationComplex S R hR).darts_faceBoundary, List.map_ofFn]
  exact List.ext_getElem List.length_ofFn fun k _ _ ↦ by rw [List.getElem_ofFn]; rfl

/-- Bijection between $1$-cochains on `presentationComplex S R hR` and generator maps `S → G`. -/
def presentationCochain1Equiv (R : I → List (S ⊕ S)) (hR : ∀ i, R i ≠ [])
    (G : Type z) [Group G] : Cochain1 (presentationComplex S R hR) G ≃ (S → G) where
  toFun α s := α (presentationGenDart S R hR s)
  invFun f := ⟨fun e ↦ evalSignedGen S f (presentationDartEquiv S R hR e),
    fun e ↦ by rw [presentationDartEquiv_rev, evalSignedGen_swap]⟩
  left_inv α := by
    ext e
    dsimp only [Cochain1.coe_mk]
    rcases hd : presentationDartEquiv S R hR e with s | s
    · have he : e = presentationGenDart S R hR s :=
        (presentationDartEquiv S R hR).injective hd
      rw [evalSignedGen_inl, he]
    · have he : e = (presentationComplex S R hR).graph.rev (presentationGenDart S R hR s) :=
        (presentationDartEquiv S R hR).injective hd
      rw [evalSignedGen_inr, he, α.map_rev]
  right_inv _ := rfl

@[simp] theorem coboundary1_presentationComplex (R : I → List (S ⊕ S)) (hR : ∀ i, R i ≠ [])
    {G : Type z} [Group G] (f : S → G) (i : (presentationComplex S R hR).Face) :
    coboundary1 ((presentationCochain1Equiv S R hR G).symm f) i =
      evalRelatorWord S f (R (presentationFaceEquiv S R hR i)) := by
  rw [coboundary1_def, evalPath_eq_prod_darts]
  have h := congrArg (fun l : List (S ⊕ S) ↦ (l.map (evalSignedGen S f)).prod)
    (presentationComplex_darts_faceBoundary S R hR i)
  rw [List.map_map] at h
  exact h

/-- Universal property of $1$-cocycles on `presentationComplex S R hR`: $1$-cocycles into `G`
correspond bijectively to `f : S → G` vanishing (`= 1`) on every relator word `R i`. -/
def presentationCocycleEquiv (R : I → List (S ⊕ S)) (hR : ∀ i, R i ≠ [])
    (G : Type z) [Group G] :
    {α : Cochain1 (presentationComplex S R hR) G // IsCocycle1 α} ≃
      {f : S → G // ∀ i : I, evalRelatorWord S f (R i) = 1} where
  toFun α := ⟨presentationCochain1Equiv S R hR G α.val, fun i ↦ by
    have h : coboundary1 α.val (presentationFace S R hR i) = 1 :=
        α.property (presentationFace S R hR i)
    rw [← (presentationCochain1Equiv S R hR G).symm_apply_apply α.val,
      coboundary1_presentationComplex, presentationFaceEquiv_face] at h
    exact h⟩
  invFun f := ⟨(presentationCochain1Equiv S R hR G).symm f.val, fun i ↦ by
    rw [coboundary1_presentationComplex]; exact f.property (presentationFaceEquiv S R hR i)⟩
  left_inv α := Subtype.ext ((presentationCochain1Equiv S R hR G).symm_apply_apply α.val)
  right_inv f := Subtype.ext ((presentationCochain1Equiv S R hR G).apply_symm_apply f.val)

/-- Canonical bijection between $1$-cocycles on `presentationComplex S R hR` into `G` and group
homomorphisms `PresentedGroup (Set.range (fun i ↦ relatorWordToFreeGroup S (R i))) →* G`. -/
def presentationCocycleEquivPresentedGroupHom (R : I → List (S ⊕ S)) (hR : ∀ i, R i ≠ [])
    (G : Type z) [Group G] :
    {α : Cochain1 (presentationComplex S R hR) G // IsCocycle1 α} ≃
      (PresentedGroup (Set.range fun i ↦ relatorWordToFreeGroup S (R i)) →* G) :=
  (presentationCocycleEquiv S R hR G).trans
    { toFun f := PresentedGroup.toGroup fun r hr ↦ by
        obtain ⟨i, rfl⟩ := hr
        rw [lift_relatorWordToFreeGroup]
        exact f.property i
      invFun φ := ⟨fun s ↦ φ (PresentedGroup.of s), fun i ↦ by
        have h1 : FreeGroup.lift (fun s ↦ φ (PresentedGroup.of s)) =
            φ.comp (PresentedGroup.mk (Set.range fun j ↦ relatorWordToFreeGroup S (R j))) :=
          FreeGroup.ext_hom _ _ fun s ↦ by simp [PresentedGroup.of]
        have hmem : relatorWordToFreeGroup S (R i) ∈
            Set.range (fun j ↦ relatorWordToFreeGroup S (R j)) := ⟨i, rfl⟩
        rw [← lift_relatorWordToFreeGroup, h1, MonoidHom.comp_apply,
          PresentedGroup.one_of_mem hmem, map_one]⟩
      left_inv f := Subtype.ext (funext fun s ↦ PresentedGroup.toGroup.of _)
      right_inv φ := PresentedGroup.ext fun s ↦ PresentedGroup.toGroup.of _ }

@[simp] theorem presentationCocycleEquivPresentedGroupHom_apply_of (R : I → List (S ⊕ S))
    (hR : ∀ i, R i ≠ []) {G : Type z} [Group G]
    (α : {α : Cochain1 (presentationComplex S R hR) G // IsCocycle1 α}) (s : S) :
    presentationCocycleEquivPresentedGroupHom S R hR G α (PresentedGroup.of s) =
      α.val (presentationGenDart S R hR s) := by
  simp [presentationCocycleEquivPresentedGroupHom, presentationCocycleEquiv]
  rfl

@[simp] theorem presentationCocycleEquivPresentedGroupHom_symm_apply_gen (R : I → List (S ⊕ S))
    (hR : ∀ i, R i ≠ []) {G : Type z} [Group G]
    (φ : PresentedGroup (Set.range fun i ↦ relatorWordToFreeGroup S (R i)) →* G) (s : S) :
    ((presentationCocycleEquivPresentedGroupHom S R hR G).symm φ).val
      (presentationGenDart S R hR s) = φ (PresentedGroup.of s) := rfl

/-- Arrow at `()` in `presentationComplex S R hR` associated to a dart `d`. -/
def presentationDartArrow (R : I → List (S ⊕ S)) (hR : ∀ i, R i ≠ [])
    (d : (presentationComplex S R hR).graph.E) :
    @Quiver.Hom (presentationComplex S R hR).graph.V
      (presentationComplex S R hR).graph.toQuiver
      (presentationBase S R hR) (presentationBase S R hR) :=
  ⟨d, Subsingleton.elim _ _, Subsingleton.elim _ _⟩

@[simp] theorem presentationDartArrow_val (R : I → List (S ⊕ S)) (hR : ∀ i, R i ≠ [])
    (d : (presentationComplex S R hR).graph.E) :
    (presentationDartArrow S R hR d).val = d := rfl

/-- Closed path at `()` in `presentationComplex S R hR` spelled by a word `w : List (S ⊕ S)`. -/
def wordToPresentationPath (R : I → List (S ⊕ S)) (hR : ∀ i, R i ≠ []) :
    List (S ⊕ S) →
      (presentationComplex S R hR).graph.Path (presentationBase S R hR) (presentationBase S R hR)
  | [] => .nil
  | e :: w =>
      (presentationDartArrow S R hR ((presentationDartEquiv S R hR).symm e)).toPath.comp
        (wordToPresentationPath R hR w)

theorem darts_wordToPresentationPath (R : I → List (S ⊕ S)) (hR : ∀ i, R i ≠ [])
    (w : List (S ⊕ S)) :
    (SerreGraph.Path.darts (presentationComplex S R hR).graph
      (wordToPresentationPath S R hR w)).map (presentationDartEquiv S R hR) = w := by
  induction w with
  | nil => simp [wordToPresentationPath]
  | cons e w ih =>
      rw [wordToPresentationPath, SerreGraph.Path.darts_comp, SerreGraph.Path.darts_toPath,
        List.map_append, List.map_singleton, presentationDartArrow_val, Equiv.apply_symm_apply,
        ih, List.singleton_append]

/-- Canonical group isomorphism identifying the combinatorial fundamental group of
`presentationComplex S R hR` at `()` with `PresentedGroup` on generators `S` and relators `R`. -/
noncomputable def presentationFundamentalGroupMulEquiv (R : I → List (S ⊕ S))
    (hR : ∀ i, R i ≠ []) :
    (presentationComplex S R hR).FundamentalGroup (presentationBase S R hR) ≃*
      PresentedGroup (Set.range fun i ↦ relatorWordToFreeGroup S (R i)) := by
  let rels : Set (FreeGroup S) := Set.range fun i ↦ relatorWordToFreeGroup S (R i)
  let ω := ((presentationCocycleEquivPresentedGroupHom S R hR (PresentedGroup rels)).symm
    (MonoidHom.id (PresentedGroup rels)))
  let forwardHom :
      (presentationComplex S R hR).FundamentalGroup (presentationBase S R hR) →*
        PresentedGroup rels :=
    ω.property.fundamentalGroupHom (presentationBase S R hR)
  let genToPi1 : S → (presentationComplex S R hR).FundamentalGroup (presentationBase S R hR) :=
    fun s ↦ PathClass.mk (presentationDartArrow S R hR (presentationGenDart S R hR s)).toPath
  have hword : ∀ w : List (S ⊕ S),
      evalRelatorWord S genToPi1 w = PathClass.mk (wordToPresentationPath S R hR w) := by
    intro w
    induction w with
    | nil => rfl
    | cons e w ih =>
        rw [evalRelatorWord_cons, ih, wordToPresentationPath]
        change evalSignedGen S genToPi1 e * PathClass.mk _ =
          PathClass.comp (PathClass.mk _) (PathClass.mk _)
        rw [PathClass.comp_mk]
        change evalSignedGen S genToPi1 e * PathClass.mk (wordToPresentationPath S R hR w) =
          (PathClass.mk _ : (presentationComplex S R hR).FundamentalGroup _) *
            PathClass.mk (wordToPresentationPath S R hR w)
        refine congrArg (fun x ↦ x * PathClass.mk (wordToPresentationPath S R hR w)) ?_
        rcases e with s | s
        · refine congrArg PathClass.mk (serrePath_eq_of_darts_eq ?_)
          simp only [SerreGraph.Path.darts_toPath, presentationDartArrow_val, List.cons.injEq,
            and_true]
          exact (presentationDartEquiv S R hR).injective (by simp)
        · change PathClass.inv (genToPi1 s) = _
          rw [PathClass.inv_mk]
          refine congrArg PathClass.mk (serrePath_eq_of_darts_eq ?_)
          simp only [Quiver.Path.reverse_toPath, SerreGraph.Path.darts_toPath,
            SerreGraph.reverse_val, presentationDartArrow_val, List.cons.injEq, and_true]
          exact (presentationDartEquiv S R hR).injective (by simp)
  have hrel : ∀ r ∈ rels, FreeGroup.lift genToPi1 r = 1 := by
    rintro _ ⟨i, rfl⟩
    rw [lift_relatorWordToFreeGroup, hword]
    have hbase_eq : (presentationComplex S R hR).faceBase (presentationFace S R hR i) =
        presentationBase S R hR := Subsingleton.elim _ _
    have hface : wordToPresentationPath S R hR (R i) =
        ((presentationComplex S R hR).faceBoundary (presentationFace S R hR i)).cast
          hbase_eq hbase_eq := by
      refine serrePath_eq_of_darts_eq (List.map_injective_iff.mpr
        (presentationDartEquiv S R hR).injective ?_)
      rw [SerreGraph.Path.darts_cast, darts_wordToPresentationPath,
        presentationComplex_darts_faceBoundary, presentationFaceEquiv_face]
    rw [hface]
    exact (PathClass.mk_eq_mk_iff (C := presentationComplex S R hR)).mpr <| by
      simpa only [Quiver.Path.cast_nil] using
        (PathHomotopic.face_boundary (presentationFace S R hR i)).cast hbase_eq hbase_eq
  let backwardHom :
      PresentedGroup rels →*
        (presentationComplex S R hR).FundamentalGroup (presentationBase S R hR) :=
    PresentedGroup.toGroup hrel
  have hfb : forwardHom.comp backwardHom = MonoidHom.id _ := by
    refine PresentedGroup.ext fun s ↦ ?_
    simp [forwardHom, backwardHom, genToPi1, ω, rels]
  have hbf : backwardHom.comp forwardHom = MonoidHom.id _ := by
    ext γ : 1
    obtain ⟨p, rfl⟩ : ∃ p : (presentationComplex S R hR).graph.Path
        (presentationBase S R hR) (presentationBase S R hR), PathClass.mk p = γ :=
      Quotient.inductionOn γ fun p ↦ ⟨p, rfl⟩
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply, forwardHom,
      IsCocycle1.fundamentalGroupHom_mk]
    have hpath : ∀ {u v : (presentationComplex S R hR).graph.V}
        (q : (presentationComplex S R hR).graph.Path u v),
        backwardHom (evalPath ω.val q) =
          PathClass.mk (q.cast (Subsingleton.elim u _) (Subsingleton.elim v _)) := by
      intro u v q
      induction q with
      | nil =>
          simp only [evalPath_nil, map_one, Quiver.Path.cast_nil]
          rfl
      | @cons b c q e ih =>
          have hb : b = presentationBase S R hR := Subsingleton.elim _ _
          have hc : c = presentationBase S R hR := Subsingleton.elim _ _
          have hu : u = presentationBase S R hR := Subsingleton.elim _ _
          subst hu hb hc
          rw [evalPath_cons, map_mul, ih, Quiver.Path.cast_rfl_rfl, Quiver.Path.cast_rfl_rfl,
            ← Quiver.Path.comp_toPath_eq_cons]
          change PathClass.mk q * backwardHom (ω.val e.val) =
            PathClass.comp (PathClass.mk q) (PathClass.mk e.toPath)
          rw [PathClass.comp_mk]
          change PathClass.mk q * backwardHom (ω.val e.val) =
            (PathClass.mk q : (presentationComplex S R hR).FundamentalGroup _) *
              PathClass.mk e.toPath
          refine congrArg (fun x ↦ PathClass.mk q * x) ?_
          rcases hd : presentationDartEquiv S R hR e.val with s | s
          · have he1 : e.val = presentationGenDart S R hR s :=
              (presentationDartEquiv S R hR).injective hd
            rw [he1]
            simp only [ω, rels, presentationCocycleEquivPresentedGroupHom_symm_apply_gen,
              MonoidHom.id_apply, backwardHom, PresentedGroup.toGroup.of, genToPi1]
            exact congrArg PathClass.mk (serrePath_eq_of_darts_eq
              (by simp [presentationDartArrow, he1]))
          · have he1 : e.val = (presentationComplex S R hR).graph.rev
                (presentationGenDart S R hR s) :=
              (presentationDartEquiv S R hR).injective hd
            rw [he1, ω.val.map_rev, map_inv]
            simp only [ω, rels, presentationCocycleEquivPresentedGroupHom_symm_apply_gen,
              MonoidHom.id_apply, backwardHom, PresentedGroup.toGroup.of]
            change PathClass.inv (genToPi1 s) = _
            rw [PathClass.inv_mk]
            exact congrArg PathClass.mk (serrePath_eq_of_darts_eq
              (by simp [presentationDartArrow, he1]))
    simpa only [Quiver.Path.cast_rfl_rfl] using hpath p
  exact MonoidHom.toMulEquiv forwardHom backwardHom hbf hfb

/-- On the $1$-vertex `presentationComplex S R hR`, the only $1$-coboundary is `1`. -/
@[simp, grind =] theorem isCoboundary1_presentationComplex_iff (R : I → List (S ⊕ S))
    (hR : ∀ i, R i ≠ []) {G : Type z} [Group G]
    (α : Cochain1 (presentationComplex S R hR) G) : IsCoboundary1 α ↔ α = 1 := by
  refine ⟨?_, fun h ↦ h ▸ isCoboundary1_one⟩
  rintro ⟨β, rfl⟩
  ext e
  rw [coboundary0_apply, Cochain1.one_apply]
  have hs : (presentationComplex S R hR).graph.src e = presentationBase S R hR :=
    Subsingleton.elim _ _
  have ht : (presentationComplex S R hR).graph.tgt e = presentationBase S R hR :=
    Subsingleton.elim _ _
  rw [hs, ht, mul_inv_cancel]

end PresentationComplex

end TauCeti.PolygonalComplex
