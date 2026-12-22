module

public import PaperLib.Combinatorics.PolygonalComplex.Homotopy

/-!
# Fiberwise Simple-Connectivity Criterion for Polygonal Complexes

Combinatorial fiberwise path-lifting, homotopy reflection, and simple-connectivity criterion for
cellular $1$-skeleton maps $\pi : M^{[1]} \to B^{[1]}$ between polygonal complexes
(`TauCeti.PolygonalComplex`), following Bakalov–Kirillov and Hatcher–Lochak–Schneps.

## Main declarations

- Canonical maps and vertical-path API: `OneSkeletonMap.id`, `OneSkeletonMap.const`,
  `OneSkeletonMap.mapPath_cast`, `OneSkeletonMap.isVerticalPath_nil`,
  `OneSkeletonMap.isVerticalPath_cons`, `OneSkeletonMap.isVerticalPath_comp`,
  `OneSkeletonMap.isVerticalPath_reverse`, `OneSkeletonMap.pathHomotopic_of_isVerticalPath`.
- Path lifting and connectedness: `OneSkeletonMap.exists_path_lift`,
  `OneSkeletonMap.isPathConnected_of_fiberCriterion`.
- Lift uniqueness and homotopy reflection: `OneSkeletonMap.pathHomotopic_of_mapPath_eq`,
  `OneSkeletonMap.pathHomotopic_of_mapPath_homotopic`.
- Fiberwise criterion and corollaries: `OneSkeletonMap.SatisfiesFiberCriterion`,
  `OneSkeletonMap.satisfiesFiberCriterion_iff`,
  `OneSkeletonMap.isSimplyConnected_of_fiberCriterion`,
  `OneSkeletonMap.SatisfiesFiberCriterion.isPathConnected`,
  `OneSkeletonMap.SatisfiesFiberCriterion.isSimplyConnected`,
  `OneSkeletonMap.isRelSimplyConnected_of_fiberCriterion`,
  `OneSkeletonMap.satisfiesFiberCriterion_of_trivialFiber`,
  `OneSkeletonMap.isSimplyConnected_of_trivialFiber`,
  `OneSkeletonMap.mapPath_pathHomotopic`, `OneSkeletonMap.fundamentalGroupHom`,
  `OneSkeletonMap.bijective_fundamentalGroupHom_of_fiberCriterion`.
- Sharpness counterexamples: `pointGraph`, `pointComplex`, `isSimplyConnected_pointComplex`,
  `circleToDigon`, `fiberCriterion_id_circleComplex_not_isSimplyConnected`,
  `const_circleComplex_pointComplex_sharpness`, `circleToDigon_sharpness`.
-/

@[expose] public section

universe u v w

namespace TauCeti.PolygonalComplex

namespace OneSkeletonMap

/-! ### 1. Canonical Maps and Vertical-Path API -/

section Basic
variable {M B : PolygonalComplex} (π : OneSkeletonMap M B)

/-- The identity $1$-skeleton map on a polygonal complex `C`. -/
def id (C : PolygonalComplex) : OneSkeletonMap C C where
  mapV := _root_.id; mapE := some; mapE_rev _ := rfl
  src_mapE_eq_some h := by cases h; rfl
  tgt_mapE_eq_some h := by cases h; rfl
  src_eq_tgt_of_mapE_eq_none h := by cases h

@[simp] theorem id_mapV (C : PolygonalComplex) (v : C.graph.V) : (id C).mapV v = v := rfl

@[simp] theorem id_mapE (C : PolygonalComplex) (e : C.graph.E) : (id C).mapE e = some e := rfl

/-- The identity $1$-skeleton map acts as the identity on all paths. -/
@[simp] theorem mapPath_id (C : PolygonalComplex) {u v : C.graph.V} (p : C.graph.Path u v) :
    (id C).mapPath p = p := by
  induction p with
  | nil => rfl
  | cons p e ih => rw [(id C).mapPath_cons_some p e rfl, ih]; rfl

/-- The constant $1$-skeleton map collapsing `M` onto a single vertex `c` of `B`. -/
def const (M B : PolygonalComplex) (c : B.graph.V) : OneSkeletonMap M B where
  mapV _ := c; mapE _ := none; mapE_rev _ := rfl
  src_mapE_eq_some h := by cases h
  tgt_mapE_eq_some h := by cases h
  src_eq_tgt_of_mapE_eq_none _ := rfl

@[simp] theorem const_mapV (M B : PolygonalComplex) (c : B.graph.V) (v : M.graph.V) :
    (const M B c).mapV v = c := rfl

@[simp] theorem const_mapE (M B : PolygonalComplex) (c : B.graph.V) (e : M.graph.E) :
    (const M B c).mapE e = none := rfl

/-- Every path in `M` is vertical under the constant $1$-skeleton map. -/
theorem isVerticalPath_const (M B : PolygonalComplex) (c : B.graph.V)
    {u v : M.graph.V} (p : M.graph.Path u v) : (const M B c).IsVerticalPath p :=
  ((const M B c).isVerticalPath_iff p).mpr fun _ _ ↦ rfl

/-- Pushing forward a cast path commutes with endpoint casts. -/
@[simp] theorem mapPath_cast {u v u' v' : M.graph.V} (hu : u = u') (hv : v = v')
    (p : M.graph.Path u v) :
    π.mapPath (p.cast hu hv) = (π.mapPath p).cast (congrArg π.mapV hu) (congrArg π.mapV hv) := by
  subst hu hv; rfl

/-- The empty path at any vertex is vertical. -/
theorem isVerticalPath_nil (u : M.graph.V) :
    π.IsVerticalPath (Quiver.Path.nil : M.graph.Path u u) :=
  (π.isVerticalPath_iff _).mpr fun _ h ↦ by simp at h

/-- Appending a collapsed dart to a vertical path yields a vertical path. -/
theorem isVerticalPath_cons {u v w : M.graph.V} {p : M.graph.Path u v}
    (e : @Quiver.Hom M.graph.V M.graph.toQuiver v w)
    (hp : π.IsVerticalPath p) (he : π.mapE e.val = none) : π.IsVerticalPath (p.cons e) :=
  (π.isVerticalPath_iff _).mpr fun d hd ↦ by
    simp only [SerreGraph.Path.darts_cons, List.mem_append, List.mem_singleton] at hd
    rcases hd with hd | rfl
    · exact (π.isVerticalPath_iff p).mp hp d hd
    · exact he

/-- Concatenation of two vertical paths is vertical. -/
theorem isVerticalPath_comp {u v w : M.graph.V} {p : M.graph.Path u v} {q : M.graph.Path v w}
    (hp : π.IsVerticalPath p) (hq : π.IsVerticalPath q) : π.IsVerticalPath (p.comp q) :=
  (π.isVerticalPath_iff _).mpr fun d hd ↦ by
    simp only [SerreGraph.Path.darts_comp, List.mem_append] at hd
    rcases hd with hd | hd
    · exact (π.isVerticalPath_iff p).mp hp d hd
    · exact (π.isVerticalPath_iff q).mp hq d hd

/-- Reversing a vertical path yields a vertical path. -/
theorem isVerticalPath_reverse {u v : M.graph.V} {p : M.graph.Path u v}
    (hp : π.IsVerticalPath p) : π.IsVerticalPath p.reverse :=
  (π.isVerticalPath_iff _).mpr fun d hd ↦ by
    simp only [SerreGraph.Path.darts_reverse, List.mem_map, List.mem_reverse] at hd
    rcases hd with ⟨e, he, rfl⟩
    rw [π.mapE_rev, (π.isVerticalPath_iff p).mp hp e he]; rfl

/-- Endpoint casts preserve verticality. -/
theorem isVerticalPath_cast {u v u' v' : M.graph.V} (hu : u = u') (hv : v = v')
    {p : M.graph.Path u v} (hp : π.IsVerticalPath p) : π.IsVerticalPath (p.cast hu hv) := by
  subst hu hv; exact hp

private theorem path_cast_nil_ne_cons {G : SerreGraph} {a a' b' c' : G.V}
    (ha : a = a') (hc : a = c') {q : G.Path a' b'}
    {d : @Quiver.Hom G.V G.toQuiver b' c'} :
    (Quiver.Path.nil : G.Path a a).cast ha hc ≠ q.cons d := by
  subst ha hc; intro h; cases h

private theorem path_cast_cons_eq_cons {G : SerreGraph} {a b c a' b' c' : G.V}
    (ha : a = a') (hc : c = c') {p : G.Path a b} {e : @Quiver.Hom G.V G.toQuiver b c}
    {q : G.Path a' b'} {d : @Quiver.Hom G.V G.toQuiver b' c'}
    (h : (p.cons e).cast ha hc = q.cons d) :
    ∃ hb : b = b', p.cast ha hb = q ∧ e.val = d.val := by
  subst ha hc; cases h; exact ⟨rfl, rfl, rfl⟩

/-- A path whose projected image casts to `.nil` must be vertical. -/
theorem isVerticalPath_of_mapPath_cast_eq_nil {u v : M.graph.V} {c : B.graph.V}
    {p : M.graph.Path u v} (hu : π.mapV u = c) (hv : π.mapV v = c)
    (hp : (π.mapPath p).cast hu hv = .nil) : π.IsVerticalPath p := by
  induction p with
  | nil => exact π.isVerticalPath_nil u
  | @cons a b p e ih =>
      rcases he : π.mapE e.val with _ | d
      · rw [π.mapPath_cons_none p e he, Quiver.Path.cast_cast] at hp
        exact π.isVerticalPath_cons e (ih _ hp) he
      · rw [π.mapPath_cons_some p e he] at hp
        have h' := congrArg (fun r : B.graph.Path c c ↦ r.cast hu.symm hv.symm) hp
        simp only [Quiver.Path.cast_cast, Quiver.Path.cast_rfl_rfl] at h'
        exact absurd h'.symm (path_cast_nil_ne_cons hu.symm hv.symm)

/-- When all vertical loops are null-homotopic in `M`, any two vertical paths sharing endpoints are
homotopic in `M`. -/
theorem pathHomotopic_of_isVerticalPath
    (hFiberLoop : ∀ {m : M.graph.V} (p : M.graph.Path m m),
      π.IsVerticalPath p → M.PathHomotopic p .nil)
    {u v : M.graph.V} {p q : M.graph.Path u v}
    (hp : π.IsVerticalPath p) (hq : π.IsVerticalPath q) : M.PathHomotopic p q :=
  (PathClass.mk_eq_mk_iff (C := M)).mp <| by
    have hloop : PathClass.mk (C := M) (p.comp q.reverse) = PathClass.id u :=
      (PathClass.mk_eq_mk_iff (C := M)).mpr
        (hFiberLoop (p.comp q.reverse) (π.isVerticalPath_comp hp (π.isVerticalPath_reverse hq)))
    rw [← PathClass.comp_id (PathClass.mk p), ← PathClass.inv_comp (PathClass.mk q),
      ← PathClass.comp_assoc, PathClass.inv_mk, PathClass.comp_mk, hloop, PathClass.id_comp]

end Basic

/-! ### 2. Path Lifting and Connectedness -/

section PathLifting
variable {M B : PolygonalComplex} (π : OneSkeletonMap M B)

private theorem path_comp_cast_nil {G : SerreGraph} {a b b' a' c' : G.V}
    (p : G.Path a b) (q : G.Path b b') (hb : b = b') (ha : a = a') (hc : b' = c')
    (hq : q.cast rfl hb.symm = .nil) :
    (p.comp q).cast ha hc = p.cast ha (hb.trans hc) := by
  subst hb ha hc; simp only [Quiver.Path.cast_rfl_rfl] at hq ⊢
  rw [hq]; exact Quiver.Path.comp_nil p

private theorem path_cast_cons_eq {G : SerreGraph} {a b c a' b' c' : G.V}
    (ha : a = a') (hb : b = b') (hc : c = c')
    (p : G.Path a b) (e : @Quiver.Hom G.V G.toQuiver b c)
    (q : G.Path a' b') (d : @Quiver.Hom G.V G.toQuiver b' c')
    (hp : p.cast ha hb = q) (he : e.val = d.val) :
    (p.cons e).cast ha hc = q.cons d := by
  subst ha hb hc hp; exact congrArg (Quiver.Path.cons p) (Subtype.ext he)

/-- Path lifting along a $1$-skeleton map: when fibers are path-connected and darts lift, any base
path `q` from `c₁` to `c₂` lifts to a path between arbitrary vertices `m₁, m₂` in the fibers over
`c₁, c₂`. -/
theorem exists_path_lift
    (hFiberConn : ∀ {m₁ m₂ : M.graph.V}, π.mapV m₁ = π.mapV m₂ →
      ∃ p : M.graph.Path m₁ m₂, π.IsVerticalPath p)
    (hEdgeLift : ∀ b : B.graph.E, ∃ e : M.graph.E, π.mapE e = some b)
    {c₁ c₂ : B.graph.V} (q : B.graph.Path c₁ c₂)
    {m₁ m₂ : M.graph.V} (hm₁ : π.mapV m₁ = c₁) (hm₂ : π.mapV m₂ = c₂) :
    ∃ p : M.graph.Path m₁ m₂, (π.mapPath p).cast hm₁ hm₂ = q := by
  induction q generalizing m₂ with
  | nil =>
      obtain ⟨v, hv⟩ := hFiberConn (hm₁.trans hm₂.symm)
      refine ⟨v, ?_⟩
      have hcast : ∀ {x y z : B.graph.V} (r : B.graph.Path x y) (hxy : x = y)
          (hx : x = z) (hy : y = z), r.cast rfl hxy.symm = .nil → r.cast hx hy = .nil := by
        rintro x _ _ r rfl rfl _ h; exact h
      exact hcast (π.mapPath v) (π.mapV_eq_of_isVerticalPath hv) hm₁ hm₂
        (π.mapPath_eq_nil_of_isVerticalPath hv)
  | @cons b c q d ih =>
      obtain ⟨e, he⟩ := hEdgeLift d.val
      have hsrc : π.mapV (M.graph.src e) = b := (π.src_mapE_eq_some he).symm.trans d.property.1
      have htgt : π.mapV (M.graph.tgt e) = c := (π.tgt_mapE_eq_some he).symm.trans d.property.2
      obtain ⟨p', hp'⟩ := ih hsrc
      obtain ⟨w, hw⟩ := hFiberConn (htgt.trans hm₂.symm)
      let earr : @Quiver.Hom M.graph.V M.graph.toQuiver (M.graph.src e) (M.graph.tgt e) :=
        ⟨e, rfl, rfl⟩
      refine ⟨(p'.cons earr).comp w, ?_⟩
      rw [π.mapPath_comp, path_comp_cast_nil _ _ (π.mapV_eq_of_isVerticalPath hw) hm₁ hm₂
        (π.mapPath_eq_nil_of_isVerticalPath hw), π.mapPath_cons_some p' earr he]
      exact path_cast_cons_eq hm₁ hsrc htgt (π.mapPath p') _ q d hp' rfl

/-- Connectedness part of the fiberwise criterion: if the base `B` is path-connected, every fiber
is nonempty and path-connected, and every base dart lifts, then `M` is path-connected. -/
theorem isPathConnected_of_fiberCriterion
    (hB : B.IsPathConnected)
    (hFiber : ∀ c : B.graph.V,
      (∃ m : M.graph.V, π.mapV m = c) ∧
      ∀ {m₁ m₂ : M.graph.V}, π.mapV m₁ = c → π.mapV m₂ = c →
        ∃ p : M.graph.Path m₁ m₂, π.IsVerticalPath p)
    (hEdgeLift : ∀ b : B.graph.E, ∃ e : M.graph.E, π.mapE e = some b) :
    M.IsPathConnected := by
  rw [M.isPathConnected_iff]
  obtain ⟨c₀⟩ := hB.1; obtain ⟨m₀, _⟩ := (hFiber c₀).1
  refine ⟨⟨m₀⟩, fun m₁ m₂ ↦ ?_⟩
  obtain ⟨q⟩ := hB.2 (π.mapV m₁) (π.mapV m₂)
  obtain ⟨p, _⟩ := π.exists_path_lift (fun h ↦ (hFiber (π.mapV _)).2 h rfl) hEdgeLift q rfl rfl
  exact ⟨p⟩

end PathLifting

/-! ### 3. Lift Uniqueness and Homotopy Reflection -/

section HomotopyReflection
variable {M B : PolygonalComplex} (π : OneSkeletonMap M B)

private theorem exists_split_last_horizontal {u v : M.graph.V} {c₁ c' c₂ : B.graph.V}
    (p : M.graph.Path u v) (hu : π.mapV u = c₁) (hv : π.mapV v = c₂)
    (q : B.graph.Path c₁ c') (d : @Quiver.Hom B.graph.V B.graph.toQuiver c' c₂)
    (hp : (π.mapPath p).cast hu hv = q.cons d) :
    ∃ (a b : M.graph.V) (ha : π.mapV a = c') (p' : M.graph.Path u a)
      (e : @Quiver.Hom M.graph.V M.graph.toQuiver a b) (r : M.graph.Path b v),
      p = (p'.cons e).comp r ∧ π.mapE e.val = some d.val ∧
      π.IsVerticalPath r ∧ (π.mapPath p').cast hu ha = q := by
  induction p with
  | nil => exact absurd hp (path_cast_nil_ne_cons hu hv)
  | @cons x y p e ih =>
      rcases he : π.mapE e.val with _ | b'
      · rw [π.mapPath_cons_none p e he, Quiver.Path.cast_cast] at hp
        obtain ⟨a, b, ha, p', e', r, hpeq, he', hr, hp'⟩ :=
          ih ((π.mapV_eq_of_arrow_none e he).trans hv) hp
        exact ⟨a, b, ha, p', e', r.cons e, by rw [hpeq, Quiver.Path.comp_cons],
          he', π.isVerticalPath_cons e hr he, hp'⟩
      · rw [π.mapPath_cons_some p e he] at hp
        obtain ⟨hx, hp', hbd⟩ := path_cast_cons_eq_cons hu hv hp
        exact ⟨x, y, hx, p, e, .nil, (Quiver.Path.comp_nil _).symm,
          he.trans (congrArg some hbd), π.isVerticalPath_nil y, hp'⟩

section LiftUniqueness
variable (hFiberLoop : ∀ {m : M.graph.V} (p : M.graph.Path m m),
    π.IsVerticalPath p → M.PathHomotopic p .nil)
variable (hSquare : ∀ {b : B.graph.E} {e₁ e₂ : M.graph.E},
    π.mapE e₁ = some b → π.mapE e₂ = some b →
    ∃ (v₁ : M.graph.Path (M.graph.src e₁) (M.graph.src e₂))
      (v₂ : M.graph.Path (M.graph.tgt e₁) (M.graph.tgt e₂)),
      π.IsVerticalPath v₁ ∧ π.IsVerticalPath v₂ ∧
      M.PathHomotopic ((M.dartPath e₁ rfl rfl).comp v₂) (v₁.comp (M.dartPath e₂ rfl rfl)))
include hFiberLoop hSquare

private theorem pathHomotopic_of_mapPath_eq_with_vertical_ends
    {c₁ c₂ : B.graph.V} (q : B.graph.Path c₁ c₂) {m₁ n₁ m₂ n₂ : M.graph.V}
    (hm₁ : π.mapV m₁ = c₁) (hn₁ : π.mapV n₁ = c₂) (hm₂ : π.mapV m₂ = c₁) (hn₂ : π.mapV n₂ = c₂)
    (p₁ : M.graph.Path m₁ n₁) (p₂ : M.graph.Path m₂ n₂)
    (hp₁ : (π.mapPath p₁).cast hm₁ hn₁ = q) (hp₂ : (π.mapPath p₂).cast hm₂ hn₂ = q)
    (vStart : M.graph.Path m₁ m₂) (vEnd : M.graph.Path n₁ n₂)
    (hvStart : π.IsVerticalPath vStart) (hvEnd : π.IsVerticalPath vEnd) :
    M.PathHomotopic (p₁.comp vEnd) (vStart.comp p₂) := by
  induction q generalizing n₁ n₂ with
  | nil =>
      exact π.pathHomotopic_of_isVerticalPath hFiberLoop
        (π.isVerticalPath_comp (π.isVerticalPath_of_mapPath_cast_eq_nil hm₁ hn₁ hp₁) hvEnd)
        (π.isVerticalPath_comp hvStart (π.isVerticalPath_of_mapPath_cast_eq_nil hm₂ hn₂ hp₂))
  | @cons c' c₂ q d ih =>
      obtain ⟨a₁, b₁, ha₁, p₁', e₁, r₁, rfl, he₁, hr₁, hp₁'⟩ :=
        π.exists_split_last_horizontal p₁ hm₁ hn₁ q d hp₁
      obtain ⟨a₂, b₂, ha₂, p₂', e₂, r₂, rfl, he₂, hr₂, hp₂'⟩ :=
        π.exists_split_last_horizontal p₂ hm₂ hn₂ q d hp₂
      rcases e₁ with ⟨d₁, rfl, rfl⟩; rcases e₂ with ⟨d₂, rfl, rfl⟩
      obtain ⟨s₁, s₂, hs₁, hs₂, hsq⟩ := hSquare he₁ he₂
      have hpre := ih ha₁ ha₂ p₁' p₂' hp₁' hp₂' s₁ hs₁
      have htail := π.pathHomotopic_of_isVerticalPath hFiberLoop
        (π.isVerticalPath_comp hr₁ hvEnd) (π.isVerticalPath_comp hs₂ hr₂)
      refine (PathClass.mk_eq_mk_iff (C := M)).mp ?_
      have hpre' := (PathClass.mk_eq_mk_iff (C := M)).mpr hpre
      have hsq' := (PathClass.mk_eq_mk_iff (C := M)).mpr hsq
      have htail' := (PathClass.mk_eq_mk_iff (C := M)).mpr htail
      let e₁a : @Quiver.Hom M.graph.V M.graph.toQuiver (M.graph.src d₁) (M.graph.tgt d₁) :=
        ⟨d₁, rfl, rfl⟩
      let e₂a : @Quiver.Hom M.graph.V M.graph.toQuiver (M.graph.src d₂) (M.graph.tgt d₂) :=
        ⟨d₂, rfl, rfl⟩
      change PathClass.mk (((p₁'.cons e₁a).comp r₁).comp vEnd) =
        PathClass.mk (vStart.comp ((p₂'.cons e₂a).comp r₂))
      rw [← Quiver.Path.comp_toPath_eq_cons p₁' e₁a, ← Quiver.Path.comp_toPath_eq_cons p₂' e₂a]
      simp only [← PathClass.comp_mk] at hpre' hsq' htail' ⊢
      let cP₁ := PathClass.mk (C := M) p₁'; let cP₂ := PathClass.mk (C := M) p₂'
      let cE₁ := PathClass.mk (C := M) (M.dartPath d₁ rfl rfl)
      let cE₂ := PathClass.mk (C := M) (M.dartPath d₂ rfl rfl)
      let cR₁ := PathClass.mk (C := M) r₁; let cR₂ := PathClass.mk (C := M) r₂
      let cS₁ := PathClass.mk (C := M) s₁; let cS₂ := PathClass.mk (C := M) s₂
      let cVs := PathClass.mk (C := M) vStart; let cVe := PathClass.mk (C := M) vEnd
      calc ((cP₁.comp cE₁).comp cR₁).comp cVe
          = (cP₁.comp cE₁).comp (cR₁.comp cVe) := PathClass.comp_assoc _ _ _
        _ = (cP₁.comp cE₁).comp (cS₂.comp cR₂) := by rw [htail']
        _ = cP₁.comp ((cE₁.comp cS₂).comp cR₂) := by simp only [PathClass.comp_assoc]
        _ = cP₁.comp ((cS₁.comp cE₂).comp cR₂) := by rw [hsq']
        _ = ((cP₁.comp cS₁).comp cE₂).comp cR₂ := by simp only [PathClass.comp_assoc]
        _ = ((cVs.comp cP₂).comp cE₂).comp cR₂ := by rw [hpre']
        _ = cVs.comp ((cP₂.comp cE₂).comp cR₂) := by simp only [PathClass.comp_assoc]

/-- Lift uniqueness up to homotopy: if vertical loops are null-homotopic in `M` and lift-comparison
squares commute up to homotopy, then any two paths in `M` with the same endpoints and the same
image in `B` are homotopic in `M`. -/
theorem pathHomotopic_of_mapPath_eq {m₁ m₂ : M.graph.V} {p₁ p₂ : M.graph.Path m₁ m₂}
    (h : π.mapPath p₁ = π.mapPath p₂) : M.PathHomotopic p₁ p₂ := by
  have hrect := π.pathHomotopic_of_mapPath_eq_with_vertical_ends hFiberLoop hSquare
    (π.mapPath p₂) rfl rfl rfl rfl p₁ p₂ h rfl .nil .nil
    (π.isVerticalPath_nil m₁) (π.isVerticalPath_nil m₂)
  simpa only [Quiver.Path.comp_nil, Quiver.Path.nil_comp] using hrect

private theorem pathHomotopic_of_mapPath_cast_eq {c₁ c₂ : B.graph.V} {m₁ m₂ : M.graph.V}
    (hm₁ : π.mapV m₁ = c₁) (hm₂ : π.mapV m₂ = c₂) {p₁ p₂ : M.graph.Path m₁ m₂}
    (h : (π.mapPath p₁).cast hm₁ hm₂ = (π.mapPath p₂).cast hm₁ hm₂) :
    M.PathHomotopic p₁ p₂ := by
  refine π.pathHomotopic_of_mapPath_eq hFiberLoop hSquare ?_
  have h' := congrArg (fun r : B.graph.Path c₁ c₂ ↦ r.cast hm₁.symm hm₂.symm) h
  simpa only [Quiver.Path.cast_cast, Quiver.Path.cast_rfl_rfl] using h'

end LiftUniqueness

private theorem path_cast_comp_eq {G : SerreGraph} {a b c a' b' c' : G.V}
    (ha : a = a') (hb : b = b') (hc : c = c')
    (p : G.Path a b) (q : G.Path b c) (p' : G.Path a' b') (q' : G.Path b' c')
    (hp : p.cast ha hb = p') (hq : q.cast hb hc = q') :
    (p.comp q).cast ha hc = p'.comp q' := by
  subst ha hb hc hp hq; rfl

/-- Homotopy reflection along a $1$-skeleton map: under path-connected fibers, null-homotopic
vertical loops, dart surjectivity, lift-comparison square homotopy, and null-homotopic face
boundary lifts, any homotopy in `B` between `π.mapPath p₁` and `π.mapPath p₂` reflects to a
homotopy between `p₁` and `p₂` in `M`. -/
theorem pathHomotopic_of_mapPath_homotopic
    (hFiberConn : ∀ {m₁ m₂ : M.graph.V}, π.mapV m₁ = π.mapV m₂ →
      ∃ p : M.graph.Path m₁ m₂, π.IsVerticalPath p)
    (hFiberLoop : ∀ {m : M.graph.V} (p : M.graph.Path m m),
      π.IsVerticalPath p → M.PathHomotopic p .nil)
    (hEdgeLift : ∀ b : B.graph.E, ∃ e : M.graph.E, π.mapE e = some b)
    (hSquare : ∀ {b : B.graph.E} {e₁ e₂ : M.graph.E},
      π.mapE e₁ = some b → π.mapE e₂ = some b →
      ∃ (v₁ : M.graph.Path (M.graph.src e₁) (M.graph.src e₂))
        (v₂ : M.graph.Path (M.graph.tgt e₁) (M.graph.tgt e₂)),
        π.IsVerticalPath v₁ ∧ π.IsVerticalPath v₂ ∧
        M.PathHomotopic ((M.dartPath e₁ rfl rfl).comp v₂) (v₁.comp (M.dartPath e₂ rfl rfl)))
    (hFaceLift : ∀ f : B.Face,
      ∃ (m : M.graph.V) (hm : π.mapV m = B.faceBase f) (p : M.graph.Path m m),
        (π.mapPath p).cast hm hm = B.faceBoundary f ∧ M.PathHomotopic p .nil)
    {m₁ m₂ : M.graph.V} {p₁ p₂ : M.graph.Path m₁ m₂}
    (h : B.PathHomotopic (π.mapPath p₁) (π.mapPath p₂)) : M.PathHomotopic p₁ p₂ := by
  suffices ∀ {c₁ c₂ : B.graph.V} {q₁ q₂ : B.graph.Path c₁ c₂}, B.PathHomotopic q₁ q₂ →
      ∀ {m₁ m₂ : M.graph.V} (hm₁ : π.mapV m₁ = c₁) (hm₂ : π.mapV m₂ = c₂)
        (p₁ p₂ : M.graph.Path m₁ m₂),
        (π.mapPath p₁).cast hm₁ hm₂ = q₁ → (π.mapPath p₂).cast hm₁ hm₂ = q₂ →
        M.PathHomotopic p₁ p₂ from this h rfl rfl p₁ p₂ rfl rfl
  intro c₁ c₂ q₁ q₂ hq
  induction hq with
  | refl _ =>
      intro m₁ m₂ hm₁ hm₂ p₁ p₂ hp₁ hp₂
      exact π.pathHomotopic_of_mapPath_cast_eq hFiberLoop hSquare hm₁ hm₂ (hp₁.trans hp₂.symm)
  | symm _ ih =>
      intro m₁ m₂ hm₁ hm₂ p₁ p₂ hp₁ hp₂
      exact (ih hm₁ hm₂ p₂ p₁ hp₂ hp₁).symm
  | trans _ _ ih₁ ih₂ =>
      intro m₁ m₂ hm₁ hm₂ p₁ p₂ hp₁ hp₂
      obtain ⟨p₃, hp₃⟩ := π.exists_path_lift hFiberConn hEdgeLift _ hm₁ hm₂
      exact (ih₁ hm₁ hm₂ p₁ p₃ hp₁ hp₃).trans (ih₂ hm₁ hm₂ p₃ p₂ hp₃ hp₂)
  | cancel_backtrack qPre d qSuf =>
      intro m₁ m₂ hm₁ hm₂ p₁ p₂ hp₁ hp₂
      obtain ⟨e, he⟩ := hEdgeLift d.val
      have hsrc : π.mapV (M.graph.src e) = _ := (π.src_mapE_eq_some he).symm.trans d.property.1
      have htgt : π.mapV (M.graph.tgt e) = _ := (π.tgt_mapE_eq_some he).symm.trans d.property.2
      obtain ⟨r₁, hr₁⟩ := π.exists_path_lift hFiberConn hEdgeLift qPre hm₁ hsrc
      obtain ⟨r₂, hr₂⟩ := π.exists_path_lift hFiberConn hEdgeLift qSuf hsrc hm₂
      let earr : @Quiver.Hom M.graph.V M.graph.toQuiver (M.graph.src e) (M.graph.tgt e) :=
        ⟨e, rfl, rfl⟩
      have hrev : π.mapE (Quiver.reverse earr).val = some (Quiver.reverse d).val := by
        rw [M.graph.reverse_val, π.mapE_rev, he, B.graph.reverse_val]; rfl
      let p₁' := ((r₁.cons earr).cons (Quiver.reverse earr)).comp r₂
      let p₂' := r₁.comp r₂
      have hp₁' : (π.mapPath p₁').cast hm₁ hm₂ =
          ((qPre.cons d).cons (Quiver.reverse d)).comp qSuf := by
        rw [π.mapPath_comp, π.mapPath_cons_some _ _ hrev, π.mapPath_cons_some _ _ he]
        refine path_cast_comp_eq hm₁ hsrc hm₂ _ _ _ _ ?_ hr₂
        exact path_cast_cons_eq hm₁ htgt hsrc _ _ (qPre.cons d) (Quiver.reverse d)
          (path_cast_cons_eq hm₁ hsrc htgt _ _ qPre d hr₁ rfl) rfl
      have hp₂' : (π.mapPath p₂').cast hm₁ hm₂ = qPre.comp qSuf := by
        rw [π.mapPath_comp]; exact path_cast_comp_eq hm₁ hsrc hm₂ _ _ _ _ hr₁ hr₂
      exact (π.pathHomotopic_of_mapPath_cast_eq hFiberLoop hSquare hm₁ hm₂
        (hp₁.trans hp₁'.symm)).trans ((PathHomotopic.cancel_backtrack r₁ earr r₂).trans
          (π.pathHomotopic_of_mapPath_cast_eq hFiberLoop hSquare hm₁ hm₂ (hp₂'.trans hp₂.symm)))
  | cancel_face f qPre qSuf =>
      intro m₁ m₂ hm₁ hm₂ p₁ p₂ hp₁ hp₂
      obtain ⟨m₀, hm₀, loop, hloopMap, hloopNil⟩ := hFaceLift f
      obtain ⟨r₁, hr₁⟩ := π.exists_path_lift hFiberConn hEdgeLift qPre hm₁ hm₀
      obtain ⟨r₂, hr₂⟩ := π.exists_path_lift hFiberConn hEdgeLift qSuf hm₀ hm₂
      let p₁' := (r₁.comp loop).comp r₂; let p₂' := r₁.comp r₂
      have hp₁' : (π.mapPath p₁').cast hm₁ hm₂ = (qPre.comp (B.faceBoundary f)).comp qSuf := by
        rw [π.mapPath_comp, π.mapPath_comp]
        exact path_cast_comp_eq hm₁ hm₀ hm₂ _ _ _ _
          (path_cast_comp_eq hm₁ hm₀ hm₀ _ _ _ _ hr₁ hloopMap) hr₂
      have hp₂' : (π.mapPath p₂').cast hm₁ hm₂ = qPre.comp qSuf := by
        rw [π.mapPath_comp]; exact path_cast_comp_eq hm₁ hm₀ hm₂ _ _ _ _ hr₁ hr₂
      have hmid : M.PathHomotopic p₁' p₂' := by
        simpa only [Quiver.Path.comp_nil] using (hloopNil.comp_left r₁).comp_right r₂
      exact (π.pathHomotopic_of_mapPath_cast_eq hFiberLoop hSquare hm₁ hm₂
        (hp₁.trans hp₁'.symm)).trans (hmid.trans
          (π.pathHomotopic_of_mapPath_cast_eq hFiberLoop hSquare hm₁ hm₂ (hp₂'.trans hp₂.symm)))

end HomotopyReflection

/-! ### 4. Fiberwise Simple-Connectivity Criterion and Corollaries -/

section Criterion
variable {M B : PolygonalComplex} (π : OneSkeletonMap M B)

/-- The five fiberwise conditions of the Bakalov–Kirillov / Hatcher–Lochak–Schneps criterion for a
$1$-skeleton map `π : OneSkeletonMap M B`: nonempty path-connected fibers, null-homotopic vertical
loops in `M`, dart surjectivity, null-homotopic lift-comparison squares, and null-homotopic lifts of
every $2$-cell boundary of `B`. -/
structure SatisfiesFiberCriterion : Prop where
  /-- Every vertex fiber is nonempty and path-connected by vertical paths. -/
  fiber : ∀ c : B.graph.V,
    (∃ m : M.graph.V, π.mapV m = c) ∧
    ∀ {m₁ m₂ : M.graph.V}, π.mapV m₁ = c → π.mapV m₂ = c →
      ∃ p : M.graph.Path m₁ m₂, π.IsVerticalPath p
  /-- Every closed vertical path is null-homotopic in `M`. -/
  fiber_loop : ∀ {m : M.graph.V} (p : M.graph.Path m m),
    π.IsVerticalPath p → M.PathHomotopic p .nil
  /-- Every dart of `B` lifts to at least one dart of `M`. -/
  edge_lift : ∀ b : B.graph.E, ∃ e : M.graph.E, π.mapE e = some b
  /-- Any two lifts of a base dart fit into a homotopy-commutative vertical-sided square in `M`. -/
  square : ∀ {b : B.graph.E} {e₁ e₂ : M.graph.E},
    π.mapE e₁ = some b → π.mapE e₂ = some b →
    ∃ (v₁ : M.graph.Path (M.graph.src e₁) (M.graph.src e₂))
      (v₂ : M.graph.Path (M.graph.tgt e₁) (M.graph.tgt e₂)),
      π.IsVerticalPath v₁ ∧ π.IsVerticalPath v₂ ∧
      M.PathHomotopic ((M.dartPath e₁ rfl rfl).comp v₂) (v₁.comp (M.dartPath e₂ rfl rfl))
  /-- Every face boundary of `B` admits a null-homotopic closed lift in `M`. -/
  face_lift : ∀ f : B.Face,
    ∃ (m : M.graph.V) (hm : π.mapV m = B.faceBase f) (p : M.graph.Path m m),
      (π.mapPath p).cast hm hm = B.faceBoundary f ∧ M.PathHomotopic p .nil

/-- Explicit logical expansion of `SatisfiesFiberCriterion`. -/
theorem satisfiesFiberCriterion_iff :
    π.SatisfiesFiberCriterion ↔
      (∀ c : B.graph.V,
        (∃ m : M.graph.V, π.mapV m = c) ∧
        ∀ {m₁ m₂ : M.graph.V}, π.mapV m₁ = c → π.mapV m₂ = c →
          ∃ p : M.graph.Path m₁ m₂, π.IsVerticalPath p) ∧
      (∀ {m : M.graph.V} (p : M.graph.Path m m),
        π.IsVerticalPath p → M.PathHomotopic p .nil) ∧
      (∀ b : B.graph.E, ∃ e : M.graph.E, π.mapE e = some b) ∧
      (∀ {b : B.graph.E} {e₁ e₂ : M.graph.E},
        π.mapE e₁ = some b → π.mapE e₂ = some b →
        ∃ (v₁ : M.graph.Path (M.graph.src e₁) (M.graph.src e₂))
          (v₂ : M.graph.Path (M.graph.tgt e₁) (M.graph.tgt e₂)),
          π.IsVerticalPath v₁ ∧ π.IsVerticalPath v₂ ∧
          M.PathHomotopic ((M.dartPath e₁ rfl rfl).comp v₂) (v₁.comp (M.dartPath e₂ rfl rfl))) ∧
      (∀ f : B.Face,
        ∃ (m : M.graph.V) (hm : π.mapV m = B.faceBase f) (p : M.graph.Path m m),
          (π.mapPath p).cast hm hm = B.faceBoundary f ∧ M.PathHomotopic p .nil) :=
  ⟨fun h ↦ ⟨h.fiber, h.fiber_loop, h.edge_lift, h.square, h.face_lift⟩,
    fun ⟨h₁, h₂, h₃, h₄, h₅⟩ ↦ ⟨h₁, h₂, h₃, h₄, h₅⟩⟩

/-- Fiberwise simple-connectivity criterion (Bakalov–Kirillov / Hatcher–Lochak–Schneps): if the
base complex `B` is simply connected and `π : OneSkeletonMap M B` has nonempty path-connected
fibers, null-homotopic vertical loops, surjective dart lifting, homotopy-commutative lift squares,
and null-homotopic face-boundary lifts, then `M` is simply connected. -/
theorem isSimplyConnected_of_fiberCriterion
    (hB : B.IsSimplyConnected)
    (hFiber : ∀ c : B.graph.V,
      (∃ m : M.graph.V, π.mapV m = c) ∧
      ∀ {m₁ m₂ : M.graph.V}, π.mapV m₁ = c → π.mapV m₂ = c →
        ∃ p : M.graph.Path m₁ m₂, π.IsVerticalPath p)
    (hFiberLoop : ∀ {m : M.graph.V} (p : M.graph.Path m m),
      π.IsVerticalPath p → M.PathHomotopic p .nil)
    (hEdgeLift : ∀ b : B.graph.E, ∃ e : M.graph.E, π.mapE e = some b)
    (hSquare : ∀ {b : B.graph.E} {e₁ e₂ : M.graph.E},
      π.mapE e₁ = some b → π.mapE e₂ = some b →
      ∃ (v₁ : M.graph.Path (M.graph.src e₁) (M.graph.src e₂))
        (v₂ : M.graph.Path (M.graph.tgt e₁) (M.graph.tgt e₂)),
        π.IsVerticalPath v₁ ∧ π.IsVerticalPath v₂ ∧
        M.PathHomotopic ((M.dartPath e₁ rfl rfl).comp v₂) (v₁.comp (M.dartPath e₂ rfl rfl)))
    (hFaceLift : ∀ f : B.Face,
      ∃ (m : M.graph.V) (hm : π.mapV m = B.faceBase f) (p : M.graph.Path m m),
        (π.mapPath p).cast hm hm = B.faceBoundary f ∧ M.PathHomotopic p .nil) :
    M.IsSimplyConnected :=
  ⟨π.isPathConnected_of_fiberCriterion hB.1 hFiber hEdgeLift, fun m p ↦
    π.pathHomotopic_of_mapPath_homotopic (fun h ↦ (hFiber (π.mapV _)).2 h rfl)
      hFiberLoop hEdgeLift hSquare hFaceLift (hB.2 (π.mapV m) (π.mapPath p))⟩

/-- Bundled connectedness corollary for maps satisfying `SatisfiesFiberCriterion`. -/
theorem SatisfiesFiberCriterion.isPathConnected {π : OneSkeletonMap M B}
    (h : π.SatisfiesFiberCriterion) (hB : B.IsPathConnected) : M.IsPathConnected :=
  π.isPathConnected_of_fiberCriterion hB h.fiber h.edge_lift

/-- Bundled simple-connectivity corollary for maps satisfying `SatisfiesFiberCriterion`. -/
theorem SatisfiesFiberCriterion.isSimplyConnected {π : OneSkeletonMap M B}
    (h : π.SatisfiesFiberCriterion) (hB : B.IsSimplyConnected) : M.IsSimplyConnected :=
  π.isSimplyConnected_of_fiberCriterion hB h.fiber h.fiber_loop h.edge_lift h.square h.face_lift

/-- `SimpleGraph` corollary: if a `SimpleGraph` $2$-complex `ofSimpleGraph G Cells hpos` admits a
$1$-skeleton map to a simply connected polygonal complex `B` satisfying `SatisfiesFiberCriterion`,
then `G.IsRelSimplyConnected Cells`. -/
theorem isRelSimplyConnected_of_fiberCriterion {V : Type u} {G : SimpleGraph V}
    {Cells : ∀ {v : V}, G.Walk v v → Prop}
    {hpos : ∀ {v : V} (w : G.Walk v v), Cells w → 0 < w.length}
    {B : PolygonalComplex} (π : OneSkeletonMap (ofSimpleGraph G Cells hpos) B)
    (hB : B.IsSimplyConnected) (h : π.SatisfiesFiberCriterion) :
    G.IsRelSimplyConnected Cells :=
  (isSimplyConnected_ofSimpleGraph_iff G Cells hpos).mp (h.isSimplyConnected hB)

/-- Any $1$-skeleton map that is bijective on vertices, collapses no darts, is bijective on darts,
and lifts every face boundary of `B` to a null-homotopic loop satisfies
`SatisfiesFiberCriterion`. -/
theorem satisfiesFiberCriterion_of_trivialFiber
    (hBijV : Function.Bijective π.mapV) (hNoVert : ∀ e : M.graph.E, π.mapE e ≠ none)
    (hEdgeLift : ∀ b : B.graph.E, ∃ e : M.graph.E, π.mapE e = some b)
    (hInjE : ∀ {b : B.graph.E} {e₁ e₂ : M.graph.E},
      π.mapE e₁ = some b → π.mapE e₂ = some b → e₁ = e₂)
    (hFaceLift : ∀ f : B.Face,
      ∃ (m : M.graph.V) (hm : π.mapV m = B.faceBase f) (p : M.graph.Path m m),
        (π.mapPath p).cast hm hm = B.faceBoundary f ∧ M.PathHomotopic p .nil) :
    π.SatisfiesFiberCriterion := by
  refine ⟨?_, ?_, hEdgeLift, ?_, hFaceLift⟩
  · intro c; refine ⟨hBijV.2 c, fun {m₁ m₂} h₁ h₂ ↦ ?_⟩
    obtain rfl : m₁ = m₂ := hBijV.1 (h₁.trans h₂.symm)
    exact ⟨.nil, π.isVerticalPath_nil m₁⟩
  · intro m p hp; cases p with
    | nil => exact .refl .nil
    | cons _ e => exact absurd ((π.isVerticalPath_iff _).mp hp e.val (by simp)) (hNoVert e.val)
  · intro b e₁ e₂ he₁ he₂; obtain rfl : e₁ = e₂ := hInjE he₁ he₂
    exact ⟨.nil, .nil, π.isVerticalPath_nil _, π.isVerticalPath_nil _, by
      simpa only [Quiver.Path.comp_nil, Quiver.Path.nil_comp] using PathHomotopic.refl _⟩

/-- Trivial-fiber simple-connectivity corollary: if `π` is bijective on vertices and darts with no
collapsed darts and lifts every face boundary of a simply connected base `B` to a null-homotopic
loop in `M`, then `M` is simply connected. -/
theorem isSimplyConnected_of_trivialFiber
    (hB : B.IsSimplyConnected) (hBijV : Function.Bijective π.mapV)
    (hNoVert : ∀ e : M.graph.E, π.mapE e ≠ none)
    (hEdgeLift : ∀ b : B.graph.E, ∃ e : M.graph.E, π.mapE e = some b)
    (hInjE : ∀ {b : B.graph.E} {e₁ e₂ : M.graph.E},
      π.mapE e₁ = some b → π.mapE e₂ = some b → e₁ = e₂)
    (hFaceLift : ∀ f : B.Face,
      ∃ (m : M.graph.V) (hm : π.mapV m = B.faceBase f) (p : M.graph.Path m m),
        (π.mapPath p).cast hm hm = B.faceBoundary f ∧ M.PathHomotopic p .nil) :
    M.IsSimplyConnected :=
  (π.satisfiesFiberCriterion_of_trivialFiber hBijV hNoVert hEdgeLift hInjE
    hFaceLift).isSimplyConnected hB

/-- When `π` maps every face boundary of `M` to a null-homotopic loop in `B`, pushing paths forward
along `π` preserves `PathHomotopic`. -/
theorem mapPath_pathHomotopic
    (hMFace : ∀ f : M.Face, B.PathHomotopic (π.mapPath (M.faceBoundary f)) .nil)
    {u v : M.graph.V} {p q : M.graph.Path u v} (h : M.PathHomotopic p q) :
    B.PathHomotopic (π.mapPath p) (π.mapPath q) := by
  induction h with
  | refl _ => exact .refl _ | symm _ ih => exact ih.symm | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | cancel_backtrack p e q =>
      rcases he : π.mapE e.val with _ | b
      · have hrev : π.mapE (Quiver.reverse e).val = none := by
          rw [M.graph.reverse_val, π.mapE_rev, he]; rfl
        rw [π.mapPath_comp, π.mapPath_comp, π.mapPath_cons_none _ _ hrev,
          π.mapPath_cons_none _ _ he, Quiver.Path.cast_cast]
        exact .refl _
      · have hrev : π.mapE (Quiver.reverse e).val = some (B.graph.rev b) := by
          rw [M.graph.reverse_val, π.mapE_rev, he]; rfl
        rw [π.mapPath_comp, π.mapPath_comp, π.mapPath_cons_some _ _ hrev,
          π.mapPath_cons_some _ _ he]
        let bArr : @Quiver.Hom B.graph.V B.graph.toQuiver _ _ :=
          ⟨b, (π.src_mapE_eq_some he).trans (congrArg π.mapV e.property.1),
            (π.tgt_mapE_eq_some he).trans (congrArg π.mapV e.property.2)⟩
        have hEq : (⟨B.graph.rev b, (π.src_mapE_eq_some hrev).trans
            (congrArg π.mapV (Quiver.reverse e).property.1),
            (π.tgt_mapE_eq_some hrev).trans (congrArg π.mapV (Quiver.reverse e).property.2)⟩ :
            @Quiver.Hom B.graph.V B.graph.toQuiver _ _) = Quiver.reverse bArr :=
          Subtype.ext (B.graph.reverse_val bArr).symm
        rw [hEq]; exact .cancel_backtrack (π.mapPath p) bArr (π.mapPath q)
  | cancel_face f p q =>
      rw [π.mapPath_comp, π.mapPath_comp, π.mapPath_comp]
      simpa only [Quiver.Path.comp_nil] using
        ((hMFace f).comp_left (π.mapPath p)).comp_right (π.mapPath q)

/-- Induced homomorphism on fundamental groups for a $1$-skeleton map sending every face boundary of
`M` to a null-homotopic loop in `B`. -/
def fundamentalGroupHom
    (hMFace : ∀ f : M.Face, B.PathHomotopic (π.mapPath (M.faceBoundary f)) .nil)
    (m : M.graph.V) : M.FundamentalGroup m →* B.FundamentalGroup (π.mapV m) where
  toFun := Quotient.lift (fun p ↦ PathClass.mk (π.mapPath p))
    fun _ _ h ↦ Quotient.sound (π.mapPath_pathHomotopic hMFace h)
  map_one' := rfl
  map_mul' := Quotient.ind₂ fun p q ↦ congrArg PathClass.mk (π.mapPath_comp p q)

@[simp] theorem fundamentalGroupHom_mk
    (hMFace : ∀ f : M.Face, B.PathHomotopic (π.mapPath (M.faceBoundary f)) .nil)
    {m : M.graph.V} (p : M.graph.Path m m) :
    π.fundamentalGroupHom hMFace m (PathClass.mk p) = PathClass.mk (π.mapPath p) := rfl

/-- Fundamental-group isomorphism theorem: if `π` satisfies `SatisfiesFiberCriterion` and sends
every face boundary of `M` to a null-homotopic loop in `B`, then the induced homomorphism
`π.fundamentalGroupHom hMFace m` is bijective at every basepoint `m`. -/
theorem bijective_fundamentalGroupHom_of_fiberCriterion
    (h : π.SatisfiesFiberCriterion)
    (hMFace : ∀ f : M.Face, B.PathHomotopic (π.mapPath (M.faceBoundary f)) .nil)
    (m : M.graph.V) : Function.Bijective (π.fundamentalGroupHom hMFace m) := by
  refine ⟨fun a b hab ↦ Quotient.inductionOn₂ a b (fun p q hpq ↦ ?_) hab,
    fun b ↦ Quotient.inductionOn b fun q ↦ ?_⟩
  · exact Quotient.sound (π.pathHomotopic_of_mapPath_homotopic
      (fun hEq ↦ (h.fiber (π.mapV _)).2 hEq rfl) h.fiber_loop h.edge_lift h.square h.face_lift
      ((PathClass.mk_eq_mk_iff (C := B)).mp hpq))
  · obtain ⟨p, hp⟩ := π.exists_path_lift (fun hEq ↦ (h.fiber (π.mapV _)).2 hEq rfl)
      h.edge_lift q rfl rfl
    exact ⟨PathClass.mk p, congrArg PathClass.mk hp⟩

end Criterion

end OneSkeletonMap

/-! ### 5. Sharpness Counterexamples -/

section Sharpness

/-- The $1$-vertex, $0$-edge Serre graph. -/
def pointGraph : SerreGraph.{0, 0} where
  V := Unit; E := PEmpty; src e := e.elim; rev e := e.elim
  rev_rev e := e.elim; rev_ne e := e.elim

/-- The $1$-vertex, $0$-edge, $0$-face polygonal complex. -/
def pointComplex : PolygonalComplex.{0, 0, 0} where
  graph := pointGraph; Face := PEmpty
  sides f := f.elim; sides_pos f := f.elim; side f := f.elim; tgt_side f := f.elim

/-- The $1$-vertex polygonal complex `pointComplex` is simply connected. -/
theorem isSimplyConnected_pointComplex : pointComplex.IsSimplyConnected := by
  refine ⟨⟨⟨()⟩, fun () () ↦ ⟨.nil⟩⟩, fun () p ↦ ?_⟩
  cases p with | nil => exact .refl .nil | cons _ e => exact e.val.elim

/-- Identity $1$-skeleton map from the faceless `circleComplex` to the filled `digonComplex`. -/
def circleToDigon : OneSkeletonMap circleComplex digonComplex where
  mapV := id; mapE := some; mapE_rev _ := rfl
  src_mapE_eq_some h := by cases h; rfl
  tgt_mapE_eq_some h := by cases h; rfl
  src_eq_tgt_of_mapE_eq_none h := by cases h

/-- Sharpness of base simple connectivity: `OneSkeletonMap.id circleComplex` satisfies all five
fiberwise conditions on a path-connected base `circleComplex`, yet `circleComplex` is not simply
connected. -/
theorem fiberCriterion_id_circleComplex_not_isSimplyConnected :
    (OneSkeletonMap.id circleComplex).SatisfiesFiberCriterion ∧
      circleComplex.IsPathConnected ∧ ¬ circleComplex.IsSimplyConnected :=
  ⟨(OneSkeletonMap.id circleComplex).satisfiesFiberCriterion_of_trivialFiber Function.bijective_id
      (fun _ h ↦ by cases h) (fun b ↦ ⟨b, rfl⟩) (fun h₁ h₂ ↦ Option.some.inj (h₁.trans h₂.symm))
      (fun f ↦ f.elim),
    isPathConnected_circleComplex, not_isSimplyConnected_circleComplex⟩

/-- Sharpness of vertical-loop null-homotopy: the constant map `circleComplex → pointComplex`
satisfies base simple connectivity, nonempty path-connected fibers, dart surjectivity, square
homotopy, and face-boundary lifting, yet fails fiber-loop null-homotopy and `circleComplex` is not
simply connected. -/
theorem const_circleComplex_pointComplex_sharpness :
    let π := OneSkeletonMap.const circleComplex pointComplex ()
    pointComplex.IsSimplyConnected ∧
      (∀ c : pointComplex.graph.V,
        (∃ m : circleComplex.graph.V, π.mapV m = c) ∧
        ∀ {m₁ m₂ : circleComplex.graph.V}, π.mapV m₁ = c → π.mapV m₂ = c →
          ∃ p : circleComplex.graph.Path m₁ m₂, π.IsVerticalPath p) ∧
      (∀ b : pointComplex.graph.E, ∃ e : circleComplex.graph.E, π.mapE e = some b) ∧
      (∀ {b : pointComplex.graph.E} {e₁ e₂ : circleComplex.graph.E},
        π.mapE e₁ = some b → π.mapE e₂ = some b →
        ∃ (v₁ : circleComplex.graph.Path (circleComplex.graph.src e₁) (circleComplex.graph.src e₂))
          (v₂ : circleComplex.graph.Path (circleComplex.graph.tgt e₁) (circleComplex.graph.tgt e₂)),
          π.IsVerticalPath v₁ ∧ π.IsVerticalPath v₂ ∧
          circleComplex.PathHomotopic ((circleComplex.dartPath e₁ rfl rfl).comp v₂)
            (v₁.comp (circleComplex.dartPath e₂ rfl rfl))) ∧
      (∀ f : pointComplex.Face,
        ∃ (m : circleComplex.graph.V) (hm : π.mapV m = pointComplex.faceBase f)
          (p : circleComplex.graph.Path m m),
          (π.mapPath p).cast hm hm = pointComplex.faceBoundary f ∧
            circleComplex.PathHomotopic p .nil) ∧
      ¬ circleComplex.IsSimplyConnected := by
  refine ⟨isSimplyConnected_pointComplex, ?_, fun b ↦ b.elim, fun {b} ↦ b.elim,
    fun f ↦ f.elim, not_isSimplyConnected_circleComplex⟩
  rintro ⟨⟩; obtain ⟨m₀⟩ := isPathConnected_circleComplex.1
  refine ⟨⟨m₀, rfl⟩, fun {m₁ m₂} _ _ ↦ ?_⟩
  obtain ⟨p⟩ := isPathConnected_circleComplex.2 m₁ m₂
  exact ⟨p, OneSkeletonMap.isVerticalPath_const circleComplex pointComplex () p⟩

/-- Sharpness of face-boundary lifting: `circleToDigon : OneSkeletonMap circleComplex digonComplex`
satisfies base simple connectivity, singleton path-connected fibers, vertical-loop null-homotopy,
dart surjectivity, and lift-comparison square homotopy, yet fails face-boundary lifting and
`circleComplex` is not simply connected. -/
theorem circleToDigon_sharpness :
    digonComplex.IsSimplyConnected ∧
      (∀ c : digonComplex.graph.V,
        (∃ m : circleComplex.graph.V, circleToDigon.mapV m = c) ∧
        ∀ {m₁ m₂ : circleComplex.graph.V},
          circleToDigon.mapV m₁ = c → circleToDigon.mapV m₂ = c →
          ∃ p : circleComplex.graph.Path m₁ m₂, circleToDigon.IsVerticalPath p) ∧
      (∀ {m : circleComplex.graph.V} (p : circleComplex.graph.Path m m),
        circleToDigon.IsVerticalPath p → circleComplex.PathHomotopic p .nil) ∧
      (∀ b : digonComplex.graph.E, ∃ e : circleComplex.graph.E, circleToDigon.mapE e = some b) ∧
      (∀ {b : digonComplex.graph.E} {e₁ e₂ : circleComplex.graph.E},
        circleToDigon.mapE e₁ = some b → circleToDigon.mapE e₂ = some b →
        ∃ (v₁ : circleComplex.graph.Path (circleComplex.graph.src e₁) (circleComplex.graph.src e₂))
          (v₂ : circleComplex.graph.Path (circleComplex.graph.tgt e₁) (circleComplex.graph.tgt e₂)),
          circleToDigon.IsVerticalPath v₁ ∧ circleToDigon.IsVerticalPath v₂ ∧
          circleComplex.PathHomotopic ((circleComplex.dartPath e₁ rfl rfl).comp v₂)
            (v₁.comp (circleComplex.dartPath e₂ rfl rfl))) ∧
      ¬ circleComplex.IsSimplyConnected := by
  refine ⟨isSimplyConnected_digonComplex, ?_, ?_, fun b ↦ ⟨b, rfl⟩, ?_,
    not_isSimplyConnected_circleComplex⟩
  · intro c; refine ⟨⟨c, rfl⟩, fun {m₁ m₂} h₁ h₂ ↦ ?_⟩
    obtain rfl : m₁ = m₂ := h₁.trans h₂.symm; exact ⟨.nil, circleToDigon.isVerticalPath_nil m₁⟩
  · intro m p hp; cases p with
    | nil => exact .refl .nil
    | cons _ e =>
        have h := (circleToDigon.isVerticalPath_iff _).mp hp e.val (by simp)
        cases h
  · intro b e₁ e₂ he₁ he₂; obtain rfl : e₁ = e₂ := Option.some.inj (he₁.trans he₂.symm)
    exact ⟨.nil, .nil, circleToDigon.isVerticalPath_nil _, circleToDigon.isVerticalPath_nil _, by
      simpa only [Quiver.Path.comp_nil, Quiver.Path.nil_comp] using PathHomotopic.refl _⟩

end Sharpness

end TauCeti.PolygonalComplex
