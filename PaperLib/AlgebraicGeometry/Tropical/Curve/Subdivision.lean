module

public import PaperLib.AlgebraicGeometry.Tropical.Curve.ChipFiring
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.MetricSpace.Basic

/-!
# Model Subdivisions and Morphism Criterion for Tropical Curves

Subdivision constructions for abstract tropical curves and a morphism criterion via pullbacks of
injective local lattice isometries:

1. **Bounded-edge and ray subdivisions**: `subdivideEdgeModel` (lifting
   `MetricGraph.subdivideEdge` to `TropicalCurve`) and `subdivideRayModel` (splitting a ray at a
   positive threshold `R > 0` into a bounded edge of length `R` and a shifted ray), together with
   their end-compactification homeomorphisms, `IsModelOf` witnesses, and looplessness preservation.
2. **Batch loopless subdivisions**: `exists_loopless_subdivision_containing`, showing that every
   tropical curve admits a `Fin`-indexed loopless model in which any prescribed finite set of finite
   points (together with all original vertices) becomes part of the vertex set, yielding
   unconditional identity morphisms and isomorphisms `isMorphism_id` and `isIso_id`.
3. **Morphism criterion**: `isMorphism_of_comp_localLatticeIsometry`, proving that a continuous map
   `φ : Γ₂.ExtPoint → Γ₁.ExtPoint` preserving finite points is a tropical curve morphism whenever
   its composition with an injective local lattice isometry `θ₁ : Γ₁.graph.Point → Fin n → ℝ` has
   piecewise integral-affine coordinates on `Γ₂`.

## Main declarations
- `TropicalCurve.subdivideEdgeModel`, `TropicalCurve.subdivideEdgeModel_graph`,
  `TropicalCurve.subdivideEdgeHomeomorph`,
  `TropicalCurve.subdivideEdgeHomeomorph_finite_vertex_none`,
  `TropicalCurve.subdivideEdgeHomeomorph_finite_vertex_some`,
  `TropicalCurve.subdivideEdgeHomeomorph_infty`, `TropicalCurve.isModelOf_subdivideEdgeModel`,
  `TropicalCurve.isLoopless_subdivideEdgeModel`
- `TropicalCurve.subdivideRayModel`, `TropicalCurve.subdivideRayHomeomorph`,
  `TropicalCurve.subdivideRayHomeomorph_finite_vertex_none`,
  `TropicalCurve.subdivideRayHomeomorph_finite_vertex_some`,
  `TropicalCurve.subdivideRayHomeomorph_infty`, `TropicalCurve.isModelOf_subdivideRayModel`,
  `TropicalCurve.isLoopless_subdivideRayModel`
- `TropicalCurve.exists_loopless_subdivision_containing`, `TropicalCurve.isMorphism_id`,
  `TropicalCurve.isIso_id`
- `TropicalCurve.isMorphism_of_comp_localLatticeIsometry`

## References

* JuAe Song, *Congruences on tropical rational function semifields and tropical curves*,
  arXiv:2305.04204 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology

namespace AlgebraicGeometry.Tropical.TropicalCurve

/-! ### 1. Bounded-Edge and Ray Model Subdivisions -/

section EdgeAndRaySubdivision

variable {V BEdge Ray : Type*}

private noncomputable def extHomeomorphOfIso {V₁ B₁ R₁ V₂ B₂ R₂ : Type*}
    {Γ₁ : TropicalCurve V₁ B₁ R₁} {Γ₂ : TropicalCurve V₂ B₂ R₂}
    (f : Γ₁.graph.Point ≃ᵢ Γ₂.graph.Point) (eR : R₁ ≃ R₂)
    (hray : ∀ r : R₁, ∃ c : ℝ, 0 ≤ c ∧
      ∀ t ≥ 0, f (Γ₁.graph.rayMap r t) = Γ₂.graph.rayMap (eR r) (c + t)) :
    Γ₁.ExtPoint ≃ₜ Γ₂.ExtPoint where
  toFun | .finite x => .finite (f x) | .infty r => .infty (eR r)
  invFun | .finite y => .finite (f.symm y) | .infty r => .infty (eR.symm r)
  left_inv
    | .finite x => congrArg _ (f.symm_apply_apply x)
    | .infty r => congrArg _ (eR.symm_apply_apply r)
  right_inv
    | .finite y => congrArg _ (f.apply_symm_apply y)
    | .infty r => congrArg _ (eR.apply_symm_apply r)
  continuous_toFun := continuous_def.mpr fun U hU ↦ (Γ₁.isOpen_extPoint_iff _).mpr
    ⟨f.continuous.isOpen_preimage _ ((Γ₂.isOpen_extPoint_iff U).mp hU).1, fun r hr ↦ by
      obtain ⟨M, hM, htail⟩ := ((Γ₂.isOpen_extPoint_iff U).mp hU).2 (eR r) hr
      obtain ⟨c, hc, hrc⟩ := hray r
      refine ⟨M, hM, fun t ht ↦ ?_⟩
      change ExtPoint.finite (f (Γ₁.graph.rayMap r t)) ∈ U
      rw [hrc t (lt_trans hM ht).le]; exact htail (c + t) (by linarith)⟩
  continuous_invFun := continuous_def.mpr fun U hU ↦ (Γ₂.isOpen_extPoint_iff _).mpr
    ⟨f.symm.continuous.isOpen_preimage _ ((Γ₁.isOpen_extPoint_iff U).mp hU).1, fun r hr ↦ by
      obtain ⟨M, hM, htail⟩ := ((Γ₁.isOpen_extPoint_iff U).mp hU).2 (eR.symm r) hr
      obtain ⟨c, hc, hrc⟩ := hray (eR.symm r)
      refine ⟨c + M, by linarith, fun t ht ↦ ?_⟩
      change ExtPoint.finite (f.symm (Γ₂.graph.rayMap r t)) ∈ U
      have h1 := hrc (t - c) (by linarith)
      rw [eR.apply_symm_apply, show c + (t - c) = t by ring] at h1
      rw [← h1, f.symm_apply_apply]; exact htail (t - c) (by linarith)⟩

/-- Subdivide a bounded edge `e₀` of a tropical curve `Γ` at an interior coordinate
`t₀ ∈ (0, edgeLen e₀)`. -/
def subdivideEdgeModel (Γ : TropicalCurve V BEdge Ray) (e₀ : BEdge) (t₀ : ℝ)
    (ht₀ : t₀ ∈ Set.Ioo 0 (Γ.graph.edgeLen e₀)) :
    TropicalCurve (Option V) (MetricGraph.SubdivideEdgeIdx e₀) Ray where
  graph := Γ.graph.subdivideEdge e₀ t₀ ht₀
  finiteV := have := Γ.finiteV; inferInstance
  finiteBEdge := have := Γ.finiteBEdge; inferInstance
  finiteRay := Γ.finiteRay
  isConnected := MetricGraph.isConnected_subdivideEdge Γ.graph e₀ t₀ ht₀
    Γ.isConnected.isPreconnected

@[simp]
lemma subdivideEdgeModel_graph (Γ : TropicalCurve V BEdge Ray) (e₀ : BEdge) (t₀ : ℝ)
    (ht₀ : t₀ ∈ Set.Ioo 0 (Γ.graph.edgeLen e₀)) :
    (Γ.subdivideEdgeModel e₀ t₀ ht₀).graph = Γ.graph.subdivideEdge e₀ t₀ ht₀ := by rfl

private noncomputable def subdivideEdgeIso (Γ : TropicalCurve V BEdge Ray) (e₀ : BEdge) (t₀ : ℝ)
    (ht₀ : t₀ ∈ Set.Ioo 0 (Γ.graph.edgeLen e₀)) :
    (Γ.subdivideEdgeModel e₀ t₀ ht₀).graph.Point ≃ᵢ Γ.graph.Point :=
  Γ.graph.subdivideEdgeIsometryEquiv e₀ t₀ ht₀

/-- End-compactification homeomorphism induced by subdividing bounded edge `e₀` at `t₀`. -/
noncomputable def subdivideEdgeHomeomorph (Γ : TropicalCurve V BEdge Ray) (e₀ : BEdge) (t₀ : ℝ)
    (ht₀ : t₀ ∈ Set.Ioo 0 (Γ.graph.edgeLen e₀)) :
    (Γ.subdivideEdgeModel e₀ t₀ ht₀).ExtPoint ≃ₜ Γ.ExtPoint :=
  extHomeomorphOfIso (subdivideEdgeIso Γ e₀ t₀ ht₀) (Equiv.refl Ray) fun r ↦
    ⟨0, le_rfl, fun t _ ↦ by rw [zero_add]; exact Γ.graph.subdivideEdgeFun_rayMap e₀ t₀ ht₀ r t⟩

@[simp]
lemma subdivideEdgeHomeomorph_finite_vertex_none (Γ : TropicalCurve V BEdge Ray) (e₀ : BEdge)
    (t₀ : ℝ) (ht₀ : t₀ ∈ Set.Ioo 0 (Γ.graph.edgeLen e₀)) :
    Γ.subdivideEdgeHomeomorph e₀ t₀ ht₀ (.finite (.vertex none)) =
      .finite (.edge e₀ ⟨t₀, ht₀⟩) := by rfl

@[simp]
lemma subdivideEdgeHomeomorph_finite_vertex_some (Γ : TropicalCurve V BEdge Ray) (e₀ : BEdge)
    (t₀ : ℝ) (ht₀ : t₀ ∈ Set.Ioo 0 (Γ.graph.edgeLen e₀)) (v : V) :
    Γ.subdivideEdgeHomeomorph e₀ t₀ ht₀ (.finite (.vertex (some v))) = .finite (.vertex v) := by
  rfl

@[simp]
lemma subdivideEdgeHomeomorph_infty (Γ : TropicalCurve V BEdge Ray) (e₀ : BEdge) (t₀ : ℝ)
    (ht₀ : t₀ ∈ Set.Ioo 0 (Γ.graph.edgeLen e₀)) (r : Ray) :
    Γ.subdivideEdgeHomeomorph e₀ t₀ ht₀ (.infty r) = .infty r := by rfl

/-- Bounded-edge subdivision produces a model of `Γ`. -/
theorem isModelOf_subdivideEdgeModel (Γ : TropicalCurve V BEdge Ray) (e₀ : BEdge) (t₀ : ℝ)
    (ht₀ : t₀ ∈ Set.Ioo 0 (Γ.graph.edgeLen e₀)) :
    (Γ.subdivideEdgeModel e₀ t₀ ht₀).IsModelOf Γ (Γ.subdivideEdgeHomeomorph e₀ t₀ ht₀) := by
  rw [isModelOf_iff]; exact ⟨subdivideEdgeIso Γ e₀ t₀ ht₀, fun _ ↦ rfl⟩

/-- Subdividing a bounded edge of a loopless tropical curve yields a loopless tropical curve. -/
theorem isLoopless_subdivideEdgeModel (Γ : TropicalCurve V BEdge Ray) (e₀ : BEdge) (t₀ : ℝ)
    (ht₀ : t₀ ∈ Set.Ioo 0 (Γ.graph.edgeLen e₀)) (hL : Γ.IsLoopless) :
    (Γ.subdivideEdgeModel e₀ t₀ ht₀).IsLoopless := by
  rw [isLoopless_iff] at hL ⊢
  intro b; rcases b with ⟨e, _⟩ | (false | true)
  · intro h; exact hL e (Option.some.inj h)
  · simp [subdivideEdgeModel]
  · simp [subdivideEdgeModel]

/-! #### Ray Subdivision -/

private noncomputable def subdivideRayGraph (G : MetricGraph V BEdge Ray) (r₀ : Ray) (R : ℝ)
    (hR : 0 < R) : MetricGraph (Option V) (Option BEdge) Ray where
  src | none => some (G.rayOrigin r₀) | some e => some (G.src e)
  tgt | none => none | some e => some (G.tgt e)
  edgeLenPos | none => ⟨R, hR⟩ | some e => G.edgeLenPos e
  rayOrigin r := by classical exact if r = r₀ then none else some (G.rayOrigin r)

private noncomputable def walkSubdivideRay (G : MetricGraph V BEdge Ray) (r₀ : Ray) (R : ℝ)
    (hR : 0 < R) {u₁ u₂ : V} :
    G.Walk u₁ u₂ → (subdivideRayGraph G r₀ R hR).Walk (some u₁) (some u₂)
  | .nil u => .nil (some u)
  | .consFwd e hs ht p =>
    .consFwd (some e) (congrArg some hs) (congrArg some ht) (walkSubdivideRay G r₀ R hR p)
  | .consBwd e ht hs p =>
    .consBwd (some e) (congrArg some ht) (congrArg some hs) (walkSubdivideRay G r₀ R hR p)

private lemma isConnected_subdivideRayGraph (G : MetricGraph V BEdge Ray) (r₀ : Ray) (R : ℝ)
    (hR : 0 < R) (hG : G.IsPreconnected) : (subdivideRayGraph G r₀ R hR).IsConnected := by
  refine ⟨⟨none⟩, fun x y ↦ ?_⟩
  have toNone : ∀ z : Option V, Nonempty ((subdivideRayGraph G r₀ R hR).Walk z none)
    | none => ⟨.nil none⟩
    | some u => let ⟨p⟩ := hG u (G.rayOrigin r₀)
      ⟨(walkSubdivideRay G r₀ R hR p).append (.consFwd none rfl rfl (.nil none))⟩
  obtain ⟨px⟩ := toNone x; obtain ⟨py⟩ := toNone y; exact ⟨px.append py.reverse⟩

private local instance instFactIsPreconnectedSubdivideRayGraph (G : MetricGraph V BEdge Ray)
    [Fact G.IsPreconnected] (r₀ : Ray) (R : ℝ) (hR : 0 < R) :
    Fact (subdivideRayGraph G r₀ R hR).IsPreconnected :=
  ⟨(isConnected_subdivideRayGraph G r₀ R hR Fact.out).isPreconnected⟩

private noncomputable def subdivideRayFun (G : MetricGraph V BEdge Ray) (r₀ : Ray) (R : ℝ)
    (hR : 0 < R) : (subdivideRayGraph G r₀ R hR).Point → G.Point
  | .vertex none => .ray r₀ ⟨R, hR⟩
  | .vertex (some v) => .vertex v
  | .edge none s => .ray r₀ ⟨s.val, s.property.1⟩
  | .edge (some e) s => .edge e s
  | .ray r s => by
    classical
    exact if r = r₀ then .ray r₀ ⟨R + s.val, add_pos hR s.property⟩ else .ray r s

private noncomputable def subdivideRayInv (G : MetricGraph V BEdge Ray) (r₀ : Ray) (R : ℝ)
    (hR : 0 < R) : G.Point → (subdivideRayGraph G r₀ R hR).Point
  | .vertex v => .vertex (some v)
  | .edge e s => .edge (some e) s
  | .ray r s => by
    classical
    exact if r = r₀ then
      if hlt : s.val < R then .edge none ⟨s.val, s.property, hlt⟩
      else if hgt : R < s.val then .ray r₀ ⟨s.val - R, sub_pos.mpr hgt⟩
      else .vertex none
    else .ray r s

private lemma subdivideRayInv_left_inv (G : MetricGraph V BEdge Ray) (r₀ : Ray) (R : ℝ)
    (hR : 0 < R) (x : (subdivideRayGraph G r₀ R hR).Point) :
    subdivideRayInv G r₀ R hR (subdivideRayFun G r₀ R hR x) = x := by
  classical
  cases x with
  | vertex o => cases o with | none => simp [subdivideRayFun, subdivideRayInv] | some _ => rfl
  | edge e s =>
    cases e with
    | none => have hs : s.val < R := s.property.2; simp [subdivideRayFun, subdivideRayInv, hs]
    | some _ => rfl
  | ray r s =>
    by_cases hr : r = r₀
    · subst r; have hs0 : (0 : ℝ) < s.val := s.property; have hgt : R < R + s.val := by linarith
      have hnot : ¬ R + s.val < R := not_lt.mpr hgt.le
      simp only [subdivideRayFun, subdivideRayInv, ↓reduceIte, hnot, ↓reduceDIte, hgt]
      exact congrArg _ (Subtype.ext (by ring))
    · simp [subdivideRayFun, subdivideRayInv, hr]

private lemma subdivideRayInv_right_inv (G : MetricGraph V BEdge Ray) (r₀ : Ray) (R : ℝ)
    (hR : 0 < R) (x : G.Point) :
    subdivideRayFun G r₀ R hR (subdivideRayInv G r₀ R hR x) = x := by
  classical
  cases x with
  | vertex _ | edge _ _ => rfl
  | ray r s =>
    by_cases hr : r = r₀
    · subst r; by_cases hlt : s.val < R
      · simp [subdivideRayInv, subdivideRayFun, hlt]
      · by_cases hgt : R < s.val
        · simp only [subdivideRayInv, ↓reduceIte, hlt, ↓reduceDIte, hgt, subdivideRayFun]
          exact congrArg _ (Subtype.ext (by ring))
        · simp only [subdivideRayInv, ↓reduceIte, hlt, ↓reduceDIte, hgt, subdivideRayFun]
          exact congrArg _ (Subtype.ext (le_antisymm (le_of_not_gt hgt) (le_of_not_gt hlt)).symm)
    · simp [subdivideRayInv, subdivideRayFun, hr]

private lemma subdivideRayFun_edgeMap_some (G : MetricGraph V BEdge Ray) (r₀ : Ray) (R : ℝ)
    (hR : 0 < R) (e : BEdge) (s : ℝ) :
    subdivideRayFun G r₀ R hR ((subdivideRayGraph G r₀ R hR).edgeMap (some e) s) =
      G.edgeMap e s := by
  set S := subdivideRayGraph G r₀ R hR
  by_cases hs0 : s ≤ 0
  · rw [S.edgeMap_of_le_zero (some e) hs0, G.edgeMap_of_le_zero e hs0]; rfl
  · by_cases hsL : G.edgeLen e ≤ s
    · rw [S.edgeMap_of_ge_edgeLen (some e) hsL, G.edgeMap_of_ge_edgeLen e hsL]; rfl
    · have hs : s ∈ Set.Ioo 0 (G.edgeLen e) := ⟨not_le.mp hs0, not_le.mp hsL⟩
      rw [S.edgeMap_of_mem_Ioo (some e) hs, G.edgeMap_of_mem_Ioo e hs]; rfl

private lemma subdivideRayFun_edgeMap_none (G : MetricGraph V BEdge Ray) (r₀ : Ray) (R : ℝ)
    (hR : 0 < R) {s : ℝ} (hs : s ∈ Set.Icc 0 R) :
    subdivideRayFun G r₀ R hR ((subdivideRayGraph G r₀ R hR).edgeMap none s) = G.rayMap r₀ s := by
  set S := subdivideRayGraph G r₀ R hR
  rcases eq_or_lt_of_le hs.1 with rfl | hs0
  · rw [S.edgeMap_zero none, G.rayMap_zero r₀]; rfl
  · rcases eq_or_lt_of_le hs.2 with rfl | hsR
    · rw [S.edgeMap_of_ge_edgeLen none (le_refl s), G.rayMap_of_pos r₀ hR]; rfl
    · rw [S.edgeMap_of_mem_Ioo none ⟨hs0, hsR⟩, G.rayMap_of_pos r₀ hs0]; rfl

private lemma subdivideRayFun_rayMap_self (G : MetricGraph V BEdge Ray) (r₀ : Ray) (R : ℝ)
    (hR : 0 < R) {s : ℝ} (hs : 0 ≤ s) :
    subdivideRayFun G r₀ R hR ((subdivideRayGraph G r₀ R hR).rayMap r₀ s) =
      G.rayMap r₀ (R + s) := by
  classical
  set S := subdivideRayGraph G r₀ R hR
  rcases eq_or_lt_of_le hs with rfl | hs0
  · rw [add_zero, S.rayMap_zero r₀, G.rayMap_of_pos r₀ hR]
    simp [S, subdivideRayGraph, subdivideRayFun]
  · rw [S.rayMap_of_pos r₀ hs0, G.rayMap_of_pos r₀ (add_pos hR hs0)]; simp [subdivideRayFun]

private lemma subdivideRayFun_rayMap_ne (G : MetricGraph V BEdge Ray) (r₀ : Ray) (R : ℝ)
    (hR : 0 < R) {r : Ray} (hr : r ≠ r₀) (s : ℝ) :
    subdivideRayFun G r₀ R hR ((subdivideRayGraph G r₀ R hR).rayMap r s) = G.rayMap r s := by
  classical
  set S := subdivideRayGraph G r₀ R hR
  by_cases hs0 : s ≤ 0
  · rw [S.rayMap_of_le_zero r hs0, G.rayMap_of_le_zero r hs0]
    simp [S, subdivideRayGraph, subdivideRayFun, hr]
  · rw [S.rayMap_of_pos r (not_le.mp hs0), G.rayMap_of_pos r (not_le.mp hs0)]
    simp [subdivideRayFun, hr]

private lemma dist_map_le_of_edge_ray_lip {V₁ E₁ R₁ V₂ E₂ R₂ : Type*}
    {G : MetricGraph V₁ E₁ R₁} {H : MetricGraph V₂ E₂ R₂}
    [Fact G.IsPreconnected] [Fact H.IsPreconnected] (f : G.Point → H.Point)
    (hE : ∀ e, ∀ s ∈ Set.Icc 0 (G.edgeLen e), ∀ t ∈ Set.Icc 0 (G.edgeLen e),
      dist (f (G.edgeMap e s)) (f (G.edgeMap e t)) ≤ |t - s|)
    (hR : ∀ r, ∀ s ≥ 0, ∀ t ≥ 0, dist (f (G.rayMap r s)) (f (G.rayMap r t)) ≤ |t - s|)
    (x y : G.Point) : dist (f x) (f y) ≤ dist x y := by
  have h := G.abs_sub_le_dist_of_edge_ray_lipschitz (f := fun z ↦ dist (f x) (f z))
    (fun e s hs t ht ↦ by
      rw [dist_comm (f x) (f (G.edgeMap e t)), dist_comm (f x) (f (G.edgeMap e s))]
      exact ((abs_dist_sub_le _ _ (f x)).trans_eq (dist_comm _ _)).trans (hE e s hs t ht))
    (fun r s hs t ht ↦ by
      rw [dist_comm (f x) (f (G.rayMap r t)), dist_comm (f x) (f (G.rayMap r s))]
      exact ((abs_dist_sub_le _ _ (f x)).trans_eq (dist_comm _ _)).trans (hR r s hs t ht)) x y
  simpa [dist_self, abs_of_nonneg dist_nonneg] using h

private noncomputable def subdivideRayIsometryEquiv (G : MetricGraph V BEdge Ray)
    [Fact G.IsPreconnected] (r₀ : Ray) (R : ℝ) (hR : 0 < R) :
    (subdivideRayGraph G r₀ R hR).Point ≃ᵢ G.Point := by
  classical
  let S := subdivideRayGraph G r₀ R hR
  have hinv_e : ∀ e s, subdivideRayInv G r₀ R hR (G.edgeMap e s) = S.edgeMap (some e) s :=
    fun e s ↦ by rw [← subdivideRayFun_edgeMap_some G r₀ R hR e s, subdivideRayInv_left_inv]
  have hinv_ne : ∀ r, r ≠ r₀ → ∀ s, subdivideRayInv G r₀ R hR (G.rayMap r s) = S.rayMap r s :=
    fun r hr s ↦ by rw [← subdivideRayFun_rayMap_ne G r₀ R hR hr s, subdivideRayInv_left_inv]
  have hinv_L : ∀ s ∈ Set.Icc 0 R, subdivideRayInv G r₀ R hR (G.rayMap r₀ s) = S.edgeMap none s :=
    fun s hs ↦ by rw [← subdivideRayFun_edgeMap_none G r₀ R hR hs, subdivideRayInv_left_inv]
  have hinv_R : ∀ s, R ≤ s → subdivideRayInv G r₀ R hR (G.rayMap r₀ s) = S.rayMap r₀ (s - R) :=
    fun s hs ↦ by
      have h := subdivideRayFun_rayMap_self G r₀ R hR (sub_nonneg.mpr hs)
      rw [show R + (s - R) = s by ring] at h; rw [← h, subdivideRayInv_left_inv]
  have hcross : ∀ a b, a ∈ Set.Icc 0 R → R ≤ b →
      dist (S.edgeMap none a) (S.rayMap r₀ (b - R)) ≤ b - a := fun a b ha hb ↦ by
    have h1 : S.edgeMap none R = .vertex none := S.edgeMap_edgeLen none
    have h2 : S.rayMap r₀ 0 = .vertex none := by rw [S.rayMap_zero r₀]; simp [S, subdivideRayGraph]
    have htri := (dist_triangle (S.edgeMap none a) (.vertex none) (S.rayMap r₀ (b - R))).trans
      (add_le_add (h1 ▸ S.dist_edgeMap_le none a R) (h2 ▸ S.dist_rayMap_le r₀ 0 (b - R)))
    rw [sub_zero, abs_of_nonneg (sub_nonneg.mpr ha.2), abs_of_nonneg (sub_nonneg.mpr hb)] at htri
    linarith
  have hfun_le := dist_map_le_of_edge_ray_lip (subdivideRayFun G r₀ R hR)
    (fun e s hs t ht ↦ by cases e with
      | none => rw [subdivideRayFun_edgeMap_none G r₀ R hR hs,
          subdivideRayFun_edgeMap_none G r₀ R hR ht]; exact G.dist_rayMap_le r₀ s t
      | some e' =>
          rw [subdivideRayFun_edgeMap_some, subdivideRayFun_edgeMap_some]
          exact G.dist_edgeMap_le e' s t)
    (fun r s hs t ht ↦ by
      by_cases hr : r = r₀
      · subst r; rw [subdivideRayFun_rayMap_self G r₀ R hR hs,
          subdivideRayFun_rayMap_self G r₀ R hR ht]
        exact (G.dist_rayMap_le r₀ (R + s) (R + t)).trans_eq (by ring_nf)
      · rw [subdivideRayFun_rayMap_ne G r₀ R hR hr, subdivideRayFun_rayMap_ne G r₀ R hR hr]
        exact G.dist_rayMap_le r s t)
  have hinv_le := dist_map_le_of_edge_ray_lip (subdivideRayInv G r₀ R hR)
    (fun e s _ t _ ↦ by rw [hinv_e, hinv_e]; exact S.dist_edgeMap_le (some e) s t)
    (fun r s hs t ht ↦ by
      by_cases hr : r = r₀
      · subst r; rcases le_total s R with hsR | hRs <;> rcases le_total t R with htR | hRt
        · rw [hinv_L s ⟨hs, hsR⟩, hinv_L t ⟨ht, htR⟩]; exact S.dist_edgeMap_le none s t
        · rw [hinv_L s ⟨hs, hsR⟩, hinv_R t hRt]
          exact (hcross s t ⟨hs, hsR⟩ hRt).trans (le_abs_self _)
        · rw [dist_comm, hinv_L t ⟨ht, htR⟩, hinv_R s hRs]
          exact (hcross t s ⟨ht, htR⟩ hRs).trans ((le_abs_self _).trans_eq (abs_sub_comm s t))
        · rw [hinv_R s hRs, hinv_R t hRt]
          exact (S.dist_rayMap_le r₀ (s - R) (t - R)).trans_eq (by ring_nf)
      · rw [hinv_ne r hr, hinv_ne r hr]; exact S.dist_rayMap_le r s t)
  exact ⟨⟨subdivideRayFun G r₀ R hR, subdivideRayInv G r₀ R hR, subdivideRayInv_left_inv G r₀ R hR,
      subdivideRayInv_right_inv G r₀ R hR⟩,
    Isometry.of_dist_eq fun x y ↦ le_antisymm (hfun_le x y) <| by
      have h := hinv_le (subdivideRayFun G r₀ R hR x) (subdivideRayFun G r₀ R hR y)
      rwa [subdivideRayInv_left_inv, subdivideRayInv_left_inv] at h⟩

/-- Subdivide a ray `r₀` of a tropical curve `Γ` at coordinate `R > 0`, replacing the initial
segment `[0, R]` with a bounded edge from `rayOrigin r₀` to the new vertex `none` and starting the
ray `r₀` at `none`. -/
noncomputable def subdivideRayModel (Γ : TropicalCurve V BEdge Ray) (r₀ : Ray) (R : ℝ)
    (hR : 0 < R) : TropicalCurve (Option V) (Option BEdge) Ray where
  graph := subdivideRayGraph Γ.graph r₀ R hR
  finiteV := have := Γ.finiteV; inferInstance
  finiteBEdge := have := Γ.finiteBEdge; inferInstance
  finiteRay := Γ.finiteRay
  isConnected := isConnected_subdivideRayGraph Γ.graph r₀ R hR Γ.isConnected.isPreconnected

private noncomputable def subdivideRayIso (Γ : TropicalCurve V BEdge Ray) (r₀ : Ray) (R : ℝ)
    (hR : 0 < R) : (Γ.subdivideRayModel r₀ R hR).graph.Point ≃ᵢ Γ.graph.Point :=
  subdivideRayIsometryEquiv Γ.graph r₀ R hR

/-- End-compactification homeomorphism induced by subdividing ray `r₀` at `R > 0`. -/
noncomputable def subdivideRayHomeomorph (Γ : TropicalCurve V BEdge Ray) (r₀ : Ray) (R : ℝ)
    (hR : 0 < R) : (Γ.subdivideRayModel r₀ R hR).ExtPoint ≃ₜ Γ.ExtPoint :=
  extHomeomorphOfIso (subdivideRayIso Γ r₀ R hR) (Equiv.refl Ray) fun r ↦ by
    classical
    by_cases hr : r = r₀
    · subst r; exact ⟨R, hR.le, fun t ht ↦ subdivideRayFun_rayMap_self Γ.graph r₀ R hR ht⟩
    · exact ⟨0, le_rfl, fun t _ ↦ by
        rw [zero_add]; exact subdivideRayFun_rayMap_ne Γ.graph r₀ R hR hr t⟩

@[simp]
lemma subdivideRayHomeomorph_finite_vertex_none (Γ : TropicalCurve V BEdge Ray) (r₀ : Ray) (R : ℝ)
    (hR : 0 < R) :
    Γ.subdivideRayHomeomorph r₀ R hR (.finite (.vertex none)) = .finite (Γ.graph.rayMap r₀ R) := by
  change ExtPoint.finite (.ray r₀ ⟨R, hR⟩) = .finite (Γ.graph.rayMap r₀ R)
  rw [Γ.graph.rayMap_of_pos r₀ hR]

@[simp]
lemma subdivideRayHomeomorph_finite_vertex_some (Γ : TropicalCurve V BEdge Ray) (r₀ : Ray) (R : ℝ)
    (hR : 0 < R) (v : V) :
    Γ.subdivideRayHomeomorph r₀ R hR (.finite (.vertex (some v))) = .finite (.vertex v) := by rfl

@[simp]
lemma subdivideRayHomeomorph_infty (Γ : TropicalCurve V BEdge Ray) (r₀ : Ray) (R : ℝ)
    (hR : 0 < R) (r : Ray) :
    Γ.subdivideRayHomeomorph r₀ R hR (.infty r) = .infty r := by rfl

/-- Ray subdivision produces a model of `Γ`. -/
theorem isModelOf_subdivideRayModel (Γ : TropicalCurve V BEdge Ray) (r₀ : Ray) (R : ℝ)
    (hR : 0 < R) :
    (Γ.subdivideRayModel r₀ R hR).IsModelOf Γ (Γ.subdivideRayHomeomorph r₀ R hR) := by
  rw [isModelOf_iff]; exact ⟨subdivideRayIso Γ r₀ R hR, fun _ ↦ rfl⟩

/-- Subdividing a ray of a loopless tropical curve yields a loopless tropical curve. -/
theorem isLoopless_subdivideRayModel (Γ : TropicalCurve V BEdge Ray) (r₀ : Ray) (R : ℝ)
    (hR : 0 < R) (hL : Γ.IsLoopless) :
    (Γ.subdivideRayModel r₀ R hR).IsLoopless := by
  rw [isLoopless_iff] at hL ⊢
  intro b; cases b with
  | none => simp [subdivideRayModel, subdivideRayGraph]
  | some e => intro h; exact hL e (Option.some.inj h)

end EdgeAndRaySubdivision

/-! ### 2. Batch Loopless Subdivisions -/

section BatchSubdivision

private lemma exists_fin_model {V BEdge Ray : Type*} (Γ : TropicalCurve V BEdge Ray) :
    ∃ (nV nE nR : ℕ) (Γ' : TropicalCurve (Fin nV) (Fin nE) (Fin nR))
      (e : Γ'.ExtPoint ≃ₜ Γ.ExtPoint) (f : Γ'.graph.Point ≃ᵢ Γ.graph.Point),
      (∀ x : Γ'.graph.Point, e (.finite x) = .finite (f x)) ∧
      (Γ.IsLoopless → Γ'.IsLoopless) ∧
      (∀ v : V, ∃ v' : Fin nV, f (.vertex v') = .vertex v) ∧
      (∀ v' : Fin nV, ∃ v : V, f (.vertex v') = .vertex v) ∧
      (∀ [Fintype BEdge] [DecidableEq V],
        (Finset.univ.filter fun b : Fin nE ↦ Γ'.graph.src b = Γ'.graph.tgt b).card =
        (Finset.univ.filter fun b : BEdge ↦ Γ.graph.src b = Γ.graph.tgt b).card) := by
  have := Γ.finiteV; have := Γ.finiteBEdge; have := Γ.finiteRay
  obtain ⟨nV, ⟨eV⟩⟩ := Finite.exists_equiv_fin V; obtain ⟨nE, ⟨eE⟩⟩ := Finite.exists_equiv_fin BEdge
  obtain ⟨nR, ⟨eR⟩⟩ := Finite.exists_equiv_fin Ray
  let G' : MetricGraph (Fin nV) (Fin nE) (Fin nR) :=
    MetricGraph.ofEdgeLen (fun b ↦ eV (Γ.graph.src (eE.symm b)))
      (fun b ↦ eV (Γ.graph.tgt (eE.symm b))) (fun b ↦ Γ.graph.edgeLen (eE.symm b))
      (fun b ↦ Γ.graph.edgeLen_pos (eE.symm b)) (fun r ↦ eV (Γ.graph.rayOrigin (eR.symm r)))
  let φ : G'.CombIso Γ.graph := ⟨eV.symm, eE.symm, eR.symm, fun _ ↦ by simp [G'],
    fun _ ↦ by simp [G'], fun _ ↦ by simp [G']⟩
  let Γ' : TropicalCurve (Fin nV) (Fin nE) (Fin nR) :=
    ⟨G', inferInstance, inferInstance, inferInstance, φ.isConnected_iff.mpr Γ.isConnected⟩
  have : Fact G'.IsPreconnected := ⟨Γ'.isConnected.isPreconnected⟩
  let e : Γ'.ExtPoint ≃ₜ Γ.ExtPoint := extHomeomorphOfIso φ.toIsometryEquiv φ.rayEquiv fun r ↦
    ⟨0, le_rfl, fun t _ ↦ by rw [zero_add]; exact φ.toIsometryEquiv_rayMap r t⟩
  refine ⟨nV, nE, nR, Γ', e, φ.toIsometryEquiv, fun _ ↦ rfl,
    fun hL ↦ by rw [isLoopless_iff] at hL ⊢; exact fun b h ↦ hL (eE.symm b) (eV.injective h),
    fun v ↦ ⟨eV v, by simp [φ, MetricGraph.CombIso.toIsometryEquiv_vertex]⟩,
    fun v' ↦ ⟨eV.symm v', by simp [φ, MetricGraph.CombIso.toIsometryEquiv_vertex]⟩,
    Finset.card_bij (fun b _ ↦ eE.symm b)
      (fun b hb ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Γ', G'] at hb ⊢
        exact eV.injective hb)
      (fun _ _ _ _ h ↦ eE.symm.injective h)
      (fun b hb ↦ ⟨eE b, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Γ', G'] at hb ⊢
        simp [hb], eE.symm_apply_apply b⟩)⟩

private lemma exists_loopless_fin_model_aux :
    ∀ (k : ℕ) {nV nE nR : ℕ} (Γ : TropicalCurve (Fin nV) (Fin nE) (Fin nR)),
      (Finset.univ.filter fun b : Fin nE ↦ Γ.graph.src b = Γ.graph.tgt b).card ≤ k →
      ∃ (nV' nE' nR' : ℕ) (Γ' : TropicalCurve (Fin nV') (Fin nE') (Fin nR'))
        (e : Γ'.ExtPoint ≃ₜ Γ.ExtPoint) (f : Γ'.graph.Point ≃ᵢ Γ.graph.Point),
        Γ'.IsLoopless ∧ (∀ x, e (.finite x) = .finite (f x)) ∧
        (∀ v : Fin nV, ∃ v' : Fin nV', f (.vertex v') = .vertex v) := by
  intro k; induction k with
  | zero =>
    intro nV nE nR Γ hcard
    exact ⟨nV, nE, nR, Γ, Homeomorph.refl _, IsometryEquiv.refl _, (isLoopless_iff _).mpr
      fun b hb ↦ by
        have := Finset.card_pos.mpr ⟨b, (Finset.mem_filter
          (p := fun b : Fin nE ↦ Γ.graph.src b = Γ.graph.tgt b)).mpr ⟨Finset.mem_univ b, hb⟩⟩
        omega, fun _ ↦ rfl, fun v ↦ ⟨v, rfl⟩⟩
  | succ k ih =>
    intro nV nE nR Γ hcard
    by_cases hne : (Finset.univ.filter fun b : Fin nE ↦ Γ.graph.src b = Γ.graph.tgt b).Nonempty
    · obtain ⟨b₀, hb₀⟩ := hne
      have hmid : Γ.graph.edgeLen b₀ / 2 ∈ Set.Ioo 0 (Γ.graph.edgeLen b₀) :=
        ⟨half_pos (Γ.graph.edgeLen_pos b₀), half_lt_self (Γ.graph.edgeLen_pos b₀)⟩
      let Γ₁ := Γ.subdivideEdgeModel b₀ (Γ.graph.edgeLen b₀ / 2) hmid
      obtain ⟨nV₁, nE₁, nR₁, Γ₁', e₁, f₁, hf₁, _, hv₁, _, hcard₁⟩ := exists_fin_model Γ₁
      have hcard_lt : (Finset.univ.filter fun b : MetricGraph.SubdivideEdgeIdx b₀ ↦
          Γ₁.graph.src b = Γ₁.graph.tgt b).card <
          (Finset.univ.filter fun b : Fin nE ↦ Γ.graph.src b = Γ.graph.tgt b).card := by
        have hle := Finset.card_le_card_of_injOn (s := Finset.univ.filter fun
            b : MetricGraph.SubdivideEdgeIdx b₀ ↦ Γ₁.graph.src b = Γ₁.graph.tgt b)
          (t := (Finset.univ.filter fun b : Fin nE ↦ Γ.graph.src b = Γ.graph.tgt b).erase b₀)
          (fun b ↦ match b with | .inl e => e.val | .inr _ => b₀)
          (fun b hb ↦ by
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hb
            rcases b with ⟨e, he⟩ | (false | true)
            · exact Finset.mem_erase.mpr ⟨he, Finset.mem_filter.mpr
                ⟨Finset.mem_univ e, Option.some.inj hb⟩⟩
            · exact absurd hb (by simp [Γ₁, subdivideEdgeModel])
            · exact absurd hb (by simp [Γ₁, subdivideEdgeModel]))
          (fun b₁ hb₁ b₂ hb₂ heq ↦ by
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hb₁ hb₂
            rcases b₁ with ⟨e₁, _⟩ | (false | true) <;> rcases b₂ with ⟨e₂, _⟩ | (false | true)
            · exact congrArg Sum.inl (Subtype.ext heq)
            all_goals simp [Γ₁, subdivideEdgeModel] at hb₁ hb₂)
        have herase := Finset.card_erase_lt_of_mem hb₀; omega
      obtain ⟨nV₂, nE₂, nR₂, Γ₂, e₂, f₂, hL₂, hf₂, hv₂⟩ := ih Γ₁' (by have := hcard₁; omega)
      exact ⟨nV₂, nE₂, nR₂, Γ₂, (e₂.trans e₁).trans (Γ.subdivideEdgeHomeomorph b₀ _ hmid),
        (f₂.trans f₁).trans (subdivideEdgeIso Γ b₀ _ hmid), hL₂,
        fun x ↦ by change Γ.subdivideEdgeHomeomorph b₀ _ hmid (e₁ (e₂ (.finite x))) = _
                   rw [hf₂, hf₁]; rfl,
        fun v ↦ let ⟨v₁, hv₁'⟩ := hv₁ (some v); let ⟨v₂, hv₂'⟩ := hv₂ v₁
          ⟨v₂, by change subdivideEdgeIso Γ b₀ _ hmid (f₁ (f₂ (.vertex v₂))) = _
                  rw [hv₂', hv₁']; rfl⟩⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      exact ⟨nV, nE, nR, Γ, Homeomorph.refl _, IsometryEquiv.refl _, (isLoopless_iff _).mpr
        fun b hb ↦ Finset.notMem_empty b (hne ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩),
        fun _ ↦ rfl, fun v ↦ ⟨v, rfl⟩⟩

private lemma exists_subdivision_of_isLoopless {nV nE nR : ℕ}
    (Γ : TropicalCurve (Fin nV) (Fin nE) (Fin nR)) (hL : Γ.IsLoopless)
    (S : Finset Γ.graph.Point) :
    ∃ (nV' nE' nR' : ℕ) (Γ' : TropicalCurve (Fin nV') (Fin nE') (Fin nR'))
      (e : Γ'.ExtPoint ≃ₜ Γ.ExtPoint) (f : Γ'.graph.Point ≃ᵢ Γ.graph.Point),
      Γ'.IsLoopless ∧ (∀ x, e (.finite x) = .finite (f x)) ∧
      (∀ x ∈ S, ∃ v' : Fin nV', f (.vertex v') = x) ∧
      (∀ v : Fin nV, ∃ v' : Fin nV', f (.vertex v') = .vertex v) ∧
      (∀ v' : Fin nV', (∃ v : Fin nV, f (.vertex v') = .vertex v) ∨ f (.vertex v') ∈ S) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨nV, nE, nR, Γ, Homeomorph.refl _, IsometryEquiv.refl _, hL, fun _ ↦ rfl,
      fun _ h ↦ (Finset.notMem_empty _ h).elim, fun v ↦ ⟨v, rfl⟩, fun v ↦ Or.inl ⟨v, rfl⟩⟩
  | @insert x₀ S _ ih =>
    obtain ⟨nV₁, nE₁, nR₁, Γ₁, e₁, f₁, hL₁, hf₁, hS₁, hv₁, hnew₁⟩ := ih
    suffices ∀ {B₂ : Type} (Γ₂ : TropicalCurve (Option (Fin nV₁)) B₂ (Fin nR₁))
        (eS : Γ₂.ExtPoint ≃ₜ Γ₁.ExtPoint) (fS : Γ₂.graph.Point ≃ᵢ Γ₁.graph.Point),
        Γ₂.IsLoopless → (∀ x, eS (.finite x) = .finite (fS x)) →
        fS (.vertex none) = f₁.symm x₀ → (∀ v, fS (.vertex (some v)) = .vertex v) → _ by
      cases hy : f₁.symm x₀ with
      | vertex v₁ =>
        exact ⟨nV₁, nE₁, nR₁, Γ₁, e₁, f₁, hL₁, hf₁, fun x hx ↦
          (Finset.mem_insert.mp hx).elim (fun h ↦ ⟨v₁, by rw [h, ← hy, f₁.apply_symm_apply]⟩)
            (hS₁ x), hv₁, fun v' ↦ (hnew₁ v').imp id (Finset.mem_insert_of_mem ·)⟩
      | edge b₀ t₀ =>
        exact this (Γ₁.subdivideEdgeModel b₀ t₀.val t₀.property)
            (Γ₁.subdivideEdgeHomeomorph b₀ t₀.val t₀.property)
          (subdivideEdgeIso Γ₁ b₀ t₀.val t₀.property)
              (Γ₁.isLoopless_subdivideEdgeModel b₀ t₀.val t₀.property hL₁)
          (fun _ ↦ rfl) (by change .edge b₀ t₀ = f₁.symm x₀; exact hy.symm) (fun _ ↦ rfl)
      | ray r₀ t₀ =>
        exact this (Γ₁.subdivideRayModel r₀ t₀.val t₀.property)
            (Γ₁.subdivideRayHomeomorph r₀ t₀.val t₀.property)
          (subdivideRayIso Γ₁ r₀ t₀.val t₀.property)
              (Γ₁.isLoopless_subdivideRayModel r₀ t₀.val t₀.property hL₁)
          (fun _ ↦ rfl) (by change .ray r₀ t₀ = f₁.symm x₀; exact hy.symm) (fun _ ↦ rfl)
    intro B₂ Γ₂ eS fS hL₂ heS hnone hsome
    obtain ⟨nV₂, nE₂, nR₂, Γ₂', e₂, f₂, hf₂, hL₂_imp, hv₂, hv₂_back, _⟩ := exists_fin_model Γ₂
    refine ⟨nV₂, nE₂, nR₂, Γ₂', (e₂.trans eS).trans e₁, (f₂.trans fS).trans f₁, hL₂_imp hL₂,
      fun x ↦ by simp [hf₂, heS, hf₁], fun x hx ↦ ?_, fun v ↦ ?_, fun v' ↦ ?_⟩
    · rcases Finset.mem_insert.mp hx with hx0 | hxS
      · exact let ⟨v', hv'⟩ := hv₂ none; ⟨v', by simp [hv', hnone, hx0]⟩
      · exact let ⟨v₁, hv₁'⟩ := hS₁ x hxS; let ⟨v', hv'⟩ := hv₂ (some v₁)
              ⟨v', by simp [hv', hsome, hv₁']⟩
    · obtain ⟨v₁, hv₁'⟩ := hv₁ v; obtain ⟨v', hv'⟩ := hv₂ (some v₁)
      exact ⟨v', by simp [hv', hsome, hv₁']⟩
    · obtain ⟨none | v₁, ho⟩ := hv₂_back v'
      · exact Or.inr (by simp [ho, hnone])
      · rw [show ((f₂.trans fS).trans f₁) (.vertex v') = f₁ (.vertex v₁) by simp [ho, hsome]]
        exact (hnew₁ v₁).imp id (Finset.mem_insert_of_mem ·)

/-- Every tropical curve `Γ` admits a `Fin`-indexed loopless model `Γ'` via `(e, f)` such that
every point of a prescribed finite set `S` and every original vertex of `Γ` becomes a vertex of
`Γ'` under `f`. -/
theorem exists_loopless_subdivision_containing {V BEdge Ray : Type*}
    (Γ : TropicalCurve V BEdge Ray) (S : Finset Γ.graph.Point) :
    ∃ (nV nE nR : ℕ) (Γ' : TropicalCurve (Fin nV) (Fin nE) (Fin nR))
      (e : Γ'.ExtPoint ≃ₜ Γ.ExtPoint) (f : Γ'.graph.Point ≃ᵢ Γ.graph.Point),
      Γ'.IsLoopless ∧ Γ'.IsModelOf Γ e ∧
      (∀ x : Γ'.graph.Point, e (.finite x) = .finite (f x)) ∧
      (∀ x ∈ S, ∃ v : Fin nV, f (.vertex v) = x) ∧
      (∀ v : V, ∃ v' : Fin nV, f (.vertex v') = .vertex v) := by
  classical
  obtain ⟨nV₀, nE₀, nR₀, Γ₀, e₀, f₀, hf₀, _, hv₀, _, _⟩ := exists_fin_model Γ
  obtain ⟨nV₁, nE₁, nR₁, Γ₁, e₁, f₁, hL₁, hf₁, hv₁⟩ := exists_loopless_fin_model_aux _ Γ₀ le_rfl
  let f₀₁ := f₁.trans f₀; let e₀₁ := e₁.trans e₀
  obtain ⟨nV₂, nE₂, nR₂, Γ₂, e₂, f₂, hL₂, hf₂, hS₂, hv₂, _⟩ :=
    exists_subdivision_of_isLoopless Γ₁ hL₁ (S.image f₀₁.symm)
  have hcomp : ∀ x : Γ₂.graph.Point, (e₂.trans e₀₁) (.finite x) = .finite ((f₂.trans f₀₁) x) :=
    fun x ↦ by simp [e₀₁, f₀₁, hf₂, hf₁, hf₀]
  exact ⟨nV₂, nE₂, nR₂, Γ₂, e₂.trans e₀₁, f₂.trans f₀₁, hL₂,
    (isModelOf_iff _ _ _).mpr ⟨f₂.trans f₀₁, hcomp⟩, hcomp,
    fun x hx ↦ let ⟨v', hv'⟩ := hS₂ (f₀₁.symm x) (Finset.mem_image_of_mem _ hx)
      ⟨v', by simp [hv']⟩,
    fun v ↦ let ⟨v₀, hv₀'⟩ := hv₀ v; let ⟨v₁, hv₁'⟩ := hv₁ v₀; let ⟨v₂, hv₂'⟩ := hv₂ v₁
      ⟨v₂, by simp [f₀₁, hv₂', hv₁', hv₀']⟩⟩

/-- The identity map on any tropical curve (including models with loops) is a morphism. -/
theorem isMorphism_id {V BEdge Ray : Type*} (Γ : TropicalCurve V BEdge Ray) :
    IsMorphism (id : Γ.ExtPoint → Γ.ExtPoint) := by
  obtain ⟨nV, nE, nR, Γ', e, _, hL', hmod, _, _, _⟩ := Γ.exists_loopless_subdivision_containing ∅
  rw [isMorphism_iff]
  refine ⟨continuous_id, nV, nE, nR, nV, nE, nR, Γ', Γ', e, e, hL', hL', hmod, hmod, ?_⟩
  rw [isModelMorphism_iff]
  exact ⟨fun v ↦ ⟨v, by simp⟩,
    fun b ↦ Or.inr ⟨b, 1, zero_lt_one, by simp, Or.inl fun t _ ↦ by simp⟩,
    fun r ↦ Or.inr ⟨r, 1, zero_lt_one, fun t _ ↦ by simp⟩⟩

/-- The identity map on any tropical curve (including models with loops) is an isomorphism. -/
theorem isIso_id {V BEdge Ray : Type*} (Γ : TropicalCurve V BEdge Ray) :
    IsIso (id : Γ.ExtPoint → Γ.ExtPoint) :=
  (isIso_iff _).mpr ⟨Function.bijective_id, Γ.isMorphism_id,
    fun ψ hLψ _ ↦ (funext hLψ : ψ = id).symm ▸ Γ.isMorphism_id⟩

end BatchSubdivision

/-! ### 3. Connectedness, Local Isometries, and Breakpoint Refinements -/

section SubdivisionGeometry

private lemma openEdgeSet_eq_image {V B R : Type*} (G : MetricGraph V B R) (b : B) :
    G.openEdgeSet b = G.edgeMap b '' Set.Ioo 0 (G.edgeLen b) :=
  Set.ext fun _ ↦ ⟨fun ⟨t, h⟩ ↦ ⟨t.val, t.property, h ▸ G.edgeMap_coe_Ioo b t⟩,
    fun ⟨t, ht, h⟩ ↦ ⟨⟨t, ht⟩, by rw [← h, G.edgeMap_of_mem_Ioo b ht]⟩⟩

private lemma openRaySet_eq_image {V B R : Type*} (G : MetricGraph V B R) (r : R) :
    G.openRaySet r = G.rayMap r '' Set.Ioi 0 :=
  Set.ext fun _ ↦ ⟨fun ⟨t, h⟩ ↦ ⟨t.val, t.property, h ▸ G.rayMap_coe_Ioi r t⟩,
    fun ⟨t, ht, h⟩ ↦ ⟨⟨t, ht⟩, by rw [← h, G.rayMap_of_pos r ht]⟩⟩

private lemma connected_subset_openEdge_or_openRay {V B R : Type*} {G : MetricGraph V B R}
    [Fact G.IsPreconnected] {s : Set G.Point}
    (hs_conn : IsPreconnected s) (hs_ne : s.Nonempty) (hs_avoid : s ⊆ G.vertexSetᶜ) :
    (∃ e : B, s ⊆ G.openEdgeSet e) ∨ (∃ r : R, s ⊆ G.openRaySet r) := by
  classical
  let P : B ⊕ R → Set G.Point | .inl e => G.openEdgeSet e | .inr r => G.openRaySet r
  have hP_open : ∀ i, IsOpen (P i)
    | .inl e => G.isOpen_openEdgeSet e | .inr r => G.isOpen_openRaySet r
  have hP_disj : ∀ {i j}, i ≠ j → Disjoint (P i) (P j) := fun {i j} hij ↦
    Set.disjoint_left.mpr fun x hi hj ↦ by
      rcases i with e₁ | r₁ <;> rcases j with e₂ | r₂
      · rcases hi with ⟨_, rfl⟩; rcases hj with ⟨_, h⟩; cases h; exact hij rfl
      · rcases hi with ⟨_, rfl⟩; rcases hj with ⟨_, h⟩; cases h
      · rcases hi with ⟨_, rfl⟩; rcases hj with ⟨_, h⟩; cases h
      · rcases hi with ⟨_, rfl⟩; rcases hj with ⟨_, h⟩; cases h; exact hij rfl
  have hcover : s ⊆ ⋃ i, P i := fun y hy ↦ by
    have hy' := hs_avoid hy; rw [G.compl_vertexSet] at hy'
    exact hy'.elim (fun ⟨_, ⟨e, rfl⟩, hye⟩ ↦ Set.mem_iUnion.mpr ⟨.inl e, hye⟩)
      (fun ⟨_, ⟨r, rfl⟩, hyr⟩ ↦ Set.mem_iUnion.mpr ⟨.inr r, hyr⟩)
  obtain ⟨x₀, hx₀⟩ := hs_ne; obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp (hcover hx₀)
  have hs_sub : s ⊆ P i₀ := fun x hx ↦ by
    let W := ⋃ (i : B ⊕ R) (_ : i ≠ i₀), P i
    have hsub : s ⊆ P i₀ ∪ W := fun y hy ↦
      let ⟨i, hi⟩ := Set.mem_iUnion.mp (hcover hy)
      if h : i = i₀ then Or.inl (h ▸ hi) else Or.inr (Set.mem_iUnion₂.mpr ⟨i, h, hi⟩)
    refine (hsub hx).resolve_right fun hxW ↦ ?_
    obtain ⟨z, _, hzU, hzW⟩ := hs_conn (P i₀) W (hP_open i₀)
      (isOpen_iUnion fun i ↦ isOpen_iUnion fun _ ↦ hP_open i) hsub ⟨x₀, hx₀, hi₀⟩ ⟨x, hx, hxW⟩
    obtain ⟨i, hi, hzi⟩ := Set.mem_iUnion₂.mp hzW
    exact Set.disjoint_left.mp (hP_disj (Ne.symm hi)) hzU hzi
  rcases i₀ with e₀ | r₀; exacts [Or.inl ⟨e₀, hs_sub⟩, Or.inr ⟨r₀, hs_sub⟩]

private lemma locally_const_on_preconnected {I : Set ℝ} (hI : IsPreconnected I) {h : ℝ → ℝ}
    (hloc : ∀ x ∈ I, ∃ ε > 0, ∀ y ∈ I, |y - x| < ε → h y = h x) {x₀ : ℝ} (hx₀ : x₀ ∈ I) :
    ∀ x ∈ I, h x = h x₀ := by
  let U : Set ℝ := {x | ∃ ε > 0, ∀ y ∈ I, |y - x| < ε → h y = h x₀}
  let V : Set ℝ := {x | ∃ ε > 0, ∀ y ∈ I, |y - x| < ε → h y ≠ h x₀}
  have hopen : ∀ P : ℝ → Prop, IsOpen {x : ℝ | ∃ ε > 0, ∀ y ∈ I, |y - x| < ε → P y} := fun P ↦
    Metric.isOpen_iff.mpr fun x ⟨ε, hε, hx⟩ ↦
      ⟨ε / 2, half_pos hε, fun z hz ↦ ⟨ε / 2, half_pos hε, fun y hyI hyz ↦ hx y hyI <| by
        rw [Metric.mem_ball, Real.dist_eq] at hz
        have htri := abs_sub_le y z x; linarith⟩⟩
  have hsub : I ⊆ U ∪ V := fun x hx ↦ by
    obtain ⟨ε, hε, hεx⟩ := hloc x hx
    by_cases hxx₀ : h x = h x₀
    · exact Or.inl ⟨ε, hε, fun y hyI hyx ↦ (hεx y hyI hyx).trans hxx₀⟩
    · exact Or.inr ⟨ε, hε, fun y hyI hyx hEq ↦ hxx₀ ((hεx y hyI hyx).symm.trans hEq)⟩
  have hx₀U : x₀ ∈ U := let ⟨ε, hε, hε₀⟩ := hloc x₀ hx₀; ⟨ε, hε, hε₀⟩
  intro x hx; rcases hsub hx with ⟨ε, hε, hxU⟩ | hxV
  · exact hxU x hx (by simp [hε])
  · obtain ⟨z, hzI, ⟨ε₁, hε₁, hzU⟩, ⟨ε₂, hε₂, hzV⟩⟩ :=
      hI U V (hopen _) (hopen _) hsub ⟨x₀, hx₀, hx₀U⟩ ⟨x, hx, hxV⟩
    exact absurd (hzU z hzI (by simp [hε₁])) (hzV z hzI (by simp [hε₂]))

private lemma local_isometry_on_open_interval {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conn : IsPreconnected I) (hI_ne : I.Nonempty) {g : ℝ → ℝ}
    (hiso : ∀ t₀ ∈ I, ∃ ε > 0, ∀ s ∈ I, ∀ t ∈ I, |s - t₀| < ε → |t - t₀| < ε →
      |g t - g s| = |t - s|) :
    ∃ (c σ : ℝ), (σ = 1 ∨ σ = -1) ∧ ∀ t ∈ I, g t = c + σ * t := by
  let A : ℝ → Set ℝ := fun σ ↦ {t ∈ I | ∃ ε > 0, ∀ s ∈ I, |s - t| < ε → g s - g t = σ * (s - t)}
  have hopen_sign : ∀ σ : ℝ, IsOpen (A σ) := fun σ ↦
    Metric.isOpen_iff.mpr fun t ⟨htI, ε, hε, ht⟩ ↦ by
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hI_open t htI
      refine ⟨min δ ε / 2, half_pos (lt_min hδ hε), fun z hz ↦ ?_⟩
      rw [Metric.mem_ball, Real.dist_eq] at hz
      have hzd : |z - t| < δ := by linarith [min_le_left δ ε, lt_min hδ hε]
      have hze : |z - t| < ε / 2 := by linarith [min_le_right δ ε]
      have hzI : z ∈ I := hball (by rwa [Metric.mem_ball, Real.dist_eq])
      exact ⟨hzI, ε / 2, half_pos hε, fun s hsI hsz ↦ by
        linarith [ht s hsI (lt_of_le_of_lt (abs_sub_le s z t) (by linarith)),
          ht z hzI (lt_trans hze (half_lt_self hε))]⟩
  have hsub : I ⊆ A 1 ∪ A (-1) := fun t₀ ht₀ ↦ by
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hI_open t₀ ht₀
    obtain ⟨ε, hε, hloc⟩ := hiso t₀ ht₀
    set η := min δ ε; have hη : 0 < η := lt_min hδ hε; set b := t₀ + η / 2
    have hb_dist : |b - t₀| = η / 2 := by rw [show b - t₀ = η / 2 by ring, abs_of_pos (half_pos hη)]
    have hbI : b ∈ I := hball <| by
      rw [Metric.mem_ball, Real.dist_eq, hb_dist]
      exact lt_of_lt_of_le (half_lt_self hη) (min_le_left δ ε)
    have hbε : |b - t₀| < ε := hb_dist ▸ lt_of_lt_of_le (half_lt_self hη) (min_le_right δ ε)
    have ht₀ε : |t₀ - t₀| < ε := by simpa using hε
    have hgb_abs : |g b - g t₀| = η / 2 := by rw [hloc t₀ ht₀ b hbI ht₀ε hbε, hb_dist]
    have hsub_eq : ∀ s ∈ I, |s - t₀| < ε →
        (g b - g t₀) * (2 * (g s - g t₀) - (g b - g t₀)) =
          (η / 2) * (2 * (s - t₀) - η / 2) := fun s hs hsε ↦ by
      have h1 : (g s - g t₀) ^ 2 = (s - t₀) ^ 2 := by
        rw [← sq_abs (g s - g t₀), ← sq_abs (s - t₀), hloc t₀ ht₀ s hs ht₀ε hsε]
      have h2 : (g s - g b) ^ 2 = (s - b) ^ 2 := by
        rw [← sq_abs (g s - g b), ← sq_abs (s - b), hloc b hbI s hs hbε hsε]
      have hsub : (g b - g t₀) * (2 * (g s - g t₀) - (g b - g t₀)) =
          (b - t₀) * (2 * (s - t₀) - (b - t₀)) := by nlinarith
      rwa [show b - t₀ = η / 2 by ring] at hsub
    rcases eq_or_eq_neg_of_abs_eq hgb_abs with hpos | hneg
    · exact Or.inl ⟨ht₀, ε, hε, fun s hs hsε ↦ by
        have h := hsub_eq s hs hsε; rw [hpos] at h; linarith [mul_left_cancel₀ (half_pos hη).ne' h]⟩
    · exact Or.inr ⟨ht₀, ε, hε, fun s hs hsε ↦ by
        have h := hsub_eq s hs hsε; rw [hneg] at h
        have hlin : -(2 * (g s - g t₀) - -(η / 2)) = 2 * (s - t₀) - η / 2 :=
          mul_left_cancel₀ (half_pos hη).ne' (by linarith)
        linarith⟩
  have hdisj : Disjoint (A 1) (A (-1)) := Set.disjoint_left.mpr fun t ⟨htI, ε₁, hε₁, h1⟩
      ⟨_, ε₂, hε₂, h2⟩ ↦ by
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hI_open t htI
    set r := min δ (min ε₁ ε₂) / 2; have hr : 0 < r := half_pos (lt_min hδ (lt_min hε₁ hε₂))
    have hlt := half_lt_self (lt_min hδ (lt_min hε₁ hε₂))
    have habs : |(t + r) - t| = r := by rw [add_sub_cancel_left, abs_of_pos hr]
    have hsI : t + r ∈ I := hball (by rw [Metric.mem_ball, Real.dist_eq, habs]
                                      exact lt_of_lt_of_le hlt (min_le_left _ _))
    have hr1 : r < ε₁ := lt_of_lt_of_le hlt ((min_le_right _ _).trans (min_le_left _ _))
    have hr2 : r < ε₂ := lt_of_lt_of_le hlt ((min_le_right _ _).trans (min_le_right _ _))
    linarith [h1 (t + r) hsI (habs.symm ▸ hr1), h2 (t + r) hsI (habs.symm ▸ hr2)]
  obtain ⟨t₀, ht₀⟩ := hI_ne
  have hfinish : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → I ⊆ A σ →
      ∃ (c σ' : ℝ), (σ' = 1 ∨ σ' = -1) ∧ ∀ t ∈ I, g t = c + σ' * t := fun σ hσ hIσ ↦ by
    have hconst := locally_const_on_preconnected hI_conn (h := fun t ↦ g t - σ * t)
      (fun t ht ↦ let ⟨_, ε, hε, hloc⟩ := hIσ ht
        ⟨ε, hε, fun s hs hst ↦ by linarith [hloc s hs hst]⟩) ht₀
    exact ⟨g t₀ - σ * t₀, σ, hσ, fun t ht ↦ by linarith [hconst t ht]⟩
  have hsep : ∀ {x y : ℝ}, x ∈ I → y ∈ I → x ∈ A 1 → y ∈ A (-1) → False := fun hx hy hx1 hy1 ↦
    let ⟨_, _, hz1, hz2⟩ := hI_conn (A 1) (A (-1)) (hopen_sign 1) (hopen_sign (-1)) hsub
      ⟨_, hx, hx1⟩ ⟨_, hy, hy1⟩
    Set.disjoint_left.mp hdisj hz1 hz2
  rcases hsub ht₀ with ht₀p | ht₀n
  · exact hfinish 1 (Or.inl rfl) fun t ht ↦ (hsub ht).resolve_right (hsep ht₀ ht ht₀p)
  · exact hfinish (-1) (Or.inr rfl) fun t ht ↦ (hsub ht).resolve_left fun htp ↦ hsep ht ht₀ htp ht₀n

private lemma eq_on_Icc_of_Ioo {α : Type*} [TopologicalSpace α] [T2Space α] {L : ℝ} (hL : 0 < L)
    {f g : ℝ → α} (heq : ∀ t ∈ Set.Ioo 0 L, f t = g t) (hf : Continuous f) (hg : Continuous g) :
    ∀ t ∈ Set.Icc 0 L, f t = g t := fun t ht ↦
  (isClosed_eq hf hg).closure_subset_iff.mpr heq (by rwa [closure_Ioo hL.ne])

private lemma eq_on_Ici_of_Ioi {α : Type*} [TopologicalSpace α] [T2Space α] {f g : ℝ → α}
    (heq : ∀ t ∈ Set.Ioi (0 : ℝ), f t = g t) (hf : Continuous f) (hg : Continuous g) :
    ∀ t ≥ 0, f t = g t := fun t ht ↦
  (isClosed_eq hf hg).closure_subset_iff.mpr heq (by rwa [closure_Ioi])

private lemma nonneg_of_Ioi_affine_pos {c d : ℝ} (h : ∀ t ∈ Set.Ioi (0 : ℝ), 0 < c + d * t) :
    0 ≤ c := by
  have hsub := (isClosed_le continuous_const
    (continuous_const.add (continuous_const.mul continuous_id))).closure_subset_iff.mpr
    fun t ht ↦ (h t ht).le
  rw [closure_Ioi] at hsub; simpa using hsub (le_rfl : (0 : ℝ) ≤ 0)

private lemma Ioo_affine_bounds {L c d : ℝ} (hL : 0 < L) :
    ((∀ t ∈ Set.Ioo 0 L, 0 < c + d * t) → 0 ≤ c ∧ 0 ≤ c + d * L) ∧
    (∀ M : ℝ, (∀ t ∈ Set.Ioo 0 L, c + d * t < M) → c ≤ M ∧ c + d * L ≤ M) := by
  have hcont : Continuous fun t : ℝ ↦ c + d * t :=
    continuous_const.add (continuous_const.mul continuous_id)
  refine ⟨fun h ↦ ?_, fun M h ↦ ?_⟩
  · have hsub := (isClosed_le continuous_const hcont).closure_subset_iff.mpr fun t ht ↦ (h t ht).le
    rw [closure_Ioo hL.ne] at hsub
    exact ⟨by simpa using hsub ⟨le_rfl, hL.le⟩, hsub ⟨hL.le, le_rfl⟩⟩
  · have hsub := (isClosed_le hcont continuous_const).closure_subset_iff.mpr fun t ht ↦ (h t ht).le
    rw [closure_Ioo hL.ne] at hsub
    exact ⟨by simpa using hsub ⟨le_rfl, hL.le⟩, hsub ⟨hL.le, le_rfl⟩⟩

private lemma sign_interval_props {c σ L' : ℝ} (hσ : σ = 1 ∨ σ = -1) (hL' : 0 < L') :
    min c (c + σ * L') < max c (c + σ * L') ∧
    (∀ s ∈ Set.Ioo (min c (c + σ * L')) (max c (c + σ * L')),
      σ * (s - c) ∈ Set.Ioo 0 L' ∧ c + σ * (σ * (s - c)) = s) ∧
    (∀ t ∈ Set.Icc 0 L', c + σ * t ∈ Set.Icc (min c (c + σ * L')) (max c (c + σ * L'))) := by
  rcases hσ with rfl | rfl
  · rw [one_mul, min_eq_left (by linarith), max_eq_right (by linarith)]
    exact ⟨by linarith, fun s hs ↦ ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, by ring⟩,
      fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
  · rw [neg_one_mul, min_eq_right (by linarith), max_eq_left (by linarith)]
    exact ⟨by linarith, fun s hs ↦ ⟨⟨by linarith [hs.2], by linarith [hs.1]⟩, by ring⟩,
      fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩

private lemma isometry_edge_structure {V B R V' B' R' : Type*}
    {G : MetricGraph V B R} {G' : MetricGraph V' B' R'}
    [Fact G.IsPreconnected] [Fact G.HasPosInfEdgeLen]
    [Fact G'.IsPreconnected] [Fact G'.HasPosInfEdgeLen]
    (f : G'.Point ≃ᵢ G.Point) (hvert : ∀ v : V, ∃ v' : V', f (.vertex v') = .vertex v)
    (b' : B') :
    (∃ (e : B) (c σ : ℝ), (σ = 1 ∨ σ = -1) ∧
      c ∈ Set.Icc 0 (G.edgeLen e) ∧ c + σ * G'.edgeLen b' ∈ Set.Icc 0 (G.edgeLen e) ∧
      ∀ t ∈ Set.Icc 0 (G'.edgeLen b'), f (G'.edgeMap b' t) = G.edgeMap e (c + σ * t)) ∨
    (∃ (r : R) (c σ : ℝ), (σ = 1 ∨ σ = -1) ∧ 0 ≤ c ∧ 0 ≤ c + σ * G'.edgeLen b' ∧
      ∀ t ∈ Set.Icc 0 (G'.edgeLen b'), f (G'.edgeMap b' t) = G.rayMap r (c + σ * t)) := by
  classical
  set L' := G'.edgeLen b'; have hL' : 0 < L' := G'.edgeLen_pos b'
  have hconn : IsPreconnected (f '' G'.openEdgeSet b') := by
    rw [openEdgeSet_eq_image, ← Set.image_comp]
    exact isPreconnected_Ioo.image _ (f.continuous.comp (G'.continuous_edgeMap b')).continuousOn
  have havoid : f '' G'.openEdgeSet b' ⊆ G.vertexSetᶜ := by
    rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩ ⟨v, hv⟩
    obtain ⟨v', hv'⟩ := hvert v; have hinj := f.injective (hv.symm.trans hv'.symm); cases hinj
  rcases connected_subset_openEdge_or_openRay hconn
      ⟨_, _, G'.edge_mem_openEdgeSet b' ⟨L' / 2, half_pos hL', half_lt_self hL'⟩, rfl⟩
      havoid with ⟨e, he⟩ | ⟨r, hr⟩
  · left; set L := G.edgeLen e
    have hex : ∀ t ∈ Set.Ioo 0 L', ∃ s ∈ Set.Ioo 0 L, f (G'.edgeMap b' t) = G.edgeMap e s :=
      fun t ht ↦
        let ⟨s, hs⟩ := (G.mem_openEdgeSet_iff e).mp
          (he ⟨G'.edgeMap b' t, by rw [openEdgeSet_eq_image]; exact ⟨t, ht, rfl⟩, rfl⟩)
        ⟨s.val, s.property, by rw [← hs, G.edgeMap_coe_Ioo e s]⟩
    let g : ℝ → ℝ := fun t ↦ if ht : t ∈ Set.Ioo 0 L' then Classical.choose (hex t ht) else 0
    have hg : ∀ t ∈ Set.Ioo 0 L', g t ∈ Set.Ioo 0 L ∧ f (G'.edgeMap b' t) = G.edgeMap e (g t) :=
      fun t ht ↦ by simp only [g, ht, ↓reduceDIte]; exact Classical.choose_spec (hex t ht)
    have hiso : ∀ t₀ ∈ Set.Ioo 0 L', ∃ ε > 0, ∀ s ∈ Set.Ioo 0 L', ∀ t ∈ Set.Ioo 0 L',
        |s - t₀| < ε → |t - t₀| < ε → |g t - g s| = |t - s| := fun t₀ ht₀ ↦ by
      set y₀ := g t₀; have hy₀ : y₀ ∈ Set.Ioo 0 L := (hg t₀ ht₀).1
      set r₀ := min y₀ (L - y₀); have hr₀ : 0 < r₀ := lt_min hy₀.1 (sub_pos.mpr hy₀.2)
      set ε := min (L' / 4) (r₀ / 2)
      have hnear : ∀ u ∈ Set.Ioo 0 L', |u - t₀| < ε → |g u - y₀| = |u - t₀| := fun u hu huε ↦ by
        have hd2 : dist (G.edgeMap e y₀) (G.edgeMap e (g u)) = |u - t₀| := by
          rw [← (hg t₀ ht₀).2, ← (hg u hu).2, f.dist_eq,
            G'.dist_edgeMap_eq_abs_sub_of_le_half b' ⟨ht₀.1.le, ht₀.2.le⟩ ⟨hu.1.le, hu.2.le⟩
              (by linarith [min_le_left (L' / 4) (r₀ / 2)])]
        have hmin := G.dist_edgeMap_eq_min e ⟨hy₀.1.le, hy₀.2.le⟩
          ⟨(hg u hu).1.1.le, (hg u hu).1.2.le⟩
        have hbig : r₀ < L - |g u - y₀| := by
          rcases le_total y₀ (g u) with hle | hle
          · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
            linarith [(hg u hu).1.2, min_le_left y₀ (L - y₀)]
          · rw [abs_of_nonpos (sub_nonpos.mpr hle)]
            linarith [(hg u hu).1.1, min_le_right y₀ (L - y₀)]
        have hstrict : |u - t₀| < L - |g u - y₀| +
            dist (MetricGraph.Point.vertex (G.src e) : G.Point) (.vertex (G.tgt e)) := by
          linarith [lt_of_lt_of_le huε (min_le_right (L' / 4) (r₀ / 2)),
            dist_nonneg (x := (MetricGraph.Point.vertex (G.src e) : G.Point))
              (y := .vertex (G.tgt e))]
        rw [hd2] at hmin
        rcases le_total |g u - y₀| (L - |g u - y₀| +
            dist (MetricGraph.Point.vertex (G.src e) : G.Point) (.vertex (G.tgt e))) with h | h
        · rw [min_eq_left h] at hmin; exact hmin.symm
        · rw [min_eq_right h] at hmin; linarith
      refine ⟨ε, lt_min (by linarith) (half_pos hr₀), fun s hs t ht hsε htε ↦ ?_⟩
      have hts_le : |t - s| ≤ L' / 2 := by
        have := abs_sub_le t t₀ s; rw [abs_sub_comm t₀ s] at this
        linarith [min_le_left (L' / 4) (r₀ / 2)]
      have hgs_le : |g t - g s| ≤ L / 2 := by
        have h1 := abs_sub_le (g t) y₀ (g s); rw [abs_sub_comm y₀ (g s)] at h1
        rw [hnear t ht htε, hnear s hs hsε] at h1
        linarith [min_le_right (L' / 4) (r₀ / 2), min_le_left y₀ (L - y₀),
          min_le_right y₀ (L - y₀)]
      rw [← G.dist_edgeMap_eq_abs_sub_of_le_half e ⟨(hg s hs).1.1.le, (hg s hs).1.2.le⟩
          ⟨(hg t ht).1.1.le, (hg t ht).1.2.le⟩ hgs_le, ← (hg s hs).2, ← (hg t ht).2, f.dist_eq,
        G'.dist_edgeMap_eq_abs_sub_of_le_half b' ⟨hs.1.le, hs.2.le⟩ ⟨ht.1.le, ht.2.le⟩ hts_le]
    obtain ⟨c, σ, hσ, hc⟩ := local_isometry_on_open_interval isOpen_Ioo isPreconnected_Ioo
      ⟨L' / 2, half_pos hL', half_lt_self hL'⟩ hiso
    have hb1 := (Ioo_affine_bounds (c := c) (d := σ) hL').1 fun t ht ↦ hc t ht ▸ (hg t ht).1.1
    have hb2 := (Ioo_affine_bounds (c := c) (d := σ) hL').2 L fun t ht ↦ hc t ht ▸ (hg t ht).1.2
    exact ⟨e, c, σ, hσ, ⟨hb1.1, hb2.1⟩, ⟨hb1.2, hb2.2⟩, eq_on_Icc_of_Ioo hL'
      (fun s hs ↦ by rw [(hg s hs).2, hc s hs]) (f.continuous.comp (G'.continuous_edgeMap b'))
      ((G.continuous_edgeMap e).comp (continuous_const.add (continuous_const.mul continuous_id)))⟩
  · right
    have hex : ∀ t ∈ Set.Ioo 0 L', ∃ s > 0, f (G'.edgeMap b' t) = G.rayMap r s := fun t ht ↦
      let ⟨s, hs⟩ := (G.mem_openRaySet_iff r).mp
        (hr ⟨G'.edgeMap b' t, by rw [openEdgeSet_eq_image]; exact ⟨t, ht, rfl⟩, rfl⟩)
      ⟨s.val, s.property, by rw [← hs, G.rayMap_coe_Ioi r s]⟩
    let g : ℝ → ℝ := fun t ↦ if ht : t ∈ Set.Ioo 0 L' then Classical.choose (hex t ht) else 0
    have hg : ∀ t ∈ Set.Ioo 0 L', 0 < g t ∧ f (G'.edgeMap b' t) = G.rayMap r (g t) :=
      fun t ht ↦ by simp only [g, ht, ↓reduceDIte]; exact Classical.choose_spec (hex t ht)
    obtain ⟨c, σ, hσ, hc⟩ := local_isometry_on_open_interval isOpen_Ioo isPreconnected_Ioo
      ⟨L' / 2, half_pos hL', half_lt_self hL'⟩ (g := g) fun t₀ _ ↦
        ⟨L' / 4, by linarith, fun s hs t ht hsε htε ↦ by
          have hts_le : |t - s| ≤ L' / 2 := by
            have := abs_sub_le t t₀ s; rw [abs_sub_comm t₀ s] at this; linarith
          rw [← G.dist_rayMap_eq_abs_sub r (hg s hs).1.le (hg t ht).1.le, ← (hg s hs).2,
            ← (hg t ht).2, f.dist_eq,
            G'.dist_edgeMap_eq_abs_sub_of_le_half b' ⟨hs.1.le, hs.2.le⟩ ⟨ht.1.le, ht.2.le⟩ hts_le]⟩
    have hb1 := (Ioo_affine_bounds (c := c) (d := σ) hL').1 fun t ht ↦ hc t ht ▸ (hg t ht).1
    exact ⟨r, c, σ, hσ, hb1.1, hb1.2, eq_on_Icc_of_Ioo hL'
      (fun s hs ↦ by rw [(hg s hs).2, hc s hs]) (f.continuous.comp (G'.continuous_edgeMap b'))
      ((G.continuous_rayMap r).comp (continuous_const.add (continuous_const.mul continuous_id)))⟩

private lemma isometry_ray_structure {V B R V' B' R' : Type*}
    {G : MetricGraph V B R} {G' : MetricGraph V' B' R'}
    [Fact G.IsPreconnected] [Fact G.HasPosInfEdgeLen]
    [Fact G'.IsPreconnected] [Fact G'.HasPosInfEdgeLen]
    (f : G'.Point ≃ᵢ G.Point) (hvert : ∀ v : V, ∃ v' : V', f (.vertex v') = .vertex v)
    (r' : R') :
    ∃ (r : R) (c : ℝ), 0 ≤ c ∧ ∀ t ≥ 0, f (G'.rayMap r' t) = G.rayMap r (c + t) := by
  classical
  have hconn : IsPreconnected (f '' G'.openRaySet r') := by
    rw [openRaySet_eq_image, ← Set.image_comp]
    exact isPreconnected_Ioi.image _ (f.continuous.comp (G'.continuous_rayMap r')).continuousOn
  have havoid : f '' G'.openRaySet r' ⊆ G.vertexSetᶜ := by
    rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩ ⟨v, hv⟩
    obtain ⟨v', hv'⟩ := hvert v; have hinj := f.injective (hv.symm.trans hv'.symm); cases hinj
  rcases connected_subset_openEdge_or_openRay hconn
      ⟨_, _, G'.ray_mem_openRaySet r' ⟨1, zero_lt_one⟩, rfl⟩ havoid with ⟨e, he⟩ | ⟨r, hr⟩
  · exfalso; have hL2 : (0 : ℝ) < G.edgeLen e + 2 := by linarith [G.edgeLen_pos e]
    obtain ⟨s₁, hs₁⟩ := (G.mem_openEdgeSet_iff e).mp
      (he ⟨G'.rayMap r' 1, by rw [openRaySet_eq_image]; exact ⟨1, zero_lt_one, rfl⟩, rfl⟩)
    obtain ⟨s₂, hs₂⟩ := (G.mem_openEdgeSet_iff e).mp
      (he ⟨G'.rayMap r' (G.edgeLen e + 2), by
        rw [openRaySet_eq_image]; exact ⟨G.edgeLen e + 2, hL2, rfl⟩, rfl⟩)
    have hdist_eq : dist (f (G'.rayMap r' 1)) (f (G'.rayMap r' (G.edgeLen e + 2))) =
        G.edgeLen e + 1 := by
      rw [f.dist_eq, G'.dist_rayMap_eq_abs_sub r' zero_le_one hL2.le,
        show G.edgeLen e + 2 - 1 = G.edgeLen e + 1 by ring,
        abs_of_pos (by linarith [G.edgeLen_pos e])]
    have hdist_le : dist (f (G'.rayMap r' 1)) (f (G'.rayMap r' (G.edgeLen e + 2))) ≤
        G.edgeLen e := by
      rw [← hs₁, ← hs₂, ← G.edgeMap_coe_Ioo e s₁, ← G.edgeMap_coe_Ioo e s₂]
      exact (G.dist_edgeMap_le e s₁.val s₂.val).trans (abs_le.mpr
        ⟨by linarith [s₁.property.1, s₁.property.2, s₂.property.1, s₂.property.2],
         by linarith [s₁.property.1, s₁.property.2, s₂.property.1, s₂.property.2]⟩)
    linarith
  · have hex : ∀ t ∈ Set.Ioi (0 : ℝ), ∃ s > 0, f (G'.rayMap r' t) = G.rayMap r s := fun t ht ↦
      let ⟨s, hs⟩ := (G.mem_openRaySet_iff r).mp
        (hr ⟨G'.rayMap r' t, by rw [openRaySet_eq_image]; exact ⟨t, ht, rfl⟩, rfl⟩)
      ⟨s.val, s.property, by rw [← hs, G.rayMap_coe_Ioi r s]⟩
    let g : ℝ → ℝ := fun t ↦ if ht : t ∈ Set.Ioi (0 : ℝ) then Classical.choose (hex t ht) else 0
    have hg : ∀ t ∈ Set.Ioi (0 : ℝ), 0 < g t ∧ f (G'.rayMap r' t) = G.rayMap r (g t) :=
      fun t ht ↦ by simp only [g, ht, ↓reduceDIte]; exact Classical.choose_spec (hex t ht)
    obtain ⟨c, σ, rfl | rfl, hc⟩ := local_isometry_on_open_interval isOpen_Ioi isPreconnected_Ioi
      ⟨1, zero_lt_one⟩ (g := g) fun _ _ ↦ ⟨1, zero_lt_one, fun s hs t ht _ _ ↦ by
        rw [← G.dist_rayMap_eq_abs_sub r (hg s hs).1.le (hg t ht).1.le, ← (hg s hs).2,
          ← (hg t ht).2, f.dist_eq, G'.dist_rayMap_eq_abs_sub r' hs.le ht.le]⟩
    · exact ⟨r, c, nonneg_of_Ioi_affine_pos (d := 1) fun t ht ↦ hc t ht ▸ (hg t ht).1,
        eq_on_Ici_of_Ioi (fun s hs ↦ by rw [(hg s hs).2, hc s hs, one_mul])
          (f.continuous.comp (G'.continuous_rayMap r'))
          ((G.continuous_rayMap r).comp (continuous_const.add continuous_id))⟩
    · exfalso; have ht : max 1 (c + 1) ∈ Set.Ioi (0 : ℝ) :=
        lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hgt := (hg (max 1 (c + 1)) ht).1
      rw [hc (max 1 (c + 1)) ht] at hgt; linarith [le_max_right 1 (c + 1)]

private lemma exists_affine_refinement_set {V B R : Type*} {n : ℕ}
    (Γ : TropicalCurve V B R) (F : Γ.graph.Point → Fin n → ℝ)
    (hF : ∀ i : Fin n, Γ.graph.IsPiecewiseAffine (fun x ↦ F x i)) :
    ∃ S : Finset Γ.graph.Point,
      ∀ {V' B' R' : Type*} (Γ' : TropicalCurve V' B' R') (f : Γ'.graph.Point ≃ᵢ Γ.graph.Point),
        (∀ x ∈ S, ∃ v' : V', f (.vertex v') = x) →
        (∀ v : V, ∃ v' : V', f (.vertex v') = .vertex v) →
        (∀ b' : B', ∃ a v : Fin n → ℝ,
          (∀ t ∈ Set.Icc 0 (Γ'.graph.edgeLen b'), ∀ i,
            F (f (Γ'.graph.edgeMap b' t)) i = a i + v i * t) ∧
          ((∃ (e : B) (t₀ : ℝ), t₀ ∈ Set.Ico 0 (Γ.graph.edgeLen e) ∧
              (v = (fun i ↦ MetricGraph.rightSlopeOnIcc 0 (Γ.graph.edgeLen e)
                (fun s ↦ F (Γ.graph.edgeMap e s) i) t₀) ∨
               v = -(fun i ↦ MetricGraph.rightSlopeOnIcc 0 (Γ.graph.edgeLen e)
                (fun s ↦ F (Γ.graph.edgeMap e s) i) t₀))) ∨
           (∃ (r : R) (t₀ : ℝ), 0 ≤ t₀ ∧
              (v = (fun i ↦ MetricGraph.rightSlopeOnIci
                (fun s ↦ F (Γ.graph.rayMap r s) i) t₀) ∨
               v = -(fun i ↦ MetricGraph.rightSlopeOnIci
                (fun s ↦ F (Γ.graph.rayMap r s) i) t₀))))) ∧
        (∀ r' : R', ∃ a v : Fin n → ℝ,
          (∀ t ≥ 0, ∀ i, F (f (Γ'.graph.rayMap r' t)) i = a i + v i * t) ∧
          (∃ (r : R) (t₀ : ℝ), 0 ≤ t₀ ∧
            v = (fun i ↦ MetricGraph.rightSlopeOnIci (fun s ↦ F (Γ.graph.rayMap r s) i) t₀))) := by
  classical
  have := Γ.finiteBEdge; have := Γ.finiteRay
  cases nonempty_fintype B; cases nonempty_fintype R
  choose Se _ hSe_aff using fun e i ↦ ((hF i).1 e).2
  choose Rr hRr_nn _ mr br hRr_tail using fun r i ↦ (hF i).2 r
  let Rmax : R → ℝ := fun r ↦ 1 + ∑ i : Fin n, Rr r i
  have hRr_le : ∀ r i, Rr r i ≤ Rmax r := fun r i ↦ by
    have := Finset.single_le_sum (f := fun j ↦ Rr r j) (fun j _ ↦ hRr_nn r j) (Finset.mem_univ i)
    dsimp only [Rmax]; linarith
  choose Sr _ hSr_aff using fun r i ↦ (((hF i).2 r).toIcc (Rmax r)).2
  let S_edges : Finset Γ.graph.Point :=
    Finset.univ.biUnion fun e : B ↦
      Finset.univ.biUnion fun i : Fin n ↦ (Se e i).image (Γ.graph.edgeMap e)
  let S_rays : Finset Γ.graph.Point :=
    Finset.univ.biUnion fun r : R ↦
      insert (Γ.graph.rayMap r (Rmax r))
        (Finset.univ.biUnion fun i : Fin n ↦ (Sr r i).image (Γ.graph.rayMap r))
  have hmem_Rmax : ∀ r, Γ.graph.rayMap r (Rmax r) ∈ S_edges ∪ S_rays := fun r ↦
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _,
      Finset.mem_insert_self _ _⟩)
  have htail_slope : ∀ r u, Rmax r ≤ u → ∀ i,
      mr r i = MetricGraph.rightSlopeOnIci (fun s ↦ F (Γ.graph.rayMap r s) i) u :=
    fun r u hRu i ↦ by
      rw [MetricGraph.rightSlopeOnIci_def]
      exact (MetricGraph.rightSlopeOnIcc_eq_of_eq_mul_add (hRr_nn r i) (le_max_right 1 (u + 1))
        ((hRr_le r i).trans hRu) (by linarith) (fun s hs ↦ hRr_tail r i s hs.1)).symm
  have hsign_vec : ∀ {σ : ℝ} {m m' : Fin n → ℝ}, (σ = 1 ∨ σ = -1) → (∀ i, m i = m' i) →
      (fun i ↦ σ * m i) = m' ∨ (fun i ↦ σ * m i) = -m' := fun hσ hm ↦
    hσ.imp (fun h ↦ funext fun i ↦ by simp [h, hm i]) (fun h ↦ funext fun i ↦ by simp [h, hm i])
  refine ⟨S_edges ∪ S_rays, fun Γ' f hS hvert ↦ ⟨fun b' ↦ ?_, fun r' ↦ ?_⟩⟩
  · set L' := Γ'.graph.edgeLen b'; have hL' : 0 < L' := Γ'.graph.edgeLen_pos b'
    have hno_pt : ∀ t ∈ Set.Ioo 0 L', ∀ x ∈ S_edges ∪ S_rays, f (Γ'.graph.edgeMap b' t) ≠ x :=
      fun t ht x hx hEq ↦ by
        obtain ⟨v', hv'⟩ := hS x hx; rw [Γ'.graph.edgeMap_of_mem_Ioo b' ht] at hEq
        have hinj := f.injective (hEq.trans hv'.symm); cases hinj
    rcases isometry_edge_structure f hvert b' with
        ⟨e, c, σ, hσ, hc, hcL, hfeq⟩ | ⟨r, c, σ, hσ, hc, hcL, hfeq⟩
    · obtain ⟨huv, hIoo_s, hIcc_s⟩ := sign_interval_props (c := c) hσ hL'
      set u := min c (c + σ * L'); set v := max c (c + σ * L')
      have hu0 : 0 ≤ u := le_min hc.1 hcL.1; have hvL : v ≤ Γ.graph.edgeLen e := max_le hc.2 hcL.2
      have hdisj : ∀ i, Disjoint (↑(Se e i) : Set ℝ) (Set.Ioo u v) := fun i ↦
        Set.disjoint_left.mpr fun s hsS hsI ↦ by
          obtain ⟨ht, hs_id⟩ := hIoo_s s hsI
          exact hno_pt _ ht _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
            ⟨e, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
              Finset.mem_image_of_mem _ (Finset.mem_coe.mp hsS)⟩⟩))
            (by simpa [hs_id] using hfeq (σ * (s - c)) ⟨ht.1.le, ht.2.le⟩)
      choose m d hmd using fun i ↦ hSe_aff e i u v hu0 huv hvL (hdisj i)
      refine ⟨fun i ↦ m i * c + d i, fun i ↦ σ * m i, fun t ht i ↦ ?_,
        Or.inl ⟨e, u, ⟨hu0, huv.trans_le hvL⟩, hsign_vec hσ fun i ↦
          (MetricGraph.rightSlopeOnIcc_eq_of_eq_mul_add hu0 hvL le_rfl huv (hmd i)).symm⟩⟩
      have h := hmd i (c + σ * t) (hIcc_s t ht); dsimp only at h; rw [hfeq t ht, h]; ring
    · obtain ⟨huv, hIoo_s, hIcc_s⟩ := sign_interval_props (c := c) hσ hL'
      set u := min c (c + σ * L'); set v := max c (c + σ * L'); have hu0 : 0 ≤ u := le_min hc hcL
      have hnoR : Rmax r ∉ Set.Ioo u v := fun hR ↦ let ⟨ht, hs_id⟩ := hIoo_s (Rmax r) hR
        hno_pt _ ht _ (hmem_Rmax r)
          (by simpa [hs_id] using hfeq (σ * (Rmax r - c)) ⟨ht.1.le, ht.2.le⟩)
      rcases le_or_gt v (Rmax r) with hleR | hgtR
      · have hdisj : ∀ i, Disjoint (↑(Sr r i) : Set ℝ) (Set.Ioo u v) := fun i ↦
          Set.disjoint_left.mpr fun s hsS hsI ↦ by
            obtain ⟨ht, hs_id⟩ := hIoo_s s hsI
            exact hno_pt _ ht _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
              ⟨r, Finset.mem_univ _, Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
                ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ (Finset.mem_coe.mp hsS)⟩)⟩))
              (by simpa [hs_id] using hfeq (σ * (s - c)) ⟨ht.1.le, ht.2.le⟩)
        choose m d hmd using fun i ↦ hSr_aff r i u v hu0 huv hleR (hdisj i)
        refine ⟨fun i ↦ m i * c + d i, fun i ↦ σ * m i, fun t ht i ↦ ?_,
          Or.inr ⟨r, u, hu0, hsign_vec hσ fun i ↦ by
            rw [MetricGraph.rightSlopeOnIci_eq_Icc ((hF i).2 r) hu0 huv]
            exact (MetricGraph.rightSlopeOnIcc_eq_of_eq_mul_add
              hu0 le_rfl le_rfl huv (hmd i)).symm⟩⟩
        have h := hmd i (c + σ * t) (hIcc_s t ht); dsimp only at h; rw [hfeq t ht, h]; ring
      · have hRu : Rmax r ≤ u := by by_contra hlt; push Not at hlt; exact hnoR ⟨hlt, hgtR⟩
        refine ⟨fun i ↦ mr r i * c + br r i, fun i ↦ σ * mr r i, fun t ht i ↦ ?_,
          Or.inr ⟨r, u, hu0, hsign_vec hσ (htail_slope r u hRu)⟩⟩
        have h := hRr_tail r i (c + σ * t) (by linarith [hRr_le r i, (hIcc_s t ht).1])
        dsimp only at h; rw [hfeq t ht, h]; ring
  · obtain ⟨r, c, hc0, hfeq⟩ := isometry_ray_structure f hvert r'
    have hRc : Rmax r ≤ c := by
      by_contra hlt; push Not at hlt; have ht : 0 < Rmax r - c := sub_pos.mpr hlt
      obtain ⟨v', hv'⟩ := hS _ (hmem_Rmax r); have heq := hfeq (Rmax r - c) ht.le
      rw [show c + (Rmax r - c) = Rmax r by ring, Γ'.graph.rayMap_of_pos r' ht] at heq
      have hinj := f.injective (heq.trans hv'.symm); cases hinj
    refine ⟨fun i ↦ mr r i * c + br r i, fun i ↦ mr r i, fun t ht i ↦ ?_, r, c, hc0,
      funext (htail_slope r c hRc)⟩
    have h := hRr_tail r i (c + t) (by linarith [hRr_le r i]); dsimp only at h; rw [hfeq t ht, h]
    ring

private lemma finset_gcd_mul_right_aux {ι : Type*} (s : Finset ι) (f : ι → ℕ) (c : ℕ) :
    s.gcd (fun i ↦ f i * c) = s.gcd f * c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp only [Finset.gcd_insert, ih]; exact Nat.gcd_mul_right (f a) c (s.gcd f)

private lemma intVec_eq_nat_smul_primitive {n : ℕ} {w : Fin n → ℤ}
    (hw : (fun i ↦ (w i : ℝ)) ≠ 0) :
    ∃ (d : ℕ) (v₀ : Fin n → ℝ), 0 < d ∧ IsPrimitiveIntVec v₀ ∧
      (fun i ↦ (w i : ℝ)) = (d : ℝ) • v₀ := by
  let d : ℕ := Finset.univ.gcd fun i ↦ (w i).natAbs
  have hd_pos : 0 < d := Nat.pos_of_ne_zero fun hd0 ↦ hw (funext fun i ↦ by
    have h0 := (Finset.gcd_eq_zero_iff).mp hd0 i (Finset.mem_univ i)
    simp [Int.natAbs_eq_zero.mp h0])
  let w₀ : Fin n → ℤ := fun i ↦ w i / (d : ℤ)
  have hw_eq : ∀ i, w i = (d : ℤ) * w₀ i := fun i ↦
    (Int.mul_ediv_cancel' (Int.natCast_dvd.mpr
      (Finset.gcd_dvd (f := fun j ↦ (w j).natAbs) (Finset.mem_univ i)))).symm
  have hgcd1 : Finset.univ.gcd (fun i ↦ (w₀ i).natAbs) = 1 :=
    Nat.eq_of_mul_eq_mul_right hd_pos <| by
      rw [one_mul, ← finset_gcd_mul_right_aux]
      exact Finset.gcd_congr rfl fun i _ ↦ by
        conv_rhs => rw [hw_eq i]
        rw [Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
  refine ⟨d, fun i ↦ (w₀ i : ℝ), hd_pos,
    (isPrimitiveIntVec_iff _).mpr ⟨w₀, fun _ ↦ rfl, hgcd1⟩, funext fun i ↦ ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul]; simpa using congrArg (Int.cast : ℤ → ℝ) (hw_eq i)

private lemma linear_param_to_chart {α : Type*} {n : ℕ} (I J : Set ℝ) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I)
    (ht₂ : t₂ ∈ I) (hlt : t₁ < t₂) {p q : ℝ → α} {θ : α → Fin n → ℝ}
    {a a₁ v₀ u₁ : Fin n → ℝ} {d : ℝ} (hd : 0 < d)
    (hv₀ : IsPrimitiveIntVec v₀) (hu₁ : IsPrimitiveIntVec u₁)
    (hex : ∀ t ∈ I, ∃ s ∈ J, p t = q s)
    (haff : ∀ t ∈ I, ∀ i, θ (p t) i = a i + (d * v₀ i) * t)
    (haff₁ : ∀ s ∈ J, ∀ i, θ (q s) i = a₁ i + u₁ i * s) :
    ∃ (c σ : ℝ), (σ = 1 ∨ σ = -1) ∧
      (∀ t ∈ I, c + σ * d * t ∈ J) ∧ (∀ t ∈ I, p t = q (c + σ * d * t)) := by
  classical
  let sFun : ℝ → ℝ := fun t ↦ if ht : t ∈ I then Classical.choose (hex t ht) else 0
  have hs : ∀ t ∈ I, sFun t ∈ J ∧ p t = q (sFun t) :=
    fun t ht ↦ by simp only [sFun, ht, ↓reduceDIte]; exact Classical.choose_spec (hex t ht)
  have hdiff : ∀ x ∈ I, ∀ y ∈ I, ((y - x) * d) • v₀ = (sFun y - sFun x) • u₁ := fun x hx y hy ↦ by
    ext i; have h1 := haff x hx i; have h2 := haff y hy i
    rw [(hs x hx).2, haff₁ _ (hs x hx).1 i] at h1; rw [(hs y hy).2, haff₁ _ (hs y hy).1 i] at h2
    simp only [Pi.smul_apply, smul_eq_mul]; linarith
  have hbase := hdiff t₁ ht₁ t₂ ht₂; have hstep : 0 < (t₂ - t₁) * d := mul_pos (sub_pos.mpr hlt) hd
  have hds_ne : sFun t₂ - sFun t₁ ≠ 0 := fun h0 ↦ by
    rw [h0, zero_smul] at hbase; exact (smul_eq_zero.mp hbase).elim hstep.ne' hv₀.ne_zero
  obtain ⟨i, hi⟩ : ∃ i, u₁ i ≠ 0 := by
    by_contra hall; push Not at hall; exact hu₁.ne_zero (funext hall)
  have hlin : ∃ (c σ : ℝ), (σ = 1 ∨ σ = -1) ∧ ∀ t ∈ I, sFun t = c + σ * d * t := by
    rcases lt_or_gt_of_ne hds_ne with hneg | hpos
    · have hbase' : ((t₂ - t₁) * d) • v₀ = (sFun t₁ - sFun t₂) • (-u₁) := by
        rw [smul_neg, ← neg_smul, neg_sub]; exact hbase
      have ⟨_, hv_eq⟩ := hv₀.eq_of_pos_smul_eq hstep (sub_pos.mpr (by linarith)) hu₁.neg hbase'
      refine ⟨sFun t₁ + d * t₁, -1, Or.inr rfl, fun t ht ↦ ?_⟩
      have hd' := congrFun (hdiff t₁ ht₁ t ht) i; rw [hv_eq] at hd'
      simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul] at hd'
      linarith [mul_right_cancel₀ hi (show -((t - t₁) * d) * u₁ i = (sFun t - sFun t₁) * u₁ i by
        linarith)]
    · have ⟨_, hv_eq⟩ := hv₀.eq_of_pos_smul_eq hstep hpos hu₁ hbase
      refine ⟨sFun t₁ - d * t₁, 1, Or.inl rfl, fun t ht ↦ ?_⟩
      have hd' := congrFun (hdiff t₁ ht₁ t ht) i; rw [hv_eq] at hd'
      simp only [Pi.smul_apply, smul_eq_mul] at hd'; linarith [mul_right_cancel₀ hi hd']
  obtain ⟨c, σ, hσ, hs_lin⟩ := hlin
  exact ⟨c, σ, hσ, fun t ht ↦ hs_lin t ht ▸ (hs t ht).1, fun t ht ↦ hs_lin t ht ▸ (hs t ht).2⟩

private lemma edgeMap_eq_vertex_iff {V B R : Type*} {G : MetricGraph V B R} (e : B)
    {s : ℝ} (hs : s ∈ Set.Icc 0 (G.edgeLen e)) :
    (∃ w : V, G.edgeMap e s = .vertex w) ↔ s = 0 ∨ s = G.edgeLen e := by
  refine ⟨fun ⟨_, hw⟩ ↦ ?_, fun h ↦ h.elim (fun h ↦ h ▸ ⟨G.src e, G.edgeMap_zero e⟩)
    (fun h ↦ h ▸ ⟨G.tgt e, G.edgeMap_edgeLen e⟩)⟩
  by_contra hne; push Not at hne
  rw [G.edgeMap_of_mem_Ioo e ⟨lt_of_le_of_ne hs.1 (Ne.symm hne.1),
    lt_of_le_of_ne hs.2 hne.2⟩] at hw; cases hw

private lemma rayMap_eq_vertex_iff {V B R : Type*} {G : MetricGraph V B R} (r : R)
    {s : ℝ} (hs : 0 ≤ s) : (∃ w : V, G.rayMap r s = .vertex w) ↔ s = 0 := by
  refine ⟨fun ⟨_, hw⟩ ↦ ?_, fun h ↦ h ▸ ⟨G.rayOrigin r, G.rayMap_zero r⟩⟩
  by_contra hne; rw [G.rayMap_of_pos r (lt_of_le_of_ne hs (Ne.symm hne))] at hw; cases hw

private lemma choose_eq_of_affine_inj {n : ℕ} {α : Type*} (D : Set ℝ) {g : ℝ → α}
    {F : α → Fin n → ℝ} {a : Fin n → ℝ} {w : Fin n → ℤ}
    (hw : (fun i ↦ (w i : ℝ)) ≠ 0) (haff : ∀ s ∈ D, ∀ i, F (g s) i = a i + (w i : ℝ) * s)
    {s₀ : ℝ} {y : α} (hex : ∃ s ∈ D, g s = y) (hs₀ : s₀ ∈ D) (hgs₀ : g s₀ = y) :
    Classical.choose hex = s₀ := by
  obtain ⟨hsD, hgs⟩ := Classical.choose_spec hex
  obtain ⟨i, hi⟩ : ∃ i, (w i : ℝ) ≠ 0 := by
    by_contra hall; push Not at hall; exact hw (funext hall)
  have h1 := haff (Classical.choose hex) hsD i; have h2 := haff s₀ hs₀ i
  have hEq : F (g (Classical.choose hex)) i = F (g s₀) i := by rw [hgs, hgs₀]
  rw [h1, h2] at hEq; exact mul_left_cancel₀ hi (by linarith)

end SubdivisionGeometry

/-! ### 4. Morphism Criterion from Local Lattice Isometry Pullback -/

section MorphismCriterion

/-- **Morphism criterion**: a continuous map `φ : Γ₂.ExtPoint → Γ₁.ExtPoint` preserving finite
points is a morphism of tropical curves whenever its pullback of an injective local lattice
isometry `θ₁ : Γ₁.graph.Point → Fin n → ℝ` has piecewise integral-affine coordinates on `Γ₂`. -/
theorem isMorphism_of_comp_localLatticeIsometry
    {V₁ B₁ R₁ V₂ B₂ R₂ : Type*}
    {Γ₁ : TropicalCurve V₁ B₁ R₁} {Γ₂ : TropicalCurve V₂ B₂ R₂}
    {n : ℕ}
    {φ : Γ₂.ExtPoint → Γ₁.ExtPoint} (hφ_cont : Continuous φ)
    {φ₀ : Γ₂.graph.Point → Γ₁.graph.Point}
    (hφ₀ : ∀ y : Γ₂.graph.Point, φ (.finite y) = .finite (φ₀ y))
    {θ₁ : Γ₁.graph.Point → Fin n → ℝ}
    (hθ₁_inj : Function.Injective θ₁)
    (hθ₁_iso : Γ₁.IsLocalLatticeIsometry θ₁)
    (hcomp : ∀ i : Fin n, Γ₂.graph.IsPiecewiseIntegralAffine (fun y ↦ θ₁ (φ₀ y) i)) :
    IsMorphism φ := by
  classical
  rw [isLocalLatticeIsometry_iff] at hθ₁_iso
  have hφ₀_cont : Continuous φ₀ := by
    rw [Γ₁.isOpenEmbedding_extPoint_finite.isInducing.continuous_iff]
    exact (hφ_cont.comp Γ₂.continuous_extPoint_finite).congr fun y ↦ hφ₀ y
  -- Step 1: Subdivide `Γ₂` at breakpoints of `θ₁ ∘ φ₀` to obtain loopless `Γ₂⁰`.
  obtain ⟨S₂_init, hS₂_init⟩ :=
    exists_affine_refinement_set Γ₂ (fun y ↦ θ₁ (φ₀ y)) (fun i ↦ (hcomp i).isPiecewiseAffine)
  obtain ⟨nV₂₀, nE₂₀, nR₂₀, Γ₂₀, e₂₀, f₂₀, hL₂₀, _, he₂₀, hS₂₀, hv₂₀⟩ :=
    Γ₂.exists_loopless_subdivision_containing S₂_init
  obtain ⟨haff₂₀_edge, haff₂₀_ray⟩ := hS₂_init Γ₂₀ f₂₀ hS₂₀ hv₂₀
  -- Step 2: Subdivide `Γ₁` at breakpoints of `θ₁` plus images of all vertices of `Γ₂⁰`.
  obtain ⟨S₁_aff, hS₁_aff⟩ := exists_affine_refinement_set Γ₁ θ₁ hθ₁_iso.1
  let S₁_vert : Finset Γ₁.graph.Point :=
    Finset.univ.image fun v : Fin nV₂₀ ↦ φ₀ (f₂₀ (.vertex v))
  obtain ⟨nV₁, nE₁, nR₁, Γ₁', e₁, f₁, hL₁, hmod₁, he₁, hS₁, hv₁⟩ :=
    Γ₁.exists_loopless_subdivision_containing (S₁_aff ∪ S₁_vert)
  obtain ⟨haff₁_edge, haff₁_ray⟩ := hS₁_aff Γ₁' f₁
    (fun x hx ↦ hS₁ x (Finset.mem_union_left _ hx)) hv₁
  let ψ₀ : Γ₂₀.graph.Point → Γ₁'.graph.Point := fun y ↦ f₁.symm (φ₀ (f₂₀ y))
  have hθ₁'_inj : Function.Injective (fun x : Γ₁'.graph.Point ↦ θ₁ (f₁ x)) :=
    hθ₁_inj.comp f₁.injective
  have hψ₀_vert : ∀ v : Fin nV₂₀, ∃ w : Fin nV₁, ψ₀ (.vertex v) = .vertex w := fun v ↦ by
    obtain ⟨w, hw⟩ := hS₁ (φ₀ (f₂₀ (.vertex v)))
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ v)))
    exact ⟨w, f₁.injective (by simp [ψ₀, hw])⟩
  have hψ₀_edge_aff : ∀ b : Fin nE₂₀, ∃ (a : Fin n → ℝ) (w : Fin n → ℤ),
      ∀ t ∈ Set.Icc 0 (Γ₂₀.graph.edgeLen b), ∀ i,
        θ₁ (f₁ (ψ₀ (Γ₂₀.graph.edgeMap b t))) i = a i + (w i : ℝ) * t := fun b ↦ by
    obtain ⟨a, v, hv, hslope⟩ := haff₂₀_edge b
    have hint : ∀ i, ∃ k : ℤ, (k : ℝ) = v i := fun i ↦ by
      rcases hslope with ⟨e, t₀, ht₀, rfl | rfl⟩ | ⟨r, t₀, ht₀, rfl | rfl⟩
      · exact (hcomp i).2.1 e t₀ ht₀
      · exact let ⟨k, hk⟩ := (hcomp i).2.1 e t₀ ht₀; ⟨-k, by simp [hk]⟩
      · exact (hcomp i).2.2 r t₀ ht₀
      · exact let ⟨k, hk⟩ := (hcomp i).2.2 r t₀ ht₀; ⟨-k, by simp [hk]⟩
    choose w hw using hint; exact ⟨a, w, fun t ht i ↦ by simpa [ψ₀, hw i] using hv t ht i⟩
  have hψ₀_ray_aff : ∀ r : Fin nR₂₀, ∃ (a : Fin n → ℝ) (w : Fin n → ℤ),
      ∀ t ≥ 0, ∀ i, θ₁ (f₁ (ψ₀ (Γ₂₀.graph.rayMap r t))) i = a i + (w i : ℝ) * t := fun r ↦ by
    obtain ⟨a, v, hv, ⟨r₀, t₀, ht₀, rfl⟩⟩ := haff₂₀_ray r
    choose w hw using fun i ↦ (hcomp i).2.2 r₀ t₀ ht₀
    exact ⟨a, w, fun t ht i ↦ by simpa [ψ₀, hw i] using hv t ht i⟩
  have hθ₁'_edge : ∀ b' : Fin nE₁, ∃ a u : Fin n → ℝ, IsPrimitiveIntVec u ∧
      ∀ t ∈ Set.Icc 0 (Γ₁'.graph.edgeLen b'), ∀ i,
        θ₁ (f₁ (Γ₁'.graph.edgeMap b' t)) i = a i + u i * t := fun b' ↦
    let ⟨a, u, hu, hslope⟩ := haff₁_edge b'
    ⟨a, u, by rcases hslope with ⟨e, t₀, ht₀, rfl | rfl⟩ | ⟨r, t₀, ht₀, rfl | rfl⟩
              · exact hθ₁_iso.2.1 e t₀ ht₀
              · exact (hθ₁_iso.2.1 e t₀ ht₀).neg
              · exact hθ₁_iso.2.2 r t₀ ht₀
              · exact (hθ₁_iso.2.2 r t₀ ht₀).neg, hu⟩
  have hθ₁'_ray : ∀ r' : Fin nR₁, ∃ a u : Fin n → ℝ, IsPrimitiveIntVec u ∧
      ∀ t ≥ 0, ∀ i, θ₁ (f₁ (Γ₁'.graph.rayMap r' t)) i = a i + u i * t := fun r' ↦ by
    obtain ⟨a, _, hu, ⟨r₀, t₀, ht₀, rfl⟩⟩ := haff₁_ray r'
    exact ⟨a, _, hθ₁_iso.2.2 r₀ t₀ ht₀, hu⟩
  -- Step 3: Collect preimages of vertices of `Γ₁'` on edges and rays of `Γ₂⁰`.
  let S₂_edge_pre : Finset Γ₂₀.graph.Point :=
    Finset.univ.biUnion fun b : Fin nE₂₀ ↦ Finset.univ.biUnion fun w : Fin nV₁ ↦
      if h : ∃ t ∈ Set.Ioo 0 (Γ₂₀.graph.edgeLen b), ψ₀ (Γ₂₀.graph.edgeMap b t) = .vertex w
      then {Γ₂₀.graph.edgeMap b (Classical.choose h)} else ∅
  let S₂_ray_pre : Finset Γ₂₀.graph.Point :=
    Finset.univ.biUnion fun r : Fin nR₂₀ ↦ Finset.univ.biUnion fun w : Fin nV₁ ↦
      if h : ∃ t ∈ Set.Ioi (0 : ℝ), ψ₀ (Γ₂₀.graph.rayMap r t) = .vertex w
      then {Γ₂₀.graph.rayMap r (Classical.choose h)} else ∅
  let S₂_extra : Finset Γ₂₀.graph.Point := S₂_edge_pre ∪ S₂_ray_pre
  have hS₂_extra_vert : ∀ x ∈ S₂_extra, ∃ w : Fin nV₁, ψ₀ x = .vertex w := fun x hx ↦ by
    rcases Finset.mem_union.mp hx with h | h <;>
    · obtain ⟨_, _, hb⟩ := Finset.mem_biUnion.mp h; obtain ⟨w, _, hw⟩ := Finset.mem_biUnion.mp hb
      split_ifs at hw with hex
      · rw [Finset.mem_singleton.mp hw]; exact ⟨w, (Classical.choose_spec hex).2⟩
      · exact (Finset.notMem_empty _ hw).elim
  -- Step 4: Subdivide loopless `Γ₂⁰` at `S₂_extra` to obtain loopless `Γ₂'`.
  obtain ⟨nV₂, nE₂, nR₂, Γ₂', e₂', f₂', hL₂, he₂', hS₂', hv₂', hnew₂'⟩ :=
    exists_subdivision_of_isLoopless Γ₂₀ hL₂₀ S₂_extra
  let e₂ := e₂'.trans e₂₀; let f₂ := f₂'.trans f₂₀
  have he₂ : ∀ x : Γ₂'.graph.Point, e₂ (.finite x) = .finite (f₂ x) := fun x ↦ by
    simp [e₂, f₂, he₂', he₂₀]
  have hmod₂ : Γ₂'.IsModelOf Γ₂ e₂ := (isModelOf_iff _ _ _).mpr ⟨f₂, he₂⟩
  let ψ : Γ₂'.graph.Point → Γ₁'.graph.Point := fun x ↦ ψ₀ (f₂' x)
  have hψ_cont : Continuous ψ :=
    f₁.symm.continuous.comp (hφ₀_cont.comp (f₂₀.continuous.comp f₂'.continuous))
  have hψ_ext : ∀ x : Γ₂'.graph.Point, e₁.symm (φ (e₂ (.finite x))) = .finite (ψ x) := fun x ↦ by
    rw [he₂ x, hφ₀ (f₂ x)]; apply e₁.injective
    rw [e₁.apply_symm_apply, he₁ (ψ x)]; simp [ψ, ψ₀, f₂]
  have hψ_vert : ∀ v : Fin nV₂, ∃ w : Fin nV₁, ψ (.vertex v) = .vertex w := fun v ↦
    (hnew₂' v).elim (fun ⟨v₀, hv₀⟩ ↦ by
      change ∃ w, ψ₀ (f₂' (.vertex v)) = _; rw [hv₀]; exact hψ₀_vert v₀) (hS₂_extra_vert _)
  have hray_in_extra : ∀ (r₀ : Fin nR₂₀) {a₀ : Fin n → ℝ} {w₀ : Fin n → ℤ},
      (fun i ↦ (w₀ i : ℝ)) ≠ 0 →
      (∀ s ≥ 0, ∀ i, θ₁ (f₁ (ψ₀ (Γ₂₀.graph.rayMap r₀ s))) i = a₀ i + (w₀ i : ℝ) * s) →
      ∀ {s : ℝ} {w₁ : Fin nV₁}, 0 < s → ψ₀ (Γ₂₀.graph.rayMap r₀ s) = .vertex w₁ →
      Γ₂₀.graph.rayMap r₀ s ∈ S₂_extra := fun r₀ {_ _} hne₀ hw₀ {_ w₁} hs hg_eq ↦ by
    have hex : ∃ t ∈ Set.Ioi (0 : ℝ), ψ₀ (Γ₂₀.graph.rayMap r₀ t) = .vertex w₁ := ⟨_, hs, hg_eq⟩
    have hs_eq := choose_eq_of_affine_inj (Set.Ioi (0 : ℝ)) (F := fun x ↦ θ₁ (f₁ x)) hne₀
      (fun t ht ↦ hw₀ t ht.le) hex hs hg_eq
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r₀, Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨w₁, Finset.mem_univ _, by
        simp only [hex, ↓reduceDIte, hs_eq, Finset.mem_singleton]⟩⟩)
  have hedge_aff_and_avoid : ∀ b : Fin nE₂,
      ∃ (a : Fin n → ℝ) (w : Fin n → ℤ),
        (∀ t ∈ Set.Icc 0 (Γ₂'.graph.edgeLen b), ∀ i,
          θ₁ (f₁ (ψ (Γ₂'.graph.edgeMap b t))) i = a i + (w i : ℝ) * t) ∧
        ((fun i ↦ (w i : ℝ)) ≠ 0 → ψ '' Γ₂'.graph.openEdgeSet b ⊆ Γ₁'.graph.vertexSetᶜ) := by
    intro b
    have hno_extra : ∀ t ∈ Set.Ioo 0 (Γ₂'.graph.edgeLen b), ∀ x ∈ S₂_extra,
        f₂' (Γ₂'.graph.edgeMap b t) ≠ x := fun t ht x hx hEq ↦ by
      obtain ⟨v', hv'⟩ := hS₂' x hx; rw [Γ₂'.graph.edgeMap_of_mem_Ioo b ht] at hEq
      have hinj := f₂'.injective (hEq.trans hv'.symm); cases hinj
    have hne_mul : ∀ {σZ : ℤ} {w₀ : Fin n → ℤ},
        (fun i ↦ ((σZ * w₀ i : ℤ) : ℝ)) ≠ 0 → (fun i ↦ (w₀ i : ℝ)) ≠ 0 := fun hne h0 ↦
      hne (funext fun i ↦ by have := congrFun h0 i; simp [this])
    rcases isometry_edge_structure f₂' hv₂' b with
        ⟨b₀, c, σ, hσ, hc, hcL, hfeq⟩ | ⟨r₀, c, σ, hσ, hc, hcL, hfeq⟩
    · obtain ⟨a₀, w₀, hw₀⟩ := hψ₀_edge_aff b₀; let σZ : ℤ := if σ = 1 then 1 else -1
      have hσZ : (σZ : ℝ) = σ := by rcases hσ with rfl | rfl <;> norm_num [σZ]
      refine ⟨fun i ↦ a₀ i + (w₀ i : ℝ) * c, fun i ↦ σZ * w₀ i, fun t ht i ↦ ?_, fun hne ↦ ?_⟩
      · have hsI : c + σ * t ∈ Set.Icc 0 (Γ₂₀.graph.edgeLen b₀) := by
          rcases hσ with rfl | rfl <;> constructor <;>
            linarith [hc.1, hc.2, hcL.1, hcL.2, ht.1, ht.2]
        change θ₁ (f₁ (ψ₀ (f₂' (Γ₂'.graph.edgeMap b t)))) i = _
        rw [hfeq t ht, hw₀ (c + σ * t) hsI i, Int.cast_mul, hσZ]; ring
      · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩ ⟨w₁, hw₁⟩
        have hmem_Ioo : c + σ * t.val ∈ Set.Ioo 0 (Γ₂₀.graph.edgeLen b₀) := by
          rcases hσ with rfl | rfl <;> constructor <;>
            linarith [hc.1, hc.2, hcL.1, hcL.2, t.property.1, t.property.2]
        have hg_eq : ψ₀ (Γ₂₀.graph.edgeMap b₀ (c + σ * t.val)) = .vertex w₁ := by
          have := hfeq t.val ⟨t.property.1.le, t.property.2.le⟩
          rw [Γ₂'.graph.edgeMap_coe_Ioo b t] at this; simpa [ψ, this] using hw₁.symm
        have hex : ∃ s ∈ Set.Ioo 0 (Γ₂₀.graph.edgeLen b₀),
            ψ₀ (Γ₂₀.graph.edgeMap b₀ s) = .vertex w₁ := ⟨c + σ * t.val, hmem_Ioo, hg_eq⟩
        have hs_eq := choose_eq_of_affine_inj (Set.Ioo 0 (Γ₂₀.graph.edgeLen b₀))
          (F := fun x ↦ θ₁ (f₁ x)) (hne_mul hne) (fun s hs ↦ hw₀ s ⟨hs.1.le, hs.2.le⟩)
          hex hmem_Ioo hg_eq
        exact hno_extra t.val t.property _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
          ⟨b₀, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨w₁, Finset.mem_univ _, by
            simp only [hex, ↓reduceDIte, hs_eq, Finset.mem_singleton]⟩⟩))
          (hfeq t.val ⟨t.property.1.le, t.property.2.le⟩)
    · obtain ⟨a₀, w₀, hw₀⟩ := hψ₀_ray_aff r₀; let σZ : ℤ := if σ = 1 then 1 else -1
      have hσZ : (σZ : ℝ) = σ := by rcases hσ with rfl | rfl <;> norm_num [σZ]
      refine ⟨fun i ↦ a₀ i + (w₀ i : ℝ) * c, fun i ↦ σZ * w₀ i, fun t ht i ↦ ?_, fun hne ↦ ?_⟩
      · have hs0 : 0 ≤ c + σ * t := by rcases hσ with rfl | rfl <;> linarith [hc, hcL, ht.1, ht.2]
        change θ₁ (f₁ (ψ₀ (f₂' (Γ₂'.graph.edgeMap b t)))) i = _
        rw [hfeq t ht, hw₀ (c + σ * t) hs0 i, Int.cast_mul, hσZ]; ring
      · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩ ⟨w₁, hw₁⟩
        have hpos : 0 < c + σ * t.val := by
          rcases hσ with rfl | rfl <;> linarith [hc, hcL, t.property.1, t.property.2]
        have hg_eq : ψ₀ (Γ₂₀.graph.rayMap r₀ (c + σ * t.val)) = .vertex w₁ := by
          have := hfeq t.val ⟨t.property.1.le, t.property.2.le⟩
          rw [Γ₂'.graph.edgeMap_coe_Ioo b t] at this; simpa [ψ, this] using hw₁.symm
        exact hno_extra t.val t.property _ (hray_in_extra r₀ (hne_mul hne) hw₀ hpos hg_eq)
          (hfeq t.val ⟨t.property.1.le, t.property.2.le⟩)
  have hray_aff_and_avoid : ∀ r : Fin nR₂,
      ∃ (a : Fin n → ℝ) (w : Fin n → ℤ),
        (∀ t ≥ 0, ∀ i, θ₁ (f₁ (ψ (Γ₂'.graph.rayMap r t))) i = a i + (w i : ℝ) * t) ∧
        ((fun i ↦ (w i : ℝ)) ≠ 0 → ψ '' Γ₂'.graph.openRaySet r ⊆ Γ₁'.graph.vertexSetᶜ) := fun r ↦ by
    obtain ⟨r₀, c, hc0, hfeq⟩ := isometry_ray_structure f₂' hv₂' r
    obtain ⟨a₀, w₀, hw₀⟩ := hψ₀_ray_aff r₀
    refine ⟨fun i ↦ a₀ i + (w₀ i : ℝ) * c, w₀, fun t ht i ↦ ?_, fun hne ↦ ?_⟩
    · change θ₁ (f₁ (ψ₀ (f₂' (Γ₂'.graph.rayMap r t)))) i = _
      rw [hfeq t ht, hw₀ (c + t) (by linarith) i]; ring
    · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩ ⟨w₁, hw₁⟩
      have ht0 : (0 : ℝ) < t.val := t.property
      have hg_eq : ψ₀ (Γ₂₀.graph.rayMap r₀ (c + t.val)) = .vertex w₁ := by
        have := hfeq t.val ht0.le
        rw [Γ₂'.graph.rayMap_coe_Ioi r t] at this; simpa [ψ, this] using hw₁.symm
      obtain ⟨v', hv'⟩ := hS₂' _ (hray_in_extra r₀ hne hw₀ (by linarith) hg_eq)
      have h1 := hfeq t.val ht0.le; rw [Γ₂'.graph.rayMap_of_pos r ht0] at h1
      have hinj := f₂'.injective (h1.trans hv'.symm); cases hinj
  -- Step 5: Verify `IsModelMorphism`.
  have hnot_lin : ∀ {d : ℝ} (M : ℝ), 0 < d → ¬ ∀ t > 0, d * t < M := fun {d} M hd h ↦ by
    have hlt := h (max 1 ((M + 1) / d)) (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    have hmul := mul_le_mul_of_nonneg_left (le_max_right 1 ((M + 1) / d)) hd.le
    rw [mul_div_cancel₀ _ hd.ne'] at hmul; linarith
  have hcont_aff : ∀ c m : ℝ, Continuous fun t : ℝ ↦ c + m * t := fun _ _ ↦
    continuous_const.add (continuous_const.mul continuous_id)
  have hmem_edge : ∀ (b' : Fin nE₁) {x}, x ∈ Γ₁'.graph.openEdgeSet b' →
      ∃ s ∈ Set.Ioo 0 (Γ₁'.graph.edgeLen b'), x = Γ₁'.graph.edgeMap b' s := fun b' _ hx ↦
    let ⟨s, hs⟩ := (Γ₁'.graph.mem_openEdgeSet_iff b').mp hx
    ⟨s.val, s.property, by rw [← hs, Γ₁'.graph.edgeMap_coe_Ioo b' s]⟩
  have hmem_ray : ∀ (r' : Fin nR₁) {x}, x ∈ Γ₁'.graph.openRaySet r' →
      ∃ s ∈ Set.Ioi (0 : ℝ), x = Γ₁'.graph.rayMap r' s := fun r' _ hx ↦
    let ⟨s, hs⟩ := (Γ₁'.graph.mem_openRaySet_iff r').mp hx
    ⟨s.val, s.property, by rw [← hs, Γ₁'.graph.rayMap_coe_Ioi r' s]⟩
  have hconst_zero : ∀ {p : ℝ → Γ₂'.graph.Point} {v : Fin nV₂} {a : Fin n → ℝ} {w : Fin n → ℤ}
      {t : ℝ}, p 0 = .vertex v → (fun i ↦ (w i : ℝ)) = 0 →
      (∀ i, θ₁ (f₁ (ψ (p t))) i = a i + (w i : ℝ) * t) →
      (∀ i, θ₁ (f₁ (ψ (p 0))) i = a i + (w i : ℝ) * 0) →
      ψ (p t) = ψ (.vertex v) := fun {p v a w t} hp0 hw0 ht h0 ↦ hθ₁'_inj <| funext fun i ↦ by
    have h1 := ht i; have h2 := h0 i; have hwi : (w i : ℝ) = 0 := congrFun hw0 i
    rw [hp0] at h2; rw [hwi] at h1 h2; linarith
  rw [isMorphism_iff]
  refine ⟨hφ_cont, nV₂, nE₂, nR₂, nV₁, nE₁, nR₁, Γ₂', Γ₁', e₂, e₁, hL₂, hL₁, hmod₂, hmod₁, ?_⟩
  rw [isModelMorphism_iff]
  refine ⟨fun v ↦ let ⟨w, hw⟩ := hψ_vert v; ⟨w, by rw [hψ_ext, hw]⟩, fun b ↦ ?_, fun r ↦ ?_⟩
  · obtain ⟨a, w, haff, havoid⟩ := hedge_aff_and_avoid b
    set L := Γ₂'.graph.edgeLen b; have hL : 0 < L := Γ₂'.graph.edgeLen_pos b
    by_cases hw0 : (fun i ↦ (w i : ℝ)) = 0
    · left; obtain ⟨w₁, hw₁⟩ := hψ_vert (Γ₂'.graph.src b)
      exact ⟨w₁, fun t ht ↦ by
        rw [hψ_ext, hconst_zero (Γ₂'.graph.edgeMap_zero b) hw0 (haff t ht)
          (haff 0 ⟨le_rfl, hL.le⟩), hw₁]⟩
    · right; obtain ⟨d, v₀, hd_pos, hv₀, hw_eq⟩ := intVec_eq_nat_smul_primitive hw0
      have hd_rpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
      have haff_v : ∀ t ∈ Set.Ioo 0 L, ∀ i,
          θ₁ (f₁ (ψ (Γ₂'.graph.edgeMap b t))) i = a i + ((d : ℝ) * v₀ i) * t := fun t ht i ↦ by
        rw [haff t ⟨ht.1.le, ht.2.le⟩ i, show (w i : ℝ) = (d : ℝ) * v₀ i by
          simpa using congrFun hw_eq i]
      have hconn : IsPreconnected (ψ '' Γ₂'.graph.openEdgeSet b) := by
        rw [openEdgeSet_eq_image, ← Set.image_comp]
        exact isPreconnected_Ioo.image _
          (hψ_cont.comp (Γ₂'.graph.continuous_edgeMap b)).continuousOn
      obtain ⟨w_s, hw_s⟩ := hψ_vert (Γ₂'.graph.src b)
      obtain ⟨w_t, hw_t⟩ := hψ_vert (Γ₂'.graph.tgt b)
      rcases connected_subset_openEdge_or_openRay hconn
          ⟨_, _, Γ₂'.graph.edge_mem_openEdgeSet b ⟨L / 2, half_pos hL, half_lt_self hL⟩, rfl⟩
          (havoid hw0) with ⟨b', hb'⟩ | ⟨r', hr'⟩
      · obtain ⟨a₁, u₁, hu₁, haff₁⟩ := hθ₁'_edge b'; set L₁ := Γ₁'.graph.edgeLen b'
        obtain ⟨c, σ, hσ, hs_mem, hs_eq⟩ := linear_param_to_chart (Set.Ioo 0 L) (Set.Ioo 0 L₁)
          (θ := fun x ↦ θ₁ (f₁ x)) (t₁ := L / 4) (t₂ := 3 * L / 4)
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) hd_rpos hv₀ hu₁
          (fun t ht ↦ hmem_edge b' (hb' ⟨Γ₂'.graph.edgeMap b t,
            by rw [openEdgeSet_eq_image]; exact ⟨t, ht, rfl⟩, rfl⟩))
          haff_v (fun s hs ↦ haff₁ s ⟨hs.1.le, hs.2.le⟩)
        have hb1 := (Ioo_affine_bounds (c := c) (d := σ * d) hL).1 fun t ht ↦ (hs_mem t ht).1
        have hb2 := (Ioo_affine_bounds (c := c) (d := σ * d) hL).2 L₁ fun t ht ↦ (hs_mem t ht).2
        have hIcc_eq := eq_on_Icc_of_Ioo hL hs_eq (hψ_cont.comp (Γ₂'.graph.continuous_edgeMap b))
          ((Γ₁'.graph.continuous_edgeMap b').comp (hcont_aff c (σ * d)))
        have h0 := hIcc_eq 0 ⟨le_rfl, hL.le⟩; have hL' := hIcc_eq L ⟨hL.le, le_rfl⟩
        rw [Γ₂'.graph.edgeMap_zero b, mul_zero, add_zero, hw_s] at h0
        rw [Γ₂'.graph.edgeMap_edgeLen b, hw_t] at hL'
        have hc_v := (edgeMap_eq_vertex_iff b' ⟨hb1.1, hb2.1⟩).mp ⟨w_s, h0.symm⟩
        have hcL_v := (edgeMap_eq_vertex_iff b' ⟨hb1.2, hb2.2⟩).mp ⟨w_t, hL'.symm⟩
        rcases hσ with rfl | rfl
        · have hc0 : c = 0 := hc_v.resolve_right fun h ↦ by nlinarith [hb2.2]
          have hcL : c + 1 * (d : ℝ) * L = L₁ := hcL_v.resolve_left fun h ↦ by nlinarith [hb1.1]
          exact ⟨b', d, hd_pos, by linarith, Or.inl fun t ht ↦ by
            rw [hψ_ext, hIcc_eq t ht, hc0]; simp⟩
        · have hcL1 : c = L₁ := hc_v.resolve_left fun h ↦ by nlinarith [hb1.2]
          have hcL0 : c + -1 * (d : ℝ) * L = 0 := hcL_v.resolve_right fun h ↦ by nlinarith [hb2.1]
          exact ⟨b', d, hd_pos, by linarith, Or.inr fun t ht ↦ by
            rw [hψ_ext, hIcc_eq t ht, show c + -1 * (d : ℝ) * t = (d : ℝ) * (L - t) by linarith]⟩
      · exfalso; obtain ⟨a₁, u₁, hu₁, haff₁⟩ := hθ₁'_ray r'
        obtain ⟨c, σ, hσ, hs_pos, hs_eq⟩ := linear_param_to_chart (Set.Ioo 0 L) (Set.Ioi (0 : ℝ))
          (θ := fun x ↦ θ₁ (f₁ x)) (t₁ := L / 4) (t₂ := 3 * L / 4)
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) hd_rpos hv₀ hu₁
          (fun t ht ↦ hmem_ray r' (hr' ⟨Γ₂'.graph.edgeMap b t,
            by rw [openEdgeSet_eq_image]; exact ⟨t, ht, rfl⟩, rfl⟩))
          haff_v (fun s hs ↦ haff₁ s hs.le)
        have hb1 := (Ioo_affine_bounds (c := c) (d := σ * d) hL).1 hs_pos
        have hIcc_eq := eq_on_Icc_of_Ioo hL hs_eq (hψ_cont.comp (Γ₂'.graph.continuous_edgeMap b))
          ((Γ₁'.graph.continuous_rayMap r').comp (hcont_aff c (σ * d)))
        have h0 := hIcc_eq 0 ⟨le_rfl, hL.le⟩; have hL' := hIcc_eq L ⟨hL.le, le_rfl⟩
        rw [Γ₂'.graph.edgeMap_zero b, mul_zero, add_zero, hw_s] at h0
        rw [Γ₂'.graph.edgeMap_edgeLen b, hw_t] at hL'
        have hc0 := (rayMap_eq_vertex_iff r' hb1.1).mp ⟨w_s, h0.symm⟩
        have hcL0 := (rayMap_eq_vertex_iff r' hb1.2).mp ⟨w_t, hL'.symm⟩
        rcases hσ with rfl | rfl <;> nlinarith
  · obtain ⟨a, w, haff, havoid⟩ := hray_aff_and_avoid r
    by_cases hw0 : (fun i ↦ (w i : ℝ)) = 0
    · left; obtain ⟨w₁, hw₁⟩ := hψ_vert (Γ₂'.graph.rayOrigin r)
      exact ⟨w₁, fun t ht ↦ by
        rw [hψ_ext, hconst_zero (Γ₂'.graph.rayMap_zero r) hw0 (haff t ht) (haff 0 le_rfl), hw₁]⟩
    · right; obtain ⟨d, v₀, hd_pos, hv₀, hw_eq⟩ := intVec_eq_nat_smul_primitive hw0
      have hd_rpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
      have haff_v : ∀ t ∈ Set.Ioi (0 : ℝ), ∀ i,
          θ₁ (f₁ (ψ (Γ₂'.graph.rayMap r t))) i = a i + ((d : ℝ) * v₀ i) * t := fun t ht i ↦ by
        rw [haff t ht.le i, show (w i : ℝ) = (d : ℝ) * v₀ i by simpa using congrFun hw_eq i]
      have hconn : IsPreconnected (ψ '' Γ₂'.graph.openRaySet r) := by
        rw [openRaySet_eq_image, ← Set.image_comp]
        exact isPreconnected_Ioi.image _ (hψ_cont.comp (Γ₂'.graph.continuous_rayMap r)).continuousOn
      rcases connected_subset_openEdge_or_openRay hconn
          ⟨_, _, Γ₂'.graph.ray_mem_openRaySet r ⟨1, zero_lt_one⟩, rfl⟩
          (havoid hw0) with ⟨b', hb'⟩ | ⟨r', hr'⟩
      · exfalso; obtain ⟨a₁, u₁, hu₁, haff₁⟩ := hθ₁'_edge b'; set L₁ := Γ₁'.graph.edgeLen b'
        obtain ⟨c, σ, rfl | rfl, hs_mem, _⟩ := linear_param_to_chart (Set.Ioi (0 : ℝ))
          (Set.Ioo 0 L₁) (θ := fun x ↦ θ₁ (f₁ x)) (t₁ := 1) (t₂ := 2) zero_lt_one (by norm_num)
          (by norm_num) hd_rpos hv₀ hu₁ (fun t ht ↦ hmem_edge b' (hb' ⟨Γ₂'.graph.rayMap r t,
            by rw [openRaySet_eq_image]; exact ⟨t, ht, rfl⟩, rfl⟩))
          haff_v (fun s hs ↦ haff₁ s ⟨hs.1.le, hs.2.le⟩)
        · exact hnot_lin (L₁ - c) hd_rpos fun t ht ↦ by linarith [(hs_mem t ht).2]
        · exact hnot_lin c hd_rpos fun t ht ↦ by linarith [(hs_mem t ht).1]
      · obtain ⟨a₁, u₁, hu₁, haff₁⟩ := hθ₁'_ray r'
        obtain ⟨c, σ, rfl | rfl, hs_pos, hs_eq⟩ := linear_param_to_chart (Set.Ioi (0 : ℝ))
          (Set.Ioi (0 : ℝ)) (θ := fun x ↦ θ₁ (f₁ x)) (t₁ := 1) (t₂ := 2) zero_lt_one (by norm_num)
          (by norm_num) hd_rpos hv₀ hu₁ (fun t ht ↦ hmem_ray r' (hr' ⟨Γ₂'.graph.rayMap r t,
            by rw [openRaySet_eq_image]; exact ⟨t, ht, rfl⟩, rfl⟩))
          haff_v (fun s hs ↦ haff₁ s hs.le)
        · have hc_ge : 0 ≤ c := nonneg_of_Ioi_affine_pos (d := (d : ℝ)) fun t ht ↦ by
            simpa [one_mul] using hs_pos t ht
          have hIci_eq : ∀ t ≥ 0, ψ (Γ₂'.graph.rayMap r t) =
              Γ₁'.graph.rayMap r' (c + (d : ℝ) * t) :=
            eq_on_Ici_of_Ioi (fun s hs ↦ by simpa [one_mul] using hs_eq s hs)
              (hψ_cont.comp (Γ₂'.graph.continuous_rayMap r))
              ((Γ₁'.graph.continuous_rayMap r').comp (hcont_aff c d))
          obtain ⟨w₁, hw₁⟩ := hψ_vert (Γ₂'.graph.rayOrigin r); have h0 := hIci_eq 0 le_rfl
          rw [Γ₂'.graph.rayMap_zero r, mul_zero, add_zero, hw₁] at h0
          have hc_eq := (rayMap_eq_vertex_iff r' hc_ge).mp ⟨w₁, h0.symm⟩
          exact ⟨r', d, hd_pos, fun t ht ↦ by rw [hψ_ext, hIci_eq t ht, hc_eq, zero_add]⟩
        · exact (hnot_lin c hd_rpos fun t ht ↦ by
            have h := hs_pos t ht; simp only [Set.mem_Ioi, neg_one_mul] at h; linarith).elim

end MorphismCriterion

end AlgebraicGeometry.Tropical.TropicalCurve
