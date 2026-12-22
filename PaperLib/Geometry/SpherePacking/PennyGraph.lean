module

public import PaperLib.Geometry.Polygon.OrientedArea
public import PaperLib.Geometry.SpherePacking.ContactNumber
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring
public import PaperLib.Topology.JordanCurve.PlanarGraph.Kuratowski
public import PaperLib.Dynamics.TopologicalAnosovRigidity.HyperbolicTorus.Basic

import PaperLib.Topology.Path.Arc

/-!
# Penny Graphs in Metric Spaces, Euclidean Plane, and Flat Torus

Metric penny graph embeddings (`IsPennyEmbedding`), metric and planar/toroidal penny graphs
(`IsPennyGraphIn`, `IsPlanarPennyGraph`, `IsToroidalPennyGraph`), invariance under graph
isomorphisms, induced subgraphs, metric isometries, and positive dilations, straight-line
planarity of every planar penny graph, non-planarity obstructions ($K_4$, $K_5$, $K_{3,3}$), and
witnesses.

## Main declarations

- **Metric penny graphs**: `EuclideanGeometry.IsPennyEmbedding`, `EuclideanGeometry.IsPennyGraphIn`,
  `EuclideanGeometry.IsPlanarPennyGraph`, `EuclideanGeometry.IsToroidalPennyGraph`,
  `EuclideanGeometry.IsPennyEmbedding.isSpherePacking`,
  `EuclideanGeometry.IsPennyEmbedding.sphereContactGraphIso`,
  `EuclideanGeometry.IsPennyEmbedding.edgeSet_ncard_eq_contactNumber`,
  `EuclideanGeometry.IsPennyGraphIn.induce`, `EuclideanGeometry.Iso.isPennyGraphIn_iff`,
  `EuclideanGeometry.IsPennyGraphIn.map_isometry`, `EuclideanGeometry.IsPennyGraphIn.map_smul`,
  `EuclideanGeometry.isPlanarPennyGraph_iff_complex`.
- **Planarity & obstructions**: `EuclideanGeometry.IsPennyEmbedding.isPlanarDrawing_complex`,
  `EuclideanGeometry.IsPlanarPennyGraph.isStraightLinePlanar`,
  `EuclideanGeometry.IsPlanarPennyGraph.isTopologicallyPlanar`,
  `EuclideanGeometry.not_isPlanarPennyGraph_completeGraph_fin4`,
  `EuclideanGeometry.not_isPlanarPennyGraph_completeGraph_fin5`,
  `EuclideanGeometry.not_isPlanarPennyGraph_completeBipartiteGraph_fin3`,
  `EuclideanGeometry.exists_nontrivial_isPlanarPennyGraph`,
  `EuclideanGeometry.exists_nontrivial_not_isPlanarPennyGraph`.

## References

* Cédric Lorand, *K5 and K3,3 are Toroidal Penny Graphs*, arXiv:2410.10673 (2024) (source
  licensed under CC0 1.0).
-/

@[expose] public section

namespace EuclideanGeometry

open Dynamics Function Metric Set SimpleGraph
open scoped RealInnerProductSpace unitInterval

/-! ### 1. Metric, planar, and toroidal penny graphs -/

section PennyDefs

variable {V W E E' : Type*} [PseudoMetricSpace E] [PseudoMetricSpace E']

/-- A map `f : V → E` is a **radius-`r` penny embedding** of a simple graph `G` if `r > 0`, `f` is
injective, distinct vertices lie at distance `≥ 2 * r`, and adjacency in `G` coincides with
tangential contact `dist (f u) (f v) = 2 * r` for `u ≠ v`. -/
def IsPennyEmbedding (G : SimpleGraph V) (r : ℝ) (f : V → E) : Prop :=
  0 < r ∧ Injective f ∧ (∀ ⦃u v : V⦄, u ≠ v → 2 * r ≤ dist (f u) (f v)) ∧
    ∀ ⦃u v : V⦄, G.Adj u v ↔ u ≠ v ∧ dist (f u) (f v) = 2 * r

/-- Explicit unfolding of `EuclideanGeometry.IsPennyEmbedding`. -/
theorem isPennyEmbedding_def (G : SimpleGraph V) (r : ℝ) (f : V → E) :
    IsPennyEmbedding G r f ↔
      0 < r ∧ Injective f ∧ (∀ ⦃u v : V⦄, u ≠ v → 2 * r ≤ dist (f u) (f v)) ∧
        ∀ ⦃u v : V⦄, G.Adj u v ↔ u ≠ v ∧ dist (f u) (f v) = 2 * r := Iff.rfl

/-- Pointwise characterization of `EuclideanGeometry.IsPennyEmbedding`. -/
@[simp, grind =]
theorem isPennyEmbedding_iff {G : SimpleGraph V} {r : ℝ} {f : V → E} :
    IsPennyEmbedding G r f ↔
      0 < r ∧ Injective f ∧ (∀ ⦃u v : V⦄, u ≠ v → 2 * r ≤ dist (f u) (f v)) ∧
        ∀ ⦃u v : V⦄, G.Adj u v ↔ u ≠ v ∧ dist (f u) (f v) = 2 * r := Iff.rfl

/-- Positive radius accessor for `EuclideanGeometry.IsPennyEmbedding`. -/
theorem IsPennyEmbedding.pos {G : SimpleGraph V} {r : ℝ} {f : V → E}
    (h : IsPennyEmbedding G r f) : 0 < r := h.1

/-- Injectivity accessor for `EuclideanGeometry.IsPennyEmbedding`. -/
theorem IsPennyEmbedding.injective {G : SimpleGraph V} {r : ℝ} {f : V → E}
    (h : IsPennyEmbedding G r f) : Injective f := h.2.1

/-- Lower distance bound accessor for `EuclideanGeometry.IsPennyEmbedding`. -/
theorem IsPennyEmbedding.two_mul_le_dist {G : SimpleGraph V} {r : ℝ} {f : V → E}
    (h : IsPennyEmbedding G r f) {u v : V} (huv : u ≠ v) : 2 * r ≤ dist (f u) (f v) := h.2.2.1 huv

/-- Adjacency characterization for `EuclideanGeometry.IsPennyEmbedding`. -/
theorem IsPennyEmbedding.adj_iff {G : SimpleGraph V} {r : ℝ} {f : V → E}
    (h : IsPennyEmbedding G r f) {u v : V} :
    G.Adj u v ↔ u ≠ v ∧ dist (f u) (f v) = 2 * r := h.2.2.2 (u := u) (v := v)

/-- Exact contact distance on adjacent vertices of `EuclideanGeometry.IsPennyEmbedding`. -/
theorem IsPennyEmbedding.dist_eq_of_adj {G : SimpleGraph V} {r : ℝ} {f : V → E}
    (h : IsPennyEmbedding G r f) {u v : V} (huv : G.Adj u v) : dist (f u) (f v) = 2 * r :=
  ((h.adj_iff).mp huv).2

/-- Strict separation on distinct non-adjacent vertices of `EuclideanGeometry.IsPennyEmbedding`. -/
theorem IsPennyEmbedding.two_mul_lt_dist_of_not_adj {G : SimpleGraph V} {r : ℝ} {f : V → E}
    (h : IsPennyEmbedding G r f) {u v : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v) :
    2 * r < dist (f u) (f v) :=
  (h.two_mul_le_dist hne).lt_of_ne' fun hEq ↦ hnadj ((h.adj_iff).mpr ⟨hne, hEq⟩)

/-- The image of a radius-`r` penny embedding is a radius-`r` sphere packing. -/
theorem IsPennyEmbedding.isSpherePacking {G : SimpleGraph V} {r : ℝ} {f : V → E}
    (h : IsPennyEmbedding G r f) : IsSpherePacking r (Set.range f) := by
  refine ⟨h.pos, ?_⟩
  rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ hne
  exact h.two_mul_le_dist (fun huv ↦ hne (congrArg f huv))

/-- A radius-`r` penny embedding induces a graph isomorphism from `G` onto the induced
`sphereContactGraph r (Set.range f)`. -/
noncomputable def IsPennyEmbedding.sphereContactGraphIso {G : SimpleGraph V} {r : ℝ} {f : V → E}
    (h : IsPennyEmbedding G r f) :
    G ≃g (sphereContactGraph r (Set.range f)).induce (Set.range f) where
  toEquiv := Equiv.ofInjective f h.injective
  map_rel_iff' {u v} := by
    simp only [Equiv.ofInjective_apply, induce_adj, sphereContactGraph_adj, Set.mem_range,
      exists_apply_eq_apply, true_and, h.injective.ne_iff]
    exact h.adj_iff.symm

/-- For a graph `G` with a radius-`r` penny embedding `f`, the edge count of `G` equals
`contactNumber r (Set.range f)`. -/
theorem IsPennyEmbedding.edgeSet_ncard_eq_contactNumber {G : SimpleGraph V} {r : ℝ}
    {f : V → E} (h : IsPennyEmbedding G r f) :
    G.edgeSet.ncard = contactNumber r (Set.range f) := by
  classical
  have h1 : G.edgeSet.ncard =
      ((sphereContactGraph r (Set.range f)).induce (Set.range f)).edgeSet.ncard := by
    let e := h.sphereContactGraphIso
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_congr (e.mapEdgeSet)
  rw [h1, contactNumber_def]
  dsimp only
  let φ : ((sphereContactGraph r (Set.range f)).induce (Set.range f)).edgeSet →
      contactPairs r (Set.range f) := fun ⟨e, he⟩ ↦
    ⟨Sym2.map Subtype.val e, by
      induction e using Sym2.ind with | _ a b =>
      simp only [mem_edgeSet, induce_adj, sphereContactGraph_adj] at he
      exact ⟨a.val, a.property, b.val, b.property, he.2.2.1, he.2.2.2, rfl⟩⟩
  have hbij : Function.Bijective φ := by
    refine ⟨fun ⟨e₁, _⟩ ⟨e₂, _⟩ hEq ↦ Subtype.ext ?_, fun ⟨e, he⟩ ↦ ?_⟩
    · exact Sym2.map.injective Subtype.val_injective (congrArg Subtype.val hEq)
    · induction e using Sym2.ind with | _ x y =>
      rcases he with ⟨a, ha, b, hb, hab, hd, hEq⟩
      rcases Sym2.eq_iff.mp hEq.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨⟨s(⟨a, ha⟩, ⟨b, hb⟩), ⟨ha, hb, hab, hd⟩⟩, rfl⟩
      · exact ⟨⟨s(⟨a, ha⟩, ⟨b, hb⟩), ⟨ha, hb, hab, hd⟩⟩, Subtype.ext Sym2.eq_swap⟩
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (Equiv.ofBijective φ hbij)

/-- Restriction of a penny embedding to an induced subgraph `G.induce s`. -/
theorem IsPennyEmbedding.induce {G : SimpleGraph V} {r : ℝ} {f : V → E}
    (h : IsPennyEmbedding G r f) (s : Set V) :
    IsPennyEmbedding (G.induce s) r (fun x : s ↦ f x.val) :=
  ⟨h.pos, h.injective.comp Subtype.val_injective,
    fun _ _ hne ↦ h.two_mul_le_dist (mt Subtype.ext hne),
    fun _ _ ↦ (h.adj_iff).trans (and_congr Subtype.val_injective.ne_iff Iff.rfl)⟩

/-- Metric isometries preserve penny embeddings. -/
theorem IsPennyEmbedding.map_isometry {G : SimpleGraph V} {r : ℝ} {f : V → E}
    (h : IsPennyEmbedding G r f) {g : E → E'} (hg : Isometry g) :
    IsPennyEmbedding G r (g ∘ f) :=
  ⟨h.pos, fun u v hEq ↦ by_contra fun huv ↦ by
      have hle := h.two_mul_le_dist huv
      dsimp only [Function.comp_apply] at hEq
      rw [← hg.dist_eq, hEq, _root_.dist_self] at hle
      linarith [h.pos],
    fun u v huv ↦ by simpa [Function.comp_apply, hg.dist_eq] using h.two_mul_le_dist huv,
    fun u v ↦ by simpa [Function.comp_apply, hg.dist_eq] using h.adj_iff (u := u) (v := v)⟩

/-- Positive dilation by `c > 0` scales a radius-`r` penny embedding to radius `c * r`. -/
theorem IsPennyEmbedding.map_smul {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    {G : SimpleGraph V} {r c : ℝ} (hc : 0 < c) {f : V → F}
    (h : IsPennyEmbedding G r f) :
    IsPennyEmbedding G (c * r) (fun v ↦ c • f v) := by
  refine ⟨mul_pos hc h.pos, fun u v hEq ↦ h.injective (smul_right_injective F hc.ne' hEq),
    fun u v huv ↦ ?_, fun u v ↦ ?_⟩
  · rw [dist_smul₀, Real.norm_of_nonneg hc.le]
    nlinarith [h.two_mul_le_dist huv]
  · rw [h.adj_iff, dist_smul₀, Real.norm_of_nonneg hc.le]
    refine and_congr Iff.rfl ⟨fun hd ↦ by nlinarith, fun hd ↦ ?_⟩
    have hc2 : 2 * (c * r) = c * (2 * r) := by ring
    rw [hc2] at hd
    exact mul_left_cancel₀ hc.ne' hd

/-- Precomposition with a graph isomorphism preserves penny embeddings. -/
theorem IsPennyEmbedding.comap_iso {H : SimpleGraph W} {G : SimpleGraph V} (e : H ≃g G)
    {r : ℝ} {f : V → E} (h : IsPennyEmbedding G r f) :
    IsPennyEmbedding H r (f ∘ e) :=
  ⟨h.pos, h.injective.comp e.injective, fun _ _ huv ↦ h.two_mul_le_dist (e.injective.ne huv),
    fun u v ↦ by
      rw [← e.map_rel_iff, h.adj_iff, Function.comp_apply, Function.comp_apply, e.injective.ne_iff]⟩

end PennyDefs

section PennyGraphIn

variable {V W E' : Type*} [PseudoMetricSpace E']

/-- A simple graph `G` is a **penny graph in `E`** if it admits a radius-`r` penny embedding into
`E` for some `r > 0`. -/
def IsPennyGraphIn (E : Type*) [PseudoMetricSpace E] (G : SimpleGraph V) : Prop :=
  ∃ (r : ℝ) (f : V → E), IsPennyEmbedding G r f

/-- Explicit unfolding of `EuclideanGeometry.IsPennyGraphIn`. -/
theorem isPennyGraphIn_def (E : Type*) [PseudoMetricSpace E] (G : SimpleGraph V) :
    IsPennyGraphIn E G ↔ ∃ (r : ℝ) (f : V → E), IsPennyEmbedding G r f := Iff.rfl

/-- A simple graph `G` is a **planar penny graph** when it is a penny graph in `ℝ²`. -/
abbrev IsPlanarPennyGraph (G : SimpleGraph V) : Prop :=
  IsPennyGraphIn (EuclideanSpace ℝ (Fin 2)) G

/-- A simple graph `G` is a **toroidal penny graph** when it is a penny graph on the flat square
torus `Dynamics.EuclideanTorus 2`. -/
abbrev IsToroidalPennyGraph (G : SimpleGraph V) : Prop :=
  IsPennyGraphIn (EuclideanTorus 2) G

/-- Induced-subgraph permanence of `EuclideanGeometry.IsPennyGraphIn`. -/
theorem IsPennyGraphIn.induce {E : Type*} [PseudoMetricSpace E] {G : SimpleGraph V}
    (h : IsPennyGraphIn E G) (s : Set V) :
    IsPennyGraphIn E (G.induce s) :=
  let ⟨r, _, hf⟩ := h
  ⟨r, _, hf.induce s⟩

/-- Graph isomorphisms preserve and reflect `EuclideanGeometry.IsPennyGraphIn`. -/
theorem Iso.isPennyGraphIn_iff {E : Type*} [PseudoMetricSpace E] {H : SimpleGraph W}
    {G : SimpleGraph V} (e : H ≃g G) :
    IsPennyGraphIn E H ↔ IsPennyGraphIn E G :=
  ⟨fun ⟨r, _, hf⟩ ↦ ⟨r, _, hf.comap_iso e.symm⟩, fun ⟨r, _, hf⟩ ↦ ⟨r, _, hf.comap_iso e⟩⟩

/-- Metric isometries transfer `EuclideanGeometry.IsPennyGraphIn` forward. -/
theorem IsPennyGraphIn.map_isometry {E : Type*} [PseudoMetricSpace E] {G : SimpleGraph V}
    (h : IsPennyGraphIn E G) {g : E → E'} (hg : Isometry g) : IsPennyGraphIn E' G :=
  let ⟨r, f, hf⟩ := h
  ⟨r, g ∘ f, hf.map_isometry hg⟩

/-- Positive dilation on a real normed space permits normalizing a penny embedding to radius `1 / 2`
(unit contact distance). -/
theorem IsPennyGraphIn.exists_unit_embedding {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : SimpleGraph V} (h : IsPennyGraphIn F G) :
    ∃ f : V → F, IsPennyEmbedding G (1 / 2) f := by
  obtain ⟨r, f, hf⟩ := h
  refine ⟨fun v ↦ (2 * r)⁻¹ • f v, ?_⟩
  have hc : 0 < (2 * r)⁻¹ := inv_pos.mpr (by linarith [hf.pos])
  have hsm := hf.map_smul hc
  rwa [show (2 * r)⁻¹ * r = 1 / 2 by field_simp [hf.pos.ne']] at hsm

/-- Planar penny graphs are equivalently penny graphs in `ℂ`. -/
theorem isPlanarPennyGraph_iff_complex {G : SimpleGraph V} :
    IsPlanarPennyGraph G ↔ IsPennyGraphIn ℂ G :=
  ⟨fun h ↦ h.map_isometry planeToComplexL2.isometry,
    fun h ↦ h.map_isometry planeToComplexL2.symm.isometry⟩

end PennyGraphIn

/-! ### 2. Straight-line planarity of planar penny graphs and Kuratowski obstructions -/

section PlanarPenny

variable {V : Type*}

private lemma dist_add_segment_eq {a b : ℂ} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    dist a (s • a + t • b) + dist (s • a + t • b) b = dist a b := by
  have hs' : s = 1 - t := by linarith
  have ht' : t = 1 - s := by linarith
  have h1 : a - (s • a + t • b) = t • (a - b) := by
    rw [hs', sub_smul, one_smul]; simp only [Complex.real_smul]; ring
  have h2 : (s • a + t • b) - b = s • (a - b) := by
    rw [ht', sub_smul, one_smul]; simp only [Complex.real_smul]; ring
  rw [dist_eq_norm, dist_eq_norm, h1, h2, norm_smul, norm_smul,
    Real.norm_of_nonneg ht, Real.norm_of_nonneg hs, ← dist_eq_norm, ← add_mul, add_comm t s,
    hst, one_mul]

private lemma real_inner_eq_mul_norm_of_norm_add {x y : ℂ} (h : ‖x + y‖ = ‖x‖ + ‖y‖) :
    inner ℝ x y = ‖x‖ * ‖y‖ := by
  have hsq := norm_add_sq_real x y
  rw [h] at hsq
  linarith

private lemma openSegment_disjoint_of_penny {a b c d : ℂ} {L : ℝ} (hL : 0 < L)
    (hab : dist a b = L) (hcd : dist c d = L)
    (hac : L ≤ dist a c) (had : L ≤ dist a d) (hbc : L ≤ dist b c) (hbd : L ≤ dist b d) :
    Disjoint (openSegment ℝ a b) (openSegment ℝ c d) := by
  rw [Set.disjoint_left]
  rintro z ⟨s₁, t₁, hs₁, ht₁, hst₁, rfl⟩ ⟨s₂, t₂, hs₂, ht₂, hst₂, hz⟩
  have h1 : dist a (s₁ • a + t₁ • b) + dist (s₁ • a + t₁ • b) b = L := by
    rw [dist_add_segment_eq hs₁.le ht₁.le hst₁, hab]
  have h2 : dist c (s₂ • c + t₂ • d) + dist (s₂ • c + t₂ • d) d = L := by
    rw [dist_add_segment_eq hs₂.le ht₂.le hst₂, hcd]
  rw [← hz] at h1
  set p := s₂ • c + t₂ • d
  rw [_root_.dist_comm p b] at h1
  rw [_root_.dist_comm c p] at h2
  have htri1 := dist_triangle a p c
  have htri2 := dist_triangle a p d
  have htri3 := dist_triangle b p c
  have htri4 := dist_triangle b p d
  have heq_ac : dist a c = dist a p + dist p c := by linarith
  have heq_bc : dist b c = dist b p + dist p c := by linarith
  have hap_pos : 0 < ‖a - p‖ := by
    rw [← dist_eq_norm, hz]
    have hsub : a - (s₁ • a + t₁ • b) = t₁ • (a - b) := by
      have : s₁ = 1 - t₁ := by linarith
      rw [this, sub_smul, one_smul]; simp only [Complex.real_smul]; ring
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg ht₁.le, ← dist_eq_norm, hab]
    exact mul_pos ht₁ hL
  have hbp_pos : 0 < ‖b - p‖ := by
    rw [← dist_eq_norm, hz]
    have hsub : b - (s₁ • a + t₁ • b) = s₁ • (b - a) := by
      have : t₁ = 1 - s₁ := by linarith
      rw [this, sub_smul, one_smul]; simp only [Complex.real_smul]; ring
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg hs₁.le, ← dist_eq_norm,
      _root_.dist_comm b a, hab]
    exact mul_pos hs₁ hL
  have hpc_pos : 0 < ‖p - c‖ := by
    rw [← dist_eq_norm]
    have hsub : (s₂ • c + t₂ • d) - c = t₂ • (d - c) := by
      have : s₂ = 1 - t₂ := by linarith
      rw [this, sub_smul, one_smul]; simp only [Complex.real_smul]; ring
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg ht₂.le, ← dist_eq_norm,
      _root_.dist_comm d c, hcd]
    exact mul_pos ht₂ hL
  have hinner1 : inner ℝ (a - p) (p - c) = ‖a - p‖ * ‖p - c‖ := by
    refine real_inner_eq_mul_norm_of_norm_add ?_
    rw [show (a - p) + (p - c) = a - c by abel, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm]
    exact heq_ac
  have hinner2 : inner ℝ (b - p) (p - c) = ‖b - p‖ * ‖p - c‖ := by
    refine real_inner_eq_mul_norm_of_norm_add ?_
    rw [show (b - p) + (p - c) = b - c by abel, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm]
    exact heq_bc
  have hopp : s₁ • (a - p) + t₁ • (b - p) = 0 := by
    rw [hz]
    have hs₁c : (s₁ : ℂ) = 1 - t₁ := by exact_mod_cast (by linarith : s₁ = 1 - t₁)
    simp only [Complex.real_smul]
    rw [hs₁c]
    ring
  have hdot : inner ℝ (s₁ • (a - p) + t₁ • (b - p)) (p - c) = 0 := by rw [hopp, inner_zero_left]
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hinner1, hinner2] at hdot
  have hpos : 0 < (s₁ * ‖a - p‖ + t₁ * ‖b - p‖) * ‖p - c‖ := by positivity
  linarith

private lemma openSegment_disjoint_of_shared {a b d : ℂ} {L : ℝ} (hL : 0 < L)
    (hab : dist a b = L) (had : dist a d = L) (hbd : b ≠ d) :
    Disjoint (openSegment ℝ a b) (openSegment ℝ a d) := by
  rw [Set.disjoint_left]
  rintro z ⟨s₁, t₁, hs₁, ht₁, hst₁, rfl⟩ ⟨s₂, t₂, hs₂, ht₂, hst₂, hz⟩
  have hsub : t₁ • (b - a) = t₂ • (d - a) := by
    have h1 : (s₁ • a + t₁ • b) - a = t₁ • (b - a) := by
      have : s₁ = 1 - t₁ := by linarith
      rw [this, sub_smul, one_smul]; simp only [Complex.real_smul]; ring
    have h2 : (s₂ • a + t₂ • d) - a = t₂ • (d - a) := by
      have : s₂ = 1 - t₂ := by linarith
      rw [this, sub_smul, one_smul]; simp only [Complex.real_smul]; ring
    rw [← h1, ← h2, hz]
  have hnorm := congrArg norm hsub
  rw [norm_smul, norm_smul, Real.norm_of_nonneg ht₁.le, Real.norm_of_nonneg ht₂.le,
    ← dist_eq_norm, _root_.dist_comm b a, hab, ← dist_eq_norm, _root_.dist_comm d a, had] at hnorm
  have ht_eq : t₁ = t₂ := mul_right_cancel₀ hL.ne' hnorm
  rw [ht_eq] at hsub
  have hba_eq := smul_right_injective ℂ ht₂.ne' hsub
  exact hbd (by linear_combination hba_eq)

private lemma path_segment_image_Ioo (a b : ℂ) :
    _root_.Path.segment a b '' Set.Ioo (0 : I) 1 = openSegment ℝ a b := by
  ext z
  simp only [Set.mem_image, Set.mem_Ioo, _root_.Path.segment_apply, AffineMap.lineMap_apply_module,
    openSegment_eq_image, Subtype.exists]
  constructor
  · rintro ⟨t, ht01, ⟨ht0, ht1⟩, rfl⟩
    exact ⟨t, ⟨Subtype.mk_lt_mk.mp ht0, Subtype.mk_lt_mk.mp ht1⟩, by simp [sub_smul, one_smul]⟩
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    exact ⟨t, ⟨ht0.le, ht1.le⟩, ⟨Subtype.mk_lt_mk.mpr ht0, Subtype.mk_lt_mk.mpr ht1⟩,
      by simp [sub_smul, one_smul]⟩

/-- Every penny embedding `ν : V → ℂ` induces a straight-line topological planar drawing
`G.IsPlanarDrawing ν (fun u v _ ↦ _root_.Path.segment (ν u) (ν v))`. -/
theorem IsPennyEmbedding.isPlanarDrawing_complex {G : SimpleGraph V} {r : ℝ} {ν : V → ℂ}
    (h : IsPennyEmbedding G r ν) :
    G.IsPlanarDrawing ν (fun u v _ ↦ _root_.Path.segment (ν u) (ν v)) := by
  let L : ℝ := 2 * r
  have hL : 0 < L := by linarith [h.pos]
  rw [isPlanarDrawing_iff]
  refine ⟨h.injective, fun u v huv ↦ _root_.Path.segment_injective_of_ne (h.injective.ne huv.ne),
    fun u v huv ↦ by simp [_root_.Path.range_segment, segment_symm],
    fun u v huv w hw ↦ ?_, fun u v u' v' huv huv' hne ↦ ?_⟩
  · rw [path_segment_image_Ioo] at hw
    obtain ⟨s, t, hs, ht, hst, hEq⟩ := hw
    by_cases hwu : w = u
    · subst hwu
      have hzero : t • (ν v - ν w) = 0 := by
        have hs' : s = 1 - t := by linarith
        rw [hs', sub_smul, one_smul] at hEq
        simp only [Complex.real_smul] at hEq ⊢
        linear_combination hEq
      rcases smul_eq_zero.mp hzero with ht0 | hdiff
      · linarith
      · exact h.injective.ne huv.ne.symm (sub_eq_zero.mp hdiff)
    · by_cases hwv : w = v
      · subst hwv
        have hzero : s • (ν u - ν w) = 0 := by
          have ht' : t = 1 - s := by linarith
          rw [ht', sub_smul, one_smul] at hEq
          simp only [Complex.real_smul] at hEq ⊢
          linear_combination hEq
        rcases smul_eq_zero.mp hzero with hs0 | hdiff
        · linarith
        · exact h.injective.ne huv.ne (sub_eq_zero.mp hdiff)
      · have hsum : dist (ν u) (ν w) + dist (ν w) (ν v) = dist (ν u) (ν v) := by
          rw [← hEq]
          exact dist_add_segment_eq hs.le ht.le hst
        have h1 : L ≤ dist (ν u) (ν w) := h.two_mul_le_dist (Ne.symm hwu)
        have h2 : L ≤ dist (ν w) (ν v) := h.two_mul_le_dist hwv
        have h3 : dist (ν u) (ν v) = L := h.dist_eq_of_adj huv
        linarith
  · rw [path_segment_image_Ioo, path_segment_image_Ioo]
    have hab : dist (ν u) (ν v) = L := h.dist_eq_of_adj huv
    have hcd : dist (ν u') (ν v') = L := h.dist_eq_of_adj huv'
    by_cases h_uu' : u = u'
    · subst h_uu'
      have hvv : v ≠ v' := fun hEq ↦ hne (by subst hEq; rfl)
      exact openSegment_disjoint_of_shared hL hab hcd (h.injective.ne hvv)
    · by_cases h_uv' : u = v'
      · subst h_uv'
        have hvu : v ≠ u' := fun hEq ↦ hne (by subst hEq; exact Sym2.eq_swap)
        rw [openSegment_symm (𝕜 := ℝ) (ν u') (ν u)]
        exact openSegment_disjoint_of_shared hL hab (by rw [_root_.dist_comm]; exact hcd)
          (h.injective.ne hvu)
      · by_cases h_vu' : v = u'
        · subst h_vu'
          rw [openSegment_symm (𝕜 := ℝ) (ν u) (ν v)]
          exact openSegment_disjoint_of_shared hL (by rw [_root_.dist_comm]; exact hab) hcd
            (h.injective.ne h_uv')
        · by_cases h_vv' : v = v'
          · subst h_vv'
            rw [openSegment_symm (𝕜 := ℝ) (ν u) (ν v), openSegment_symm (𝕜 := ℝ) (ν u') (ν v)]
            exact openSegment_disjoint_of_shared hL (by rw [_root_.dist_comm]; exact hab)
              (by rw [_root_.dist_comm]; exact hcd) (h.injective.ne h_uu')
          · exact openSegment_disjoint_of_penny hL hab hcd
              (h.two_mul_le_dist h_uu') (h.two_mul_le_dist h_uv')
              (h.two_mul_le_dist h_vu') (h.two_mul_le_dist h_vv')

/-- Every planar penny graph is straight-line planar (`SimpleGraph.IsStraightLinePlanar`). -/
theorem IsPlanarPennyGraph.isStraightLinePlanar {G : SimpleGraph V} (h : IsPlanarPennyGraph G) :
    G.IsStraightLinePlanar := by
  obtain ⟨r, f, hf⟩ := isPlanarPennyGraph_iff_complex.mp h
  exact ⟨f, hf.isPlanarDrawing_complex⟩

/-- Every planar penny graph is topologically planar (`SimpleGraph.IsTopologicallyPlanar`). -/
theorem IsPlanarPennyGraph.isTopologicallyPlanar {G : SimpleGraph V} (h : IsPlanarPennyGraph G) :
    G.IsTopologicallyPlanar :=
  h.isStraightLinePlanar.isTopologicallyPlanar

/-- `K₄` (`completeGraph (Fin 4)`) is not a planar penny graph, because `c(4, 2) = 5 < 6`. -/
theorem not_isPlanarPennyGraph_completeGraph_fin4 :
    ¬ IsPlanarPennyGraph (completeGraph (Fin 4)) := by
  rintro ⟨r, f, hf⟩
  have hcnt : (completeGraph (Fin 4)).edgeSet.ncard = contactNumber r (Set.range f) :=
    hf.edgeSet_ncard_eq_contactNumber
  have h6 : (completeGraph (Fin 4)).edgeSet.ncard = 6 := by
    rw [← coe_edgeFinset, Set.ncard_coe_finset]
    decide
  have hle1 : contactNumber r (Set.range f) ≤
      subsetMaxContactNumber (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) r 4 :=
    contactNumber_le_subsetMaxContactNumber (Set.subset_univ _) (Set.finite_range f)
      (by rw [Set.ncard_range_of_injective hf.injective, Nat.card_fin]) hf.isSpherePacking
  rw [subsetMaxContactNumber_univ_eq_euclideanMaxContactNumber hf.pos 4 2] at hle1
  have hle2 : euclideanMaxContactNumber 4 2 ≤ 5 :=
    (euclideanMaxContactNumber_add_two_le 2).trans (by decide)
  omega

/-- `K₅` (`completeGraph (Fin 5)`) is not a planar penny graph. -/
theorem not_isPlanarPennyGraph_completeGraph_fin5 :
    ¬ IsPlanarPennyGraph (completeGraph (Fin 5)) := fun h ↦
  not_isTopologicallyPlanar_completeGraph_fin5 h.isTopologicallyPlanar

/-- `K₃,₃` (`completeBipartiteGraph (Fin 3) (Fin 3)`) is not a planar penny graph. -/
theorem not_isPlanarPennyGraph_completeBipartiteGraph_fin3 :
    ¬ IsPlanarPennyGraph (completeBipartiteGraph (Fin 3) (Fin 3)) := fun h ↦
  not_isTopologicallyPlanar_completeBipartiteGraph_fin3 h.isTopologicallyPlanar

/-- Positive witness: `K₃` (`completeGraph (Fin 3)`) is a planar penny graph. -/
theorem exists_nontrivial_isPlanarPennyGraph :
    ∃ (V : Type) (_ : Nontrivial V) (G : SimpleGraph V), IsPlanarPennyGraph G := by
  let f : Fin 3 → EuclideanSpace ℝ (Fin 2)
    | 0 => WithLp.toLp 2 ![0, 0]
    | 1 => WithLp.toLp 2 ![2, 0]
    | 2 => WithLp.toLp 2 ![1, Real.sqrt 3]
  have hdist : ∀ i j : Fin 3, i ≠ j → dist (f i) (f j) = 2 := by
    intro i j hij
    have hsq : dist (f i) (f j) ^ 2 = 4 := by
      rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      fin_cases i <;> fin_cases j <;>
        simp [f, Real.norm_eq_abs, sq_abs] at hij ⊢ <;> nlinarith
    nlinarith [dist_nonneg (x := f i) (y := f j)]
  refine ⟨Fin 3, inferInstance, completeGraph (Fin 3), 1, f, by norm_num, ?_, ?_, ?_⟩
  · intro i j hij
    by_contra hne
    have h2 := hdist i j hne
    rw [hij, _root_.dist_self] at h2
    norm_num at h2
  · intro i j hij
    rw [hdist i j hij]; norm_num
  · intro i j
    simp only [completeGraph_eq_top, top_adj, ne_eq, mul_one]
    exact ⟨fun hij ↦ ⟨hij, hdist i j hij⟩, fun h ↦ h.1⟩

/-- Negative witness: `K₄` is not a planar penny graph. -/
theorem exists_nontrivial_not_isPlanarPennyGraph :
    ∃ (V : Type) (_ : Nontrivial V) (G : SimpleGraph V), ¬ IsPlanarPennyGraph G :=
  ⟨Fin 4, inferInstance, completeGraph (Fin 4), not_isPlanarPennyGraph_completeGraph_fin4⟩

end PlanarPenny

end EuclideanGeometry
