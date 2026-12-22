module

public import PaperLib.Geometry.Group.HyperbolicBoundaryAction
public import PaperLib.Geometry.Group.WordMetric
public import PaperLib.Topology.GeodesicQuasiIsometry

import TauCeti.GroupTheory.LyndonLength.FreeGroup

/-!
# Isometric Cayley Graph Actions, Acylindrical Hyperbolicity, and Finite Quotients

This module constructs the canonical isometric left-multiplication action of a group $G$ on the
unit-edge metric realization `(SimpleGraph.mulCayley S).toUnitMetricGraph.Point` of its Cayley
graph, defines universe-polymorphic acylindrical hyperbolicity (`Group.IsAcylindricallyHyperbolic`)
and its Cayley-graph specialization (`Group.HasHyperbolicAcylindricalCayley`), proves
Minasyan–Osin quotient stability under finite normal subgroups
(`Group.HasHyperbolicAcylindricalCayley.quotient_of_finite`), and exhibits (Lean with standard
axioms) positive and
negative witnesses on `FreeGroup (Fin 2)` and finite groups.

## Main declarations

- `SimpleGraph.Iso.toUnitMetricGraphCombIso`,
  `SimpleGraph.instMulActionUnitMetricGraphMulCayley`,
  `SimpleGraph.instIsIsometricSMulUnitMetricGraphMulCayley`,
  `SimpleGraph.smul_mulCayley_vertex`, `SimpleGraph.smul_toUnitMetricGraphVertex_mulCayley`,
  `SimpleGraph.exists_smul_vertex_one_dist_le_half`, `SimpleGraph.limitSet_mulCayley_eq_univ`:
  isometric left action of $G$ on `(SimpleGraph.mulCayley S).toUnitMetricGraph.Point` and full
  orbital limit set when `Subgroup.closure S = ⊤`.
- `Group.IsAcylindricallyHyperbolic`, `Group.isAcylindricallyHyperbolic_def`,
  `Group.isAcylindricallyHyperbolic_iff`, `Group.isAcylindricallyHyperbolic_congr`:
  universe-polymorphic acylindrical hyperbolicity predicate and isomorphism invariance.
- `Group.HasHyperbolicAcylindricalCayley`, `Group.hasHyperbolicAcylindricalCayley_def`,
  `Group.hasHyperbolicAcylindricalCayley_iff`, `Group.hasHyperbolicAcylindricalCayley_congr`,
  `Group.HasHyperbolicAcylindricalCayley.isAcylindricallyHyperbolic`: Cayley-graph acylindrical
  hyperbolicity and bridge to `Group.IsAcylindricallyHyperbolic`.
- `Group.HasHyperbolicAcylindricalCayley.quotient_of_finite`: Minasyan–Osin stability of
  `Group.HasHyperbolicAcylindricalCayley` under quotients by finite normal subgroups.
- `Group.Generators.isAcylindrical_mulCayley_of_finite`,
  `Group.hasHyperbolicAcylindricalCayley_freeGroup_fin_two`,
  `Group.isAcylindricallyHyperbolic_freeGroup_fin_two`,
  `Group.not_isAcylindricallyHyperbolic_of_finite`: finite-generator acylindricity and concrete
  witnesses on `FreeGroup (Fin 2)` and finite groups.
-/

@[expose] public section

open Filter Set Topology

universe u v

/-! ### 1. Canonical Isometric Left Action on Unit-Edge Cayley Graphs -/

namespace SimpleGraph

section UnitMetricGraphIso

variable {V₁ V₂ V₃ : Type*}
  {Γ₁ : SimpleGraph V₁} {Γ₂ : SimpleGraph V₂} {Γ₃ : SimpleGraph V₃}

/-- A graph isomorphism `φ : Γ₁ ≃g Γ₂` induces a combinatorial metric-graph isomorphism
between `Γ₁.toUnitMetricGraph` and `Γ₂.toUnitMetricGraph`. -/
noncomputable def Iso.toUnitMetricGraphCombIso (φ : Γ₁ ≃g Γ₂) :
    Γ₁.toUnitMetricGraph.CombIso Γ₂.toUnitMetricGraph where
  vEquiv := φ.toEquiv
  bEdgeEquiv :=
    { toFun := fun e ↦ ⟨Sym2.map φ e.val, by
        rcases e with ⟨⟨a, b⟩, he⟩
        exact Γ₂.mem_edgeSet.mpr (φ.map_rel_iff.mpr (Γ₁.mem_edgeSet.mp he))⟩
      invFun := fun e ↦ ⟨Sym2.map φ.symm e.val, by
        rcases e with ⟨⟨a, b⟩, he⟩
        exact Γ₁.mem_edgeSet.mpr (φ.symm.map_rel_iff.mpr (Γ₂.mem_edgeSet.mp he))⟩
      left_inv := fun e ↦ by ext : 1; rcases e with ⟨⟨a, b⟩, _⟩; simp
      right_inv := fun e ↦ by ext : 1; rcases e with ⟨⟨a, b⟩, _⟩; simp }
  rayEquiv := Equiv.refl Empty
  edgeLen_eq _ := rfl
  endpoints_eq e := by
    rcases e with ⟨⟨a, b⟩, he⟩
    have h1 : s(Γ₁.toUnitMetricGraph.src ⟨s(a, b), he⟩,
        Γ₁.toUnitMetricGraph.tgt ⟨s(a, b), he⟩) = s(a, b) :=
      SimpleGraph.toUnitMetricGraph_endpoints Γ₁ ⟨s(a, b), he⟩
    have h2 := SimpleGraph.toUnitMetricGraph_endpoints Γ₂
      ⟨Sym2.map φ s(a, b),
        Γ₂.mem_edgeSet.mpr (φ.map_rel_iff.mpr (Γ₁.mem_edgeSet.mp he))⟩
    dsimp only [Equiv.coe_fn_mk] at h2 ⊢
    rw [h2, ← h1]
    rfl
  rayOrigin_eq r := Empty.elim r

@[simp, grind =]
theorem Iso.toUnitMetricGraphCombIso_vEquiv (φ : Γ₁ ≃g Γ₂) :
    φ.toUnitMetricGraphCombIso.vEquiv = φ.toEquiv := rfl

@[simp]
theorem Iso.refl_toUnitMetricGraphCombIso (Γ : SimpleGraph V₁) :
    (SimpleGraph.Iso.refl : Γ ≃g Γ).toUnitMetricGraphCombIso =
      MetricGraph.CombIso.refl Γ.toUnitMetricGraph := by
  ext x; exacts [rfl, by rcases x with ⟨⟨a, b⟩, _⟩; rfl, Empty.elim x]

/-- Functoriality of `SimpleGraph.Iso.toUnitMetricGraphCombIso` under graph-isomorphism
composition. -/
theorem Iso.comp_toUnitMetricGraphCombIso (ψ : Γ₂ ≃g Γ₃) (φ : Γ₁ ≃g Γ₂) :
    (ψ.comp φ).toUnitMetricGraphCombIso =
      φ.toUnitMetricGraphCombIso.trans ψ.toUnitMetricGraphCombIso := by
  ext x; exacts [rfl, by rcases x with ⟨⟨a, b⟩, _⟩; rfl, Empty.elim x]

private lemma unitMetricGraph_edge_orient_ne
    (Φ : Γ₁.toUnitMetricGraph.CombIso Γ₂.toUnitMetricGraph)
    (e : { p : Sym2 V₁ // p ∈ Γ₁.edgeSet })
    (hrev : Γ₂.toUnitMetricGraph.src (Φ.bEdgeEquiv e) =
      Φ.vEquiv (Γ₁.toUnitMetricGraph.tgt e)) :
    ¬ (Γ₂.toUnitMetricGraph.src (Φ.bEdgeEquiv e) =
        Φ.vEquiv (Γ₁.toUnitMetricGraph.src e) ∧
      Γ₂.toUnitMetricGraph.tgt (Φ.bEdgeEquiv e) =
        Φ.vEquiv (Γ₁.toUnitMetricGraph.tgt e)) :=
  fun ⟨hs, _⟩ ↦ Γ₁.ne_of_adj (Γ₁.toUnitMetricGraph_adj e)
    (Φ.vEquiv.injective (hs.symm.trans hrev))

/-- Composition law for induced point bijections on unit-edge realizations of simple graphs. -/
theorem Iso.toUnitMetricGraphCombIso_trans_pointEquiv (φ : Γ₁ ≃g Γ₂)
    (ψ : Γ₂ ≃g Γ₃) (x : Γ₁.toUnitMetricGraph.Point) :
    (φ.toUnitMetricGraphCombIso.trans ψ.toUnitMetricGraphCombIso).pointEquiv x =
      ψ.toUnitMetricGraphCombIso.pointEquiv (φ.toUnitMetricGraphCombIso.pointEquiv x) := by
  classical
  cases x with
  | vertex _ | ray _ _ => rfl
  | edge e s =>
    set Φ := φ.toUnitMetricGraphCombIso
    set Ψ := ψ.toUnitMetricGraphCombIso
    have htv : (Φ.trans Ψ).vEquiv = Φ.vEquiv.trans Ψ.vEquiv := rfl
    have hte : (Φ.trans Ψ).bEdgeEquiv = Φ.bEdgeEquiv.trans Ψ.bEdgeEquiv := rfl
    rw [← MetricGraph.edgeMap_coe_Ioo]
    rcases Φ.endpoints_or e with ⟨h1s, h1t⟩ | ⟨h1s, h1t⟩
    · have hc1 := And.intro h1s h1t
      rw [Φ.pointEquiv_edgeMap_of_preserve e hc1 s.val]
      rcases Ψ.endpoints_or (Φ.bEdgeEquiv e) with ⟨h2s, h2t⟩ | ⟨h2s, h2t⟩
      · rw [(Φ.trans Ψ).pointEquiv_edgeMap_of_preserve e
            ⟨h2s.trans (congrArg Ψ.vEquiv h1s), h2t.trans (congrArg Ψ.vEquiv h1t)⟩ s.val,
          Ψ.pointEquiv_edgeMap_of_preserve (Φ.bEdgeEquiv e) ⟨h2s, h2t⟩ s.val, hte]
        rfl
      · have hc2 := unitMetricGraph_edge_orient_ne Ψ (Φ.bEdgeEquiv e) h2s
        have hc12 := unitMetricGraph_edge_orient_ne (Φ.trans Ψ) e
          (h2s.trans (congrArg Ψ.vEquiv h1t))
        rw [(Φ.trans Ψ).pointEquiv_edgeMap_of_reverse e hc12 s.val,
          Ψ.pointEquiv_edgeMap_of_reverse (Φ.bEdgeEquiv e) hc2 s.val, hte, Φ.edgeLen_eq e]
        rfl
    · have hc1 := unitMetricGraph_edge_orient_ne Φ e h1s
      rw [Φ.pointEquiv_edgeMap_of_reverse e hc1 s.val]
      rcases Ψ.endpoints_or (Φ.bEdgeEquiv e) with ⟨h2s, h2t⟩ | ⟨h2s, h2t⟩
      · have hc12 := unitMetricGraph_edge_orient_ne (Φ.trans Ψ) e
          (h2s.trans (congrArg Ψ.vEquiv h1s))
        rw [(Φ.trans Ψ).pointEquiv_edgeMap_of_reverse e hc12 s.val,
          Ψ.pointEquiv_edgeMap_of_preserve (Φ.bEdgeEquiv e) ⟨h2s, h2t⟩, hte]
        rfl
      · have hc2 := unitMetricGraph_edge_orient_ne Ψ (Φ.bEdgeEquiv e) h2s
        rw [(Φ.trans Ψ).pointEquiv_edgeMap_of_preserve e
            ⟨h2s.trans (congrArg Ψ.vEquiv h1t), h2t.trans (congrArg Ψ.vEquiv h1s)⟩ s.val,
          Ψ.pointEquiv_edgeMap_of_reverse (Φ.bEdgeEquiv e) hc2, hte, Φ.edgeLen_eq e,
          sub_sub_cancel]
        rfl

end UnitMetricGraphIso

section CayleyUnitAction

variable {G : Type*} [Group G]

/-- Canonical left-multiplication action of `G` on the unit-edge Cayley graph realization
`(SimpleGraph.mulCayley S).toUnitMetricGraph.Point`, induced by `SimpleGraph.mulCayleyLeftIso`. -/
noncomputable instance instMulActionUnitMetricGraphMulCayley (S : Set G) :
    MulAction G (SimpleGraph.mulCayley S).toUnitMetricGraph.Point where
  smul g x := (SimpleGraph.mulCayleyLeftIso S g).toUnitMetricGraphCombIso.pointEquiv x
  one_smul x := by
    change (SimpleGraph.mulCayleyLeftIso S 1).toUnitMetricGraphCombIso.pointEquiv x = x
    rw [SimpleGraph.mulCayleyLeftIso_one, Iso.refl_toUnitMetricGraphCombIso,
      MetricGraph.CombIso.refl_pointEquiv]
    rfl
  mul_smul g h x := by
    change (SimpleGraph.mulCayleyLeftIso S (g * h)).toUnitMetricGraphCombIso.pointEquiv x =
      (SimpleGraph.mulCayleyLeftIso S g).toUnitMetricGraphCombIso.pointEquiv
        ((SimpleGraph.mulCayleyLeftIso S h).toUnitMetricGraphCombIso.pointEquiv x)
    rw [SimpleGraph.mulCayleyLeftIso_mul, Iso.comp_toUnitMetricGraphCombIso,
      Iso.toUnitMetricGraphCombIso_trans_pointEquiv]

/-- Left multiplication by `g : G` acts isometrically on
`(SimpleGraph.mulCayley S).toUnitMetricGraph.Point` when `SimpleGraph.mulCayley S` is
connected. -/
instance instIsIsometricSMulUnitMetricGraphMulCayley (S : Set G)
    [Fact (SimpleGraph.mulCayley S).Connected] :
    IsIsometricSMul G (SimpleGraph.mulCayley S).toUnitMetricGraph.Point where
  isometry_smul g :=
    (SimpleGraph.mulCayleyLeftIso S g).toUnitMetricGraphCombIso.toIsometryEquiv.isometry

@[simp, grind =]
theorem smul_mulCayley_vertex (S : Set G) (g v : G) :
    g • (MetricGraph.Point.vertex v : (SimpleGraph.mulCayley S).toUnitMetricGraph.Point) =
      .vertex (g * v) := rfl

@[simp, grind =]
theorem smul_toUnitMetricGraphVertex_mulCayley (S : Set G) (g : G)
    (x : (SimpleGraph.mulCayley S).WithGraphDist) :
    g • (SimpleGraph.mulCayley S).toUnitMetricGraphVertex x = .vertex (g * x.toVert) := rfl

/-- Every point of `(SimpleGraph.mulCayley S).toUnitMetricGraph.Point` lies within distance
`1 / 2` of the `G`-orbit of `.vertex (1 : G)` whenever `SimpleGraph.mulCayley S` is connected. -/
theorem exists_smul_vertex_one_dist_le_half (S : Set G)
    [Fact (SimpleGraph.mulCayley S).Connected]
    (x : (SimpleGraph.mulCayley S).toUnitMetricGraph.Point) :
    ∃ g : G, Dist.dist (g • (MetricGraph.Point.vertex (1 : G) :
      (SimpleGraph.mulCayley S).toUnitMetricGraph.Point)) x ≤ 1 / 2 := by
  obtain ⟨v, hv⟩ := SimpleGraph.exists_vertex_dist_le_half x
  refine ⟨v, ?_⟩
  rw [smul_mulCayley_vertex, mul_one]
  exact hv

/-- When `SimpleGraph.mulCayley S` is connected and its unit-edge realization is Gromov
hyperbolic, the orbital limit set of `G` based at `.vertex (1 : G)` is `Set.univ`. -/
theorem limitSet_mulCayley_eq_univ (S : Set G) [Fact (SimpleGraph.mulCayley S).Connected]
    [Metric.IsGromovHyperbolic (SimpleGraph.mulCayley S).toUnitMetricGraph.Point] :
    MulAction.limitSet G (MetricGraph.Point.vertex (1 : G) :
      (SimpleGraph.mulCayley S).toUnitMetricGraph.Point) = Set.univ :=
  MulAction.limitSet_eq_univ_of_cobounded ⟨1 / 2, exists_smul_vertex_one_dist_le_half S⟩

end CayleyUnitAction

end SimpleGraph

/-! ### 2. Acylindrically Hyperbolic Groups and Cayley-Graph Characterization -/

section TransferHelpers

private lemma gromovProduct_rough_ge {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {C : ℝ} {f : X → Y} (hf : Metric.IsRoughIsometricEmbedding C f) (o x y : X) :
    Metric.gromovProduct o x y - 3 / 2 * C ≤ Metric.gromovProduct (f o) (f x) (f y) := by
  rw [Metric.gromovProduct_eq, Metric.gromovProduct_eq]
  have h1 := hf.le_dist o x; have h2 := hf.le_dist o y; have h3 := hf.dist_le x y
  rw [inv_one, one_mul] at h1 h2; rw [one_mul] at h3; linarith

private lemma gromovProduct_rough_le {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {C : ℝ} {f : X → Y} (hf : Metric.IsRoughIsometricEmbedding C f) (o x y : X) :
    Metric.gromovProduct (f o) (f x) (f y) ≤ Metric.gromovProduct o x y + 3 / 2 * C := by
  rw [Metric.gromovProduct_eq, Metric.gromovProduct_eq]
  have h1 := hf.dist_le o x; have h2 := hf.dist_le o y; have h3 := hf.le_dist x y
  rw [one_mul] at h1 h2; rw [inv_one, one_mul] at h3; linarith

private lemma isGromovSeq_of_rough {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {C : ℝ} {f : X → Y} (hf : Metric.IsRoughIsometricEmbedding C f) {o : X} {u : ℕ → X}
    (hu : Metric.IsGromovSeq o u) :
    Metric.IsGromovSeq (f o) (fun n ↦ f (u n)) := fun M ↦
  let ⟨N, hN⟩ := hu (M + 3 / 2 * C)
  ⟨N, fun m hm n hn ↦ by linarith [hN m hm n hn, gromovProduct_rough_ge hf o (u m) (u n)]⟩

private lemma gromovSeqEquiv_rough_iff {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {C : ℝ} {f : X → Y} (hf : Metric.IsRoughIsometricEmbedding C f) {o : X} {u v : ℕ → X} :
    Metric.GromovSeqEquiv (f o) (fun n ↦ f (u n)) (fun n ↦ f (v n)) ↔
      Metric.GromovSeqEquiv o u v := by
  refine ⟨fun h M ↦ let ⟨N, hN⟩ := h (M + 3 / 2 * C); ⟨N, fun m hm n hn ↦
      by linarith [hN m hm n hn, gromovProduct_rough_le hf o (u m) (v n)]⟩,
    fun h M ↦ let ⟨N, hN⟩ := h (M + 3 / 2 * C); ⟨N, fun m hm n hn ↦
      by linarith [hN m hm n hn, gromovProduct_rough_ge hf o (u m) (v n)]⟩⟩

private noncomputable def roughGromovBoundaryMap {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {C : ℝ} {f : X → Y} (hf : Metric.IsRoughIsometricEmbedding C f)
    [Metric.IsGromovHyperbolic X] [Metric.IsGromovHyperbolic Y] (o : X) :
    Metric.GromovBoundary o → Metric.GromovBoundary (f o) :=
  Quotient.map (fun s ↦ ⟨fun n ↦ f (s.val n), isGromovSeq_of_rough hf s.property⟩)
    (fun _ _ h ↦ (gromovSeqEquiv_rough_iff hf).mpr h)

private lemma injective_roughGromovBoundaryMap {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {C : ℝ} {f : X → Y} (hf : Metric.IsRoughIsometricEmbedding C f)
    [Metric.IsGromovHyperbolic X] [Metric.IsGromovHyperbolic Y] (o : X) :
    Function.Injective (roughGromovBoundaryMap hf o) := by
  intro ξ₁ ξ₂
  induction ξ₁ using Metric.GromovBoundary.ind with | h u hu =>
  induction ξ₂ using Metric.GromovBoundary.ind with | h v hv =>
  change Metric.GromovBoundary.mk (fun n ↦ f (u n)) _ =
    Metric.GromovBoundary.mk (fun n ↦ f (v n)) _ →
    Metric.GromovBoundary.mk u hu = Metric.GromovBoundary.mk v hv
  rw [Metric.GromovBoundary.mk_eq_mk_iff, Metric.GromovBoundary.mk_eq_mk_iff]
  exact (gromovSeqEquiv_rough_iff hf).mp

private lemma infinite_limitSet_of_equivariant_isometry {G H X Y : Type*} [Group G] [Group H]
    (e : G ≃* H) [PseudoMetricSpace X] [PseudoMetricSpace Y] [MulAction G X] [MulAction H Y]
    {f : X → Y} (hf : Isometry f) (hequiv : ∀ (g : G) (x : X), f (g • x) = e g • f x)
    [Metric.IsGromovHyperbolic X] [Metric.IsGromovHyperbolic Y] {o : X}
    (hlim : (MulAction.limitSet G o).Infinite) :
    (MulAction.limitSet H (f o)).Infinite := by
  refine (hlim.image
    (injective_roughGromovBoundaryMap hf.isRoughIsometricEmbedding_zero o).injOn).mono ?_
  rintro _ ⟨ξ, hξ, rfl⟩
  obtain ⟨u, hu⟩ := MulAction.mem_limitSet_iff_exists_seq.mp hξ
  obtain ⟨hu', rfl⟩ := Metric.tendsto_inl_inr_iff.mp hu
  refine MulAction.mem_limitSet_iff_exists_seq.mpr ⟨fun n ↦ e (u n), ?_⟩
  rw [show (fun n ↦ Metric.GromovCompactification.inl (f o) (e (u n) • f o)) =
      (fun n ↦ Metric.GromovCompactification.inl (f o) (f (u n • o))) from
    funext fun n ↦ by rw [hequiv]]
  exact Metric.tendsto_inl_mk (isGromovSeq_of_rough hf.isRoughIsometricEmbedding_zero hu')

private lemma isAcylindrical_of_mulEquiv_isometry {G H X Y : Type*} [Group G] [Group H]
    (e : G ≃* H) [PseudoMetricSpace X] [PseudoMetricSpace Y] [MulAction G X] [MulAction H Y]
    {f : X → Y} (hf : Isometry f) (hsurj : Function.Surjective f)
    (hequiv : ∀ (g : G) (x : X), f (g • x) = e g • f x)
    (hX : MulAction.IsAcylindrical G X) :
    MulAction.IsAcylindrical H Y := by
  refine ⟨fun ε hε ↦ ?_⟩
  obtain ⟨R, hR, N, hbound⟩ := hX.acylindrical ε hε
  refine ⟨R, hR, N, fun y₁ y₂ hy ↦ ?_⟩
  obtain ⟨x₁, rfl⟩ := hsurj y₁
  obtain ⟨x₂, rfl⟩ := hsurj y₂
  obtain ⟨hfin, hcard⟩ := hbound x₁ x₂ (by rwa [hf.dist_eq] at hy)
  have hset : MulAction.coarseDoubleStabilizer H ε (f x₁) (f x₂) =
      e '' MulAction.coarseDoubleStabilizer G ε x₁ x₂ := by
    ext h; simp only [MulAction.mem_coarseDoubleStabilizer_iff, Set.mem_image]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨e.symm h, ⟨?_, ?_⟩, e.apply_symm_apply h⟩,
      fun ⟨g, ⟨h1, h2⟩, hg⟩ ↦ hg ▸ ⟨by rw [← hequiv, hf.dist_eq]; exact h1,
        by rw [← hequiv, hf.dist_eq]; exact h2⟩⟩
    · rw [← hf.dist_eq, hequiv, e.apply_symm_apply]; exact h1
    · rw [← hf.dist_eq, hequiv, e.apply_symm_apply]; exact h2
  rw [hset]; exact ⟨hfin.image e, (Set.ncard_image_le hfin).trans hcard⟩

end TransferHelpers

namespace Group

/-- A group `G` is **acylindrically hyperbolic** if it admits a non-elementary acylindrical
isometric action on a geodesic Gromov hyperbolic pseudometric space `X` in the same universe
as `G`, witnessed by an infinite orbital limit set `MulAction.limitSet G o`. -/
def IsAcylindricallyHyperbolic (G : Type u) [Group G] : Prop :=
  ∃ (X : Type u) (_ : PseudoMetricSpace X) (_ : TauCeti.IsGeodesicSpace X) (_ : MulAction G X)
    (_ : IsIsometricSMul G X) (_ : Metric.IsGromovHyperbolic X),
    MulAction.IsAcylindrical G X ∧ ∃ o : X, (MulAction.limitSet G o).Infinite

/-- Definitional unfolding of `Group.IsAcylindricallyHyperbolic`. -/
theorem isAcylindricallyHyperbolic_def (G : Type u) [Group G] :
    IsAcylindricallyHyperbolic G =
      (∃ (X : Type u) (_ : PseudoMetricSpace X) (_ : TauCeti.IsGeodesicSpace X)
        (_ : MulAction G X) (_ : IsIsometricSMul G X) (_ : Metric.IsGromovHyperbolic X),
        MulAction.IsAcylindrical G X ∧ ∃ o : X, (MulAction.limitSet G o).Infinite) := rfl

/-- Logical characterization of `Group.IsAcylindricallyHyperbolic`. -/
@[grind =]
theorem isAcylindricallyHyperbolic_iff (G : Type u) [Group G] :
    IsAcylindricallyHyperbolic G ↔
      ∃ (X : Type u) (_ : PseudoMetricSpace X) (_ : TauCeti.IsGeodesicSpace X)
        (_ : MulAction G X) (_ : IsIsometricSMul G X) (_ : Metric.IsGromovHyperbolic X),
        MulAction.IsAcylindrical G X ∧ ∃ o : X, (MulAction.limitSet G o).Infinite := Iff.rfl

/-- A group `G` has a **hyperbolic acylindrical Cayley graph** if it admits a generating subset
`S ⊆ G` (`Subgroup.closure S = ⊤`) whose unit-edge Cayley graph realization
`(SimpleGraph.mulCayley S).toUnitMetricGraph.Point` is Gromov hyperbolic with acylindrical left
`G`-action and infinite orbital limit set at `.vertex (1 : G)`. -/
def HasHyperbolicAcylindricalCayley (G : Type u) [Group G] : Prop :=
  ∃ S : Set G, ∃ hS : Subgroup.closure S = ⊤,
    let _ : Fact (SimpleGraph.mulCayley S).Connected :=
      ⟨SimpleGraph.mulCayley_connected_iff.mpr hS⟩
    ∃ (_ : Metric.IsGromovHyperbolic (SimpleGraph.mulCayley S).toUnitMetricGraph.Point),
      MulAction.IsAcylindrical G (SimpleGraph.mulCayley S).toUnitMetricGraph.Point ∧
        (MulAction.limitSet G (MetricGraph.Point.vertex (1 : G) :
          (SimpleGraph.mulCayley S).toUnitMetricGraph.Point)).Infinite

/-- Definitional unfolding of `Group.HasHyperbolicAcylindricalCayley`. -/
theorem hasHyperbolicAcylindricalCayley_def (G : Type u) [Group G] :
    HasHyperbolicAcylindricalCayley G =
      (∃ S : Set G, ∃ hS : Subgroup.closure S = ⊤,
        let _ : Fact (SimpleGraph.mulCayley S).Connected :=
          ⟨SimpleGraph.mulCayley_connected_iff.mpr hS⟩
        ∃ (_ : Metric.IsGromovHyperbolic (SimpleGraph.mulCayley S).toUnitMetricGraph.Point),
          MulAction.IsAcylindrical G (SimpleGraph.mulCayley S).toUnitMetricGraph.Point ∧
            (MulAction.limitSet G (MetricGraph.Point.vertex (1 : G) :
              (SimpleGraph.mulCayley S).toUnitMetricGraph.Point)).Infinite) := rfl

/-- Logical characterization of `Group.HasHyperbolicAcylindricalCayley`. -/
@[grind =]
theorem hasHyperbolicAcylindricalCayley_iff (G : Type u) [Group G] :
    HasHyperbolicAcylindricalCayley G ↔
      ∃ S : Set G, ∃ hS : Subgroup.closure S = ⊤,
        let _ : Fact (SimpleGraph.mulCayley S).Connected :=
          ⟨SimpleGraph.mulCayley_connected_iff.mpr hS⟩
        ∃ (_ : Metric.IsGromovHyperbolic (SimpleGraph.mulCayley S).toUnitMetricGraph.Point),
          MulAction.IsAcylindrical G (SimpleGraph.mulCayley S).toUnitMetricGraph.Point ∧
            (MulAction.limitSet G (MetricGraph.Point.vertex (1 : G) :
              (SimpleGraph.mulCayley S).toUnitMetricGraph.Point)).Infinite := Iff.rfl

/-- Any group with a hyperbolic acylindrical Cayley graph is acylindrically hyperbolic. -/
theorem HasHyperbolicAcylindricalCayley.isAcylindricallyHyperbolic {G : Type u} [Group G]
    (hG : HasHyperbolicAcylindricalCayley G) : IsAcylindricallyHyperbolic G := by
  obtain ⟨S, hS, hhyp, hacyl, hlim⟩ := hG
  let _ : Fact (SimpleGraph.mulCayley S).Connected :=
    ⟨SimpleGraph.mulCayley_connected_iff.mpr hS⟩
  exact ⟨(SimpleGraph.mulCayley S).toUnitMetricGraph.Point, inferInstance, inferInstance,
    inferInstance, inferInstance, hhyp, hacyl, MetricGraph.Point.vertex (1 : G), hlim⟩

private lemma isAcylindricallyHyperbolic_of_mulEquiv {G : Type u} {H : Type v}
    [Group G] [Group H] (e : G ≃* H) (hG : IsAcylindricallyHyperbolic G) :
    IsAcylindricallyHyperbolic H := by
  classical
  rcases hG with ⟨X, _, _, _, _, _, hacyl, o, hlim⟩
  let γ : X → X → ℝ → X := fun x y ↦
    Classical.choose (TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x y)
  have hγ : ∀ x y : X, TauCeti.IsGeodesicSegment (γ x y) x y := fun x y ↦
    Classical.choose_spec (TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x y)
  let S : ℕ → Set X := Nat.rec {o} fun _ sn ↦
    (⋃ g : G, (g • ·) '' sn) ∪
      ⋃ x ∈ sn, ⋃ y ∈ sn, γ x y '' Set.Icc (0 : ℝ) 1
  have hS_mono : ∀ n : ℕ, S n ⊆ S (n + 1) := fun n z hz ↦
    Or.inl (Set.mem_iUnion.mpr ⟨1, z, hz, one_smul G z⟩)
  have hSmall_G : Small.{v, u} G := ⟨⟨H, ⟨e.toEquiv⟩⟩⟩
  have hSmall_S : ∀ n : ℕ, Small.{v, u} ↥(S n) := by
    intro n
    induction n with
    | zero => exact small_single o
    | succ n ih =>
      let _ : Small.{v, u} ↥(S n) := ih
      exact inferInstance
  let Y : Set X := ⋃ n : ℕ, S n
  have hSmall_Y : Small.{v, u} ↥Y :=
    @small_iUnion.{v} _ _ inferInstance S hSmall_S
  have hoY : o ∈ Y := Set.mem_iUnion.mpr ⟨0, Set.mem_singleton o⟩
  have hsmulY : ∀ (g : G) {x : X}, x ∈ Y → g • x ∈ Y := fun g x hx ↦ by
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨n + 1, Or.inl (Set.mem_iUnion.mpr ⟨g, x, hn, rfl⟩)⟩
  have hgeodY : ∀ {x y : X}, x ∈ Y → y ∈ Y →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, γ x y t ∈ Y := fun {x y} hx hy t ht ↦ by
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hx
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hy
    have hmono := monotone_nat_of_le_succ hS_mono
    exact Set.mem_iUnion.mpr ⟨max m k + 1, Or.inr (Set.mem_iUnion₂.mpr
      ⟨x, hmono (le_max_left m k) hm,
        Set.mem_iUnion₂.mpr ⟨y, hmono (le_max_right m k) hk, t, ht, rfl⟩⟩)⟩
  let _ : MulAction G Y :=
    { smul := fun g x ↦ ⟨g • x.val, hsmulY g x.property⟩
      one_smul := fun x ↦ Subtype.ext (one_smul G x.val)
      mul_smul := fun g h x ↦ Subtype.ext (mul_smul g h x.val) }
  let _ : IsIsometricSMul G Y := ⟨fun g ↦ Isometry.of_dist_eq fun x y ↦ dist_smul g x.val y.val⟩
  let _ : TauCeti.IsGeodesicSpace Y :=
    ⟨fun x y ↦ ⟨fun t ↦ if ht : t ∈ Set.Icc (0 : ℝ) 1 then
      ⟨γ x.val y.val t, hgeodY x.property y.property t ht⟩ else x,
      ⟨by simp [(hγ x.val y.val).source], by simp [(hγ x.val y.val).target], fun s hs t ht ↦ by
        simp only [hs, ht, ↓reduceDIte]; exact (hγ x.val y.val).dist_eq s hs t ht⟩⟩⟩
  have hacylY : MulAction.IsAcylindrical G Y :=
    hacyl.of_equivariant_isometry (isometry_subtypeVal (s := Y)) (fun _ _ ↦ rfl)
  have hlimY : (MulAction.limitSet G (⟨o, hoY⟩ : Y)).Infinite := by
    let bMap := roughGromovBoundaryMap
      (isometry_subtypeVal (s := Y)).isRoughIsometricEmbedding_zero (⟨o, hoY⟩ : Y)
    refine Set.Infinite.of_image (f := bMap) (hlim.mono fun ξ hξ ↦ ?_)
    obtain ⟨u, hu⟩ := MulAction.mem_limitSet_iff_exists_seq.mp hξ
    obtain ⟨hu', rfl⟩ := Metric.tendsto_inl_inr_iff.mp hu
    have huY :
        Metric.IsGromovSeq (⟨o, hoY⟩ : Y) (fun n ↦ ⟨u n • o, hsmulY (u n) hoY⟩) :=
      fun M ↦ by simpa only [← (isometry_subtypeVal (s := Y)).gromovProduct_eq] using hu' M
    exact ⟨Metric.GromovBoundary.mk _ huY,
      MulAction.mem_limitSet_iff_exists_seq.mpr ⟨u, Metric.tendsto_inl_mk huY⟩, rfl⟩
  let Z : Type v := @Shrink.{v, u} ↥Y hSmall_Y
  let eqv : ↥Y ≃ Z := @equivShrink.{v, u} ↥Y hSmall_Y
  let _ : PseudoMetricSpace Z := PseudoMetricSpace.induced eqv.symm inferInstance
  let iso : ↥Y ≃ᵢ Z :=
    ⟨eqv, Isometry.of_dist_eq fun x y ↦ by
      change dist (eqv.symm (eqv x)) (eqv.symm (eqv y)) = dist x y
      rw [eqv.symm_apply_apply, eqv.symm_apply_apply]⟩
  let _ : TauCeti.IsGeodesicSpace Z := TauCeti.IsGeodesicSpace.of_isometryEquiv iso
  let _ : MulAction H Z :=
    { smul := fun h z ↦ iso ((e.symm h) • iso.symm z)
      one_smul := fun z ↦ by
        change iso ((e.symm 1) • iso.symm z) = z
        rw [map_one, one_smul, iso.apply_symm_apply]
      mul_smul := fun h₁ h₂ z ↦ by
        change iso ((e.symm (h₁ * h₂)) • iso.symm z) =
          iso ((e.symm h₁) • iso.symm (iso ((e.symm h₂) • iso.symm z)))
        rw [map_mul, mul_smul, iso.symm_apply_apply] }
  let _ : IsIsometricSMul H Z :=
    ⟨fun h ↦ Isometry.of_dist_eq fun z₁ z₂ ↦ by
      change dist (iso ((e.symm h) • iso.symm z₁))
        (iso ((e.symm h) • iso.symm z₂)) = dist z₁ z₂
      rw [iso.dist_eq, dist_smul, iso.symm.dist_eq]⟩
  let _ : Metric.IsGromovHyperbolic Z := iso.isGromovHyperbolic_iff.mp inferInstance
  have hequiv : ∀ (g : G) (y : Y), iso (g • y) = e g • iso y := fun g y ↦ by
    change iso (g • y) = iso ((e.symm (e g)) • iso.symm (iso y))
    rw [e.symm_apply_apply, iso.symm_apply_apply]
  exact ⟨Z, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    isAcylindrical_of_mulEquiv_isometry e iso.isometry iso.surjective hequiv hacylY,
    iso ⟨o, hoY⟩, infinite_limitSet_of_equivariant_isometry e iso.isometry hequiv hlimY⟩

/-- Acylindrical hyperbolicity is invariant under group isomorphisms across arbitrary universes. -/
theorem isAcylindricallyHyperbolic_congr {G : Type u} {H : Type v} [Group G] [Group H]
    (e : G ≃* H) :
    IsAcylindricallyHyperbolic G ↔ IsAcylindricallyHyperbolic H :=
  ⟨isAcylindricallyHyperbolic_of_mulEquiv e, isAcylindricallyHyperbolic_of_mulEquiv e.symm⟩

private def mulCayleyMulEquivIso {G : Type u} {H : Type v} [Group G] [Group H] (e : G ≃* H)
    (S : Set G) :
    SimpleGraph.mulCayley S ≃g SimpleGraph.mulCayley (e '' S) where
  toEquiv := e.toEquiv
  map_rel_iff' {a b} := by
    dsimp only [MulEquiv.toEquiv_eq_coe, Equiv.toFun_as_coe, EquivLike.coe_coe]
    rw [SimpleGraph.mulCayley_adj, SimpleGraph.mulCayley_adj, ne_eq, ne_eq,
      e.apply_eq_iff_eq, Set.mem_image, Set.mem_image]
    refine and_congr_right fun _ ↦ or_congr ?_ ?_
    · refine ⟨fun ⟨x, hx, h⟩ ↦ ?_, fun h ↦ ⟨a⁻¹ * b, h, by simp⟩⟩
      rw [← map_inv, ← map_mul] at h; exact e.injective h ▸ hx
    · refine ⟨fun ⟨x, hx, h⟩ ↦ ?_, fun h ↦ ⟨b⁻¹ * a, h, by simp⟩⟩
      rw [← map_inv, ← map_mul] at h; exact e.injective h ▸ hx

private lemma hasHyperbolicAcylindricalCayley_of_mulEquiv {G : Type u} {H : Type v}
    [Group G] [Group H] (e : G ≃* H) (hG : HasHyperbolicAcylindricalCayley G) :
    HasHyperbolicAcylindricalCayley H := by
  obtain ⟨S, hS, hhyp, hacyl, hlim⟩ := hG
  have hS' : Subgroup.closure (e '' S) = ⊤ := by
    change Subgroup.closure (e.toMonoidHom '' S) = ⊤
    rw [← MonoidHom.map_closure, hS, Subgroup.map_top_of_surjective _ e.surjective]
  let _ : Fact (SimpleGraph.mulCayley S).Connected :=
    ⟨SimpleGraph.mulCayley_connected_iff.mpr hS⟩
  let _ : Fact (SimpleGraph.mulCayley (e '' S)).Connected :=
    ⟨SimpleGraph.mulCayley_connected_iff.mpr hS'⟩
  let iso := (mulCayleyMulEquivIso e S).toUnitMetricGraphCombIso.toIsometryEquiv
  have hequiv : ∀ (g : G) (x : (SimpleGraph.mulCayley S).toUnitMetricGraph.Point),
      iso (g • x) = e g • iso x := by
    intro g x
    have hiso : (mulCayleyMulEquivIso e S).comp (SimpleGraph.mulCayleyLeftIso S g) =
        (SimpleGraph.mulCayleyLeftIso (e '' S) (e g)).comp (mulCayleyMulEquivIso e S) := by
      ext y; simp [mulCayleyMulEquivIso, map_mul]
    change (mulCayleyMulEquivIso e S).toUnitMetricGraphCombIso.pointEquiv
        ((SimpleGraph.mulCayleyLeftIso S g).toUnitMetricGraphCombIso.pointEquiv x) =
      (SimpleGraph.mulCayleyLeftIso (e '' S) (e g)).toUnitMetricGraphCombIso.pointEquiv
        ((mulCayleyMulEquivIso e S).toUnitMetricGraphCombIso.pointEquiv x)
    rw [← SimpleGraph.Iso.toUnitMetricGraphCombIso_trans_pointEquiv,
      ← SimpleGraph.Iso.toUnitMetricGraphCombIso_trans_pointEquiv,
      ← SimpleGraph.Iso.comp_toUnitMetricGraphCombIso,
      ← SimpleGraph.Iso.comp_toUnitMetricGraphCombIso, hiso]
  let _ : Metric.IsGromovHyperbolic (SimpleGraph.mulCayley (e '' S)).toUnitMetricGraph.Point :=
    iso.isGromovHyperbolic_iff.mp hhyp
  have h1 : iso (MetricGraph.Point.vertex (1 : G) :
      (SimpleGraph.mulCayley S).toUnitMetricGraph.Point) =
      (MetricGraph.Point.vertex (1 : H) :
        (SimpleGraph.mulCayley (e '' S)).toUnitMetricGraph.Point) := by
    change (MetricGraph.Point.vertex (e 1) : _) = _; rw [map_one]
  exact ⟨e '' S, hS', inferInstance,
    isAcylindrical_of_mulEquiv_isometry e iso.isometry iso.surjective hequiv hacyl,
    h1 ▸ infinite_limitSet_of_equivariant_isometry e iso.isometry hequiv hlim⟩

/-- Having a hyperbolic acylindrical Cayley graph is invariant under group isomorphisms across
arbitrary universes. -/
theorem hasHyperbolicAcylindricalCayley_congr {G : Type u} {H : Type v} [Group G] [Group H]
    (e : G ≃* H) :
    HasHyperbolicAcylindricalCayley G ↔ HasHyperbolicAcylindricalCayley H :=
  ⟨hasHyperbolicAcylindricalCayley_of_mulEquiv e,
    hasHyperbolicAcylindricalCayley_of_mulEquiv e.symm⟩

/-! ### 3. Minasyan–Osin Finite-Kernel Quotient Stability -/

private lemma closure_quotient_image_eq_top {G : Type*} [Group G] (K : Subgroup G) [K.Normal]
    {S : Set G} (hS : Subgroup.closure S = ⊤) :
    Subgroup.closure (QuotientGroup.mk '' S : Set (G ⧸ K)) = ⊤ := by
  change Subgroup.closure (QuotientGroup.mk' K '' S) = ⊤
  rw [← MonoidHom.map_closure, hS,
    Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective K)]

private lemma walk_cast_left_length {V : Type*} {Γ : SimpleGraph V} {a b c : V}
    (h : a = b) (w : Γ.Walk b c) : (h.symm ▸ w).length = w.length := by
  subst h; rfl

private lemma exists_mulCayley_walk_proj {G : Type*} [Group G] (K : Subgroup G) [K.Normal]
    (S : Set G) {x y : G} (w : (SimpleGraph.mulCayley S).Walk x y) :
    ∃ w' : (SimpleGraph.mulCayley (QuotientGroup.mk '' S : Set (G ⧸ K))).Walk
      (QuotientGroup.mk x) (QuotientGroup.mk y), w'.length ≤ w.length := by
  induction w with
  | nil => exact ⟨.nil, le_rfl⟩
  | @cons a b c hadj q ih =>
    obtain ⟨q', hq'⟩ := ih
    by_cases heq : (QuotientGroup.mk a : G ⧸ K) = QuotientGroup.mk b
    · exact ⟨heq.symm ▸ q', by rw [walk_cast_left_length heq q']; simp; omega⟩
    · have hadj' : (SimpleGraph.mulCayley (QuotientGroup.mk '' S : Set (G ⧸ K))).Adj
          (QuotientGroup.mk a) (QuotientGroup.mk b) := by
        rcases (SimpleGraph.mulCayley_adj S a b).mp hadj with ⟨-, h₁ | h₂⟩
        · refine (SimpleGraph.mulCayley_adj _ _ _).mpr ⟨heq, Or.inl ?_⟩
          rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul]; exact ⟨a⁻¹ * b, h₁, rfl⟩
        · refine (SimpleGraph.mulCayley_adj _ _ _).mpr ⟨heq, Or.inr ?_⟩
          rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul]; exact ⟨b⁻¹ * a, h₂, rfl⟩
      exact ⟨.cons hadj' q', by simp; omega⟩

private lemma mulCayley_quotient_dist_le {G : Type*} [Group G] (K : Subgroup G) [K.Normal]
    (S : Set G) (hconn : (SimpleGraph.mulCayley S).Connected) (x y : G) :
    (SimpleGraph.mulCayley (QuotientGroup.mk '' S : Set (G ⧸ K))).dist
      (QuotientGroup.mk x) (QuotientGroup.mk y) ≤ (SimpleGraph.mulCayley S).dist x y := by
  obtain ⟨w, hw⟩ := hconn.exists_walk_length_eq_dist x y
  obtain ⟨w', hw'⟩ := exists_mulCayley_walk_proj K S w
  exact (SimpleGraph.dist_le w').trans (hw'.trans_eq hw)

private lemma exists_mulCayley_walk_lift {G : Type*} [Group G] (K : Subgroup G) [K.Normal]
    (S : Set G) {u' v' : G ⧸ K}
    (w' : (SimpleGraph.mulCayley (QuotientGroup.mk '' S : Set (G ⧸ K))).Walk u' v') :
    ∀ u : G, QuotientGroup.mk u = u' →
      ∃ v : G, QuotientGroup.mk v = v' ∧
        ∃ w : (SimpleGraph.mulCayley S).Walk u v, w.length = w'.length := by
  induction w' with
  | nil => exact fun u hu ↦ ⟨u, hu, .nil, rfl⟩
  | @cons a' b' c' hadj q' ih =>
    intro u hu
    rcases (SimpleGraph.mulCayley_adj _ a' b').mp hadj with
        ⟨hne, ⟨s, hs, hsq⟩ | ⟨s, hs, hsq⟩⟩
    · set z := u * s
      have hz : QuotientGroup.mk z = b' := by
        rw [QuotientGroup.mk_mul, hu, hsq, mul_inv_cancel_left]
      have hadj_uz : (SimpleGraph.mulCayley S).Adj u z :=
        (SimpleGraph.mulCayley_adj S u z).mpr
          ⟨fun h ↦ hne (by rw [← hu, h, hz]), Or.inl (by simp [z, hs])⟩
      obtain ⟨v, hv, q, hq⟩ := ih z hz
      exact ⟨v, hv, .cons hadj_uz q, by simp [hq]⟩
    · set z := u * s⁻¹
      have hz : QuotientGroup.mk z = b' := by
        rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, hu, hsq]; group
      have hadj_uz : (SimpleGraph.mulCayley S).Adj u z :=
        (SimpleGraph.mulCayley_adj S u z).mpr
          ⟨fun h ↦ hne (by rw [← hu, h, hz]), Or.inr (by simp [z, hs])⟩
      obtain ⟨v, hv, q, hq⟩ := ih z hz
      exact ⟨v, hv, .cons hadj_uz q, by simp [hq]⟩

private lemma exists_quotient_dist_lift {G : Type*} [Group G] (K : Subgroup G) [K.Normal]
    (S : Set G)
    (hconn' : (SimpleGraph.mulCayley (QuotientGroup.mk '' S : Set (G ⧸ K))).Connected)
    (x : G) (y' : G ⧸ K) :
    ∃ v : G, QuotientGroup.mk v = y' ∧
      (SimpleGraph.mulCayley S).dist x v ≤
        (SimpleGraph.mulCayley (QuotientGroup.mk '' S : Set (G ⧸ K))).dist
          (QuotientGroup.mk x) y' := by
  obtain ⟨w', hw'⟩ := hconn'.exists_walk_length_eq_dist (QuotientGroup.mk x) y'
  obtain ⟨v, hv, w, hw⟩ := exists_mulCayley_walk_lift K S w' x rfl
  exact ⟨v, hv, (SimpleGraph.dist_le w).trans_eq (hw.trans hw')⟩

private lemma mulCayley_dist_self_mul {G : Type*} [Group G] (S : Set G) (y k : G) :
    (SimpleGraph.mulCayley S).dist y (y * k) = (SimpleGraph.mulCayley S).dist 1 k := by
  simpa using (SimpleGraph.mulCayleyLeftIso S y).dist_eq 1 k

private lemma exists_mulCayley_dist_one_bound {G : Type*} [Group G] (S : Set G)
    (K : Subgroup G) [Finite K] :
    ∃ C : ℕ, ∀ k ∈ K, (SimpleGraph.mulCayley S).dist 1 k ≤ C := by
  classical
  let _ := Fintype.ofFinite K
  exact ⟨Finset.univ.sup fun k : K ↦ (SimpleGraph.mulCayley S).dist 1 k.val, fun k hk ↦
    Finset.le_sup (f := fun k : K ↦ (SimpleGraph.mulCayley S).dist 1 k.val)
      (Finset.mem_univ ⟨k, hk⟩)⟩

private noncomputable def cayleyAnchorVertex {G : Type*} [Group G] (S : Set G) :
    (SimpleGraph.mulCayley S).toUnitMetricGraph.Point → G
  | .vertex g => g
  | .edge e _ => (SimpleGraph.mulCayley S).toUnitMetricGraph.src e
  | .ray r _ => Empty.elim r

private lemma dist_cayleyAnchorVertex_le {G : Type*} [Group G] (S : Set G)
    [Fact (SimpleGraph.mulCayley S).Connected]
    (x : (SimpleGraph.mulCayley S).toUnitMetricGraph.Point) :
    dist x (.vertex (cayleyAnchorVertex S x) :
      (SimpleGraph.mulCayley S).toUnitMetricGraph.Point) ≤ 1 := by
  cases x with
  | vertex _ => simp [cayleyAnchorVertex]
  | ray r _ => exact Empty.elim r
  | edge e t =>
    let G₀ := (SimpleGraph.mulCayley S).toUnitMetricGraph
    have hd := G₀.dist_edgeMap_le e t.val 0
    rw [G₀.edgeMap_coe_Ioo e t, G₀.edgeMap_zero e, zero_sub, abs_neg, abs_of_pos t.property.1] at hd
    exact hd.trans t.property.2.le

/-- **Minasyan–Osin finite-kernel quotient theorem**: if `G` has a hyperbolic acylindrical Cayley
graph and `K` is a finite normal subgroup of `G`, then the quotient `G ⧸ K` also has a hyperbolic
acylindrical Cayley graph. -/
theorem HasHyperbolicAcylindricalCayley.quotient_of_finite {G : Type u} [Group G]
    (hG : HasHyperbolicAcylindricalCayley G) (K : Subgroup G) [K.Normal] [Finite K] :
    HasHyperbolicAcylindricalCayley (G ⧸ K) := by
  obtain ⟨S, hS, hhyp, hacyl, hlim⟩ := hG
  have hconn : (SimpleGraph.mulCayley S).Connected := SimpleGraph.mulCayley_connected_iff.mpr hS
  let _ : Fact (SimpleGraph.mulCayley S).Connected := ⟨hconn⟩
  set S' : Set (G ⧸ K) := QuotientGroup.mk '' S
  have hS' : Subgroup.closure S' = ⊤ := closure_quotient_image_eq_top K hS
  have hconn' : (SimpleGraph.mulCayley S').Connected := SimpleGraph.mulCayley_connected_iff.mpr hS'
  let _ : Fact (SimpleGraph.mulCayley S').Connected := ⟨hconn'⟩
  obtain ⟨C, hC⟩ := exists_mulCayley_dist_one_bound S K
  let X := (SimpleGraph.mulCayley S).toUnitMetricGraph.Point
  let Y := (SimpleGraph.mulCayley S').toUnitMetricGraph.Point
  let φ : X → Y := fun x ↦ .vertex (QuotientGroup.mk (cayleyAnchorVertex S x))
  have hφ_qi : Metric.IsQuasiIsometry 1 ((C : ℝ) + 2) φ := by
    refine ⟨⟨le_rfl, by positivity, fun x₁ x₂ ↦ ?_⟩, fun y ↦ ?_⟩
    · set v₁ := cayleyAnchorVertex S x₁; set v₂ := cayleyAnchorVertex S x₂
      have hd1 := dist_cayleyAnchorVertex_le S x₁
      have hd2 := dist_cayleyAnchorVertex_le S x₂
      have htri1 :
          dist (MetricGraph.Point.vertex v₁ : X) (.vertex v₂) ≤ dist x₁ x₂ + 2 := by
        rw [dist_comm] at hd1
        linarith [dist_triangle4 (MetricGraph.Point.vertex v₁ : X) x₁ x₂ (.vertex v₂)]
      have htri2 :
          dist x₁ x₂ ≤ dist (MetricGraph.Point.vertex v₁ : X) (.vertex v₂) + 2 := by
        rw [dist_comm] at hd2
        linarith [dist_triangle4 x₁ (MetricGraph.Point.vertex v₁ : X) (.vertex v₂) x₂]
      have hup :
          dist (φ x₁) (φ x₂) ≤ dist (MetricGraph.Point.vertex v₁ : X) (.vertex v₂) := by
        dsimp only [φ]
        rw [SimpleGraph.dist_toUnitMetricGraph_vertex_vertex,
          SimpleGraph.dist_toUnitMetricGraph_vertex_vertex]
        exact_mod_cast mulCayley_quotient_dist_le K S hconn v₁ v₂
      have hlo : dist (MetricGraph.Point.vertex v₁ : X) (.vertex v₂) ≤
          dist (φ x₁) (φ x₂) + C := by
        dsimp only [φ]
        rw [SimpleGraph.dist_toUnitMetricGraph_vertex_vertex,
          SimpleGraph.dist_toUnitMetricGraph_vertex_vertex]
        obtain ⟨w, hw, hdw⟩ := exists_quotient_dist_lift K S hconn' v₁ (QuotientGroup.mk v₂)
        have hdwk : (SimpleGraph.mulCayley S).dist w v₂ ≤ C := by
          rw [(SimpleGraph.mulCayley S).dist_comm,
            show w = v₂ * (v₂⁻¹ * w) from (mul_inv_cancel_left v₂ w).symm,
            mulCayley_dist_self_mul]
          exact hC _ (QuotientGroup.eq.mp hw.symm)
        exact_mod_cast (hconn.dist_triangle (u := v₁) (v := w) (w := v₂)).trans
          (Nat.add_le_add hdw hdwk)
      rw [inv_one, one_mul]; exact ⟨by linarith, by linarith⟩
    · obtain ⟨v', hv'⟩ := SimpleGraph.exists_vertex_dist_le_half y
      obtain ⟨v, rfl⟩ := QuotientGroup.mk_surjective v'
      exact ⟨.vertex v, by simpa [φ, cayleyAnchorVertex] using hv'.trans (by linarith)⟩
  let _ : Metric.IsGromovHyperbolic Y :=
    hφ_qi.isGromovHyperbolic_iff_of_isGeodesicSpace.mp hhyp
  have hacyl' : MulAction.IsAcylindrical (G ⧸ K) Y := by
    refine ⟨fun ε hε ↦ ?_⟩
    obtain ⟨R₀, hR₀, N, hbound⟩ := hacyl.acylindrical (ε + 1 + C) (by positivity)
    refine ⟨R₀ + 1, by linarith, N, fun p₁ p₂ hp ↦ ?_⟩
    obtain ⟨xK, hxK⟩ := SimpleGraph.exists_vertex_dist_le_half p₁
    obtain ⟨yK, hyK⟩ := SimpleGraph.exists_vertex_dist_le_half p₂
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective xK
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective yK
    have hxK' : dist p₁ (.vertex (QuotientGroup.mk x) : Y) ≤ 1 / 2 := dist_comm _ p₁ ▸ hxK
    have hyK' : dist p₂ (.vertex (QuotientGroup.mk y) : Y) ≤ 1 / 2 := dist_comm _ p₂ ▸ hyK
    have hsub1 : MulAction.coarseDoubleStabilizer (G ⧸ K) ε p₁ p₂ ⊆
        MulAction.coarseDoubleStabilizer (G ⧸ K) (ε + 1)
          (MetricGraph.Point.vertex (QuotientGroup.mk x) : Y)
          (.vertex (QuotientGroup.mk y)) := by
      simpa [two_mul] using
        MulAction.coarseDoubleStabilizer_subset_of_dist (G := G ⧸ K) hxK' hyK'
    have hdist_xy : R₀ ≤ dist (MetricGraph.Point.vertex x : X) (.vertex y) := by
      have htri : R₀ ≤ dist (MetricGraph.Point.vertex (QuotientGroup.mk x) : Y)
          (.vertex (QuotientGroup.mk y)) := by
        linarith [dist_triangle4 p₁ (MetricGraph.Point.vertex (QuotientGroup.mk x) : Y)
          (.vertex (QuotientGroup.mk y)) p₂]
      simp only [SimpleGraph.dist_toUnitMetricGraph_vertex_vertex] at htri ⊢
      exact htri.trans (by exact_mod_cast mulCayley_quotient_dist_le K S hconn x y)
    obtain ⟨hfin, hcard⟩ :=
      hbound (MetricGraph.Point.vertex x : X) (.vertex y) hdist_xy
    have himg : MulAction.coarseDoubleStabilizer (G ⧸ K) (ε + 1)
          (MetricGraph.Point.vertex (QuotientGroup.mk x) : Y)
          (.vertex (QuotientGroup.mk y)) ⊆
        QuotientGroup.mk '' MulAction.coarseDoubleStabilizer G (ε + 1 + C)
          (MetricGraph.Point.vertex x : X) (.vertex y) := by
      intro gK hgK
      rw [MulAction.mem_coarseDoubleStabilizer_iff, SimpleGraph.smul_mulCayley_vertex,
        SimpleGraph.smul_mulCayley_vertex] at hgK
      obtain ⟨v, hv, hdv⟩ := exists_quotient_dist_lift K S hconn' x (gK * QuotientGroup.mk x)
      set g := v * x⁻¹
      have hgK_eq : QuotientGroup.mk g = gK := by
        rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, hv, mul_inv_cancel_right]
      refine ⟨g, ?_, hgK_eq⟩
      rw [MulAction.mem_coarseDoubleStabilizer_iff, SimpleGraph.smul_mulCayley_vertex,
        SimpleGraph.smul_mulCayley_vertex]
      refine ⟨?_, ?_⟩
      · have hdx : dist (MetricGraph.Point.vertex x : X) (.vertex (g * x)) ≤ ε + 1 := by
          rw [inv_mul_cancel_right v x]
          have h1 : dist (MetricGraph.Point.vertex x : X) (.vertex v) ≤
              dist (MetricGraph.Point.vertex (QuotientGroup.mk x) : Y)
                (.vertex (gK * QuotientGroup.mk x)) := by
            simp only [SimpleGraph.dist_toUnitMetricGraph_vertex_vertex]; exact_mod_cast hdv
          linarith [hgK.1]
        linarith [show (0 : ℝ) ≤ C by positivity]
      · obtain ⟨w, hw, hdw⟩ := exists_quotient_dist_lift K S hconn' y (gK * QuotientGroup.mk y)
        have hdwk : dist (MetricGraph.Point.vertex w : X) (.vertex (g * y)) ≤ C := by
          rw [dist_comm, SimpleGraph.dist_toUnitMetricGraph_vertex_vertex,
            show w = g * y * ((g * y)⁻¹ * w) from (mul_inv_cancel_left (g * y) w).symm,
            mulCayley_dist_self_mul]
          exact_mod_cast hC _ (QuotientGroup.eq.mp (by rw [QuotientGroup.mk_mul, hgK_eq, hw]))
        have hdyw : dist (MetricGraph.Point.vertex y : X) (.vertex w) ≤ ε + 1 :=
          (by simp only [SimpleGraph.dist_toUnitMetricGraph_vertex_vertex]; exact_mod_cast hdw :
            dist (MetricGraph.Point.vertex y : X) (.vertex w) ≤
              dist (MetricGraph.Point.vertex (QuotientGroup.mk y) : Y)
                (.vertex (gK * QuotientGroup.mk y))).trans hgK.2
        linarith [dist_triangle (MetricGraph.Point.vertex y : X) (.vertex w) (.vertex (g * y))]
    exact ⟨(hfin.image QuotientGroup.mk).subset (hsub1.trans himg),
      (Set.ncard_le_ncard (hsub1.trans himg) (hfin.image QuotientGroup.mk)).trans
        ((Set.ncard_image_le hfin).trans hcard)⟩
  have hlim' :
      (MulAction.limitSet (G ⧸ K) (MetricGraph.Point.vertex (1 : G ⧸ K) : Y)).Infinite := by
    have hinj := injective_roughGromovBoundaryMap
      (hφ_qi.1 : Metric.IsRoughIsometricEmbedding ((C : ℝ) + 2) φ)
      (MetricGraph.Point.vertex (1 : G) : X)
    have h1 : φ (MetricGraph.Point.vertex (1 : G) : X) =
        (MetricGraph.Point.vertex (1 : G ⧸ K) : Y) := by simp [φ, cayleyAnchorVertex]
    have hinfY : (Set.univ : Set
        (Metric.GromovBoundary (MetricGraph.Point.vertex (1 : G ⧸ K) : Y))).Infinite :=
      h1 ▸ (hlim.image hinj.injOn).mono (Set.subset_univ _)
    rwa [SimpleGraph.limitSet_mulCayley_eq_univ S']
  exact ⟨S', hS', inferInstance, hacyl', hlim'⟩

/-! ### 4. Finite-Generator Acylindricity and Concrete Witnesses (under standard Lean axioms) -/

private lemma mulCayley_range_dist {G ι : Type*} [Group G] (P : Group.Generators G ι) (u v : G) :
    (SimpleGraph.mulCayley (Set.range P.val)).dist u v = P.wordLength (u⁻¹ * v) := by
  rw [← P.mulCayley_def, P.dist_mulCayley]

/-- For any finite generating family `P : Group.Generators G ι` (`[Finite ι]`), the canonical
left-multiplication action of `G` on
`(SimpleGraph.mulCayley (Set.range P.val)).toUnitMetricGraph.Point` is acylindrical. -/
theorem Generators.isAcylindrical_mulCayley_of_finite {G ι : Type*} [Group G] [Finite ι]
    (P : Group.Generators G ι) :
    let _ : Fact (SimpleGraph.mulCayley (Set.range P.val)).Connected :=
      ⟨SimpleGraph.mulCayley_connected_iff.mpr P.closure_eq_top⟩
    MulAction.IsAcylindrical G
      (SimpleGraph.mulCayley (Set.range P.val)).toUnitMetricGraph.Point := by
  let _ : Fact (SimpleGraph.mulCayley (Set.range P.val)).Connected :=
    ⟨SimpleGraph.mulCayley_connected_iff.mpr P.closure_eq_top⟩
  refine ⟨fun ε hε ↦
    ⟨0, le_rfl, (P.closedWordBall ⌊ε + 1⌋₊).ncard, fun x y _ ↦ ?_⟩⟩
  obtain ⟨v, hv⟩ := SimpleGraph.exists_vertex_dist_le_half x
  have hsub : MulAction.coarseDoubleStabilizer G ε x y ⊆
      (fun h : G ↦ v * h * v⁻¹) '' P.closedWordBall ⌊ε + 1⌋₊ := by
    intro g hg
    rw [MulAction.mem_coarseDoubleStabilizer_iff] at hg
    have hdv : dist (MetricGraph.Point.vertex v :
        (SimpleGraph.mulCayley (Set.range P.val)).toUnitMetricGraph.Point) (g • .vertex v) ≤
        ε + 1 := by
      have hgv : dist (g • x) (g • (MetricGraph.Point.vertex v :
          (SimpleGraph.mulCayley (Set.range P.val)).toUnitMetricGraph.Point)) ≤ 1 / 2 := by
        rw [dist_smul, dist_comm]; exact hv
      linarith [dist_triangle4 (MetricGraph.Point.vertex v :
        (SimpleGraph.mulCayley (Set.range P.val)).toUnitMetricGraph.Point)
        x (g • x) (g • .vertex v)]
    rw [SimpleGraph.smul_mulCayley_vertex, SimpleGraph.dist_toUnitMetricGraph_vertex_vertex,
      mulCayley_range_dist P] at hdv
    refine ⟨v⁻¹ * g * v, P.mem_closedWordBall_iff.mpr ?_, by group⟩
    rw [mul_assoc]
    exact (Nat.le_floor_iff (by positivity)).mpr hdv
  have hfin : ((fun h : G ↦ v * h * v⁻¹) '' P.closedWordBall ⌊ε + 1⌋₊).Finite :=
    (P.finite_closedWordBall ⌊ε + 1⌋₊).image _
  exact ⟨hfin.subset hsub, (Set.ncard_le_ncard hsub hfin).trans
    (Set.ncard_image_le (P.finite_closedWordBall ⌊ε + 1⌋₊))⟩

private lemma isReduced_replicate {α : Type*} (k : ℕ) (a : α × Bool) :
    FreeGroup.IsReduced (List.replicate k a) := by
  induction k with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [List.replicate_succ, List.replicate_succ, FreeGroup.IsReduced, List.isChain_cons_cons]
      exact ⟨by simp, ih⟩

private lemma isReduced_replicate_zero_append_one (k m : ℕ) :
    FreeGroup.IsReduced
      (List.replicate k ((0 : Fin 2), true) ++ List.replicate m ((1 : Fin 2), true)) := by
  refine List.isChain_append.mpr ⟨isReduced_replicate k _, isReduced_replicate m _, ?_⟩
  intro x hx y hy
  rw [List.getLast?_replicate] at hx; rw [List.head?_replicate] at hy
  split at hx <;> [simp at hx; split at hy <;>
    [simp at hy; (rw [Option.mem_def, Option.some.injEq] at hx hy; subst hx hy; simp)]]

private lemma toWord_of_zero_pow_mul_of_one_pow (k m : ℕ) :
    ((FreeGroup.of (0 : Fin 2)) ^ k * (FreeGroup.of (1 : Fin 2)) ^ m).toWord =
      List.replicate k ((0 : Fin 2), true) ++ List.replicate m ((1 : Fin 2), true) := by
  rw [FreeGroup.of, FreeGroup.of, FreeGroup.pow_mk, FreeGroup.pow_mk,
    List.flatten_replicate_singleton, List.flatten_replicate_singleton,
    FreeGroup.mul_mk, FreeGroup.toWord_mk]
  exact (isReduced_replicate_zero_append_one k m).reduce_eq

private lemma commonPrefixLength_replicate_append {α : Type*} [DecidableEq α]
    (k : ℕ) (a : α) (l₁ l₂ : List α) :
    List.commonPrefixLength (List.replicate k a ++ l₁) (List.replicate k a ++ l₂) =
      k + List.commonPrefixLength l₁ l₂ := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, ih]; omega

private lemma commonPrefixLength_replicate_self {α : Type*} [DecidableEq α]
    (m n : ℕ) (a : α) :
    List.commonPrefixLength (List.replicate m a) (List.replicate n a) = min m n := by
  induction m generalizing n with
  | zero => simp
  | succ m ih => cases n with | zero => simp | succ n => simp [List.replicate_succ, ih]

/-- The free group `FreeGroup (Fin 2)` admits a hyperbolic acylindrical Cayley graph (with
respect to the standard basis `{FreeGroup.of 0, FreeGroup.of 1}`). -/
theorem hasHyperbolicAcylindricalCayley_freeGroup_fin_two :
    HasHyperbolicAcylindricalCayley (FreeGroup (Fin 2)) := by
  let P := FreeGroup.basisGenerators (Fin 2)
  let S : Set (FreeGroup (Fin 2)) := Set.range P.val
  have hS : Subgroup.closure S = ⊤ := P.closure_eq_top
  let _ : Fact (SimpleGraph.mulCayley S).Connected :=
    ⟨SimpleGraph.mulCayley_connected_iff.mpr hS⟩
  have hgp_eq : ∀ o' x' y' : (SimpleGraph.mulCayley S).WithGraphDist,
      Metric.gromovProduct o' x' y' =
        (List.commonPrefixLength (o'.toVert⁻¹ * x'.toVert).toWord
          (o'.toVert⁻¹ * y'.toVert).toWord : ℝ) := by
    intro o' x' y'
    set u := o'.toVert⁻¹ * x'.toVert; set v := o'.toVert⁻¹ * y'.toVert
    have huv : u⁻¹ * v = x'.toVert⁻¹ * y'.toVert := by dsimp only [u, v]; group
    have hnorm := FreeGroup.norm_inv_mul_add_two_mul_commonPrefixLength u v
    rw [huv] at hnorm
    have hd : ∀ a b : (SimpleGraph.mulCayley S).WithGraphDist,
        dist a b = ((a.toVert⁻¹ * b.toVert).norm : ℝ) := fun a b ↦ by
      rw [SimpleGraph.dist_withGraphDist, SimpleGraph.realDist_def,
        mulCayley_range_dist P, FreeGroup.wordLength_basisGenerators]
    rw [Metric.gromovProduct_eq, hd o' x', hd o' y', hd x' y']
    have hreal : ((u.norm : ℝ) + (v.norm : ℝ) - ((x'.toVert⁻¹ * y'.toVert).norm : ℝ)) =
        2 * (List.commonPrefixLength u.toWord v.toWord : ℝ) := by
      exact_mod_cast (by omega : (u.norm : ℤ) + (v.norm : ℤ) -
        ((x'.toVert⁻¹ * y'.toVert).norm : ℤ) =
        2 * (List.commonPrefixLength u.toWord v.toWord : ℤ))
    linarith
  have hhyp_graph : Metric.IsGromovHyperbolic (SimpleGraph.mulCayley S).WithGraphDist := by
    refine ⟨0, le_rfl, fun w x y z ↦ ?_⟩
    rw [hgp_eq w x y, hgp_eq w y z, hgp_eq w x z, sub_zero]
    exact_mod_cast List.min_commonPrefixLength_le (w.toVert⁻¹ * x.toVert).toWord
      (w.toVert⁻¹ * y.toVert).toWord (w.toVert⁻¹ * z.toVert).toWord
  let _ : Metric.IsGromovHyperbolic (SimpleGraph.mulCayley S).toUnitMetricGraph.Point :=
    SimpleGraph.isGromovHyperbolic_withGraphDist_iff_toUnitMetricGraph.mp hhyp_graph
  let X := (SimpleGraph.mulCayley S).toUnitMetricGraph.Point
  let o : X := .vertex 1
  have hgp_vertex : ∀ x y : FreeGroup (Fin 2),
      Metric.gromovProduct o (.vertex x) (.vertex y) =
        (List.commonPrefixLength x.toWord y.toWord : ℝ) := fun x y ↦ by
    have h1 := hgp_eq (.ofVert 1) (.ofVert x) (.ofVert y)
    simp only [inv_one, one_mul] at h1
    simpa only [o, ← SimpleGraph.toUnitMetricGraphVertex_ofVert,
      SimpleGraph.isometry_toUnitMetricGraphVertex.gromovProduct_eq] using h1
  let u : ℕ → ℕ → FreeGroup (Fin 2) := fun k n ↦
    (FreeGroup.of (0 : Fin 2)) ^ k * (FreeGroup.of (1 : Fin 2)) ^ n
  have hseq : ∀ k : ℕ, Metric.IsGromovSeq o (fun n ↦ u k n • o) := fun k M ↦ by
    obtain ⟨N, hN⟩ := exists_nat_ge M
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    dsimp only [o, X]
    rw [SimpleGraph.smul_mulCayley_vertex, SimpleGraph.smul_mulCayley_vertex,
      mul_one, mul_one, hgp_vertex, toWord_of_zero_pow_mul_of_one_pow,
      toWord_of_zero_pow_mul_of_one_pow, commonPrefixLength_replicate_append,
      commonPrefixLength_replicate_self]
    exact hN.trans (by exact_mod_cast (by omega : N ≤ k + min m n))
  let ξ : ℕ → Metric.GromovBoundary o := fun k ↦
    Metric.GromovBoundary.mk (fun n ↦ u k n • o) (hseq k)
  have hinj : Function.Injective ξ := by
    intro k j hkj
    by_contra hne
    wlog hlt : k < j generalizing k j
    · exact this hkj.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    obtain ⟨N, hN⟩ :=
      (Metric.GromovBoundary.mk_eq_mk_iff (hseq k) (hseq (k + d + 1))).mp hkj ((k : ℝ) + 1)
    have hle := hN (N + 1) (by omega) N le_rfl
    dsimp only [o, X] at hle
    rw [SimpleGraph.smul_mulCayley_vertex, SimpleGraph.smul_mulCayley_vertex,
      mul_one, mul_one, hgp_vertex, toWord_of_zero_pow_mul_of_one_pow,
      toWord_of_zero_pow_mul_of_one_pow,
      show k + d + 1 = k + (d + 1) from Nat.add_assoc k d 1] at hle
    nth_rw 2 [List.replicate_add] at hle
    rw [List.append_assoc, commonPrefixLength_replicate_append] at hle
    have hzero : List.commonPrefixLength (List.replicate (N + 1) ((1 : Fin 2), true))
        (List.replicate (d + 1) ((0 : Fin 2), true) ++
          List.replicate N ((1 : Fin 2), true)) = 0 := by simp [List.replicate_succ]
    rw [hzero, add_zero] at hle; linarith
  have hlim : (MulAction.limitSet (FreeGroup (Fin 2)) o).Infinite :=
    (Set.infinite_range_of_injective hinj).mono (Set.range_subset_iff.mpr fun k ↦
      MulAction.mem_limitSet_iff_exists_seq.mpr ⟨u k, Metric.tendsto_inl_mk (hseq k)⟩)
  exact ⟨S, hS, inferInstance, P.isAcylindrical_mulCayley_of_finite, hlim⟩

/-- The free group `FreeGroup (Fin 2)` is acylindrically hyperbolic. -/
theorem isAcylindricallyHyperbolic_freeGroup_fin_two :
    IsAcylindricallyHyperbolic (FreeGroup (Fin 2)) :=
  hasHyperbolicAcylindricalCayley_freeGroup_fin_two.isAcylindricallyHyperbolic

/-- No finite group is acylindrically hyperbolic, since any isometric action of a finite group
has bounded orbits and hence an empty orbital limit set. -/
theorem not_isAcylindricallyHyperbolic_of_finite (G : Type u) [Group G] [Finite G] :
    ¬ IsAcylindricallyHyperbolic G := by
  rintro ⟨X, _, _, _, _, _, _, o, hlim⟩
  obtain ⟨ξ, hξ⟩ := hlim.nonempty
  obtain ⟨u, hu⟩ := MulAction.mem_limitSet_iff_exists_seq.mp hξ
  obtain ⟨hu', _⟩ := Metric.tendsto_inl_inr_iff.mp hu
  obtain ⟨B, hB⟩ := (Set.finite_range fun g : G ↦ dist o (g • o)).bddAbove
  obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hu'.tendsto_dist_atTop (B + 1)
  linarith [hB ⟨u N, rfl⟩, hN N le_rfl]

end Group
